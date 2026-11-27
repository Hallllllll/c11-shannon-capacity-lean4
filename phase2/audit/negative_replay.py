#!/usr/bin/env python3
"""Plan or run the two Lean certificate negative controls and a clean control."""

import argparse
from dataclasses import dataclass
from difflib import unified_diff
import hashlib
from itertools import combinations
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time
import tomllib


ROOT = Path("/root/shannon_phase2")
MATHLIB_REV = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def only(pattern, source):
    hits = list(re.finditer(pattern, source, re.MULTILINE))
    require(len(hits) == 1, f"expected one source match, found {len(hits)}: {pattern}")
    return hits[0]


def inside(root, relative):
    path = root / relative
    require(path.resolve().is_relative_to(root), f"path escapes {root}: {relative}")
    return path


def digest(path):
    with path.open("rb") as source:
        return hashlib.file_digest(source, "sha256").hexdigest()


def snapshot(root, exclude=(), *, metadata=False):
    values = {}

    def scan(directory):
        for path in sorted(directory.iterdir()):
            relative = path.relative_to(root)
            if path.name == ".git" or str(relative) in exclude:
                continue
            require(not path.is_symlink(), f"symlink in replay inputs: {path}")
            if path.is_dir():
                scan(path)
            else:
                require(path.is_file(), f"unexpected file type: {path}")
                if metadata:
                    stat = path.stat()
                    values[str(relative)] = [stat.st_size, stat.st_mtime_ns, stat.st_ctime_ns]
                else:
                    values[str(relative)] = digest(path)

    scan(root)
    return values


def write_json(path, data):
    path.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")


def vertex_word(vertex, n, width):
    return tuple(vertex // n**axis % n for axis in range(width))


def conflict(first, second, n):
    return all(abs(a - b) in (0, 1, n - 1) for a, b in zip(first, second))


def adjacency_change(rows, sep, n, width):
    require(type(rows) is list and all(type(row) is list for row in rows),
            "base rows must be lists")
    require(len(rows) == len(sep) and all(type(row) is list and len(row) == len(rows)
                and all(type(bit) is bool for bit in row) for row in sep), "invalid separation matrix")
    require(all(not sep[i][i] and all(sep[i][j] == sep[j][i] for j in range(i))
                for i in range(len(rows))), "separation must be symmetric and irreflexive")
    for row in rows:
        require(all(type(v) is int and 0 <= v < n**width for v in row)
                and len(row) == len(set(row)), "base input contains invalid or duplicate IDs")
        require(not any(conflict(vertex_word(x, n, width), vertex_word(y, n, width), n)
                        for x, y in combinations(row, 2)), "base input already has adjacency")

    # Prefer a first/last digit edge so the test exercises wraparound.
    for wrap in (True, False):
        for label, row in enumerate(rows):
            if len(row) < 2:
                continue
            neighbours = [vertex_word(v, n, width) for j, other in enumerate(rows)
                          if sep[label][j] for v in other]
            row_words = [vertex_word(v, n, width) for v in row]
            for peer in row:
                peer_word = vertex_word(peer, n, width)
                for axis, digit in enumerate(peer_word):
                    for step in (-1, 1):
                        neighbour = (digit + step) % n
                        if (abs(neighbour - digit) == n - 1) != wrap:
                            continue
                        new = peer + (neighbour - digit) * n**axis
                        if new in row:
                            continue
                        new_word = vertex_word(new, n, width)
                        if any(conflict(new_word, word, n) for word in neighbours):
                            continue
                        hits = [i for i, word in enumerate(row_words) if conflict(new_word, word, n)]
                        peer_index = row.index(peer)
                        if len(hits) > 2:
                            continue
                        ix = next((i for i in hits if i != peer_index),
                                  1 if peer_index == 0 else 0)
                        old = row[ix]
                        assert 0 <= new < n**width and new != peer and old != peer
                        assert [i for i in hits if i != ix] == [peer_index]
                        return label, ix, {
                            "family": label, "index": ix, "old": old, "new": new,
                            "peer": peer, "new_word": new_word, "peer_word": peer_word,
                            "axis": axis, "wraparound": wrap,
                        }
    raise ValueError("no in-range single-pair adjacency mutation preserving cross-row separation")


@dataclass
class Patch:
    file: str
    text: str
    pristine_sha256: str
    proof_line: int
    proposition: str
    witness: dict


def check_definitions(project, manifest, required):
    definition_hashes = {}
    for line in manifest.read_text(encoding="utf-8").splitlines():
        checksum, path = line.split(maxsplit=1)
        require(digest(inside(project, path)) == checksum, f"definition hash mismatch: {path}")
        definition_hashes[path] = checksum
    require(set(definition_hashes) >= required, "definition manifest is missing graph/checker files")


def plan(project, args):
    check_definitions(project, args.definitions, {
        "CheckedBase.lean", "CheckedTable.lean", "ShannonBounds/Defs.lean",
        "ShannonBounds/Lift.lean", "Spec.lean", "lean-toolchain",
    })
    cert = json.loads(args.certificate.read_bytes())
    n, width, count = int(cert["n"]), int(cert["base_dimension"]), int(cert["M"])
    require(n >= 3 and width > 0 and count > 0, "invalid n, width or M")
    if args.definitions.resolve() == FROZEN.resolve():
        require((n, width) == (11, 3), "frozen CheckedBase checks C11 to power 3")

    base = inside(project, args.base_file).read_bytes().decode("utf-8")
    width_match = only(r"^abbrev A := Fin ([0-9]+)$", base)
    alphabet = int(width_match[1])
    sep = cert["sep"]
    require(len(sep) == alphabet, "Lean alphabet differs from certificate")
    masks = only(r"^private def sepMasks : Array Nat := #(\[[\d\s,]+\])", base)[1]
    sep_masks = json.loads(masks)
    require(sep_masks == [sum((1 << j) for j, bit in enumerate(row) if bit) for row in sep],
            "Lean separation masks differ from certificate")
    only(r"^def sep \(i j : A\) : Bool :=\s*\(sepMasks\[i\.val\]\?\.getD 0\)\.testBit j\.val$", base)
    arrays = list(re.finditer(r"^(?:private )?def " + re.escape(args.row_array) + r"(?P<suffix>\d*)"
                             + r" : Array \(List Nat\) := #(?P<rows>\[\s*(?:\[[\d,\s]*\]\s*,?\s*)*\])",
                             base, re.MULTILINE))
    names = sorted(cert["bases"])
    require(len(arrays) == len(names) and names, "emitted base declarations do not match certificate")
    for ordinal, (name, array) in enumerate(zip(names, arrays)):
        rows = json.loads(re.sub(r",(?=\s*\])", "", array["rows"]))
        require(rows == cert["bases"][name], f"Lean base {name!r} differs from certificate")
        if ordinal:
            prefix = base[arrays[ordinal - 1].end():array.start()]
            require(re.search(r"^namespace Base" + str(ordinal) + r"$", prefix, re.MULTILINE),
                    f"unexpected base namespace for {name!r}")
    name = args.base_name or ("v" if "v" in names else names[0])
    require(name in names, f"unknown certificate base {name!r}")
    ordinal = names.index(name)
    array = arrays[ordinal]
    body = array["rows"]
    rows = cert["bases"][name]
    suffix = array["suffix"]
    require(suffix in ("", str(ordinal)), "unexpected emitted base suffix")
    accessor = "rows" + suffix
    row_array = args.row_array + suffix
    theorem = args.inside_theorem + suffix
    section_end = arrays[ordinal + 1].start() if ordinal + 1 < len(arrays) else len(base)
    section = base[array.end():section_end]
    only(r"^def " + accessor + r" \(i : A\) : List Nat := " + re.escape(row_array)
         + r"\[i\.val\]\?\.getD \[\]$", section)
    prop = f"inside ({accessor} i) = true"
    base_check = only(r"^theorem " + re.escape(theorem)
                      + r" : ∀ i, " + re.escape(prop) + r" := by decide$", section)
    label, ix, witness = adjacency_change(rows, sep, n, width)
    witness["base"] = name
    row_span = list(re.finditer(r"\[[\d,\s]*\]", body))[label]
    token = list(re.finditer(r"\d+", row_span[0]))[ix]
    start = array.start("rows") + row_span.start() + token.start()
    end = start + len(token[0])
    require(int(base[start:end]) == witness["old"], "wrong adjacency patch offset")
    patched_base = base[:start] + str(witness["new"]) + base[end:]
    require(patched_base.count("\n") == base.count("\n"), "adjacency patch moves proof line")
    adjacency = Patch(args.base_file, patched_base, hashlib.sha256(base.encode()).hexdigest(),
                      base.count("\n", 0, array.end() + base_check.start()) + 1,
                      prop, witness)

    return {"01-adjacent": adjacency, "02-m-plus-one": plan_claim(project, args, count)}


def plan_claim(project, args, count):
    claim = inside(project, args.claim_file).read_bytes().decode("utf-8")
    literal = only(r"^def M : (?:ℕ|Nat) :=\s+([0-9]+)[ \t]*$", claim)
    require(int(literal[1]) == count, "Lean M differs from certificate M")
    count_check = only(r"^(?:private )?theorem " + re.escape(args.count_theorem)
                       + r"\s*:\s*(rowWeight [^\n]+ = M) := by decide$", claim)
    start, end = literal.span(1)
    patched_claim = claim[:start] + str(count + 1) + claim[end:]
    return Patch(args.claim_file, patched_claim, hashlib.sha256(claim.encode()).hexdigest(),
                 claim.count("\n", 0, count_check.start(1)) + 1,
                 count_check[1], {"old": str(count), "new": str(count + 1)})


def intended_failure(log, patch):
    diagnostics = re.findall(r"^error: (.+)", log, re.MULTILINE)
    if len(diagnostics) != 2 or diagnostics[-1] != "build failed":
        return False
    # Lake can print a project-relative or absolute source path.
    target = re.search(r"^error: (?:[^\n]*/)?" + re.escape(patch.file) + ":"
                       + str(patch.proof_line) + r":\d+: Tactic `decide` proved that the proposition"
                       + r"\s+[^\n]*" + re.escape(patch.proposition) + r"\s+is false\b", log, re.MULTILINE)
    return bool(target)


def copy_project(project, copy, packages, source_hashes):
    copy.mkdir()
    for child in sorted(project.iterdir()):
        if child.name not in (".git", ".lake"):
            subprocess.run(["cp", "-a", "--reflink=auto", "--", child, copy], check=True)
    (copy / ".lake").mkdir()
    subprocess.run(["cp", "-a", "--reflink=auto", "--",
                    project / ".lake/build", copy / ".lake"], check=True)
    (copy / ".lake/packages").symlink_to(packages, target_is_directory=True)
    require(snapshot(copy, exclude=(".lake",)) == source_hashes, "scratch source mismatch")


def invalidate(copy, file):
    stem = Path(file).with_suffix("")
    for directory in ("lib/lean", "ir"):
        module = copy / ".lake/build" / directory / stem
        for path in module.parent.glob(module.name + ".*"):
            if path.is_file():
                path.unlink()


def package_guard(packages):
    if os.statvfs(packages).f_flag & os.ST_RDONLY:
        return []
    return [
        "unshare", "--mount", "--propagation", "private", "--", "bash", "-ceu",
        'mount --bind "$1" "$1"; mount -o remount,bind,ro "$1"; shift; exec "$@"',
        "--", str(packages),
    ]


def build(copy, guard, out, name, patch, cores):
    env = os.environ.copy()
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LAKE_HOME"):
        env.pop(key, None)
    env.update(LC_ALL="C", NO_COLOR="1", TERM="dumb")
    command = ["taskset", "-c", cores, "lake", "build"] if cores else ["lake", "build"]
    timing = out / f"{name}.time"
    guarded = [*guard, "/usr/bin/time", "-v", "-o", str(timing), "--", *command]
    start = time.monotonic()
    with (out / f"{name}.log").open("wb") as log:
        code = subprocess.run(guarded, cwd=copy, env=env, stdout=log, stderr=subprocess.STDOUT).returncode
    write_json(out / f"{name}.result.json", {
        "command": guarded, "exit": code, "seconds": round(time.monotonic() - start, 3),
        "timing_file": timing.name,
    })
    (out / f"{name}.exit").write_text(f"{code}\n", encoding="ascii")
    if patch:
        log = (out / f"{name}.log").read_text(encoding="utf-8", errors="replace")
        return code == 1 and intended_failure(log, patch)
    return code == 0


def replay(project, args, patches, restoration_check=None):
    require(ROOT.is_dir() and project.is_relative_to(ROOT), f"run from a project under {ROOT}")
    pane = os.environ.get("TMUX_PANE")
    require(pane, "builds require the shannon_phase2 tmux session")
    session = subprocess.check_output(
        ["tmux", "display-message", "-p", "-t", pane, "#{session_name}"], text=True).strip()
    require(session == "shannon_phase2", f"unexpected tmux session: {session}")
    out = args.evidence.resolve()
    require(out.is_relative_to(ROOT) and not out.is_relative_to(project),
            "evidence must be outside the canonical project and inside the remote workspace")
    require(args.certificate.is_relative_to(ROOT), "run with the remote winning certificate")

    config = tomllib.loads((project / "lakefile.toml").read_text(encoding="utf-8"))
    require(not (project / "lakefile.lean").exists(), "expected a lakefile.toml project")
    require(not set(config) & {"buildDir", "packagesDir", "leanLibDir", "nativeLibDir", "irDir",
                              "binDir", "srcDir", "lakeDir"}, "custom Lake paths need review")
    manifest = json.loads((project / "lake-manifest.json").read_text(encoding="utf-8"))
    lake_dir = project / ".lake"
    build_dir = lake_dir / "build"
    require(lake_dir.resolve() == lake_dir and build_dir.is_dir() and not build_dir.is_symlink(),
            "project needs its own populated .lake/build")
    packages = (lake_dir / "packages").resolve(strict=True)
    require(packages.is_dir() and not out.is_relative_to(packages)
            and not packages.is_relative_to(build_dir), "unexpected dependency cache location")
    require(manifest["packagesDir"] == ".lake/packages" and manifest.get("lakeDir", ".lake") == ".lake"
            and all(package["type"] == "git" for package in manifest["packages"]),
            "dependency layout needs review")
    revisions = {package["name"]: package["rev"] for package in manifest["packages"]}
    require(revisions.get("mathlib") == args.mathlib_rev, "Mathlib manifest revision differs from audit")
    for package in revisions:
        checkout = packages / package
        for path in (checkout, checkout / ".lake", checkout / ".lake/build"):
            require(path.resolve() == path,
                    f"dependency build directory must be inside the protected mount: {path}")
    require((packages / "mathlib/Mathlib/Combinatorics/SimpleGraph/CycleGraph.lean").is_file(),
            "pinned Mathlib cycle source is missing from cache")
    cycle_path = "Mathlib/Combinatorics/SimpleGraph/CycleGraph.lean"
    committed = subprocess.check_output(["git", "-C", packages / "mathlib", "show",
                                         f"{args.mathlib_rev}:{cycle_path}"])
    require(committed == (packages / "mathlib" / cycle_path).read_bytes(),
            "cached Mathlib cycle definition differs from pinned commit")
    guard = package_guard(packages)
    if guard:
        subprocess.run([*guard, "true"], check=True)

    out.mkdir(parents=True, exist_ok=False)
    def canonical():
        return {
            "sources": snapshot(project, exclude=(".lake",)),
            "build_metadata": snapshot(build_dir, metadata=True),
            "packages_target": str((lake_dir / "packages").resolve(strict=True)),
            "certificate_sha256": digest(args.certificate),
        }

    before = canonical()
    source_hashes = before["sources"]
    write_json(out / "canonical.before.json", before)
    write_json(out / "patches.json", {name: patch.witness for name, patch in patches.items()})
    results = {}
    try:
        with tempfile.TemporaryDirectory(dir=out, prefix="scratch-") as scratch:
            copy = Path(scratch) / "project"
            copy_project(project, copy, packages, source_hashes)
            for name, patch in [*patches.items(), ("03-restored", None)]:
                require(snapshot(copy, exclude=(".lake",)) == source_hashes,
                        "scratch sources differ from canonical before build")
                if patch:
                    path = copy / patch.file
                    old = path.read_bytes()
                    require(hashlib.sha256(old).hexdigest() == patch.pristine_sha256,
                            f"{patch.file} changed after planning")
                    delta = unified_diff(old.decode("utf-8").splitlines(keepends=True),
                                         patch.text.splitlines(keepends=True),
                                         fromfile=f"a/{patch.file}", tofile=f"b/{patch.file}")
                    (out / f"{name}.diff").write_text("".join(delta), encoding="utf-8")
                    path.write_bytes(patch.text.encode("utf-8"))
                    invalidate(copy, patch.file)
                else:
                    invalidate(copy, "Main.lean")
                try:
                    print(f"{name}: running lake build", flush=True)
                    results[name] = build(copy, guard, out, name, patch, args.cores)
                finally:
                    if patch:
                        path.write_bytes(old)
                        invalidate(copy, patch.file)
                print(f"{name}: {'verified' if results[name] else 'unexpected result'}", flush=True)
            require(snapshot(copy, exclude=(".lake",)) == source_hashes,
                    "restored scratch sources differ from canonical")
            if restoration_check is not None:
                write_json(out / "03-restored.projected.json", restoration_check(copy))
                results["restored_projection_verified"] = True
    finally:
        after = canonical()
        write_json(out / "canonical.after.json", after)
        results["canonical_unchanged"] = before == after
        write_json(out / "summary.json", results)
    return 0 if all(results.values()) else 1


FROZEN = Path(__file__).resolve().with_name("frozen-definitions.sha256")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path, help="actual emitted stage Lake project")
    parser.add_argument("--certificate", required=True, type=Path, help="winning JSON file or project-relative path")
    parser.add_argument("--certificate-sha256", help="expected SHA-256 from the winning handoff")
    parser.add_argument("--plan", action="store_true", help="check sources and print witnesses only")
    parser.add_argument("--evidence", type=Path, help="new evidence directory for remote run")
    parser.add_argument("--cores", help="main-approved CPU list for taskset")
    parser.add_argument("--definitions", type=Path, default=FROZEN, help="reviewed definition SHA-256 manifest")
    parser.add_argument("--mathlib-rev", default=MATHLIB_REV)
    parser.add_argument("--base-file", default="Data.lean")
    parser.add_argument("--base-name", help="certificate base to patch (default: v, then first sorted base)")
    parser.add_argument("--row-array", default="rowData")
    parser.add_argument("--inside-theorem", default="hi")
    parser.add_argument("--claim-file", default="Schedule.lean")
    parser.add_argument("--count-theorem", default="countFinal")
    args = parser.parse_args()
    if not args.plan and not args.evidence:
        parser.error("--evidence is required for remote replay")
    project = args.project.resolve(strict=True)
    try:
        for source in (args.base_file, args.claim_file):
            path = inside(project, source)
            require(path.relative_to(project).as_posix() == source, f"use a project-relative path: {source}")
        if not args.certificate.is_absolute() and (project / args.certificate).is_file():
            args.certificate = project / args.certificate
        args.certificate = args.certificate.resolve(strict=True)
        embedded = project / "certificates/c11.json"
        if embedded.is_file():
            require(digest(args.certificate) == digest(embedded), "candidate and embedded certificate differ")
        if args.certificate_sha256:
            require(digest(args.certificate) == args.certificate_sha256, "certificate SHA-256 mismatch")
        patches = plan(project, args)
        if args.plan:
            print(json.dumps({name: {"file": p.file, "line": p.proof_line,
                                     "proposition": p.proposition, "witness": p.witness}
                              for name, p in patches.items()}, indent=2))
            return 0
        return replay(project, args, patches)
    except (OSError, subprocess.SubprocessError, ValueError, KeyError, TypeError) as error:
        parser.exit(2, f"audit error: {error}\n")


if __name__ == "__main__":
    raise SystemExit(main())
