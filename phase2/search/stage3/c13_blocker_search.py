#!/usr/bin/env python3
"""Bounded exact search around the C13 d=522 typed finite seed.

Scope:
* frozen Inan/BPZ-compatible C13 typed seed;
* positive child supports only;
* candidates with zero, one, or two current blockers;
* bounded exact packing for 1..K inserted cells;
* full exact root recomputation for each retained proposal.

This constructs lower-bound candidates.  It does not prove an upper bound.
"""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import combinations, product
import json
from math import prod
from pathlib import Path
from typing import NamedTuple


LETTERS = "BNADOHV"
EDGES = {
    ("B", "O"), ("B", "H"), ("B", "V"),
    ("N", "A"), ("N", "D"), ("N", "O"), ("N", "H"), ("N", "V"),
    ("A", "D"), ("A", "H"), ("D", "V"),
}
PAIRS = EDGES | {(right, left) for left, right in EDGES}
TYPES = [
    (family, mask)
    for family in range(7)
    for mask in range(128)
    if mask & (1 << family)
    and all(not (mask & (1 << other))
            for other in range(7)
            if (LETTERS[family], LETTERS[other]) in PAIRS)
]

# Inan's C13 d=522 certificate, which the frozen 58-label R8 transfer also
# reproduces.  The base input below is already represented in quotient
# syndrome coordinates; the physical fibre has size 169.
INAN_C13_D522_BASELINE = int(
    "229652076004617767126901621976258184503530030198979369395043407896785612"
    "121933164407982396165421586876156799484512323514638784413116872362673833"
    "641104874515026707212748633504121764108668953174290076728193028377365667"
    "139439939558795537373701399170582022196555392843510925624912526407103059"
    "581363513259286227300822971577152218250647871884604532575166688941091716"
    "8900896498145167381703517151401483049658353402623180144640"
)


def reject(message: str) -> None:
    raise ValueError(message)


def type_relation(left: int, right: int) -> bool:
    a, left_mask = TYPES[left]
    b, right_mask = TYPES[right]
    return (
        (a == b and left_mask != right_mask)
        or not (left_mask & (1 << b))
        or not (right_mask & (1 << a))
    )


SEPARATION = [
    [type_relation(left, right) for right in range(len(TYPES))]
    for left in range(len(TYPES))
]


def separated(left: tuple[int, ...], right: tuple[int, ...]) -> bool:
    return any(SEPARATION[a][b] for a, b in zip(left, right, strict=True))


def digits(word: int) -> tuple[int, int, int, int]:
    return tuple(word // 13**position % 13 for position in reversed(range(4)))


def six_offset_syndrome(word: tuple[int, ...]) -> tuple[int, int, int, int]:
    a, b, c, d, e, f = word
    return ((b - 2 * a) % 13, (d - 11 * c) % 13, e % 13, (f - a) % 13)


def base_weights(raw: dict) -> tuple[list[int], dict]:
    if raw["cycle_order"] != 13 or raw["base_dimension"] != 6:
        reject("C13 base input identity mismatch")
    if raw["syndrome_matrix"] != [
        [11, 1, 0, 0, 0, 0],
        [0, 0, 2, 1, 0, 0],
        [0, 0, 0, 0, 1, 0],
        [12, 0, 0, 0, 0, 1],
    ]:
        reject("C13 syndrome matrix mismatch")
    if raw["kernel_generators"] != [
        [1, 2, 0, 0, 0, 1],
        [0, 0, 1, 11, 0, 0],
    ]:
        reject("C13 kernel generator mismatch")
    size_limit = 13**4
    raw_sets = {}
    for key in ("S", "SX", "SP", "SA", "SF0", "SF1"):
        values = raw[key]
        if (len(values) != len(set(values))
                or any(type(value) is not int or not 0 <= value < size_limit
                       for value in values)):
            reject(f"bad C13 base list {key}")
        raw_sets[key] = set(values)

    vectors = {
        word: digits(word)
        for values in raw_sets.values()
        for word in values
    }
    offsets = list(product((-1, 0, 1), repeat=6))
    delta = {six_offset_syndrome(word) for word in offsets}
    if len(delta) != 483:
        reject("C13 offset syndrome count changed")
    if [word for word in offsets if six_offset_syndrome(word) == (0, 0, 0, 0)] != [
        (0, 0, 0, 0, 0, 0)
    ]:
        reject("C13 zero syndrome is not uniquely represented by the zero offset")

    def conflict(left: int, right: int) -> bool:
        return tuple(
            (a - b) % 13 for a, b in zip(vectors[left], vectors[right], strict=True)
        ) in delta

    parents = raw_sets["S"]
    alternatives = raw_sets["SX"]
    horizontal = raw_sets["SP"]
    vertical = raw_sets["SA"]
    left_hits = {
        word for word in alternatives
        if any(conflict(word, parent) for parent in horizontal)
    }
    right_hits = {
        word for word in alternatives
        if any(conflict(word, parent) for parent in vertical)
    }
    if left_hits != raw_sets["SF0"] or right_hits != raw_sets["SF1"]:
        reject("C13 private footprint mismatch")

    families = [
        parents - horizontal,
        alternatives - left_hits - right_hits,
        left_hits,
        right_hits,
        horizontal,
        vertical,
        horizontal,
    ]
    expected = [61516, 60502, 1014, 1014, 1014, 1014, 1014]
    checked_pairs = 0
    for family in families:
        for left, right in combinations(family, 2):
            if conflict(left, right):
                reject("C13 base family lost quotient independence")
            checked_pairs += 1
    for left_family, left_members in enumerate(families):
        for right_family in range(left_family):
            if set(LETTERS[left_family] + LETTERS[right_family]) not in {
                frozenset(pair) for pair in EDGES
            }:
                continue
            for left in left_members:
                for right in families[right_family]:
                    if conflict(left, right):
                        reject("C13 base quotient separation failure")
                    checked_pairs += 1
    profiles = []
    for family, members in enumerate(families):
        counts = Counter()
        for word in members:
            mask = sum(
                1 << other
                for other, candidate_family in enumerate(families)
                if any(conflict(word, target) for target in candidate_family)
            )
            if not (mask & (1 << family)):
                reject("C13 base profile omitted self family")
            counts[mask] += 1
        if 169 * sum(counts.values()) != expected[family]:
            reject("C13 base family cardinality mismatch")
        profiles.append(counts)

    weights = [
        169 * profiles[family].get(mask, 0)
        for family, mask in TYPES
    ]
    return weights, {
        "family_weights": [169 * sum(row.values()) for row in profiles],
        "nonempty_types": sum(weight > 0 for weight in weights),
        "offset_syndromes": len(delta),
        "quotient_pair_checks": checked_pairs,
    }


class Cell(NamedTuple):
    label: int
    word: tuple[int, ...]


def normalize_tables(certificate: dict) -> dict[str, list[Cell]]:
    tables = {}
    for node in certificate["nodes"]:
        if node["kind"] == "base":
            continue
        table = certificate["tables"][node["kind"]]
        terminal = table["kind"] == "terminal"
        rows = [table["rows"]] if terminal else table["rows"]
        cells = []
        for label, row in enumerate(rows):
            for word in row:
                cells.append(Cell(label, tuple(word)))
        if len(cells) != len(set(cells)):
            reject(f"duplicate C13 cell at {node['name']}")
        tables[node["name"]] = cells
    return tables


def evaluate(certificate: dict,
             base: list[int],
             tables: dict[str, list[Cell]],
             override: str | None = None,
             replacement: list[Cell] | None = None) -> dict[str, list[int]]:
    values = {"base": base}
    for node in certificate["nodes"]:
        name = node["name"]
        if node["kind"] == "base":
            continue
        rows = 1 if node["kind"] == "terminal" else len(TYPES)
        output = [0] * rows
        cells = replacement if name == override and replacement is not None else tables[name]
        for cell in cells:
            output[cell.label] += prod(
                values[child][letter]
                for child, letter in zip(node["children"], cell.word, strict=True)
            )
        values[name] = output
    return values


def adjoints(certificate: dict,
             base: list[int],
             tables: dict[str, list[Cell]],
             values: dict[str, list[int]]) -> dict[str, list[int]]:
    result = {"base": [0] * len(TYPES)}
    for node in certificate["nodes"]:
        if node["kind"] != "base":
            result[node["name"]] = [
                0
            ] * (1 if node["kind"] == "terminal" else len(TYPES))
    result[certificate["root"]][0] = 1

    for node in reversed(certificate["nodes"]):
        name = node["name"]
        if node["kind"] == "base":
            continue
        for cell in tables[name]:
            coefficient = result[name][cell.label]
            if coefficient == 0:
                continue
            factors = [
                values[child][letter]
                for child, letter in zip(node["children"], cell.word, strict=True)
            ]
            for position, (child, letter) in enumerate(
                    zip(node["children"], cell.word, strict=True)):
                derivative = 1
                for other, factor in enumerate(factors):
                    if other != position:
                        derivative *= factor
                result[child][letter] += coefficient * derivative
    return result


def table_valid(node: dict, cells: list[Cell]) -> bool:
    terminal = node["kind"] == "terminal"
    for index, left in enumerate(cells):
        if left.label < 0 or left.label >= (1 if terminal else len(TYPES)):
            return False
        for right in cells[index + 1:]:
            if ((left.label == right.label
                 or SEPARATION[left.label][right.label])
                    and not separated(left.word, right.word)):
                return False
    return True


def cell_weight(node: dict, cell: Cell, values: dict[str, list[int]]) -> int:
    return prod(
        values[child][letter]
        for child, letter in zip(node["children"], cell.word, strict=True)
    )


def cell_score(node: dict,
               cell: Cell,
               values: dict[str, list[int]],
               gradients: dict[str, list[int]]) -> int:
    return cell_weight(node, cell, values) * gradients[node["name"]][cell.label]


def candidate_words(node: dict,
                    cells: list[Cell],
                    values: dict[str, list[int]],
                    beam_width: int,
                    exhaustive_limit: int,
                    mutation_bases: int,
                    mutation_width: int) -> list[tuple[int, ...]]:
    supports = []
    ranked_types = []
    for child in node["children"]:
        support = [
            label for label, value in enumerate(values[child]) if value > 0
        ]
        supports.append(support)
        ranked_types.append(sorted(
            support, key=lambda label: (-values[child][label], label)
        ))

    words = {cell.word for cell in cells}
    if prod(len(support) for support in supports) <= exhaustive_limit:
        words.update(product(*supports))
    else:
        words.update(product(*[types[:beam_width] for types in ranked_types]))
    for base_word in sorted(words, key=lambda word: (
            -prod(values[child][letter]
                  for child, letter in zip(node["children"], word, strict=True)),
            word))[:mutation_bases]:
        for position, ranked in enumerate(ranked_types):
            for replacement in ranked[:mutation_width]:
                mutated = list(base_word)
                mutated[position] = replacement
                words.add(tuple(mutated))
    return sorted(words)


def search_node(certificate: dict,
                node: dict,
                base: list[int],
                tables: dict[str, list[Cell]],
                values: dict[str, list[int]],
                gradients: dict[str, list[int]],
                options: argparse.Namespace,
                current_root: int) -> tuple[dict | None, dict]:
    name = node["name"]
    selected = tables[name]
    selected_set = set(selected)
    selected_scores = [
        cell_score(node, cell, values, gradients) for cell in selected
    ]
    words = candidate_words(
        node, selected, values, options.beam_width, options.exhaustive_limit,
        options.mutation_bases, options.mutation_width,
    )
    rows = 1 if node["kind"] == "terminal" else len(TYPES)

    raw_candidates = []
    for label in range(rows):
        row_candidates = []
        for word in words:
            cell = Cell(label, word)
            if cell not in selected_set:
                score = cell_score(node, cell, values, gradients)
                if score > 0:
                    row_candidates.append((score, cell))
        row_candidates.sort(key=lambda item: (-item[0], item[1].word))
        raw_candidates.extend(row_candidates)

    capped = []
    for label in range(rows):
        row = [item for item in raw_candidates if item[1].label == label]
        capped.extend(row[:options.max_candidates_per_label])

    candidates = []
    blocker_distribution = Counter()
    for score, cell in capped:
        blockers = []
        for index, old in enumerate(selected):
            if ((cell.label == old.label
                 or SEPARATION[cell.label][old.label])
                    and not separated(cell.word, old.word)):
                blockers.append(index)
                if len(blockers) > options.max_blockers:
                    break
        if len(blockers) > options.max_blockers:
            continue
        blocker_distribution[len(blockers)] += 1
        candidates.append({
            "cell": cell,
            "score": score,
            "weight": cell_weight(node, cell, values),
            "blockers": tuple(blockers),
        })

    singleton = defaultdict(list)
    pair = defaultdict(list)
    zero = []
    for index, candidate in enumerate(candidates):
        blockers = candidate["blockers"]
        if not blockers:
            zero.append(index)
        elif len(blockers) == 1:
            singleton[blockers[0]].append(index)
        else:
            pair[blockers].append(index)

    def rank_pool(pool: list[int]) -> list[int]:
        return sorted(
            pool,
            key=lambda index: (-candidates[index]["score"], candidates[index]["cell"].word),
        )

    jobs = []
    if zero:
        jobs.append(((), rank_pool(zero)))
    for blocker, indices in singleton.items():
        jobs.append(((blocker,), rank_pool(zero + indices)))
    for blockers, indices in pair.items():
        pool = zero + singleton.get(blockers[0], []) + singleton.get(blockers[1], [])
        jobs.append((blockers, rank_pool(pool + indices)))

    def removed_score(key: tuple[int, ...]) -> int:
        return sum(selected_scores[index] for index in key)

    jobs.sort(key=lambda item: (
        -(
            sum(candidates[index]["score"] for index in item[1][:options.max_insertions])
            - removed_score(item[0])
        ),
        item[0],
    ))
    jobs = jobs[:options.max_jobs_per_node]

    proposals = []
    local_nodes = 0
    budget_hits = 0
    for key, pool_indices in jobs:
        if not pool_indices:
            continue
        scores = [candidates[index]["score"] for index in pool_indices]
        prefix = [0]
        for score in scores:
            prefix.append(prefix[-1] + score)

        for target in range(1, min(options.max_insertions, len(pool_indices)) + 1):
            best_score = None
            best_indices: list[int] = []
            chosen: list[int] = []
            nodes = 0
            cutoff = False

            def visit(position: int, current: int) -> None:
                nonlocal best_score, best_indices, nodes, cutoff
                if nodes >= options.dfs_budget:
                    cutoff = True
                    return
                nodes += 1
                need = target - len(chosen)
                if need == 0:
                    if best_score is None or current > best_score:
                        best_score = current
                        best_indices = list(chosen)
                    return
                if position >= len(pool_indices) or len(pool_indices) - position < need:
                    return
                if best_score is not None:
                    upper = current + prefix[min(len(scores), position + need)] - prefix[position]
                    if upper <= best_score:
                        return
                candidate_index = pool_indices[position]
                candidate = candidates[candidate_index]
                if all(not (
                    (candidate["cell"].label == candidates[index]["cell"].label
                     or SEPARATION[candidate["cell"].label][candidates[index]["cell"].label])
                    and not separated(candidate["cell"].word, candidates[index]["cell"].word)
                ) for index in chosen):
                    chosen.append(candidate_index)
                    visit(position + 1, current + candidate["score"])
                    chosen.pop()
                    if cutoff:
                        return
                visit(position + 1, current)

            visit(0, 0)
            local_nodes += nodes
            if cutoff:
                budget_hits += 1
            if best_score is None:
                continue

            actual_blockers = set()
            for index in best_indices:
                actual_blockers.update(candidates[index]["blockers"])
            actual_blockers = tuple(sorted(actual_blockers))
            added = [candidates[index]["cell"] for index in best_indices]
            replacement = [
                cell for index, cell in enumerate(selected)
                if index not in set(key)
            ] + added
            replacement.sort()
            if not table_valid(node, replacement):
                reject(f"generated dependent table at {name}")
            proposals.append({
                "node": name,
                "row_count": rows,
                "removed": actual_blockers,
                "removed_cells": [selected[index] for index in actual_blockers],
                "added": added,
                "replacement": replacement,
                "predicted_gain": best_score - sum(selected_scores[index] for index in actual_blockers),
            })

    proposals.sort(key=lambda proposal: (
        -proposal["predicted_gain"],
        len(proposal["removed"]),
        len(proposal["added"]),
        proposal["added"],
    ))
    proposals = proposals[:options.max_root_evals_per_node]

    best = None
    for proposal in proposals:
        proposal_values = evaluate(
            certificate, base, tables, name, proposal["replacement"]
        )
        candidate_root = proposal_values[certificate["root"]][0]
        proposal["root"] = candidate_root
        if candidate_root > current_root and (
            best is None or candidate_root > best["root"]
        ):
            best = proposal

    evidence = {
        "node": name,
        "dimension": 0,
        "selected_cells": len(selected),
        "raw_candidates": len(raw_candidates),
        "capped_candidates": len(capped),
        "eligible_candidates": len(candidates),
        "blocker_distribution": dict(sorted(blocker_distribution.items())),
        "jobs": len(jobs),
        "local_nodes": local_nodes,
        "budget_hits": budget_hits,
        "proposals": len(proposals),
        "root_reevaluations": len(proposals),
    }
    return best, evidence


def update_certificate(certificate: dict,
                       tables: dict[str, list[Cell]],
                       root_count: int) -> dict:
    result = json.loads(json.dumps(certificate))
    for node in certificate["nodes"]:
        if node["kind"] == "base":
            continue
        name = node["name"]
        rows = [[] for _ in range(1 if node["kind"] == "terminal" else len(TYPES))]
        for cell in tables[name]:
            rows[cell.label].append(list(cell.word))
        result["tables"][node["kind"]]["rows"] = rows[0] if node["kind"] == "terminal" else rows
    result["N"] = str(root_count)
    return result


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certificate", type=Path, required=True)
    parser.add_argument("--base-input", type=Path, required=True)
    parser.add_argument("--out-dir", type=Path, required=True)
    parser.add_argument("--max-rounds", type=int, default=2)
    parser.add_argument("--max-blockers", type=int, choices=(1, 2), default=2)
    parser.add_argument("--max-insertions", type=int, default=3)
    parser.add_argument("--max-candidates-per-label", type=int, default=48)
    parser.add_argument("--max-jobs-per-node", type=int, default=128)
    parser.add_argument("--max-root-evals-per-node", type=int, default=32)
    parser.add_argument("--dfs-budget", type=int, default=1000)
    parser.add_argument("--beam-width", type=int, default=3)
    parser.add_argument("--exhaustive-limit", type=int, default=5000)
    parser.add_argument("--mutation-bases", type=int, default=24)
    parser.add_argument("--mutation-width", type=int, default=2)
    parser.add_argument("--include-terminal", action="store_true", default=True)
    options = parser.parse_args()
    if any(value <= 0 for value in (
        options.max_rounds,
        options.max_blockers,
        options.max_insertions,
        options.max_candidates_per_label,
        options.max_jobs_per_node,
        options.max_root_evals_per_node,
        options.dfs_budget,
        options.beam_width,
        options.exhaustive_limit,
        options.mutation_bases,
        options.mutation_width,
    )):
        parser.error("search limits must be positive")
    if options.max_insertions > 4:
        parser.error("--max-insertions is capped at 4")

    certificate_path = options.certificate
    base_path = options.base_input
    certificate = json.loads(certificate_path.read_bytes())
    raw_base = json.loads(base_path.read_bytes())
    if certificate.get("schema") != "C13_TYPED_58_R8_V1":
        reject("unsupported C13 certificate schema")
    if certificate["letters"] != [
        {"family": LETTERS[family], "mask": mask} for family, mask in TYPES
    ]:
        reject("C13 typed alphabet mismatch")
    if int(certificate["N"]) != INAN_C13_D522_BASELINE:
        reject("C13 certificate is not the pinned Inan d=522 baseline")

    base, base_audit = base_weights(raw_base)
    tables = normalize_tables(certificate)
    for node in certificate["nodes"]:
        if node["kind"] != "base" and not table_valid(node, tables[node["name"]]):
            reject(f"seed table failed validity at {node['name']}")
    values = evaluate(certificate, base, tables)
    initial_root = values[certificate["root"]][0]
    if initial_root != int(certificate["N"]):
        reject("seed root count mismatch")

    baseline = INAN_C13_D522_BASELINE
    if initial_root != baseline:
        reject("C13 exact seed replay does not match Inan d=522")
    edits = []
    coverage = {}
    all_evidence = {}
    rounds_attempted = 0
    current = initial_root
    for round_index in range(options.max_rounds):
        rounds_attempted += 1
        values = evaluate(certificate, base, tables)
        gradients = adjoints(certificate, base, tables, values)
        best_global = None
        for node in certificate["nodes"]:
            if node["kind"] == "base":
                continue
            if node["kind"] == "terminal" and not options.include_terminal:
                continue
            best, evidence = search_node(
                certificate, node, base, tables, values, gradients, options,
                current
            )
            all_evidence[node["name"]] = evidence
            coverage[node["name"]] = True
            if best is not None and (
                best_global is None or best["root"] > best_global["root"]
            ):
                best_global = best
        if best_global is None:
            break
        name = best_global["node"]
        tables[name] = best_global["replacement"]
        candidate_values = evaluate(certificate, base, tables)
        candidate_root = candidate_values[certificate["root"]][0]
        if candidate_root != best_global["root"] or candidate_root <= current:
            reject("accepted C13 edit failed exact root replay")
        edits.append({
            "round": round_index + 1,
            "node": name,
            "removed": [
                [cell.label, list(cell.word)] for cell in best_global["removed_cells"]
            ],
            "added": [
                [cell.label, list(cell.word)] for cell in best_global["added"]
            ],
            "before": str(current),
            "after": str(candidate_root),
            "gain": str(candidate_root - current),
        })
        current = candidate_root

    final_values = evaluate(certificate, base, tables)
    final_root = final_values[certificate["root"]][0]
    if final_root != current:
        reject("final C13 root drift")
    all_nodes = [
        node["name"] for node in certificate["nodes"] if node["kind"] != "base"
    ]
    if not all(all_evidence.get(name) for name in all_nodes):
        missing = [name for name in all_nodes if name not in all_evidence]
        reject("C13 node coverage incomplete: " + ",".join(missing))
    candidate = update_certificate(certificate, tables, final_root)

    output = options.out_dir
    output.mkdir(parents=True, exist_ok=True)
    candidate_path = output / "c13-candidate.json"
    candidate_path.write_text(
        json.dumps(candidate, separators=(",", ":")) + "\n", encoding="utf-8"
    )
    evidence = {
        "schema": "c13-stage3-blocker-search-v1",
        "inputs": {
            "certificate_sha256": sha256(certificate_path.read_bytes()).hexdigest(),
            "base_input_sha256": sha256(base_path.read_bytes()).hexdigest(),
        },
        "scope": {
            "cycle": 13,
            "dimension": 522,
            "base_dimension": 6,
            "seed_schema": certificate["schema"],
            "search_tables": all_nodes,
            "max_blockers": options.max_blockers,
            "max_insertions": options.max_insertions,
            "candidate_cap_per_label": options.max_candidates_per_label,
            "job_cap_per_node_round": options.max_jobs_per_node,
            "root_eval_cap_per_node_round": options.max_root_evals_per_node,
            "dfs_budget_per_exact_cardinality": options.dfs_budget,
            "exhaustive_support_limit": options.exhaustive_limit,
            "upper_bound_claimed": False,
            "baseline_attribution": "Emirhan Inan C13 d=522 certificate",
        },
        "base_audit": base_audit,
        "coverage": [{
            "node": name,
            "covered": coverage.get(name, False),
            **all_evidence.get(name, {}),
        } for name in all_nodes],
        "edits": edits,
        "result": {
            "baseline_N": str(baseline),
            "final_N": str(final_root),
            "exact_gain": str(final_root - baseline),
            "strictly_improves_seed": final_root > baseline,
            "baseline_dimension": 522,
            "candidate_dimension": 522,
            "same_dimension_comparison": final_root > baseline,
        },
        "candidate_validity": {
            "table_separation_checked_after_every_edit": True,
            "full_root_recomputed_after_every_accepted_edit": True,
            "candidate_root_matches_claim": final_root == int(candidate["N"]),
        },
    }
    (output / "c13-evidence.json").write_text(
        json.dumps(evidence, indent=2) + "\n", encoding="utf-8"
    )
    print(json.dumps({
        "baseline_N": str(baseline),
        "final_N": str(final_root),
        "strict_gain": final_root > baseline,
        "edits": len(edits),
        "covered_nodes": len(all_nodes),
        "rounds": rounds_attempted,
    }, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
