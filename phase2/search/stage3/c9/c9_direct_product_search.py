#!/usr/bin/env python3
"""Bounded exact search on the direct strong square of the affine C9 cube.

Let C be the 81-word affine code in (Z/9Z)^3 and let T = C x C.  A tensor
word (u,v) conflicts with a seed word (x,y) exactly when both halves are
coordinatewise close in all three coordinates.  Therefore

  B_(u,v)(T) = B_u(C) x B_v(C).

The script exhaustively classifies all tensor-universe words outside C x C by
the exact blocker-set cardinality, pins the independent reference histogram,
and materializes representative blocker sets using the direct all-six-close
test.  It then performs one deterministic finite coordinate sweep over exact
3-/4-blocker removal keys, with independent packing of multiple insertions.

This is a finite candidate search.  It proves no upper bound and makes no
claim about the coordinator-owned punctured-port 261D recursion.
"""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from dataclasses import dataclass
from hashlib import sha256
from itertools import combinations, product
import json
from pathlib import Path
import sys
import time
from typing import Iterable, Sequence


N = 9
BASE_DIMENSION = 3
TENSOR_DIMENSION = 6
BASE_SIZE = 81
TENSOR_BASELINE_SIZE = BASE_SIZE**2
CONFUSABLE_DIFFERENCES = frozenset((0, 1, N - 1))
BASE_UNIVERSE = tuple(product(range(N), repeat=BASE_DIMENSION))

# Independent remote reference over all words outside the 6561-word tensor
# seed.  The script rejects before searching if its own exact classification
# differs.
REFERENCE_OUTSIDE_HISTOGRAM = {
    3: 78732,
    4: 26244,
    9: 236196,
    12: 157464,
    16: 26244,
}

Word = tuple[int, ...]


def reject(message: str) -> None:
    raise ValueError(message)


def checked_word(word: Sequence[int], dimension: int) -> Word:
    result = tuple(word)
    if len(result) != dimension:
        reject(f"word has dimension {len(result)}, expected {dimension}")
    if any(type(value) is not int or not 0 <= value < N for value in result):
        reject(f"word lies outside (Z/9Z)^{dimension}")
    return result


def confusable(left: Sequence[int], right: Sequence[int]) -> bool:
    if len(left) != len(right):
        reject("confusability test received different dimensions")
    return all(
        (a - b) % N in CONFUSABLE_DIFFERENCES
        for a, b in zip(left, right, strict=True)
    )


def independent(words: Iterable[Sequence[int]], dimension: int) -> bool:
    ordered = sorted(checked_word(word, dimension) for word in words)
    if len(ordered) != len(set(ordered)):
        return False
    return all(
        not confusable(left, right)
        for left, right in combinations(ordered, 2)
    )


def affine_cube_audit() -> tuple[tuple[Word, ...], dict]:
    seed = tuple(sorted({
        ((-2 * y - 4 * z) % N, y, z)
        for y, z in product(range(N), repeat=2)
    }))
    equation_words = tuple(sorted(
        word for word in BASE_UNIVERSE
        if (word[0] + 2 * word[1] + 4 * word[2]) % N == 0
    ))
    if seed != equation_words or len(seed) != BASE_SIZE:
        reject("affine C9 cube reconstruction mismatch")
    if (0, 0, 0) not in seed:
        reject("affine C9 cube omitted zero")
    if not independent(seed, BASE_DIMENSION):
        reject("affine C9 cube failed pairwise independence")

    coordinate_histograms = [
        [sum(word[axis] == value for word in seed) for value in range(N)]
        for axis in range(BASE_DIMENSION)
    ]
    if any(histogram != [9] * N for histogram in coordinate_histograms):
        reject("affine C9 cube projection is not uniform")

    seed_set = set(seed)
    closure_checks = 0
    for left in seed:
        for right in seed:
            closure_checks += 1
            closure_word = tuple(
                (a + b) % N for a, b in zip(left, right, strict=True)
            )
            if closure_word not in seed_set:
                reject("affine C9 cube is not additively closed")
    return seed, {
        "equation": "x + 2*y + 4*z = 0 (mod 9)",
        "base_universe_size": len(BASE_UNIVERSE),
        "seed_size": len(seed),
        "coordinate_histograms": coordinate_histograms,
        "pairwise_independence_checks":
            BASE_SIZE * (BASE_SIZE - 1) // 2,
        "addition_closure_checks": closure_checks,
    }


def base_blockers(seed: tuple[Word, ...]) -> tuple[tuple[Word, ...], ...]:
    result = []
    for word in BASE_UNIVERSE:
        result.append(tuple(
            seed_word for seed_word in seed
            if confusable(word, seed_word)
        ))
    return tuple(result)


def tensor_confusable(left_code: int, right_code: int) -> bool:
    left_first, left_second = divmod(left_code, len(BASE_UNIVERSE))
    right_first, right_second = divmod(right_code, len(BASE_UNIVERSE))
    return (
        confusable(
            BASE_UNIVERSE[left_first],
            BASE_UNIVERSE[right_first],
        )
        and confusable(
            BASE_UNIVERSE[left_second],
            BASE_UNIVERSE[right_second],
        )
    )


def direct_blocker_set(
        candidate_code: int,
        tensor_seed: set[tuple[Word, Word]],
) -> set[tuple[Word, Word]]:
    first, second = divmod(candidate_code, len(BASE_UNIVERSE))
    candidate = BASE_UNIVERSE[first] + BASE_UNIVERSE[second]
    return {
        seed_pair
        for seed_pair in tensor_seed
        if confusable(candidate, seed_pair[0] + seed_pair[1])
    }


@dataclass(frozen=True)
class TensorClassification:
    seed_set: frozenset[Word]
    blockers: tuple[tuple[Word, ...], ...]
    eligible_codes: tuple[int, ...]
    by_factor_blockers: dict[
        tuple[tuple[Word, ...], tuple[Word, ...]], list[int]
    ]
    histogram: dict[int, int]
    factor_size_histogram: dict[int, int]
    materialized_checks: list[dict]


def classify_tensor_universe(
        seed: tuple[Word, ...],
        blockers: tuple[tuple[Word, ...], ...],
        materialized_check_cap: int,
) -> TensorClassification:
    seed_set = frozenset(seed)
    histogram: Counter[int] = Counter()
    eligible_codes = []
    by_factor_blockers: dict[
        tuple[tuple[Word, ...], tuple[Word, ...]], list[int]
    ] = defaultdict(list)
    representatives_by_cardinality: dict[int, list[int]] = defaultdict(list)
    universe_width = len(BASE_UNIVERSE)

    for first in range(universe_width):
        first_blockers = blockers[first]
        for second in range(universe_width):
            if BASE_UNIVERSE[first] in seed_set and BASE_UNIVERSE[second] in seed_set:
                continue
            second_blockers = blockers[second]
            cardinality = len(first_blockers) * len(second_blockers)
            histogram[cardinality] += 1
            if (cardinality in REFERENCE_OUTSIDE_HISTOGRAM
                    and len(representatives_by_cardinality[cardinality]) < 2):
                representatives_by_cardinality[cardinality].append(
                    first * universe_width + second
                )
            if cardinality not in (3, 4):
                continue
            code = first * universe_width + second
            eligible_codes.append(code)
            by_factor_blockers[(first_blockers, second_blockers)].append(code)

    histogram_dict = {
        size: count
        for size, count in sorted(histogram.items())
        if count
    }
    if histogram_dict != REFERENCE_OUTSIDE_HISTOGRAM:
        reject(
            "direct-product blocker histogram does not match the independent "
            f"reference: got {histogram_dict}"
        )
    outside_count = universe_width**2 - len(seed_set)**2
    if sum(histogram_dict.values()) != outside_count:
        reject("tensor outside-word histogram total mismatch")

    tensor_seed = set(product(seed, repeat=2))
    if len(tensor_seed) != TENSOR_BASELINE_SIZE:
        reject("Cartesian tensor seed has duplicate words")
    representative_codes = []
    for size in sorted(representatives_by_cardinality):
        representative_codes.extend(representatives_by_cardinality[size])
    representative_codes = list(dict.fromkeys(representative_codes))
    representative_codes = representative_codes[:materialized_check_cap]
    if not representative_codes:
        reject("no 3-/4-blocker tensor candidates found for materialized checks")

    materialized_checks = []
    for code in representative_codes:
        first, second = divmod(code, universe_width)
        expected = {
            (left, right)
            for left in blockers[first]
            for right in blockers[second]
        }
        actual = direct_blocker_set(code, tensor_seed)
        if actual != expected:
            reject(
                "materialized all-six-close blocker set does not equal the "
                "factor product"
            )
        materialized_checks.append({
            "candidate": [
                list(BASE_UNIVERSE[first]),
                list(BASE_UNIVERSE[second]),
            ],
            "blocker_cardinality": len(actual),
            "all_six_coordinates_close": True,
        })

    factor_size_histogram = Counter(len(value) for value in blockers)
    return TensorClassification(
        seed_set=seed_set,
        blockers=blockers,
        eligible_codes=tuple(eligible_codes),
        by_factor_blockers=dict(by_factor_blockers),
        histogram=histogram_dict,
        factor_size_histogram=dict(sorted(factor_size_histogram.items())),
        materialized_checks=materialized_checks,
    )


@dataclass(frozen=True)
class PackingResult:
    codes: tuple[int, ...]
    nodes: int
    cutoff: bool
    greedy_size: int


def pack_independent_candidates(pool: Sequence[int],
                                max_inserts: int,
                                dfs_budget: int) -> PackingResult:
    ordered = tuple(sorted(set(pool)))
    if len(ordered) != len(pool):
        reject("tensor candidate pool contains duplicates")
    conflicts = [
        [tensor_confusable(ordered[i], ordered[j]) for j in range(len(ordered))]
        for i in range(len(ordered))
    ]

    greedy = []
    for index in range(len(ordered)):
        if all(not conflicts[index][other] for other in greedy):
            greedy.append(index)
            if len(greedy) == max_inserts:
                break

    best = list(greedy)
    chosen: list[int] = []
    nodes = 0
    cutoff = False

    def visit(start: int) -> None:
        nonlocal best, nodes, cutoff
        if nodes >= dfs_budget:
            cutoff = True
            return
        nodes += 1
        if len(chosen) > len(best):
            best = list(chosen)
        if len(chosen) == max_inserts:
            return
        remaining_needed = len(best) + 1 - len(chosen)
        if len(ordered) - start < remaining_needed:
            return
        for index in range(start, len(ordered)):
            if nodes >= dfs_budget:
                cutoff = True
                return
            if len(chosen) + len(ordered) - index <= len(best):
                return
            if all(not conflicts[index][other] for other in chosen):
                chosen.append(index)
                visit(index + 1)
                chosen.pop()
                if cutoff:
                    return

    visit(0)
    return PackingResult(
        codes=tuple(ordered[index] for index in best),
        nodes=nodes,
        cutoff=cutoff,
        greedy_size=len(greedy),
    )


def gather_job_pool(
        key: tuple[tuple[Word, ...], tuple[Word, ...]],
        by_factor_blockers: dict[
            tuple[tuple[Word, ...], tuple[Word, ...]], list[int]
        ],
) -> list[int]:
    left_key, right_key = key
    pool = set()
    for left_subset_size in range(1, len(left_key) + 1):
        for right_subset_size in range(1, len(right_key) + 1):
            for left_subset in combinations(left_key, left_subset_size):
                for right_subset in combinations(right_key, right_subset_size):
                    pool.update(by_factor_blockers.get(
                        (tuple(left_subset), tuple(right_subset)), ()
                    ))
    return sorted(pool)


@dataclass(frozen=True)
class SearchResult:
    key: tuple[tuple[Word, ...], tuple[Word, ...]] | None
    added_codes: tuple[int, ...]
    removed_pairs: tuple[tuple[Word, Word], ...]
    root_count: int
    evidence: dict


def finite_coordinate_sweep(
        classification: TensorClassification,
        max_jobs: int,
        pool_cap: int,
        max_inserts: int,
        dfs_budget: int,
) -> SearchResult:
    groups = [
        (key, len(codes))
        for key, codes in classification.by_factor_blockers.items()
    ]
    groups.sort(key=lambda item: (
        -item[1],
        -len(item[0][0]) * len(item[0][1]),
        item[0],
    ))
    jobs_truncated = len(groups) > max_jobs
    groups = groups[:max_jobs]

    proposals = []
    total_nodes = 0
    pool_truncations = 0
    packing_cutoffs = 0
    for key, exact_group_size in groups:
        full_pool = gather_job_pool(key, classification.by_factor_blockers)
        if len(full_pool) > pool_cap:
            pool = full_pool[:pool_cap]
            pool_truncations += 1
        else:
            pool = full_pool
        packing = pack_independent_candidates(
            pool, max_inserts, dfs_budget
        )
        total_nodes += packing.nodes
        if packing.cutoff:
            packing_cutoffs += 1
        removal_size = len(key[0]) * len(key[1])
        gain = len(packing.codes) - removal_size
        if gain <= 0:
            continue

        for code in packing.codes:
            first, second = divmod(code, len(BASE_UNIVERSE))
            first_blockers = classification.blockers[first]
            second_blockers = classification.blockers[second]
            if not set(first_blockers).issubset(set(key[0])):
                reject("packed tensor candidate has first-half blockers outside key")
            if not set(second_blockers).issubset(set(key[1])):
                reject("packed tensor candidate has second-half blockers outside key")
        proposals.append({
            "key": key,
            "added_codes": packing.codes,
            "gain": gain,
            "root": TENSOR_BASELINE_SIZE + gain,
            "exact_group_size": exact_group_size,
            "full_pool_size": len(full_pool),
            "considered_pool_size": len(pool),
            "dfs_nodes": packing.nodes,
            "dfs_cutoff": packing.cutoff,
        })

    proposals.sort(key=lambda proposal: (
        -proposal["root"],
        -proposal["gain"],
        proposal["key"],
        proposal["added_codes"],
    ))
    best = proposals[0] if proposals else None
    evidence = {
        "candidate_words_with_3_or_4_blockers":
            len(classification.eligible_codes),
        "factor_blocker_keys": len(classification.by_factor_blockers),
        "jobs_considered": len(groups),
        "jobs_truncated": jobs_truncated,
        "pool_truncations": pool_truncations,
        "packing_cutoffs": packing_cutoffs,
        "total_dfs_nodes": total_nodes,
        "positive_proposals": len(proposals),
        "selected_root": best["root"] if best else TENSOR_BASELINE_SIZE,
        "selected_gain": best["gain"] if best else 0,
    }
    if best is None:
        return SearchResult(
            key=None,
            added_codes=(),
            removed_pairs=(),
            root_count=TENSOR_BASELINE_SIZE,
            evidence=evidence,
        )
    removed_pairs = tuple(sorted(product(best["key"][0], best["key"][1])))
    return SearchResult(
        key=best["key"],
        added_codes=best["added_codes"],
        removed_pairs=removed_pairs,
        root_count=best["root"],
        evidence=evidence,
    )


def materialize_replacement(
        classification: TensorClassification,
        result: SearchResult,
) -> tuple[tuple[Word, Word], ...]:
    if result.key is None:
        return ()
    tensor_seed = set(product(sorted(classification.seed_set), repeat=2))
    removed = set(result.removed_pairs)
    if not removed.issubset(tensor_seed):
        reject("selected removal key lies outside the tensor seed")
    added = []
    for code in result.added_codes:
        first, second = divmod(code, len(BASE_UNIVERSE))
        added.append((BASE_UNIVERSE[first], BASE_UNIVERSE[second]))
    if len(added) != len(set(added)):
        reject("selected tensor additions contain duplicates")
    if not independent(
            [left + right for left, right in added], TENSOR_DIMENSION
    ):
        reject("selected tensor additions are pairwise dependent")
    for candidate_pair in added:
        candidate = candidate_pair[0] + candidate_pair[1]
        direct = {
            seed_pair for seed_pair in tensor_seed
            if confusable(candidate, seed_pair[0] + seed_pair[1])
        }
        if not direct.issubset(removed):
            reject("selected tensor addition conflicts with a retained seed word")
    if result.root_count != (
            TENSOR_BASELINE_SIZE - len(removed) + len(added)):
        reject("selected tensor root count does not replay")
    return tuple(sorted(added))


def positive(value: str) -> int:
    parsed = int(value)
    if parsed <= 0:
        raise argparse.ArgumentTypeError("value must be positive")
    return parsed


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out-dir", type=Path, required=True)
    parser.add_argument("--max-jobs", type=positive, default=512)
    parser.add_argument("--pool-cap", type=positive, default=96)
    parser.add_argument("--max-inserts", type=positive, default=8)
    parser.add_argument("--dfs-budget", type=positive, default=30000)
    parser.add_argument("--materialized-checks", type=positive, default=16)
    options = parser.parse_args()
    if options.max_inserts > 16:
        parser.error("--max-inserts is capped at 16")
    if options.materialized_checks > 64:
        parser.error("--materialized-checks is capped at 64")

    started = time.monotonic()
    seed, seed_audit = affine_cube_audit()
    blockers = base_blockers(seed)
    classification = classify_tensor_universe(
        seed, blockers, options.materialized_checks
    )
    result = finite_coordinate_sweep(
        classification,
        options.max_jobs,
        options.pool_cap,
        options.max_inserts,
        options.dfs_budget,
    )
    added_pairs = materialize_replacement(classification, result)

    options.out_dir.mkdir(parents=True, exist_ok=True)
    source_path = Path(__file__).resolve()
    candidate = {
        "schema": "C9_STAGE3_DIRECT_PRODUCT_CANDIDATE_V1",
        "status": (
            "FINITE_EXACT_CANDIDATE_NOT_UPPER_BOUND_NOT_LEAN_CHECKED"
        ),
        "dimension": TENSOR_DIMENSION,
        "base_dimension": BASE_DIMENSION,
        "seed_affine_equation": "x + 2*y + 4*z = 0 (mod 9)",
        "baseline_tensor_N": str(TENSOR_BASELINE_SIZE),
        "N": str(result.root_count),
        "exact_gain": str(result.root_count - TENSOR_BASELINE_SIZE),
        "conflict_rule": (
            "every coordinate difference in each half lies in {0,1,8} mod 9"
        ),
        "blocker_rule": "B_u(C) x B_v(C)",
        "removed": [
            [list(left), list(right)]
            for left, right in result.removed_pairs
        ],
        "added": [
            [list(left), list(right)]
            for left, right in added_pairs
        ],
    }
    (options.out_dir / "c9-candidate.json").write_text(
        json.dumps(candidate, sort_keys=True, separators=(",", ":")) + "\n",
        encoding="utf-8",
    )

    evidence = {
        "schema": "C9_STAGE3_DIRECT_PRODUCT_EVIDENCE_V1",
        "source_sha256": sha256(source_path.read_bytes()).hexdigest(),
        "seed_audit": seed_audit,
        "tensor_blocker_classification": {
            "tensor_universe_size": len(BASE_UNIVERSE) ** 2,
            "tensor_baseline_size": TENSOR_BASELINE_SIZE,
            "outside_tensor_words":
                len(BASE_UNIVERSE) ** 2 - TENSOR_BASELINE_SIZE,
            "factor_blocker_size_histogram":
                classification.factor_size_histogram,
            "outside_blocker_cardinality_histogram":
                classification.histogram,
            "independent_reference_histogram":
                REFERENCE_OUTSIDE_HISTOGRAM,
            "histogram_exactly_matched": True,
            "factorization": "B_(u,v)(C x C) = B_u(C) x B_v(C)",
            "materialized_checks": classification.materialized_checks,
            "materialized_checks_use_all_six_coordinates": True,
        },
        "scope": {
            "max_jobs": options.max_jobs,
            "pool_cap": options.pool_cap,
            "max_inserts": options.max_inserts,
            "dfs_budget": options.dfs_budget,
            "materialized_check_cap": options.materialized_checks,
            "coordinate_rounds": 1,
            "upper_bound_claimed": False,
            "coordinator_owned_component": "punctured-port 261D recursion",
        },
        "search": result.evidence,
        "validity": {
            "all_universe_pairs_classified_for_blocker_cardinality": True,
            "materialized_blocker_sets_independently_compared": True,
            "all_six_coordinates_required_to_close": True,
            "packed_insertions_pairwise_independent": True,
            "selected_added_blockers_subset_of_removed_pairs": True,
            "selected_replacement_materialized_and_checked": True,
            "exact_root_recomputed": True,
            "no_upper_bound": True,
        },
        "exact_comparison": {
            "baseline_N": str(TENSOR_BASELINE_SIZE),
            "candidate_N": str(result.root_count),
            "baseline_dimension": TENSOR_DIMENSION,
            "candidate_dimension": TENSOR_DIMENSION,
            "same_dimension_exact_gain":
                str(result.root_count - TENSOR_BASELINE_SIZE),
            "strictly_larger": result.root_count > TENSOR_BASELINE_SIZE,
        },
        "elapsed_seconds_local_process": round(time.monotonic() - started, 6),
    }
    (options.out_dir / "c9-evidence.json").write_text(
        json.dumps(evidence, indent=2, sort_keys=True) + "\n",
        encoding="utf-8",
    )
    print(json.dumps({
        "baseline_N": str(TENSOR_BASELINE_SIZE),
        "final_N": str(result.root_count),
        "exact_gain": str(result.root_count - TENSOR_BASELINE_SIZE),
        "eligible_candidates": len(classification.eligible_codes),
        "histogram_matched": True,
        "upper_bound_claimed": False,
    }, sort_keys=True))
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except ValueError as error:
        print(f"FAIL: {error}", file=sys.stderr)
        raise SystemExit(2)
