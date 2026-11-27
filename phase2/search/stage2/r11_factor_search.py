#!/usr/bin/env python3
"""Bounded tensor-square terminal search using factorized blocker boxes.

For terminal words S and a new eight-coordinate word (a,b), compatibility
against S*S is cached exactly as blockers(a) x blockers(b), where blockers(a)
is the set of S words having no separating coordinate from a.

This is a constructive lower-bound search.  It does not claim an upper bound.
"""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import product
import json
from math import prod
from pathlib import Path
from typing import Iterable


def reject(message: str) -> None:
    raise ValueError(message)


def load_certificate(path: Path) -> dict:
    return json.loads(path.read_bytes())


def node_weights(cert: dict) -> tuple[dict[str, list[int]], list]:
    base = cert["bases"]
    values = {name: [len(row) for row in rows] for name, rows in base.items()}
    ordered = []
    for node in cert["nodes"]:
        children = [values[name] for name in node["children"]]
        row_weights = [
            sum(prod(child[word[pos]] for pos, child in enumerate(children))
                for word in row)
            for row in cert["tables"][node["table"]]
        ]
        values[node["name"]] = row_weights
        ordered.append(row_weights)
    return values, ordered


def separated(left: Iterable[int], right: Iterable[int], sep: list[list[bool]]) -> bool:
    return any(sep[a][b] for a, b in zip(left, right, strict=True))


def build_halves(
    terminal: list[tuple[int, ...]],
    supports: list[list[int]],
    child_weights: list[list[int]],
    half_limit: int,
    base_limit: int,
    mutation_width: int,
    beam_width: int,
) -> list[tuple[tuple[int, ...], int]]:
    ranked_types = []
    for weights, support in zip(child_weights, supports, strict=True):
        ranked_types.append(sorted(support, key=lambda a: (-weights[a], a)))

    words = set(terminal)
    beam_choices = [types[:beam_width] for types in ranked_types]
    words.update(product(*beam_choices))

    def word_weight(word: tuple[int, ...]) -> int:
        return prod(child_weights[pos][a] for pos, a in enumerate(word))

    for base in sorted(terminal, key=lambda word: (-word_weight(word), word))[:base_limit]:
        for coordinate, values in enumerate(ranked_types):
            for replacement in values[:mutation_width]:
                if replacement == base[coordinate]:
                    continue
                mutated = list(base)
                mutated[coordinate] = replacement
                words.add(tuple(mutated))

    ranked_words = sorted(words, key=lambda word: (-word_weight(word), word))
    return [(word, word_weight(word)) for word in ranked_words[:half_limit]]


def compatible_words(left: tuple[int, ...], right: tuple[int, ...],
                     sep: list[list[bool]]) -> bool:
    return separated(left, right, sep)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--out-dir", type=Path, required=True)
    parser.add_argument("--half-limit", type=int, default=128)
    parser.add_argument("--base-limit", type=int, default=48)
    parser.add_argument("--mutation-width", type=int, default=3)
    parser.add_argument("--beam-width", type=int, default=3)
    parser.add_argument("--pair-limit", type=int, default=200)
    parser.add_argument("--max-seed-removals", type=int, choices=(1, 2), default=2)
    parser.add_argument("--neighborhood-limit", type=int, default=64)
    parser.add_argument("--pool-limit", type=int, default=48)
    parser.add_argument("--max-additions", type=int, default=2)
    parser.add_argument("--dfs-budget", type=int, default=2000)
    args = parser.parse_args()

    if any(value <= 0 for value in (
        args.half_limit, args.base_limit, args.mutation_width, args.beam_width,
        args.pair_limit, args.neighborhood_limit, args.pool_limit,
        args.max_additions, args.dfs_budget,
    )):
        parser.error("all limits must be positive")
    if args.max_additions > 3:
        parser.error("--max-additions is intentionally capped at 3")

    cert = load_certificate(args.candidate)
    sep = cert["sep"]
    dimension = int(cert.get("d", cert.get("dimension", 0)))
    claimed_m = int(cert["M"])
    if dimension <= 0:
        reject("candidate has no positive dimension")

    values, ordered_weights = node_weights(cert)
    root = next(node for node in cert["nodes"] if node["name"] == cert["root"])
    root_weights = ordered_weights[cert["nodes"].index(root)]
    if root_weights != [claimed_m]:
        reject("candidate root count does not match M")
    terminal = [tuple(word) for word in cert["tables"][root["table"]][0]]
    if len(set(terminal)) != len(terminal) or len(terminal[0]) != 4:
        reject("expected a unique four-coordinate terminal")
    terminal_set = set(terminal)

    child_weights = [values[name] for name in root["children"]]
    supports = [
        [label for label, weight in enumerate(weights) if weight]
        for weights in child_weights
    ]
    terminal_weights = [
        prod(child_weights[pos][label] for pos, label in enumerate(word))
        for word in terminal
    ]

    halves = build_halves(
        terminal,
        supports,
        child_weights,
        args.half_limit,
        min(args.base_limit, len(terminal)),
        args.mutation_width,
        args.beam_width,
    )

    # bad[position][label] is a K-bit mask of terminal words not separated from
    # label at this position.  Intersection over four positions gives N(a).
    bad = []
    for position, support in enumerate(supports):
        masks = {}
        for label in support:
            mask = 0
            for index, old in enumerate(terminal):
                if not sep[label][old[position]]:
                    mask |= 1 << index
            masks[label] = mask
        bad.append(masks)

    factors = []
    blocker_distribution = Counter()
    for word, weight in halves:
        mask = (1 << len(terminal)) - 1
        for position, label in enumerate(word):
            mask &= bad[position][label]
        blockers = tuple(
            index for index in range(len(terminal)) if mask >> index & 1
        )
        blocker_distribution[len(blockers)] += 1
        factors.append((word, weight, blockers))

    candidates = []
    eligible_seen = 0
    terminal_count = len(terminal)
    for left in factors:
        for right in factors:
            blocker_count = len(left[2]) * len(right[2])
            if blocker_count > args.max_seed_removals:
                continue
            if left[0] in terminal_set and right[0] in terminal_set:
                continue
            eligible_seen += 1
            blockers = tuple(
                i * terminal_count + j for i in left[2] for j in right[2]
            )
            weight = left[1] * right[1]
            removed = sum(
                terminal_weights[index // terminal_count] *
                terminal_weights[index % terminal_count]
                for index in blockers
            )
            candidates.append({
                "word": left[0] + right[0],
                "weight": weight,
                "blockers": blockers,
                "gain": weight - removed,
            })

    candidates.sort(key=lambda item: (-item["gain"], -item["weight"], item["word"]))
    candidates = candidates[:args.pair_limit]

    # For each bounded removal set, gather factor-pair candidates whose exact
    # S*S blockers are subsets.  Then run a deterministic small packing DFS.
    by_removal = defaultdict(dict)
    removal_keys = set()
    for candidate in candidates:
        blockers = candidate["blockers"]
        removal_keys.add(blockers)
        by_removal[blockers][candidate["word"]] = candidate

    singletons = [
        candidate["blockers"][0]
        for candidate in candidates if len(candidate["blockers"]) == 1
    ]
    for left in singletons:
        for right in singletons:
            if left < right:
                removal_keys.add((left, right))

    def removal_weight(key: tuple[int, ...]) -> int:
        return sum(
            terminal_weights[index // terminal_count] *
            terminal_weights[index % terminal_count]
            for index in key
        )

    ranked_removals = []
    for key in removal_keys:
        pool = dict(by_removal.get(key, {}))
        pool.update(by_removal.get((), {}))
        for subset_size in range(1, len(key) + 1):
            for subset in product(key, repeat=subset_size):
                if len(set(subset)) == subset_size:
                    pool.update(by_removal.get(tuple(sorted(subset)), {}))
        pool_items = sorted(
            pool.values(), key=lambda item: (-item["weight"], item["word"])
        )[:args.pool_limit]
        upper = sum(item["weight"] for item in pool_items[:args.max_additions])
        ranked_removals.append((upper - removal_weight(key), key, pool_items))

    ranked_removals.sort(key=lambda item: (-item[0], item[1]))
    ranked_removals = ranked_removals[:args.neighborhood_limit]

    best = {
        "gain": 0,
        "removed": [],
        "added": [],
        "removed_weight": 0,
        "added_weight": 0,
    }
    dfs_nodes = 0
    budget_hits = 0
    searched_neighborhoods = 0

    for upper, key, pool in ranked_removals:
        searched_neighborhoods += 1
        chosen = []
        over_budget = False
        local_nodes = 0

        def visit(start: int, total: int) -> None:
            nonlocal best, local_nodes, over_budget
            if local_nodes >= args.dfs_budget:
                over_budget = True
                return
            local_nodes += 1
            if chosen:
                gain = total - removal_weight(key)
                if gain > best["gain"]:
                    best = {
                        "gain": gain,
                        "removed": list(key),
                        "added": [item["word"] for item in chosen],
                        "removed_weight": removal_weight(key),
                        "added_weight": total,
                    }
            if len(chosen) >= args.max_additions:
                return
            for index in range(start, len(pool)):
                candidate = pool[index]
                if all(compatible_words(candidate["word"], item["word"], sep)
                       for item in chosen):
                    chosen.append(candidate)
                    visit(index + 1, total + candidate["weight"])
                    chosen.pop()
                    if over_budget:
                        return

        visit(0, 0)
        dfs_nodes += local_nodes
        if over_budget:
            budget_hits += 1

    removed_indices = set(best["removed"])
    if len(removed_indices) != len(best["removed"]):
        reject("final candidate removes a seed pair more than once")
    if any(index < 0 or index >= terminal_count * terminal_count
           for index in removed_indices):
        reject("final candidate removes an out-of-range seed pair")
    if len(set(best["added"])) != len(best["added"]):
        reject("final candidate contains a duplicate added word")
    for left_pos, left in enumerate(best["added"]):
        for right in best["added"][left_pos + 1:]:
            if not separated(left, right, sep):
                reject("final candidate contains unseparated added words")
    for word in best["added"]:
        direct_blockers = {
            left_index * terminal_count + right_index
            for left_index, left in enumerate(terminal)
            for right_index, right in enumerate(terminal)
            if not separated(word[:4], left, sep)
            and not separated(word[4:], right, sep)
        }
        if not direct_blockers.issubset(removed_indices):
            reject("final candidate omits a directly recomputed seed blocker")

    seed_count = claimed_m * claimed_m
    final_count = seed_count - best["removed_weight"] + best["added_weight"]
    strict_gain = final_count > seed_count
    output = args.out_dir
    output.mkdir(parents=True, exist_ok=True)

    source_digest = sha256(args.candidate.read_bytes()).hexdigest()
    summary = {
        "schema": "shannon-stage2-r11-factor-search-v1",
        "source": {
            "sha256": source_digest,
            "d": dimension,
            "M": str(claimed_m),
            "labels": len(sep),
            "terminal_words": len(terminal),
        },
        "doubled_schema": {
            "children": root["children"] + root["children"],
            "d": 2 * dimension,
            "seed_kind": "cartesian_product",
            "seed_count": str(seed_count),
        },
        "factor_search": {
            "positive_supports": [len(support) for support in supports],
            "halves_examined": len(factors),
            "blocker_count_distribution": {
                str(key): value for key, value in sorted(blocker_distribution.items())
            },
            "eligible_factor_pairs": eligible_seen,
            "candidate_factor_pairs_examined": len(candidates),
            "removal_sets_considered": len(removal_keys),
            "neighborhoods_searched": searched_neighborhoods,
            "dfs_nodes": dfs_nodes,
            "dfs_budget_hits": budget_hits,
        },
        "budget": {
            "half_limit": args.half_limit,
            "base_limit": args.base_limit,
            "mutation_width": args.mutation_width,
            "beam_width": args.beam_width,
            "pair_limit": args.pair_limit,
            "max_seed_removals": args.max_seed_removals,
            "neighborhood_limit": args.neighborhood_limit,
            "pool_limit": args.pool_limit,
            "max_additions": args.max_additions,
            "dfs_budget_per_neighborhood": args.dfs_budget,
        },
        "result": {
            "final_count": str(final_count),
            "count_gain": str(final_count - seed_count),
            "strict_count_improvement": strict_gain,
            "removed_seed_pairs": best["removed"],
            "added_words": best["added"],
        },
        "scope": {
            "constructive_search_only": True,
            "upper_bound_claimed": False,
            "full_terminal_universe_enumerated": False,
            "full_seed_product_materialized": False,
            "single_add_and_two_add_windows": True,
        },
    }
    candidate_record = {
        "schema": "shannon-stage2-factorized-candidate-v1",
        "source_sha256": source_digest,
        "seed": {
            "kind": "cartesian_product",
            "terminal_words": [list(word) for word in terminal],
            "child_names": root["children"] + root["children"],
            "d": 2 * dimension,
            "M": str(seed_count),
        },
        "removed_seed_pair_indices": best["removed"],
        "added_words": [list(word) for word in best["added"]],
        "removed_weight": str(best["removed_weight"]),
        "added_weight": str(best["added_weight"]),
        "M": str(final_count),
        "strict_count_improvement": strict_gain,
        "upper_bound_claimed": False,
    }

    (output / "r11-summary.json").write_text(
        json.dumps(summary, indent=2) + "\n", encoding="utf-8"
    )
    (output / "r11-candidate.json").write_text(
        json.dumps(candidate_record, separators=(",", ":")) + "\n",
        encoding="utf-8",
    )
    print(json.dumps({
        "seed_count": str(seed_count),
        "final_count": str(final_count),
        "strict_count_improvement": strict_gain,
        "pairs_examined": len(candidates),
        "neighborhoods": searched_neighborhoods,
        "solvers_budget_hits": budget_hits,
    }, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
