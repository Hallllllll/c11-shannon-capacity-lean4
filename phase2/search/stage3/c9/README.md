# C9 direct-product blocker search

This is the bounded secondary C9 track. The coordinator owns the separate
punctured-port 261D recursion.

The source reconstructs the 81-word affine cube

```text
C = {(x,y,z) in (Z/9Z)^3 : x + 2y + 4z = 0 mod 9}
```

and verifies its cardinality, uniform coordinate projections, additive
closure, and all `C(81,2)` pairwise independence conditions.

## Direct strong square

The tensor under test is the direct strong square `C x C`. A tensor word
`(u,v)` conflicts with a seed word `(x,y)` exactly when all three coordinates
of `u` and `x` are close and all three coordinates of `v` and `y` are close.
Equivalently, all six coordinates satisfy

```text
difference in {0,1,8} mod 9.
```

Therefore the exact blocker set is the Cartesian product

```text
B_(u,v)(C x C) = B_u(C) x B_v(C).
```

The script classifies every one of the `9^6` tensor words. Outside `C x C`, it
pins and requires the independent reference histogram

```text
blocker size 3:   78732
blocker size 4:   26244
blocker size 9:  236196
blocker size 12: 157464
blocker size 16:  26244
```

It also materializes deterministic representative blocker sets directly from
the 6,561-word tensor seed using the all-six-close test and requires exact
equality with the factor product.

## Search

The finite coordinate sweep considers exact blocker sets of sizes 3 and 4.
Candidates are grouped by their two factor blocker sets. For one removal key,
the pool contains only candidates whose two factor blocker sets are subsets of
the corresponding key factors. Deterministic DFS packs multiple pairwise
independent insertions. The selected replacement is then materialized and
checked against the full tensor seed.

Default limits:

```text
exact jobs                         512
candidates per capped job pool      96
insertions per removal key           8
DFS nodes per job pool           30000
materialized blocker-set checks     16
coordinate rounds                    1
```

Job truncation, pool truncation, and DFS cutoffs are recorded. The output is a
finite candidate only. No upper bound is claimed.

## Remote launcher

From `search/stage3`:

```sh
./run_c9_search.sh
```

The launcher writes:

```text
stage3_run/c9/c9-candidate.json
stage3_run/c9/c9-evidence.json
stage3_run/c9/search.stdout
stage3_run/c9/search.stderr
stage3_run/c9/search.time
stage3_run/c9/search.exit
```

The environment variables in the launcher override the finite limits. Do not
run the search locally.
