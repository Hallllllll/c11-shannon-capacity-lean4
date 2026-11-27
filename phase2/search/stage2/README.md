# Stage 2 supplementary R11 factor search

This is a bounded constructive search over the tensor-square terminal schema.
It starts from `S x S`, where `S` is the completed Stage 1 terminal word set.
The search does not materialize all `|S|^2` seed rectangles and does not claim
an upper bound.

For a factor pair `(a,b)`, compatibility with the factorized seed is cached
exactly by

```text
blockers(a,b) = blockers(a) x blockers(b).
```

The script examines a configured number of highest-ranked factor pairs whose
Cartesian blocker set has at most two seed pairs. It then checks deterministic
one- and two-rectangle augmentations inside a bounded set of removal
neighborhoods.

Remote launch from this directory:

```sh
./run_r11_factor.sh
```

Equivalent direct command:

```sh
python3 -B r11_factor_search.py ../../stage1/candidate.json \
  --out-dir stage2_run \
  --half-limit 128 \
  --pair-limit 200 \
  --max-seed-removals 2 \
  --neighborhood-limit 64 \
  --pool-limit 48 \
  --max-additions 2 \
  --dfs-budget 2000
```

Measured outputs are `stage2_run/search.time`, `search.stdout`,
`search.stderr`, and `search.exit`. Search records are
`stage2_run/r11-summary.json` and `stage2_run/r11-candidate.json`.

Limits are recorded in every summary. A zero-gain run covers only the stated
factor, removal-neighborhood, insertion, and DFS budgets.
