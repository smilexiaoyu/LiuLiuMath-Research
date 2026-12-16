# The classical four-letter Rauzy tile is a closed 3-ball
**Chunqing Liu and Chuyu Liu**

For the substitution **1 → 12, 2 → 13, 3 → 14, 4 → 1**, the central Rauzy tile is homeomorphic to the closed unit ball in three dimensions. This result concerns that particular substitution, also called Tetranacci.

Lean entry point: [RauzyN4.OriginalClosedThreeBallCertified.originalTile_closedThreeBall](RauzyN4/OriginalClosedThreeBallCertified.lean).

## Reproduce the Lean check

Use Python 3.9 or newer, Git, and the official Lean / Lake 4.33.1 toolchain specified in [lean-toolchain](lean-toolchain). Run these commands from this directory:

~~~sh
python3 -B replay.py --check-sources
python3 -B replay.py --prepare
python3 -B replay.py --jobs 3
~~~

The first command checks the source hashes without Lean. The second fetches the Git revisions pinned in [lake-manifest.json](lake-manifest.json) and their Mathlib build cache. The third rebuilds all proof modules in a fresh `.replay` directory. To repeat it without touching an existing build, pass `--work-dir` with a new directory.

Use the replay script, not bare `lake build`: the build plan includes a dependency on a compiled module read by a verification command rather than by an ordinary Lean import. A complete run ends with `FULL_CLEAN_REPLAY_PASS` after checking the closed-ball theorem and recording only `propext`, `Classical.choice`, and `Quot.sound` as axioms.

The source is distributed under [Apache-2.0](LICENSE). See [NOTICE](NOTICE) and [third-party attribution](third-party/README.md) for upstream material.

