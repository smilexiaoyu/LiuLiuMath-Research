# Verification guide

## Independent checks

- Compared the manuscript statement to `LiuClassification.liu_n_bonacci_closed_ball_iff` on `RauzyNonball.standardFixedTile`. Its fixed-word prefix closure is the one in the manuscript and transports through `standardFixedTile_eq_fullTile`, rather than stopping at a surrogate tile or a condition on integer vectors.
- At orders 5–9, replayed all 892 graph rows, including 904 allowed and 875 excluded run-legal edges. The replay checks bounded remainder filtering, the stated cutoff, edge closure, and rank-zero continuations.
- At orders 10–16, solved 1,561 periodic templates using exact fraction arithmetic, with 126 having integral displacements and exactly two actual reaching pairs at each order. The fresh exact replay also examines 131,072 raw local bit configurations; the 45 satisfying the convexity and value hypotheses give the copy/zero implications required for column deletion.
- Round-trip examined the infinite-address argument: normalize an arbitrary address to its actual legal finite head and periodic tail, any additional reaching pair at n ≥ 17 deletes to a distinct additional pair at n−1, and the seven base cases exclude it. The exact calculations are not evidence by extrapolation from measured orders; this descent needs the written argument and matching Lean modules.
- Checked the integrated depth-eight cut for n ≥ 10 and depth-ten separation for all n ≥ 5, and audited the theorem from the actual projected tile to non-ball. The low-order data come from the integrated archive; witness choice and cutoff need not match an earlier independently assembled archive.
- Verified all 4,040 archived Lean source files and the topological import order of the 4,037-file closure of `LiuClassification.AllOrders`. Compiled and visually checked all 11 pages of the English PDF. These source and manuscript checks are new; the archived native and kernel checks have their separately recorded scope below.

## How to run the independent arithmetic replay

Run from the work directory (one level above this verification folder). Python 3.11+ is sufficient. No external Python dependencies, floating-point decisions, or network calls.

```sh
python3 -B verification/replay.py
python3 -B verification/replay.py --source Lean-4.33.1-Source/source/RauzyNonball
```

The first command reads the canonical low-order JSON data; the second reconstructs it from archived Lean literals before running checks. Both should produce the results in `verification/replay-expected.json`. The replay is finite: it does not on its own prove the statement about every infinite address or establish the local topological lemma.

## Lean and proof trust

Download [the complete frozen source archive](Lean-4.33.1-Source.tar.xz) and unpack it in the work directory. The [AllOrders.lean](AllOrders.lean) shown here is for inspection; for rebuilding use the copy in the source archive.

The frozen Lean 4.33.1 endpoint has the usual `propext`, `Classical.choice`, and `Quot.sound` dependency signature. Archived evidence records a native successful combined endpoint; a fresh Tribonacci replay of 172 project modules; an independent Tetranacci kernel replay of 31,452 project declarations in 823 project modules; and the separate Tetranacci coordinate bridge kernel replay of 234 declarations in 13 project modules. These are distinct scopes, not a claim that every module in the combined project was rebuilt or independently replayed together. In particular, this preparation did not perform that whole-source build or all-order independent kernel replay.

`Lean-4.33.1-Source/README.md` (inside the archive) explains locked-dependency reproduction and the source-only check. This combined release targets Lean 4.33.1; the separate 4.36.0 five- and six-order packages do not validate the combined theorem under a different toolchain.

Build the editable manuscript by running `xelatex -no-shell-escape -halt-on-error Closed-Ball-Classification.tex` twice in `paper/`, using a standard distribution with AMS classes and packages. No proprietary fonts or scripts are needed.

## Check the release files

On Linux use `sha256sum -c SHA256SUMS`; on macOS use `shasum -a 256 -c SHA256SUMS`, from the work directory. SHA-256 verifies local integrity, not mathematical trust.
