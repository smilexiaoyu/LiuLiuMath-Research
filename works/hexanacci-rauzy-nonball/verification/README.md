# Verification: the classical Hexanacci non-ball theorem

These sources concern the original projected prefix-count closure,
`RauzyNonball.standardFixedTile 6`. No finite-stage surrogate is used for
the topological conclusion.

## The checked declarations

Open [RauzyNonball/Hexanacci.lean](RauzyNonball/Hexanacci.lean). The names
below are in `RauzyNonball.Hexanacci`.

| Claim | Lean declaration |
| --- | --- |
| The witness has exactly two infinite legal addresses | `exactly_two_addresses` |
| Its only depth-six columns and the signed carry | `exact_columns`, `carry_vector` |
| The first crossing of the short-step threshold | `before_six`, `cut_value` |
| The witness lies on the boundary | `witness_mem_frontier` |
| Every sufficiently small neighborhood has disconnected local interior | `locally_disconnected_interior` |
| No closed five-ball subset containing a relative neighborhood of the witness | `hexanacci_no_ball_neighborhood` |
| The original central tile is not a closed five-ball | `hexanacci_not_closed_five_ball` |

`LowSourcesCase6.lean` proves the uniform scalar bound and that every
bounded legal residual orbit follows the complete finite graph.
`GeometryColumns.lean` supplies
`RauzyNonball.Geometry.original_incidenceWalk` for interior points;
`Geometry.lean` and `Topology.lean` pass from short-step obstruction
to local separation and the invariance-of-domain argument.

## Independent integer replay

With Python 3.9 or later, run in this folder:

```sh
python3 replay.py
```

The script reads only [certificate.json](certificate.json), not the Lean
transition table. It verifies the finite convolution, rederives the five
signed row tests, regenerates all reachable states, and removes the dead
states. It checks 36 reachable / 35 live states, the two exact eventually
periodic addresses, the signed carry and the first strict crossing at
depth six. No floating-point computation is used. This replay is the
finite part of the proof; the strip and topology argument is in Lean
and in the note.

## Lean build

Use Git, curl, Python >=3.9, and [Elan](https://github.com/leanprover/elan):

```sh
elan toolchain install leanprover/lean4:v4.36.0
lean --version
python3 bootstrap.py --workspace /path/to/isolated-dependency-workspace --jobs 2
```

Choose a writable directory with several GB of free space. The script
prepares an isolated Lake workspace from the nine public Git pins in
[dependency-manifest.json](dependency-manifest.json). It gets the
transitive import closure from the official Mathlib cache. It does not
build all of Mathlib or fall back to an unpinned cache. It then replays
the integer certificate and compiles all 58 project modules into a new
output directory, checking the axioms of the main declarations.

An existing complete, trusted set of prebuilt objects at those same
checkouts avoids dependency downloads:

```sh
python3 bootstrap.py --packages /path/to/pinned/.lake/packages --out /path/to/new-proof-output --jobs 2
```

The same compiler check can be invoked directly with
`python3 verify.py --packages /path/to/pinned/.lake/packages --out /path/to/new-proof-output --jobs 2`.
The project was rebuilt from an empty project output using the pinned
prebuilt dependencies; this does not claim a new clean rebuild of all
dependencies or separate kernel replay of Mathlib. The audited results
use only `propext`, `Classical.choice`, and `Quot.sound`.
There are no dependency caches, Lean objects or logs in this package.
See [SOURCE-PROVENANCE.md](SOURCE-PROVENANCE.md) for licenses on retained
framework and third-party sources.
