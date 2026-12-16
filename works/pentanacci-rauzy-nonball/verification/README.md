# Verification: Pentanacci non-ball theorem

This source package proves the result for the original central Rauzy tile
of the classical five-letter substitution, not a finite-stage model.

## Inspect the declarations

Open [RauzyNonball/Pentanacci.lean](RauzyNonball/Pentanacci.lean).
The namespace is `RauzyNonball.Pentanacci`.

| Mathematical claim | Declaration |
| --- | --- |
| Exactly two legal infinite addresses at the witness | `exactly_two_addresses` |
| The witness lies on the boundary | `witness_mem_frontier` |
| The local interior is disconnected | `locally_disconnected_interior` |
| No closed four-ball subset containing a relative neighborhood of the witness | `pentanacci_no_ball_neighborhood` |
| The full tile is not a closed four-ball | `pentanacci_not_closed_four_ball` |

`GeometryColumns.lean` contains `RauzyNonball.Geometry.original_incidenceWalk`,
the short-step chain theorem for actual interior points. `Geometry.lean`
and `Topology.lean` connect the witness to local separation and apply
invariance of domain. `ModelFixedWord.lean` connects the address model to
the original fixed-word tile.

## Recompute the finite certificate

In this directory run:

```sh
python3 replay.py
```

The independent integer replay enumerates 40 reachable states, of which
37 admit an infinite path. It checks the two eventually periodic addresses
and the depth-ten carry vector. The replay is the finite part only;
the geometric argument and topological conclusion are proved in Lean.

## Compile and audit the Lean proof

Use Git, curl, Python >=3.9, and [Elan](https://github.com/leanprover/elan).
Install the exact toolchain with Elan and ensure its `lean` and `lake` shims
are on PATH:

```sh
elan toolchain install leanprover/lean4:v4.36.0
lean --version
```

On macOS or Linux, run from this directory:

```sh
python3 bootstrap.py --workspace /path/to/isolated-dependency-workspace --jobs 2
```

Choose a new writable workspace (outside this source package) with several
GB of free space. Omit `--workspace` to have a temporary directory created.
The script generates a Lake manifest and config in that workspace from
the pins in [dependency-manifest.json](dependency-manifest.json). It fetches the
pinned **public** Git checkouts and obtains prebuilt objects for the transitive
import closure using the official Mathlib cache. It does not invoke a full
Mathlib build or fall back to a cache at a different commit. Internet access
to GitHub and the Mathlib cache server is required. The compressed cache is
kept in the selected workspace, not in the uploaded package.

If an official cache download is unavailable, use a trusted set of prebuilt
objects at the same pins instead; no private local package is required.
For a machine with such dependencies already installed:

```sh
python3 bootstrap.py --packages /path/to/pinned/.lake/packages --out /path/to/new-proof-output --jobs 2
```

The direct compiler command is `python3 verify.py --packages /path/to/pinned/.lake/packages --jobs 2`.
It checks the toolchain, all nine Git revision pins and source hashes,
then compiles the 59 project modules in dependency order into an empty output
directory. The verifier checks the printed axioms of the witness and
main declarations against Lean's three usual axioms (`propext`,
`Classical.choice`, `Quot.sound`). This is a clean rebuild of the proof
with pinned prebuilt dependencies, not a source rebuild or separate kernel
replay of all dependencies. The build writes objects, log files and a receipt
under its output directory; none is included in this source package.

The Mathlib revision is
[fc4f59e577feb1a4956671bc04ac18aaaf8cd842](https://github.com/leanprover-community/mathlib4/commit/fc4f59e577feb1a4956671bc04ac18aaaf8cd842).
For third-party source attribution and licenses see
[RauzyNonball/TopologyVendor/SOURCES.txt](RauzyNonball/TopologyVendor/SOURCES.txt).

