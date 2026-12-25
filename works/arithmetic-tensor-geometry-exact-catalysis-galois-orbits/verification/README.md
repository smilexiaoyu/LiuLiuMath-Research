# Formal verification

Chunqing Liu and Chuyu Liu, *Exact Catalysis and Galois Orbits in Arithmetic Tensor Geometry*.

The complete [Lean source archive, part 1](lean-source.tar.xz.part01) and [part 2](lean-source.tar.xz.part02) contains 688 project source files, fixed Lean 4.36.0/Mathlib dependencies, the dependency order, exact source and historically accepted object hashes, and the actual import-readback and deliberately false negative-control probes. The archive SHA-256 is ba1833ca0f63fa13d9210044eb040650f886f3b775f6971bbc5aee0094bccc20. The 58-group [paper correspondence](PAPER-LEAN-58.tsv) maps the manuscript and separate mathematical companion to exact registered declarations; it does not assert that every expository proof line follows the same route in Lean. Open questions in the article remain open.

Ordinary Lean checking accepted the 21 final bridge and entry modules and the exact import-readback of 263 distinct roots. The deliberate false term was rejected. Only standard Lean axioms (propext, Classical.choice, Quot.sound) or subsets were used; no extra axioms or sorryAx. A 3051-root complete proof-closure stream was independently checked by leanchecker-paranoid and leanchecker with exit 0 on the same input. Nanoda aborted technically with main-thread stack overflow; the four outstanding independent checks are not represented as successes. See verification-status.json. The 561291325-byte original raw stream is separately retained; this repository does not duplicate it or toolchain/cache binaries.

## Reproduce

Download both source-archive parts and verify the checksums in SOURCE-ARCHIVE-SHA256SUMS. Concatenate in order to recover the exact complete tar.xz:

    cat lean-source.tar.xz.part01 lean-source.tar.xz.part02 > lean-source.tar.xz
    shasum -a 256 lean-source.tar.xz
    tar -xJf lean-source.tar.xz

The reconstructed archive must have SHA-256 ba1833ca0f63fa13d9210044eb040650f886f3b775f6971bbc5aee0094bccc20. All 688 source files were independently extracted and hash-verified against the approved source package. No source or mathematical claim changed.

Extract the reconstructed lean-source.tar.xz in an isolated directory, verify SOURCE-OBJECT-IDENTITY.tsv against the provided sources, then use the exact Lean 4.36.0 toolchain and prebuilt compatible dependencies at the commits in dependencies.json. Put the new private object directory, followed by the fixed dependency .lake/build/lib/lean paths, on LEAN_PATH. BUILD_ORDER.txt gives the exact order of project modules. For each file, the historical compiler argument pattern is:

    lean --trust=0 -j1 -M5120 -s32768 -DElab.async=false -R /absolute/src -o /isolated/obj/MODULE.olean /absolute/src/MODULE.lean

Import all final objects in acceptance/ReadFinal.lean and verify its 263 #check and axiom outputs; acceptance/RejectFalse.lean must fail specifically at its False term, not during import. Proof closure: export the first column of ROOTS-3051.tsv (excluding header), in order, using one invocation of leanexport with SupplementAll R4NumericAll R4FrameAll DegreeCyclotomic ATGFinalAll followed by -- and exactly those root names. A newly regenerated stream's SHA must be measured rather than presumed identical. The two checked native replay commands take the exact original NDJSON with --from-export. On any shared system, comply with the owner's admission and resource rules.

Code: Apache-2.0. Mathematical text: CC BY 4.0. Machine verification is distinct from peer review.
