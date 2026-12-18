# Verification

The manuscript proves the asymptotic upper bound using cited theorems. The Lean development is **partial**: `SmoothWords.MainStatement` and `RaoVariant` name target propositions but have no proof terms. Do not count them as theorems.

The finite derivative uses run lengths in {1,2} and drops a singleton at either end. Five substantive Lean 4.36.0 modules define the actual finite language and prove exact primitive length, complement and grandchild identities for every depth; they also check two rational arithmetic gates and general finite-path potential inequalities. The finite-path lemmas alone do not certify an explicit 33-level transducer. The strong-bispecial count for the full language, all-words frequency input and final analytic transfer are not all proved here.

- [Lean sources and axiom audit](lean/); [compiler pin](lean/lean-toolchain)
- [Independent Python checks](check.py); [expected output](replay.txt)
- Checks: `python3 check.py`; the Python standard library is sufficient. They cover all binary candidates at lengths 0 through 17, exact first inverse moments at eight levels and alternative rational enclosures of the two constants. They neither establish an asymptotic theorem independently nor recompute Rao’s cycle optimization.
- Lean: with pinned Lean 4.36.0 installed, `sh lean/replay.sh` compiles the modules into a fresh temporary output directory, serially and without fetching any dependencies. All exported auxiliary theorems were checked using at most propext, Classical.choice and Quot.sound. No mathlib or vendored third-party proof code is needed for these modules.
