# Formal verification

Original Lean source for the Burcroff–Winsor extension conjecture. No dependency cache or third-party source archive is bundled.

- Lean 4.36.0.
- PaperLib revision 73c76b4ba5589d4214cc55baeacc7d3984d29c86, pinned in the dependency lock.
- Declaration: Papers.BurcroffWinsor.extension : InfiniteWord.BurcroffWinsorConjecture.

From this directory, use the pinned dependencies and compile with **lake build**. For the exact type and transitive axiom audit, run **lake env lean proof/Axioms.lean**. The independent source rebuild, separate elaboration with **--trust=0**, and axiom audit passed. Only propext, Classical.choice, and Quot.sound are used.

A fresh export (SHA-256 7ff26f0035c052aab2b8945593aaa93043d2aff20c480916320c412567ca9124) was accepted by Lean default, Lean paranoid, lean4lean, nanoda, con-leche, and con-ron, each in a macOS sandbox that denied network and file writes. This reports the actual six checker runs, not success of the Linux-sandbox Lake wrapper or upstream PaperLib CI.
