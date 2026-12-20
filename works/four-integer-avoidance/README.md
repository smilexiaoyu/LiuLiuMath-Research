# Four integers suffice for an infinite additive-square-free word

**Chunqing Liu, Chuyu Liu**

[Hexagon preprint 2612.04047v1](https://hexagonmath.org/2612.04047v1)

An additive square consists of two adjacent nonempty blocks with the same
length and sum. The frozen R29 release proves that an infinite word avoiding
all additive squares exists on the positive integers
**{1, 341747, 241702884, 241774791}**, and that three integers do not suffice.
Thus the minimum alphabet size is four.

**Scope.** The proof covers the infinite word, not only a tested prefix.
Minimum alphabet size is different from minimum possible integer diameter;
this entry makes no optimal-diameter claim.

- [Fixed English paper and verification sources](https://github.com/smilexiaoyu/four-integers-additive-square-free/tree/144d71ea821b871700de7f1a595cbfeec4bdabb6) (release R29, commit 144d71e).
- [Lean theorem and optimal alphabet-size statements](https://github.com/smilexiaoyu/four-integers-additive-square-free/blob/144d71ea821b871700de7f1a595cbfeec4bdabb6/verification/lean/R29/lean/src/FourPositive.lean#L134-L138).
- [Lean build and verification entry point](https://github.com/smilexiaoyu/four-integers-additive-square-free/tree/144d71ea821b871700de7f1a595cbfeec4bdabb6/verification/lean/R29).

Cite the authors' paper and the exact R29 source commit when referring to
this construction. This catalog points to an external Lean proof; it does
not claim that the proof itself is in PaperLib.
