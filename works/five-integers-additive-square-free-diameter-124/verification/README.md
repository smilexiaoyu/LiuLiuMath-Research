# Verification of Theorem 1.1

The [frozen Lean 4.36.0 source and replay instructions](https://github.com/smilexiaoyu/LiuLiuMath-Research/releases/download/five-integers-additive-square-free-diameter-124-v1/D124-Lean4.36.0-Final-Source-and-Audit.zip) include the complete source closure, per-module audit summaries, and hashes. Both final declarations in [D124PaperFinal.lean](D124PaperFinal.lean) were accepted by Lean with only `propext`, `Classical.choice` and `Quot.sound`. No external search output is assumed as a premise. The [numerical supplement](Five-Integers-D124-Reproducibility.zip) contains the original construction tables, 8192 labels, and the independent finite relabeling checker. A bound sharp for this one label sequence does not imply it is sharp across all five-letter words.

Lean and verification programs: Apache-2.0. Paper, documentation, and numerical data: CC BY 4.0.
