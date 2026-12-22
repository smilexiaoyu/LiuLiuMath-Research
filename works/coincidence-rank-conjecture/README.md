# Coincidence rank for one-dimensional homological Pisot substitutions

**Chunqing Liu and Chuyu Liu**

For a primitive one-dimensional homological Pisot substitution on a finite
nonempty alphabet, let `c` be its coincidence rank and `N` the absolute norm
of its inflation factor. The [original BBJS statement](https://arxiv.org/html/1001.2027v2#S1)
holds: `c` divides `N^k` for some positive integer `k`. The rank refers to
almost-everywhere fibres of the maximal equicontinuous factor of the real
tiling flow. The theorem does not assume irreducibility of the incidence matrix.

The stronger exponent-one statement in
[Barge's Conjecture 3](https://www.numdam.org/item/10.24033/bsmf.2691.pdf#page=5)
fails. A primitive, aperiodic 72-letter example has rank 9, absolute norm
7005 and rational first Čech cohomology of dimension 1. Its least admissible
positive exponent is 2: 9 divides `7005^2` but not `7005`. This is not a
counterexample to the original BBJS statement.

- [Fixed source and reproduction instructions](https://github.com/smilexiaoyu/coincidence-rank-conjecture/blob/05bcdcf2bfb3b0e9e15c6a366b3c17fd63b6f13f/README.md)
- [Joint Lean 4.36.0 theorem `LiuLiuMath.CRC.resolution`](https://github.com/smilexiaoyu/coincidence-rank-conjecture/blob/05bcdcf2bfb3b0e9e15c6a366b3c17fd63b6f13f/LiuLiuMath/CRC/Resolution.lean)
- [Lean statements for the measured rank, aperiodicity and exact exponents](https://github.com/smilexiaoyu/coincidence-rank-conjecture/blob/05bcdcf2bfb3b0e9e15c6a366b3c17fd63b6f13f/ReviewCRC.lean)

This entry indexes existing public verification sources. It does not deposit
a manuscript or claim PaperLib inclusion or independent peer review.
