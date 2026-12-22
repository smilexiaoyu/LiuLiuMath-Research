# The Coincidence Rank Conjecture for Homological Pisot Substitutions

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

### Paper and reproducible materials

- [English paper (PDF, v4)](../../docs/research/coincidence-rank-conjecture/manuscript-v4.pdf) · [LaTeX](paper/v4/main.tex) · [Complete source archive](paper/v4/manuscript-v4-source.zip) · [Finite witness](paper/v4/anc/tiny.txt)
- [Research website](https://smilexiaoyu.github.io/LiuLiuMath-Research/research/coincidence-rank-conjecture/). The paper is publicly available as [Hexagon preprint 2612.06012v1](https://hexagonmath.org/2612.06012v1); publication as a preprint is not journal peer review.
- The paper and TeX are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The authors designate their Lean source separately as Apache-2.0; source revision and theorem endpoints are linked above. The Lean theorems concern the actual positive-roof suspension. Its identification with labelled interval tilings is proved on paper.

### 中文摘要

一维同调 Pisot 代换的重合秩整除膨胀因子绝对范数的某个正整数次幂。更强的一次整除一般不成立：本稿给出一个 72 字母例子，其重合秩为 9、绝对范数为 7005，最小可取指数为 2。正文与完整编译源码见上；已公开为 [Hexagon 预印本 2612.06012v1](https://hexagonmath.org/2612.06012v1)，不代表期刊同行评审。
