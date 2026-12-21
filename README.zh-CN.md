# LiuLiuMath 数学研究成果

[English](README.md) · [引用](CITATION.cff) · [版本记录](HISTORY.md)

Chunqing Liu、Chuyu Liu 的数学成果公开目录。
每项列出准确结论、边界及固定复验版本。作品页区分英文论文与源码；仅发布源码的条目不附论文。

| 成果 | 本版本证明了什么 | 证据状态 |
| --- | --- | --- |
| [广义 Lyndon 词的最终周期延拓定理](works/burcroff-winsor-lyndon-extension/README.zh-CN.md) | 对任意字母表及逐位置全序，证明 Burcroff–Winsor 原延拓猜想。 | [英文 PDF](works/burcroff-winsor-lyndon-extension/paper/Burcroff-Winsor-Extension-Theorem.pdf) · [Lean 4.36.0](works/burcroff-winsor-lyndon-extension/verification/README.md) |
| [一般不可约 Pisot 代换](works/pisot-substitution/README.md) | 任意有限非空字母表上的不可约 Pisot 代换：双向移位与正 Perron 瓦长实悬挂流均有纯离散谱。 | [Hexagon 预印本 2612.04443v1](https://hexagonmath.org/2612.04443v1) · Lean；已被 PaperLib 收录 |
| [四整数加法平方规避](works/four-integer-avoidance/README.md) | 四个正整数足够构造无限加法平方规避词，三个整数不够。本条不主张数值直径最优。 | [Hexagon 预印本 2612.04047v1](https://hexagonmath.org/2612.04047v1) · Lean；证明在独立仓库 |
| [Erdős #193：三维五种步向量](works/erdos-193/README.md) | 三维整数格上五种固定步向量足够，三种不够。本版证明最少为四或五，未判定四种是否可行。 | [Hexagon 预印本 2612.04542v1](https://hexagonmath.org/2612.04542v1) · Lean；证明在独立仓库 |
| [高维 Pisot 猜想 7.6：完全非周期反例](works/higher-dimensional-pisot-76/README.md) | 四种二维原型瓦片构成反例：每个合法铺砌都无非零平移周期，但平移谱不是纯离散。 | Lean；复验源码在本仓 |
| [高维同调 Pisot 猜想 7.9：二维反例](works/higher-dimensional-pisot-79/README.md) | 24 种带标记的二维矩形瓦片给出同调反例：Čech 上同调维数达到猜想要求，但平移谱不是纯离散。 | Lean；复验源码在本仓 |
| [周期指令 Arnoux–Rauzy 词的超越性](works/periodic-ar-transcendence/README.md) | 周期指令涵盖全部字母时，任意非恒定整数编码在任意模大于 1 的复代数底数中都给出超越数。 | Lean；复验源码在本仓 |
| [原版 S-adic Pisot 猜想 3.5：二字母反例](works/s-adic-pisot-35-counterexample/README.md) | 二字母指令反驳 2019 年原版猜想的单重铺砌结论。 | [Hexagon 预印本 2612.04955v1](https://hexagonmath.org/2612.04955v1) · Lean；证明在独立仓库 |
| [幺模 PRICE 型 S-adic Pisot 定理](works/s-adic-pisot-price/README.md) | 任意有限字母数下，幺模 PRICE 型条件推出单重铺砌、环面平移测度共轭和纯离散谱。 | Lean；证明在独立仓库 |
| [共同矩阵 S-adic Pisot：显式几何实现](works/s-adic-pisot-common-matrix/README.md) | 共享同一不可约 Pisot 矩阵时，任意规则切换仍有实数–非阿基米德几何实现，涵盖非幺模情形。 | Lean；证明在独立仓库 |
| [非交换 S-adic Pisot 谱定理：固定块收缩](works/s-adic-pisot-noncommuting/README.md) | 固定块正性与二阶复合矩阵收缩推出唯一遍历和纯离散谱，允许非交换、非幺模及任意切换。 | Lean；证明在独立仓库 |
| [经典四字母 Rauzy 瓦片是闭三球](works/tetranacci-rauzy-closed-three-ball/README.md) | 经典代换 1→12、2→13、3→14、4→1 的中央 Rauzy 瓦片同胚于闭三球；不涉及任意四字母代换。 | [Hexagon 预印本 2612.04493v1](https://hexagonmath.org/2612.04493v1) · [Lean 4.33.1 复验源码](https://github.com/smilexiaoyu/LiuLiuMath-Research/tree/68bf4a44a1b91812d1e5e2a57aba3aa5ff54e867/works/tetranacci-rauzy-closed-three-ball/verification)；本条仅发布源码 |
| [经典五字母 Rauzy 瓦片不同胚于闭四球](works/pentanacci-rauzy-nonball/README.md) | 给出经典 Pentanacci 中央瓦片的一个显式边界点，该点没有闭四球邻域；整个瓦片不同胚于闭四球。 | [Hexagon 预印本 2612.04990v1](https://hexagonmath.org/2612.04990v1) · [英文 PDF](https://github.com/smilexiaoyu/LiuLiuMath-Research/blob/d40cf00f27ae9ac300891d3858efe9542f906cf1/works/pentanacci-rauzy-nonball/paper/Pentanacci-Rauzy-Nonball.pdf) · [Lean 4.36.0 复验源码](https://github.com/smilexiaoyu/LiuLiuMath-Research/blob/d40cf00f27ae9ac300891d3858efe9542f906cf1/works/pentanacci-rauzy-nonball/verification/README.md) |
| [经典六字母 Rauzy 瓦片的边界不是四维球面](works/hexanacci-rauzy-nonball/README.md) | 原始中央瓦片的边界不同胚于四维球面；瓦片本身也不同胚于闭五球。 | [新版英文论文](works/hexanacci-rauzy-nonball/paper/Hexanacci-Boundary.pdf) · [边界定理 Lean 4.36.0](works/hexanacci-rauzy-nonball/verification-boundary/README.md) · [英文 PDF](https://github.com/smilexiaoyu/LiuLiuMath-Research/blob/6bb189ad1cb8c2ddc6da0f213b1cf10a94a161cb/works/hexanacci-rauzy-nonball/paper/Hexanacci-Nonball.pdf) · [Lean 4.36.0 复验源码](https://github.com/smilexiaoyu/LiuLiuMath-Research/blob/6bb189ad1cb8c2ddc6da0f213b1cf10a94a161cb/works/hexanacci-rauzy-nonball/verification/README.md) |
| [经典 n-bonacci 中央 Rauzy 瓦片的闭球性与边界球面性：全阶分类](works/classical-n-bonacci-rauzy-ball-classification/README.zh-CN.md) | 原始中央瓦片同胚于闭 (n−1) 球，以及其环境边界同胚于球面 S^(n−2)，分别当且仅当 n 为 2、3 或 4。 | [英文 PDF](works/classical-n-bonacci-rauzy-ball-classification/paper/Classical-n-bonacci-Ball-and-Boundary.pdf) · [Lean 4.36.0 边界源码](works/classical-n-bonacci-rauzy-ball-classification/verification-boundary/README.md) · [Lean 4.33.1 瓦片本体源码](https://github.com/smilexiaoyu/LiuLiuMath-Research/blob/d04c216adda5a5bf38bbc433bff40c7dd28cc46b/works/classical-n-bonacci-rauzy-ball-classification/verification/README.md) |
| [光滑二元词复杂度的近临界上界](works/smooth-binary-word-complexity/README.zh-CN.md) | 全体光滑二元词的复杂度为 O(n^(ρ + 1.63 × 10⁻⁸))；另引 Rao 报告的深度 33 循环界可取 1.62 × 10⁻⁸。 | [英文短札](works/smooth-binary-word-complexity/paper/smooth-word-complexity.pdf) · [部分 Lean 4.36.0 证明与精确复算](works/smooth-binary-word-complexity/verification/README.md) |
| [有理底数下的傅里叶消去、模式频率与重复](works/rational-base-fourier-and-repetitions/README.zh-CN.md) | 证明一般互素有理底数的统一傅里叶消去及有理联合频率律；两种 3/2 底 Thue–Morse 词的临界指数恰为 5。 | [Hexagon 预印本 2612.04597v1](https://hexagonmath.org/2612.04597v1) · [英文 PDF](https://github.com/smilexiaoyu/LiuLiuMath-Research/blob/c07e3cb6571e7c22e9f356fefa55e83a4413e707/works/rational-base-fourier-and-repetitions/paper/rational-base-fourier.pdf) · [Lean 4.36.0 复验源码](https://github.com/smilexiaoyu/LiuLiuMath-Research/blob/59d085a26cefce06ef067eb5b90d41f0006e37d2/works/rational-base-fourier-and-repetitions/verification/README.md) |

引用单项成果时，请使用该成果的固定论文或源码链接，而非总仓的 main。
代码内核核验、上游收录和同行评审是不同的状态。
