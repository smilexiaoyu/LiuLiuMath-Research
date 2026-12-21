# 广义 Lyndon 词的最终周期延拓定理

**Chunqing Liu、Chuyu Liu** · [English](README.md)

证明 Burcroff–Winsor 的[原延拓猜想](https://arxiv.org/pdf/1905.04746v2#page=13)：对任意字母表及任意逐比较位置给定的全序，每个长度至少为二的有限广义 Lyndon 词，都可在同一套序下延拓为无限广义 Lyndon 词。构造选取与原词有最长公共前缀的一个旋转切点，重复从该处开始的后缀，保留原旋转的首次严格失配；所有正移位都归约到这些比较。

- [Hexagon 预印本 2612.05310v1](https://hexagonmath.org/2612.05310v1)
- [英文论文 PDF](paper/Burcroff-Winsor-Extension-Theorem.pdf) · [LaTeX 源码](paper/main.tex)
- [Lean 4.36.0 源码及复验范围](verification/README.md) · [校验值](SHA256SUMS) · [许可](LICENSE.md)

Lean 验收覆盖 PaperLib 中原猜想的固定声明。论文另给周期及首次失配位置的界，未声称这些加强项已分别形式化。本仓发布不等于被 PaperLib 收录或通过同行评审。
