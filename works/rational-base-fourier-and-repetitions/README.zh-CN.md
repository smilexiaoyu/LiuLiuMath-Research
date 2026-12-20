# 有理底数下的傅里叶消去、模式频率与重复

[English](README.md) · [成果目录](../../README.zh-CN.md)

**Chunqing Liu、Chuyu Liu**

[Hexagon 预印本 2612.04597v1](https://hexagonmath.org/2612.04597v1)

对于互素整数 $p>q\ge2$，以 $s(n)$ 表示非负整数 $n$ 在有理底数 $p/q$ 下的数字和。论文证明：

- **统一傅里叶消去（定理 1.1）**：当 $\omega^{p-q}\ne1$ 时，$\omega^{s(n)}e^{2\pi i\theta n}$ 在长度为 $L$ 的区间上的和有 $O_{p,q}(L^{1-c_{p,q}|1-\omega^{p-q}|^2})$ 上界，统一适用于任意区间起点和实频率 $\theta$。排除的情形恰好是加性字符共振。
- **数字和与联合模式（推论 4.1、定理 5.1）**：固定等差数列上的数字和分布只有一个确切的同余障碍。任意固定偏移处的数字和模余数组合具有可计算的有理频率，由有限吸收进位过程给出，误差对区间起点统一有幂次节省。
- **独立的重复定理（定理 7.1）**：两种定义下的 $3/2$ 底 Thue–Morse 词的临界指数都等于 $5$，包括分数幂。非归一化词从零基下标 $18$ 起出现 $(101)^5$。证明借助 Cassaigne、Espinoza、Rigo 和 Stipulanti 的九位差分结构，解决 Dekking 刊版第 10 条所述的 Shallit 猜想。论文另行说明前人的结果已能推出第 7–9 条的哪些结论。

[英文论文 PDF](paper/rational-base-fourier.pdf) · [LaTeX 源码](paper/rational-base-fourier.tex) · [BibTeX](paper/references.bib)

**状态：** 定理 1.1、推论 4.1、定理 5.1（含动力系统结论）及定理 7.1 均已有 Lean 4.36.0 证明。[论文与 Lean 声明对照、复验说明](verification/README.md)。结论不涉及素数或平方数输入。

论文 PDF 与原创 LaTeX 正文源码采用 [CC BY 4.0](paper/LICENSE)。原创 Lean 源码及复验脚本采用 [Apache-2.0](verification/LICENSE)。第三方材料继续适用其原有条款。
