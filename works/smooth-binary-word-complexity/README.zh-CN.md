# 光滑二元词复杂度的近临界上界

**Chunqing Liu、Chuyu Liu** · [English](README.md)

记 p(n) 为字母表 {1,2} 上长度为 n 的**全部光滑词**的数量，ρ = log 3 / log(3/2)。[英文短札](paper/smooth-word-complexity.pdf)证明：

**p(n) = O(n^(ρ + 1.63 × 10⁻⁸))。**

关键是把互补的两个分支放在一起看：它们一样长，但 1 与 2 的个数之差正好相反。在下一次长度更新中取负次幂的平均，一阶误差便会抵消。由此，同一条字母频率估计造成的指数损失从一阶降为二阶。对比 [Cassaigne–Henry 第 6 版 §5.1](https://arxiv.org/html/2603.10733v6#S5.SS1) 的 ρ + 0.00023，缩小的是**指数余量**，不是词数量本身。

主结论使用上述论文针对全体光滑词的命题 5.1。另采用 [Rao 报告的深度 33 循环界](https://www.arthy.org/kola/kola.php)时，指数余量可取 1.62 × 10⁻⁸；本稿未重新计算这张表。尚未证明临界处 O(n^ρ) 的上界，也未证明给定 Kolakoski 序列的半密度。

- [英文 PDF](paper/smooth-word-complexity.pdf) · [LaTeX 源码](paper/smooth-word-complexity.tex)
- [核验范围](verification/README.md)：已用 Lean 4.36.0 验证若干组合恒等式及有理数值界，**尚非完整渐近定理的形式化证明**。
- [许可](LICENSE.md) · [文件校验清单](SHA256SUMS)
