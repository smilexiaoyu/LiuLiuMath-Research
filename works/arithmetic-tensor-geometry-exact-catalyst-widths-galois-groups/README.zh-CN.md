# 伽罗华群 C_p × C_{p^a} 的精确催化宽度

**作者：** Chunqing Liu、Chuyu Liu

**系列：** 算术张量几何（ATG-P8）  
**状态：** 作者自有库预印本，原始论文独立公开，后续冻结 Lean 工程另行验收；已于 2026-12-28（UTC）在 Hexagon 正式公开：[2612.10521v1](https://hexagonmath.org/2612.10521v1)。[永久论文页面](https://smilexiaoyu.github.io/LiuLiuMath-Research/papers/2612.10521/)。

## 主要结论

在论文所列分裂分母、集中赋值及正缺口条件下，对奇素数 p 与 a≥1，群 C_p×C_{p^a} 的精确催化宽度为 p^a(p²−p+1)。取等迫使稳定子具有循环补子群；给定九次域实例的最小宽度为21。

具体条件和结论见论文定理 1.1、1.2、4.1 与推论 1.3。该共同中心结果是有理结构分类，不是全部最优催化剂整格分类。

## 论文

- [英文 PDF（11页）](../../docs/research/arithmetic-tensor-geometry-exact-catalyst-widths-galois-groups/manuscript.pdf)
- [纯英文作者 TeX 源稿 ZIP（18 文件）](paper/source.zip)
- [永久引用页面](https://smilexiaoyu.github.io/LiuLiuMath-Research/research/arithmetic-tensor-geometry-exact-catalyst-widths-galois-groups/)

纯英文作者源稿以 `P8-EN.tex` 为入口，已重编并核验与原英文论文一致。公开论文材料采用 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)。

作者使用 OpenAI ChatGPT Pro 进行数学推导、独立的 AI 辅助证明复审、精确计算及双语组稿。Codex/Astra 用于后续独立形式化准备。Lean 4.37.0 冻结工程验收：205 模块、934 审计根；六路同源正验、4 常规负控 + 2 签署精确语义拒绝补证。原始两个 FAIL 记录保留。

[English](README.md)

- [冻结工程验收记录](https://github.com/smilexiaoyu/LiuLiuMath-Research/blob/main/works/arithmetic-tensor-geometry-exact-catalyst-widths-galois-groups/verification/README.md) · [英文 Lean 源码与验证资料](https://github.com/smilexiaoyu/LiuLiuMath-Research/blob/main/works/arithmetic-tensor-geometry-exact-catalyst-widths-galois-groups/verification/lean-source.zip)
