# 同调 Pisot 代换猜想的一个平面反例

**Chunqing Liu and Chuyu Liu** · [English](README.md)

公开预印本: [Hexagon 2612.06143v1](https://hexagonmath.org/2612.06143v1) · [PDF](https://hexagonmath.org/pdf/2612.06143v1).

[七页英文稿](../../docs/research/higher-dimensional-pisot-79/manuscript-v1.pdf) · [TeX](paper/main.tex) · [Lean 4.36.0 固定源码](verification-bg3/lean-source.zip) · [最终定理](verification-bg3/BGOriginalConjectureThree.lean) · [校验清单](release-sha256.txt)

24 种带标记矩形给出反例：整系数一阶 Čech 上同调为 ℤ⁴，但平移谱不是纯离散谱；几何实现的每个非空纤维至少含三个铺砌。 膨胀为 (9+4√5)I₂，广义次数为四。反例分别否定 Akiyama 等人猜想 7.9、Barge–Gambaudo 猜想 5 的同调秩预测，以及后者猜想 3 的一般纤维数为一预测。结论针对整个非空纤维，不断言精确重数为三，也不涉及本质上同调。论文给出这一具体几何实现的障碍，不重新证明 Barge–Gambaudo 的一般定理 2。

有理上同调和平移谱部分沿用[原验证源码](https://github.com/smilexiaoyu/LiuLiuMath-Research/tree/a21066dbd4168be2a9a9a30b53a22c22a229db5a/works/higher-dimensional-pisot-79/verification)；新增 80 个 Lean 模块给出整系数上同调与几何实现纤维结论。固定源码内区分原先的编译记录与文件完整性检查。

论文及 PDF：[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)；作者的 Lean 源码：Apache-2.0；第三方依赖保留原许可。
