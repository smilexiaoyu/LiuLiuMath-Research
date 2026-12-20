# 经典 n-bonacci 中央 Rauzy 瓦片的闭球性与边界球面性：全阶分类

**Chunqing Liu 和 Chuyu Liu** · [English](README.md)

设 `K_n` 是经典 `n`-bonacci 代换的原始中央 Rauzy 瓦片，`n ≥ 2`。两个分类分别成立：

- 瓦片 `K_n` 同胚于闭 (n−1) 球，当且仅当 `n = 2, 3, 4`。
- 环境边界 `∂K_n` 同胚于球面 `S^(n−2)`，当且仅当 `n = 2, 3, 4`。

对每个 `n ≥ 5`，两个彼此分离的局部内部部分与外部都逼近同一个显式边界点。书面证明分别用区域不变性和 Čech–Alexander 对偶得到两个否定结论，不假设嵌入局部平坦。分类适用于这个固定的经典代换族，不推广到任意同字母数的代换。

- [合并版英文论文 PDF](paper/Classical-n-bonacci-Ball-and-Boundary.pdf) · [LaTeX 源码](paper/Classical-n-bonacci-Ball-and-Boundary.tex)
- [Lean 4.36.0 边界形式化源码与复验说明](verification-boundary/README.md) · [Lean 4.33.1 瓦片本体形式化](https://github.com/smilexiaoyu/LiuLiuMath-Research/blob/d04c216adda5a5bf38bbc433bff40c7dd28cc46b/works/classical-n-bonacci-rauzy-ball-classification/verification/README.md)
- [校验和](SHA256SUMS) · [许可](LICENSE.md)

两条主定理分别在两个固定 Lean 版本中完成验证。边界的形式化采用整数奇异同调与 Mayer–Vietoris。它还独立验证：对每个 `n ≥ 5`，边界上存在一个点，不具有任何有限维的欧氏或半空间局部坐标图。这条形式化存在性结论不宣称识别书面证明中的显式点。

## 原闭球性版本

[原英文 PDF](https://github.com/smilexiaoyu/LiuLiuMath-Research/blob/d04c216adda5a5bf38bbc433bff40c7dd28cc46b/works/classical-n-bonacci-rauzy-ball-classification/paper/Closed-Ball-Classification.pdf)、[原 LaTeX](paper/Closed-Ball-Classification.tex)、[Lean 4.33.1 冻结源码](verification/Lean-4.33.1-Source.tar.xz)及[有限整数证书复验](verification/replay.py)保持不变。高阶结论由统一归纳覆盖，不是从有限阶数的计算外推。

相关专篇：[四字母闭三球](https://hexagonmath.org/2612.04493v1)、[五字母不是闭四球](https://hexagonmath.org/2612.04990v1)、[六字母边界不是四球面](https://github.com/smilexiaoyu/LiuLiuMath-Research/blob/675e29cf350d4069edfc7911c4c7d03bf5de25e1/works/hexanacci-rauzy-nonball/paper/Hexanacci-Boundary.pdf)。
