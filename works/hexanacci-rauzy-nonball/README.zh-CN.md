# 经典六字母 Rauzy 瓦片的边界不是四维球面

Chunqing Liu and Chuyu Liu

经典 Hexanacci 代换 （1→12、2→13、3→14、4→15、5→16、6→1） 的原始中央 Rauzy 瓦片，其环境拓扑边界不同胚于 S⁴。论文给出一个明确的边界点，在该点边界没有四维流形坐标邻域。瓦片本身也不同胚于闭五球。

- [Hexagon 预印本 2612.05023v1](https://hexagonmath.org/2612.05023v1)
- [英文论文 PDF](paper/Hexanacci-Boundary.pdf) · [LaTeX 源码](paper/Hexanacci-Boundary.tex)
- [边界定理的 Lean 4.36.0 源码与复验](verification-boundary/README.md)
- [原六字母非闭五球短札与固定 Lean 源码](https://github.com/smilexiaoyu/LiuLiuMath-Research/blob/6bb189ad1cb8c2ddc6da0f213b1cf10a94a161cb/works/hexanacci-rauzy-nonball/README.md)

边界不是 S⁴ 与存在一个无四维坐标邻域的边界点均已通过 Lean 核验。论文指定坐标的局部加强用 Čech–Alexander 对偶书面证明；形式化对边界命题使用整数奇异同调和 Mayer–Vietoris，不冒充逐步形式化这一书面证明。

参见[四字母闭三球](https://hexagonmath.org/2612.04493v1)与[五字母非闭四球](https://hexagonmath.org/2612.04990v1)。结论针对经典六字母代换，不推广为任意六字母代换。
