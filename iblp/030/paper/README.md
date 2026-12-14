# iBLP 030 与三阶算术 · 序型等式证明

[030 导读](../README.zh-CN.md) · [English overview](../README.md) · [完整 PDF，65 页](IBLP-030-Z3-equality.zh-CN.pdf) · [Lean 良序证明](../lean/README.zh-CN.md)

设 $`D=I[0][3][0]`$。本文给出一份不依赖大基数的良基性证明，并将 $`D`$ 的严格初段序型与无选择的经典三阶算术的证明论序数作双向比较。

```math
|I[0][3][0]|\,=\,|Z_3|_{\mathrm{WO}}
```

上界逐个证明固定基本项的展开历史良序。下界对每个有限片段只需一个基本项。

```math
|\Pi^2_r\text{-}\mathrm{CA}_0|_{\mathrm{WO}}\ \leq\ |D[r+7]|\ <\ |Z_3|_{\mathrm{WO}}\qquad (r\geq1)
```

本文采用原版 iBLP 的数学展开。结论依赖纸面推导，尚未经独立审稿或完整形式化。

## 目录

初读可先看第五章的上界和第九章的合并。各章保留 PDF 的公式编号。五幅图在这里用文字和箭头表示，原图见对应的 PDF 页。术语、参考文献和证明范围均以原文为准。

| 篇章 | 内容 | PDF 页码 |
|---|---|---:|
| 导论 | [主定理与证明路线](00-introduction.zh-CN.md) | 2–3 |
| 第一章 | [前缀替换和接力映射](01-splice.zh-CN.md) | 4–9 |
| 第二章 | [接入一行与整座阶梯](02-extension.zh-CN.md) | 10–15 |
| 第三章 | [同时构造两种反射](03-reflection.zh-CN.md) | 16–19 |
| 第四章 | [回到无选择的三阶算术](04-foundations.zh-CN.md) | 20–22 |
| 第五章 | [良基性、序数上界与接缝实例](05-upper.zh-CN.md) | 23–25 |
| 第六章 | [父链上的两种映射](06-maps.zh-CN.md) | 26–32 |
| 第七章 | [从基本项分配任意有限批命令](07-allocation.zh-CN.md) | 33–35 |
| 第八章 | [有限反驳树的解释与下界](08-lower.zh-CN.md) | 36–42 |
| 第九章 | [等号、不可统一性与返回实例](09-equality.zh-CN.md) | 43–45 |
| 附录 A | [行的结构、起点与严格下降](A-structure.zh-CN.md) | 46–50 |
| 附录 B | [复制与等宽补全](B-copy.zh-CN.md) | 51–54 |
| 附录 C | [归纳条件的保持](C-preservation.zh-CN.md) | 55–59 |
| 附录 D | [连续蓝边与红星的配对](D-pairing.zh-CN.md) | 60–63 |
| 附录 E | [固定基本项的概括片段界](E-fragments.zh-CN.md) | 64–65 |
