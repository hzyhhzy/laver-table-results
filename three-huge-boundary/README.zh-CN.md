# $q(8)$、almost 3-huge、3-huge 与 $q(9)$ · [English](README.md)

**一个 almost 3-huge 基数就足以证明首行周期能达到 256。到了周期 512，即使允许 3-huge，也会遇到短证明障碍。**

记 $p_d$ 为大小 $2^d$ 的普通 Laver 表首行的最小正周期。如果 $p_d=2^k$，把满足等式的最小 $d$ 记作 $q(k)$。[Lean 联合定理](doubling/EightNine.lean)把这条链分成三个结论。

| 结论 | Lean 入口 |
| --- | --- |
| 假设背景宇宙中存在 3-huge 基数，则 ZFC 加一个 3-huge 基数对“$q(9)$ 存在”的任何证明都超过下文的预算。只假设有一张有限表的首行周期达到 512，也能得出同样的结论。 | [FinalNine](lean/FinalNine.lean) |
| 在每一个 3-huge 基数以下，都有无界多个 almost 3-huge 基数。因此只要最小的 3-huge 基数存在，它就严格大于最小的 almost 3-huge 基数。 | [降阶](lean/Boundary/Descent.lean) · [最小值](lean/Boundary/Minima.lean) |
| 一个 almost 3-huge 基数推出 $q(5)$ 存在，从而推出直到 $q(8)$ 的每一项都存在。 | [周期 32](lean/Almost.lean) · [有限表](doubling/EightBridge.lean) · [周期 256](doubling/EightNine.lean) |

若 $s=q(5)$ 存在，接下来三个最小阶数依次为 $2s-1$、$4s-3$、$8s-7$。这一步只用有限表。[倍增证明与审计](doubling/README.zh-CN.md)说明怎样核验 Discord 附件，以及怎样借助两个 Lean 模块接到[原定理](lean/Boundary.lean)上。[早期研究记录](research/README.zh-CN.md)和[笔记索引](research/INDEX.md)保留了其他路线。

## 短证明的含义

取 $T_3$ 为 ZFC 加存在一个 3-huge 基数，采用[纯成员语言的 Hilbert 演算](lean/CertMembershipTheory.lean)。[树形证明](lean/CertMembershipCost.lean)和[逐行证明](lean/CertMembershipLines.lean)分别按规定符号计费。[增长层级](lean/Q5Bounds/Q5/Lower/Cantor.lean)取 $f_0(n)=n+1$，后继步迭代 $n+1$ 次，$\omega[n]=n+1$，$\varepsilon_0[n]=t_n$，其中 $t_0=1$、$t_{n+1}=\omega^{t_n}$。上表第一行的两个前提任取其一，就能对**所有 $k\ge9$** 推出以下两条结论。

- “$q(k)$ 存在”的树形证明成本大于 $f_{\varepsilon_0}(120)$。
- 允许引用先前各行的书写成本大于 $f_{\varepsilon_0}(119)>2\uparrow\uparrow10$。

在 $k=9$ 处，[待证句子本身的成本小于 $2^{64}$](lean/CertMembershipResult.lean)。

[语义定理](lean/Boundary.lean)证明了编码中的越界条件与首次达到精确周期等价。证明长度按[规定的符号计价](lean/CertMembershipCost.lean)计算。这个结果允许更长的证明。在背景中假定 3-huge 时，不需要事先知道 $q(9)$ 存在。

还有一个数值结论。对规定形式的有界矩阵存在句，收集所有能在给定预算内证明的句子，逐个取最小自然数见证，再把 0 也放进去取最大值。树形证明和逐行证明对应的最大值分别记为 $W_t,W_l$。[见证界定理](lean/FinalNine.lean)证明，只要 $q(9)$ 存在，就有

$$
\max\bigl\{W_t(f_{\varepsilon_0}(120)),W_l(f_{\varepsilon_0}(119))\bigr\}<q(9).
$$

## 证明与核验

- [从首行周期 512 到短证明障碍](NINE.zh-CN.md)给出有限表计算、见证提取和两种前提下的推论。
- [从完整测度向下反射测度塔](DESCENT.zh-CN.md)证明中间的严格比较。降下来的四个参数都在一个不可达基数以下，文末说明如何取秩初段得到传递模型。
- [从测度塔到首行周期 32](ALMOST.zh-CN.md)给出两个外加元素的构造，附树代数和有限表的论证。[原来使用完整测度的证明](../three-huge/README.zh-CN.md)仍然保留。
- [核验说明](VERIFICATION.md)列出固定版本、编译命令、依赖审计和内核重放。

Lean 用[一个正规细测度](lean/ThreeHuge/Standard.lean)表达 3-huge，用[相容测度塔](lean/Almost/Measure.lean)表达 almost 3-huge。纸面证明说明它们与初等嵌入的关系。形式化直接证明集合型陈述，未计算正向存在性证明在上述 Hilbert 演算中的长度。

[返回 Laver 表研究结果](../README.zh-CN.md)
