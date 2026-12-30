# 三次倍增与 $q(8)$、$q(9)$ 的分界 · [English](README.md)

**一个 almost 3-huge 基数足以推出首行周期达到 256。到了周期 512，ZFC 加一个 3-huge 基数会遇到[证明长度下界](../NINE.zh-CN.md)。** 从原来的周期 32 推到 256，用的是 [Discord 消息](https://discord.com/channels/960643023006490684/1587253080695509295/1587940418195038420)所附、署名 AstraMath 的 `AstraDoubling.lean`。

[联合定理](EightNine.lean) · [两套有限表的比较](EightBridge.lean) · [依赖审计](Audit.lean) · [核验记录](verification.txt) · [上级目录](../README.zh-CN.md)

## 三个比较各指什么

记 $q(k)$ 为普通 Laver 表首行周期恰好达到 $2^k$ 的最小阶数，只在这样的阶数存在时使用这个记号。[`boundary_eight`](EightNine.lean) 分别列出三个结论所需的假设。[`comparison_eight`](EightNine.lean) 在背景宇宙有 3-huge 基数的共同假设下把它们合在一起。

| 结论 | Lean 证明 |
| --- | --- |
| 给定 almost 3-huge 测度塔，就能找到首行周期首次达到 256 的阶数。周期 32 的同一个最小阶数 $s$ 确定了周期 64、128、256 的最小阶数。 | `four_of_almost`、`eight_of_almost` |
| 若存在 3-huge 基数，最小的 almost 3-huge 基数严格小于最小的 3-huge 基数。 | [`ThreeHuge.least_points`](../lean/Boundary/Minima.lean) |
| 若背景宇宙有 3-huge 基数，ZFC 加一个 3-huge 基数在指定演算内没有周期 512 存在性的短证明。这里无需假设周期 512 能达到。 | [`q9_threehuge_barrier`](../lean/FinalNine.lean) |

最后一项中，树形证明的成本严格大于 $f_{\varepsilon_0}(120)$，允许复用先前各行时，书写成本严格大于 $f_{\varepsilon_0}(119)$。单独假设某张有限表达到周期 512，[也可推出相同的长度下界](../lean/Boundary.lean)。这仍允许更长的证明。对于周期 256，Lean 从相容测度塔推出存在性，没有估算把它写成这一 Hilbert 演算的证明需要多少符号。三个比较中，只有中间一项直接比较基数的大小。

`both_ends_eight` 从完整的 3-huge 假设同时得到测度塔、周期 256 的见证和周期 512 的短证明障碍。`adjacent_ranges` 给出全部 $k\le8$ 的存在性和全部 $k\ge9$ 的证明长度下界。`encoded_through_eight` 还证明，当 $1\le k\le8$ 时，存在性结论使右端所用的同一套编码 `Cert.reach k` 在集合宇宙中为真。

## 附件证明了什么

假设 $q(5)=s$，则

$$
q(6)=2s-1,\qquad q(7)=4s-3,\qquad q(8)=8s-7.
$$

每一步恰好翻倍的是 $q(k)-1$。`Laver.inverse_doublings` 只需要给定 $q(5)$ 的见证，既不用无限表，也不用预设所有 $q(k)$ 存在。

要看为什么这些阶数恰好最小，令 $L=s-1$。附件在阶数 $m$、输入 $i$ 处考察 `act m 1 i`，即使 $2^r$ 整除首行第 $2^i$ 列表项的最大 $r\le m$。投影到较小的表，就能把这个值与首次达到某周期的阶数联系起来。由 `isQ_iff_act`，阶数 $L+1$、输入 4 时的值恰为 $L$。再由 `fifth_selfPower` 和 `inverse_lower`，$L$ 是数列 $x_0=2$、$x_{n+1}=x_n^{x_n}$ 的一项，且 $L\ge256$。

核心的有限表推导 `Laver.Doubling.readings` 给出，在阶数 $256L$，输入 5、6、7 时的值分别是 $2L,4L,8L$。三个值都严格小于当前阶数，所以 `firstAt` 能把它们还原成三个最小阶数 $2L+1,4L+1,8L+1$。附件还证明了哪些已定义的 $q(k)$ 是费马数。联合证明只需要三次倍增。

## 两边的定义怎样对应

[`EightBridge.lean`](EightBridge.lean) 利用左自分配律、相同的后继列和有限表运算唯一性，证明两套独立构造的表在所有阶数、所有行列上的表项相同（`astra_entries`）。再根据首个正零点，证明每一行的周期都相同（`astra_period`）。

首次达到的定义有两个差别。附件的 `Laver.IsQ` 从**正阶数**开始，寻找首行周期**至少**为 $2^k$ 的第一张表。仓库的 `FirstAt` 从零阶表开始，要求首次达到时**恰好等于**目标。零阶表周期为 1，而周期每次只能保持或翻倍，首次达到 $2^k$ 时不可能跳过它。因此 `astra_iff` 对所有 $k>0$ 证明两者等价。$k=0$ 时两边取值依次为 1 和 0。

`first_six_seven_eight` 由此把三个结果及其最小性转成仓库的定义。`five_iff_eight` 不用大基数假设就证明了 $q(5)$ 与 $q(8)$ 的存在性等价。把正向蕴含用在原先的 [`five_of_almost`](../lean/Boundary/Periods.lean) 上，即得上界。

## 如何复现审计

请原样保存 [Discord 附件](https://discord.com/channels/960643023006490684/1587253080695509295/1587940418195038420)。文件注明了 AstraMath 和 [Rogerhu12 的有限表工作](https://github.com/Rogerhu12/laver-reflection/tree/90b46bfe40481994ea73a3d79de9dd3b9ff8423b/LT)等来源，未声明授予再分发许可。本目录收录衔接证明和检查器，运行时从本地读取附件。检查器不联网。

使用 Python 3.9 以上版本。在仓库根目录，用 Lean 4.34.1 单独核验原件。

~~~sh
elan run leanprover/lean4:v4.34.1 python three-huge-boundary/doubling/check.py /path/to/AstraDoubling.lean --original
~~~

联合证明使用[仓库固定的 Lean 4.33.1 工程](../VERIFICATION.md)。同样从仓库根目录开始，已核验过串行构建时可跳过前两条 Lake 命令。

~~~sh
cd three-huge-boundary/lean
lake exe cache get
lake env python ../audit/check.py --build --deps --replay
lake env python ../doubling/check.py /path/to/AstraDoubling.lean --objects .lake/serial-check
~~~

若用 `lake build Boundary` 常规构建，省去 `--objects .lake/serial-check`。检查器先核对原件的 SHA-256，再为 4.33.1 创建临时副本，把 9 处 `ite_eq_left` 换成 `if_pos`，15 处 `ite_eq_right` 换成 `if_neg`。改动全部位于证明体内。检查器还会核对副本的第二个摘要。

两种版本都用 `leanchecker --fresh` 重放 `AstraDoubling`。联合核验还会在已核验的导入模块上分别重放两个新模块，并检查全部 700 个本地模块的依赖。添加 `--fresh-all` 可另行在新环境中重放整个联合导入图，可能需要数小时。[本次记录](verification.txt)采用分模块重放。

[`Audit.lean`](Audit.lean) 在内核环境里逐个遍历定理类型和证明体。发现本地公理、unsafe 或 partial 依赖、`propext`、`Classical.choice`、`Quot.sound` 之外的公理时，审计即失败。它还检查周期 256 的证明确实同时使用有限表倍增与 almost 3-huge 证明，排查完整测度及旧的完整测度上界定理，并核实联合定理确实引用三段比较。
