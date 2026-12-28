# 只取第一阶、宽度一的路线

这是本工程为目标不等式证明的较短路线。它不要求证明全部迹链等价。下文把已经过 Lean 检验的结论汇总。符号 $K_i$、$\operatorname{Seg}_1(1)$ 和 $\triangleright$ 按稿件 2237 的第 2 节使用。$\triangleright$ 是嵌入应用，$\circ$ 是函数复合。

## 有限表与标签

取等距位置 $s_0,s_1,\ldots$ 和上方位置 $t$。把从 $s_a$ 到 $s_{a+1}$ 的转移经 $C_{s_b,t}$ 作左应用，记作 $P_{a,b}$，其中 $a<b$。无效编号使用同一张顶行。相邻两项的编号用偶数编码，以便对应列有空余。每次取有限初段，空间条件由同步块给出。

- [BandExit](../YarnI3/BandExit.lean) 证明行固定起点以下的标签位置，在中间逐步前进，最后把 $z_{b-1}$ 送到 $y_0$。
- [Arrays](../YarnI3/Arrays.lean) 及其依赖证明上方有足够空间时的行恒等式。后面需要 $P_{a,r}\triangleright P_{b,r}=P_{b+1,r}$（$a\le b$ 且 $b+1<r$）和 $P_{b,b+1}\triangleright P_{a,b+1}=P_{a,b}$（$a<b$）。
- [TwoTables](../YarnI3/TwoTables.lean) 把位置与图表一起放进同一模型。在直极限良基与存在任意快增长反例的条件下得到该模型。
- [GraphTable](../YarnI3/GraphTable.lean) 与 [TransportChart](../YarnI3/TransportChart.lean) 在普通标签商中检验公式（12）、（13）。对任意满足指定行恒等式的三个编号，移动后的图在有界区域中刻画结果行对每个新输入的作用。

- [RowIdentities](../YarnI3/RowIdentities.lean) 与 [Stability](../YarnI3/Stability.lean) 在普通标签商上证明内部编号的行恒等式、相邻图一致性及宽度一所需的交换式。
- [MapSlice](../YarnI3/MapSlice.lean) 在集合商上证明传递截段的相容性和移动规律。[RankModels](../YarnI3/RankModels.lean) 将它们识别为累积层次。[FullGraph](../YarnI3/FullGraph.lean) 和 [InternalElementarity](../YarnI3/InternalElementarity.lean) 证明实际图的存在与内部初等性。
- [TrackedGraphs](../YarnI3/TrackedGraphs.lean) 与 [ShiftGraph](../YarnI3/ShiftGraph.lean) 给出式（14）的图像和任意子域版本。[GraphFamily](../YarnI3/GraphFamily.lean) 统一收集图族。
- [Omega](../YarnI3/Omega.lean) 验证每层模型的自然数与共同算术模型的序同构。

## 已经验证的集合论推导

以下将行和它们诱导的集合嵌入暂用相同字母。上面已把图族收集成工作模型内的集合。[FifthRanks](../YarnI3/FifthRanks.lean)、[FifthSquare](../YarnI3/FifthSquare.lean) 与 [FifthApp](../YarnI3/FifthApp.lean) 把这些结论组合成 v30 的 `Grid.Geometry` 所要求的同一层内的关系。

在第五层中已取得 $\kappa_i=\operatorname{Cut}(z_i)$、$\Lambda=\operatorname{Cut}(y_0)$ 与相应的嵌入。写 $S_b=P_{b,b+1}$。当 $a<b$ 时，边界恒等式给出
$$
P_{a,b}\circ S_b = S_b\circ P_{a,b+1}.
$$
在 $V_{\kappa_{b-1}}$ 内，$S_b$ 固定输入，也固定右边 $P_{a,b+1}$ 的输出。后者用到 $P_{a,b+1}(\kappa_{b-1})=\kappa_b$。因此两张相邻图在这一整段相等。

令 $\lambda=\sup_i\kappa_i$。在每个 $V_{\kappa_n}$ 上取 $b\ge n+1$ 且 $b>a$ 的稳定值，拼出 $e_a$。$S_n$ 在 $V_{\kappa_n}$ 上恒等且把 $\kappa_n$ 送到 $\Lambda$，故有 $V_{\kappa_n}\prec V_\Lambda$。这给出把初等性传到并集的途径。[RestrictedRows](../YarnI3/RestrictedRows.lean) 和 v30 的 `Grid.ShiftAt` 将应用等式传给稳定极限，得到 $e_0\triangleright e_a=e_{a+1}$，从而有 $e_a=K_a(e_0)$。

宽度一只需排除 $\xi_n<\kappa_{n+1}$ 且 $\xi_{n+1}<e_n(\xi_n)$ 的序列。上面的边界式取 $a=n,\ b=n+1$ 得
$$
S_{n+1}(e_n(\xi_n))=S_n(\xi_n).
$$
于是 $S_{n+1}(\xi_{n+1})<S_n(\xi_n)<\Lambda$。在工作模型内，这与序数良基性冲突。这里是理解宽度一的简化写法。Lean 实际调用 v30 的 `HasGeometry.rows`、`HasRows.grid`、`HasGrid.seg`，其中对内部宽度和下降码逐一处理。[ConcreteWidth.width_one](../YarnI3/ConcreteWidth.lean) 已由 Lean 验证。[SegReduction](../YarnI3/SegReduction.lean) 将证书实数和 `HasSeg 1` 放在同一模型。

## 选择公理

上述模型只保证了 ZF。联合工程 [bridge](../bridge/YarnBridge/) 中的 `Iteration.first_extension` 在第一临界点处的强迫扩张内取得满足 ZFC 与 I3 的秩段。相应的读取定理使坏实数不可能存在。详见 [有限初段与树秩](finite-ranks.zh-CN.md)。
