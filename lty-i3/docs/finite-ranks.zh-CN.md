# 以有限初段和树秩处理选择公理

这是为本题设计的已通过 Lean 核验的论证。它只针对第一阶宽度一与 I3 的比较。它还没有证明 2237 附录 B 的一般转换条件。这里记录 Lean 检验的量词，尤其是非标准模型内的统一性。

## 已经达到的起点

[SegReduction](../YarnI3/SegReduction.lean) 产生的反例模型 $A$ 满足纯 ZF、$\mathrm{HasSeg}(1)$，并有编码在集合中的坏实数 $R$。取相应的 $U=V_\lambda$、$j$、临界列 $\kappa_i$ 和 $K_i$。$K_i$ 是把 $j$ 左应用 $i$ 次于 $j$ 的结果。在 $V_{\kappa_i}$ 上它逐点固定，且 $K_i(\kappa_i)=\kappa_{i+1}$。本论证的所有 $i$ 分布于 $A$ 的整个 $\omega$。

v30 的 [FiberMinimum](../inputs/v30/F1PA/FiberMinimum.lean) 给出了一个有用的等价障碍。如果有一张内部关系 $D$，在零处有值，且任取 $(i,\xi)\in D$，都有
$$
\xi<\kappa_{i+1},\quad \exists\eta\ ((i+1,\eta)\in D\land\eta<K_i(\xi)),
$$
就能在每一纤维取最小值，得到宽度一禁止的下降列。[SerialRanks](../YarnI3/SerialRanks.lean) 已在可定义性、起点、上界和后继条件下证明 $D$ 是集合，并核对 $K_i(\xi)$ 是序数。外部可数列无法代替这一步。

[CriticalRanks](../YarnI3/CriticalRanks.lean) 还在每个内部 $i$ 证明 $V_{\kappa_i}$ 含 $\omega$、满足 ZF 且对从其元素到它的函数图封闭。证明图封闭只需把图移到下一层。所有输入、输出已固定，因此移动后的图的值仍落在原层。由初等性把图的秩界反射回来。[NumericChallenge](../YarnI3/NumericChallenge.lean) 把反例实数转换为一个内部函数，证明只要任一相应封闭秩段保留这个函数和自然数，就不能同时满足 AC 和 I3。此处的分离、替换与归纳覆盖非标准证明行。

## 已验证的强迫步骤

在 `bridge/YarnBridge` 中，`CriticalOrder` 将相应临界点认作强迫的直接极限截点。`Iteration.stop` 在坏实数假设下给出相应临界秩层的 ZFC 和 I3 的否定。`AlignedSteps` 给出相容条件的单步延长、加强及向下投影。`StablePrefix` 与 `Adjacent` 给出包含映射和两种提升。

`MoveGraph` 在新扩张内用名字构造限制图。`FixedBelow` 以最小反例的秩做内部归纳，证明当前临界提升在旧临界层上逐点等于包含映射。`OldQuantifier` 和 `OldTable` 处理量词、所有内部有限赋值和真值表。`InternalMove` 及 `RankBridge` 因而得到内部初等嵌入谓词。这里的初等性涵盖模型内部的公式码。

`Tree` 定义顶点为编码 $(\alpha,\beta,f)$ 的有序对。`Tip` 在第 $j+2$ 步由相容条件给出一个顶点，其中 $j>0$，源和目标分别是 $V_{\kappa_j}$ 和 $V_{\kappa_{j+1}}$。其非平凡性由第零临界点的移动保证。`Tip.follows` 证明所选后继与旧顶点的临界提升之间的边。

## 一张秩函数即可

在 $Q_i$ 的扩张中，`Tree.Score` 要求一张函数 $f:V_{\kappa_i}\to\kappa_{i+1}$，使每条边 $p\to q$ 满足 $f(q)<f(p)$。$K_i$ 的提升将整张图送到下一层，在那一张图上可直接比较已固定的旧顶点和新顶点。因此只需在第零层构造一张秩函数，无需在不同扩张里独立计算并比较规范秩。

[Descending](../bridge/YarnBridge/Descending.lean) 将 $D(i,\xi)$ 分四种情形。它们都要求 $\xi<\kappa_{i+1}$，并存在满足相容要求的条件，强迫存在以下见证。

- $i=0$ 时有秩函数，并在其值的上方至 $\xi$ 预留两个额外界。
- $i=1,2$ 分别预留一个、零个额外界。
- $i=j+2$ 且 $j>0$ 时有指定顶点，且秩函数在其上的值为 $\xi$。

[PairCover](../bridge/YarnBridge/PairCover.lean) 与 [DecodeTip](../bridge/YarnBridge/DecodeTip.lean) 通过名字对刻画指定图，毋需把无限泛型族作为一个地面参数。每一步延长相容条件后取一个穿过它的泛型滤子，比较提升后的旧值与新值，再加强条件决定新值。由此每一纤维中的每个值都能下移。[LocalForcing](../bridge/YarnBridge/LocalForcing.lean) 把所用强迫关系在原模型中统一定义，从而 [NoFirst](../bridge/YarnBridge/NoFirst.lean) 可调用宽度一，证明第零步秩函数不能存在。这包括模型内的非标准下标。

## 从没有秩函数到 I3

[Scoring](../bridge/YarnBridge/Scoring.lean) 在第零扩张内按 $\kappa_1$ 递归，分层取所有后继都在更早层的点。由小强迫保留的有界性，若剩余点不能组成非空且每点有后继的子集，则按首次出现的层数给出起始秩函数，与前述结论冲突。[SerialTree](../bridge/YarnBridge/SerialTree.lean) 将得到的子集移到第一扩张。

此时才在第一扩张的 $V_{\kappa_1}$ 中使用选择公理。[Branch](../bridge/YarnBridge/Branch.lean) 内部递归构造一条分支。每个节点给出初等包含和一张非平凡初等图。后一个节点的域是前者的目标，且图相容。两列秩段有同一个并，合并后的图仍然移动一个序数。[UnionElementary](../bridge/YarnBridge/UnionElementary.lean) 和 [TreeI3](../bridge/YarnBridge/TreeI3.lean) 核对内部初等性。[ChoiceI3](../bridge/YarnBridge/ChoiceI3.lean) 得到 ZFC 与 I3，同时由坏实数得到其否定，完成可数模型上的排除。
