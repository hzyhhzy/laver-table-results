# 从第一阶迹链理论的可靠性得到严格比较

[2230 稿](https://github.com/ZhiqiuCao/AI-for-googology/blob/main/googology-related-en/02_Yarn_Order_Types_and_Trace_Chain_Ordinals.pdf) 第 1 节假定 $T_n$ 证明为良序的原始递归序确实是良序。取 $n=1$。本工程在该前提下证明

$$
\mathrm{LTY}_1\ \text{存在},\qquad
\mathrm{PTO}(\mathrm{ZFC}+I3)<\mathrm{LTY}_1=|T_1| .
$$

在 $T_1$ 中只需用到两族特定良序断言的可靠性。ZFC + I3 的良序可靠性也由证明得到。[FromTraces.lean](../bridge/YarnBridge/FromTraces.lean) 同时给出证明码版与一阶语义后承版。可以在联合工程中新建如下检查文件。

~~~lean
import YarnBridge.TraceEquivalence

#print YarnI3.Traces.Reliable
#print YarnI3.Traces.Proves
#print YarnI3.Target
#check YarnI3.Traces.proves_iff
#check YarnBridge.target_of_tests
#check YarnBridge.target_of_trace_sound
#check YarnBridge.LTY_gt_PTO_of_trace_sound
#check YarnBridge.logical_of_trace_sound
#print axioms YarnBridge.target_of_trace_sound
#print axioms YarnBridge.logical_of_trace_sound
#check YarnI3.Traces.LTY_eq_PTO₁
#print axioms YarnBridge.target_iff_trace_sound
#print axioms YarnBridge.trace_comparison
~~~

## 迹链公理

[TraceAxiom](../YarnI3/TraceAxiom.lean) 用下标 $k$ 表示正宽度 $m=k+1$。取极限序数 $\omega<\theta<\eta$，要求 $V_\theta\prec V_\eta$ 且 $\theta$ 下方的极限序数无界。一个允许的迹由 $V_\theta\to V_\xi$ 的初等嵌入 $e$ 给出，其中 $\theta\le\xi\le\eta$，$\xi$ 是极限序数。采用成员迹 $(x,y)\in T_e$ 当且仅当 $x,y\in V_\theta$ 且 $y\in e(x)$。除包含迹外，首个对角点的轨道须在有限步内离开 $\theta$。[TraceCrossing](../YarnI3/TraceCrossing.lean) 由这个轨道条件推出 v30 使用的截段条件。

令 $I$ 为包含迹。对于迹应用 $R\triangleright B$，在每个 $\alpha<\theta$ 处取 $B$ 在 $V_\alpha^2$ 上的限制，经 $R$ 的嵌入作用后再限制到这个方块。令 $K_0(a)=a$，$K_{i+1}(a)=a\triangleright K_i(a)$。要求有一个定义域为整个内部 $\omega$ 的序列满足

$$
K_k(a_0)\ne I,\qquad a_i=K_i(a_{i+1})\triangleright a_{i+1}.
$$

这里有两层自然数。公理方案的 $k$ 是外部标准数。轨道、右幂和链的递推使用模型内部的数，允许非标准长度。[TraceFormulas](../YarnI3/TraceFormulas.lean)、[TraceRecurrences](../YarnI3/TraceRecurrences.lean) 与 [TraceSentences](../YarnI3/TraceSentences.lean) 给出纯成员语言公式并逐项证明语义。一个证明使用有限多个宽度，其数值编码见 [TraceTheory](../YarnI3/TraceTheory.lean)。其中的 `entails` 把有限证明与全体 ZF 模型中的相应后承等价起来。

## 怎样得到周期无界与良基性

[TraceRanks](../YarnI3/TraceRanks.lean) 从两个累积层次的初等包含取得共同的迹代数。对每个生成元，[TraceChart](../YarnI3/TraceChart.lean) 和 [TraceHeight](../YarnI3/TraceHeight.lean) 用首个对角点标记有限表中的位置。未饱和的各位置映到严格递增的序数。左右幂的用途不同，左幂列给出有限表，右幂 $K_i$ 控制第 $i$ 步转移。[TraceRoom](../YarnI3/TraceRoom.lean) 证明移到下一张表时，未饱和位置的首次命中与原来的序数标记相同。

| 外部参数 | 用到的公理 | 该条公理在 ZF 上证明的良序 |
|---|---|---|
| $k\ge0$ | $\mathrm{Tr}_1(k+2)$ | 第一行尚未找到输入 $k$ 的首次命中证书的预算，按自然数逆序排列 |
| $k\ge0$ | $\mathrm{Tr}_1(k+1)$ | 起点小于 $k+1$ 的有限下降记录，按带编码区分的 Kleene–Brouwer 序排列 |

第一族若对某个输入永远搜索失败，外部所有预算就给出无限下降列。第二族的记录允许任意长的跳步。跳步内部只减倒计数，真正下落时所标序数严格变小。[TraceStop](../YarnI3/TraceStop.lean) 先取最小的可继续序数，再取该处最小的可继续倒计数，排除可继续关系。这个论证适用于非标准集合模型，不用对象理论中的可数选择。记录编码和跳步细节见[分段证明的第 2–3 节](upper.zh-CN.md)。

[TraceTests](../YarnI3/TraceTests.lean) 排除所有起点、所有跳步方式的外部下降列。至此取得比较所需的全部输入，接下来使用[严格比较](comparison.zh-CN.md)，无需先证 $\lambda_1=|T_1|$ 或 2237 附录 B 的一般强迫转换。

## 用有限记录序给 LTY_1 定界

[TestBounds](../bridge/YarnBridge/TestBounds.lean) 的 `trace_bounds` 合并两个方向，得到 $|\mathrm{ZFC}+I3|<\lambda_1\le |T_1|$。同样的推理还适用于原始分段方案。右侧不等式的证明分三步。

1. 对每个点 $x=[i,b]$，考虑一个记录 $u$，要求在它下方能找到以 $(b,e)$ 为第 $i$ 位末项的记录，且倒计数 $e$ 可以任意选择。初始点 $[0,b]$ 在宽度 $b+1$ 的空记录处满足这一条件。
2. 给定 $y<x$，可在某个更晚的第 $j+1$ 层同时表示两个点。选足够大的倒计数，沿真实转移走到第 $j$ 层。取此时的记录 $v$。它严格在 $u$ 下方。下一步能严格降到 $y$，因而此时可以任意重置倒计数。这正好说明 $v$ 对 $y$ 满足第 1 步的条件。[KBReady](../YarnI3/KBReady.lean) 的 `Ready.lower` 给出这一步。
3. 由良基归纳得到 $x$ 的秩不超过 $u$ 在记录序中的秩。第零层在直极限中共尾，所以 $\mathrm{LTY}_1$ 不超过这些可证良序的序型上确界。见 [KBHeight](../YarnI3/KBHeight.lean)。

反方向，[KBSound](../YarnI3/KBSound.lean) 利用直极限中的点和自然数倒计数，排除任意集合上的可继续关系。结合预算搜索的有界性可知，$\mathrm{LTY}_1$ 的存在性也推出这两族测试都正确。[TestBounds](../bridge/YarnBridge/TestBounds.lean) 的 `target_iff_tests` 将其与严格比较合并，所得等价定理不带可靠性假设。

## 从直极限良序返回迹链理论

固定一个原始递归表示 $D$。如果有一份 $T_1$ 对 $\operatorname{WO}(D)$ 的证明，它只用到有限多个宽度，取其中最大下标 $n$ 即可。下面的模型随 $D$ 及这份证明而变。

1. [FixedBatch](../YarnI3/FixedBatch.lean) 把固定的 $D$ 代入有限表构造。若不能产生任意增长要求下的有限反例，由直极限良基性得到 $D$ 良基。当 $D$ 良序时，同一个排除条件还能给出直极限的一个真初段容纳 $D$。
2. 假设反例总能产生。先将递归计算的完整证书翻译成一阶算术公式，再把校验条件转移到解释模型的自然数上。[FixedDescending](../YarnI3/FixedDescending.lean) 得到一条模型内的下降列，且它同时在模型的每个所需层上可读。另取恒为真的比较关系，可以随时产生这样的模型，用来将线性反映回外部。
3. [WideRanks](../YarnI3/WideRanks.lean) 在任给的有限高度上给出 $V_\theta\prec V_\eta$。第一对秩段使用最高行对底层的逐点固定。后续各对通过初等映射转移整个句子，包括对模型中非标准公式码的要求。秩段以下极限序数无界也通过初等性得到。
4. [WideApplication](../YarnI3/WideApplication.lean) 取 $\theta=\Lambda_{n+1}$、$\eta=\Lambda_{n+2}$。上一层 $\Lambda_n$ 的迹是一个可由当前行映射作用的集合，且其像就是新一行的迹。利用原工程的 `Presentation.wide_image`，从这一个截片得到所有更低截片所要求的应用等式。
5. 记 $F_{x,z}$ 为区间行。取 $a_0$ 为最高行的迹，$i>0$ 时取 $a_i$ 为 $F_{0,i}$ 的迹。沿固定列从 $F_{0,i+1}$ 走到 $F_{i,i+1}$ 给出 $K_i(a_{i+1})$。再应用到 $a_{i+1}$ 时，$i=0$ 走到最高行，否则走到 $F_{0,i}$。[WidePower](../YarnI3/WidePower.lean) 用模型内部的递归图验证全部 $i$。
6. [WideCritical](../YarnI3/WideCritical.lean) 从相邻行对 $\Lambda_0$ 的原像收集整个下方临界序列。$F_{0,i+1}$ 从 $\kappa_0$ 经 $i+1$ 步走到 $\Lambda_0$。此后每步沿 $\Lambda_j$ 上升一级，直到 $\theta$。最高行从 $\Lambda_0$ 起步。[WideOrbits](../YarnI3/WideOrbits.lean) 验证有限越界，[WideDiags](../YarnI3/WideDiags.lean) 验证对每个 $k\le n$ 有 $K_k(a_0)\ne I$。
7. 因而 [WideTraceModel](../YarnI3/WideTraceModel.lean) 的同一个模型满足这份证明所用的全部迹链公理。该模型内的下降列与 $\operatorname{WO}(D)$ 矛盾。由第 1 步得每个这样的 $D$ 的序型严格小于 $\mathrm{LTY}_1$。对所有证明取上确界得到 $|T_1|\le\lambda_1$。

[TraceEquality](../YarnI3/TraceEquality.lean) 将这个结论与有限记录上界合并，得到 $\lambda_1=|T_1|$。[TraceEquivalence](../bridge/YarnBridge/TraceEquivalence.lean) 给出 $|\mathrm{ZFC}+I3|<\lambda_1=|T_1|$ 及完整目标与 $T_1$ 可靠性的等价性。此处“完整目标”包含序数的存在。已知 $\mathrm{LTY}_1$ 存在时，可以直接使用严格比较定理。

## 核验边界

可靠性是显式的数学前提。审计证明没有引入额外的 Lean 公理，不提供该前提的无条件证明。这里实现的是一阶情形，未把其他阶的结论或整份文稿的其他主张计作已证。

## 一份证明只需一个宽度

[TraceWidths](../YarnI3/TraceWidths.lean) 的 `axiom_down` 对模型内部的下标 $i\le j$ 也成立。将第一个生成元放进有限表。$K_j$ 仍非恒等，结合临界高度单调性可知 $K_i$ 也非恒等，原链的其他部分保持不变。`one_width` 由此证明每个有限证明都可改为仅用一个宽度。空列表可以补上宽度一的公理。

`fragment R k` 表示 $S_{1,k+1}=\mathrm{ZF}+\mathrm{Tr}_1(k+1)$ 所证明的原始递归良序的序型上确界。`fragment_mono` 证明这些序型随宽度单调不减，$|T_1|=\sup_k |S_{1,k+1}|$ 由 `union_ordinal` 给出。

[固定宽度和单个检验序](single-order.zh-CN.md) 继续说明每个固定宽度的上确界为何严格小于 $\mathrm{LTY}_1$，以及充分大的固定宽度为何已经超过 ZFC + I3。文中还比较了逐个标准宽度的公理方案与单个内部全称句。
