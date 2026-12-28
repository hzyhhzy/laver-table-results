# 从分段方案的可靠性证明 LTY_1 存在

[FromSegments.lean](../bridge/YarnBridge/FromSegments.lean) 给出完整条件定理。

```lean
import YarnBridge.FromSegments

#check YarnBridge.target_of_segment_sound
#check YarnBridge.LTY_gt_PTO_of_segment_sound
#print axioms YarnBridge.target_of_segment_sound
```

唯一的数学前提是 [SegmentTheory.Reliable](../YarnI3/SegmentTheory.lean)。对于任何用原始递归函数描述子域和次序的表示 $D$，如果存在一个有限正整数列表 $m_1,\ldots,m_k$，使纯 ZF 证明
$$
\operatorname{Seg}_1(m_1)\to \cdots\to\operatorname{Seg}_1(m_k)\to \operatorname{WO}(D),
$$
则 $D$ 在外部是良序。每个宽度允许各自的嵌入见证，宽度是外部标准正整数。理论中没有加 AC，也没有要求理论证明自身可靠。[PlainTruth.segment_proof](../YarnI3/PlainTruth.lean) 将有限证明与相应的一阶语义后承等价起来。

## 1. 先把第一行周期的搜索变成良序问题

[UpperMarks](../YarnI3/UpperMarks.lean) 与 [UpperLevels](../YarnI3/UpperLevels.lean) 用 v30 的成员迹计算得到严格递增的极限序数 $\gamma_b$。$K_i(\gamma_b)=\gamma_t$ 对应机器首次在高度 $t+1$ 得到未饱和的结果。这一对应在集合模型自己的自然数上成立。

固定外部输入 $b$。把没有在预算 $B$ 内找到首次命中证书的 $B$ 按自然数逆序排列。有见证时，足够大的预算一概被排除，故该逆序良基。宽度一足以在理论内给出见证。若外部无见证，则 $0,1,2,\ldots$ 是这个逆序中的真下降列，违反可靠性。[UpperSearch.periods](../YarnI3/UpperSearch.lean) 因而给出所需的周期无界。此处逐个 $b$ 使用可靠性。

[PRMatrix](../YarnI3/PRMatrix.lean)、[PRFirst](../YarnI3/PRFirst.lean) 与 [PRPresentations](../YarnI3/PRPresentations.lean) 验证了从有界公式到原始递归表示的转换。对外部自然数用求值，对集合模型的内部自然数用图公式。即使完整搜索的终止性尚未建立，也可以使用这些有界检查器。

## 2. 把任意跳步拆成单步

给每个位置 $b$ 配自然数 $e$。从第 $i$ 层的 $(b,e)$ 到下一层的 $(c,d)$，若该行把 $b$ 送到 $t$，准许且只准许
$$
c<t\quad\text{或}\quad(c=t \ \land\ d<e).
$$
因此两次真下降之间允许有限次只移动层数的步骤。对任意跨层下降，先选择下一个必须到达的目标层，把剩余距离填入 $e$。到达该层时严格减小主值，并按下一个目标重设计数。[KBJumps.from_jumps](../YarnI3/KBJumps.lean) 处理了初始层不为零的情况。

在分段公理的见证中，用 $\gamma_b+e$ 解释状态。相邻标记是严格分离的极限序数，有限尾数不跨越下一个标记，嵌入又保持这些尾数。因此上式蕴含对应的真序数下降。只需从 $b_0<m$ 出发便能在第 $i$ 步保持在 $\kappa_{i+m}$ 以下。[UpperSerial.no_continuing](../YarnI3/UpperSerial.lean) 还排除了每个状态都能继续的可定义多值关系。在 ZF 内可以用序数的最小元避免额外选择原理。

## 3. 用原始递归的有限记录排除所有无限路径

[KBCompare](../YarnI3/KBCompare.lean) 的 `wordOrder m` 取所有满足起点界和每一步证书检查的有限记录。共同前缀后先出现的不同非零数按从小到大比较，真延长排在原记录之前。不同数字编码若表示同一串状态，则再按编码自然数比较。[KBOrder](../YarnI3/KBOrder.lean) 验证这给出线性序。

假设内部存在一条下降列，在值域内考虑具有某一共同前缀的记录。若这部分非空且没有最小记录，则它含有下一位非零的记录。否则最小的编码会是最小记录。选取出现的最小非零下一位，限制到这个更长的前缀，仍无最小记录。这个论证的每一步都在模型中可定义，[KBLeast](../YarnI3/KBLeast.lean) 使用模型自己的最小数原理。[KBValid.word_proved](../YarnI3/KBValid.lean) 将所得的可继续关系代入上一步，得到单独的第 $m$ 条分段公理已能证明此序良序。

反过来，有无限路径时，每个有限初段可以选择独立的大预算和基数，编码成满足全部检查的自然数。长度增加给出真延长，于是这些编码在上述同一个序中严格下降。[KBStop](../YarnI3/KBStop.lean) 及 [KBJumps.wf](../YarnI3/KBJumps.lean) 由可靠性排除这种路径，再用任意跳步刻画得到整个直极限良基。

## 4. 接回严格比较

[Comparison](../bridge/YarnBridge/Comparison.lean) 由周期无界和直极限良基得到严格比较。上面的推导独立于该比较所用的 ZFC + I3 可靠性证明。[Logical](../bridge/YarnBridge/Logical.lean) 还把同一个上界推广到所有一阶语义后承。各步骤的 Lean 公理依赖见 [主工程报告](../reports/YarnI3.txt) 和 [联合工程报告](../reports/YarnBridge.txt)。

这里采用稿件 2237 中第一阶分段方案的原始 ZF 版本。稿件 2230 第 25–26 节以迹链方案 $T_1$ 的可靠性为前提。[迹链证明](trace.zh-CN.md) 从该稿的假设直接得到相同结论。这里没有使用两套公理相互推导。

## 5. 上确界恰好是 LTY_1

[KBHeight](../YarnI3/KBHeight.lean) 把每个相应的有界初段嵌入有限记录序，得到 $\lambda_1\le |T_{\rm seg}|$。反方向可以从[迹链那一侧](trace.zh-CN.md)的同一批行映射直接取分段。设某份证明所用的全部标准宽度 $m$ 都满足 $1\le m\le n+1$。在足够高的同一个模型中，按 $\Lambda_0,\ldots,\Lambda_{m+1}$ 取上方标记。对高度、交换方块和逐级移动的验证要同时覆盖所有这些宽度。

- [WideSquare](../YarnI3/WideSquare.lean) 和 [WideShift](../YarnI3/WideShift.lean) 把方块等式扩展到用到的每一级。行的完整定义域可高于第二个标记。
- [ManyCaps](../YarnI3/ManyCaps.lean) 将标记打包成模型内部的表。因宽度是标准数，其下方没有额外的非标准编号。[ManyGeometry](../YarnI3/ManyGeometry.lean) 验证 v30 所需的几何条件。
- [WideScheme](../YarnI3/WideScheme.lean) 的 `many_segments` 在同一个模型中同时给出所要求的公理。[SegmentEquality](../YarnI3/SegmentEquality.lean) 随后使用固定良序表示的下降列排除法，得到 $|T_{\rm seg}|\le\lambda_1$，并证明两种可靠性前提等价。

[BothSchemes](../bridge/YarnBridge/BothSchemes.lean) 给出严格比较及两个等式。这里没有用到一般的选择公理保存猜想，也没有从序数相等推断两理论有相同的全部定理。
