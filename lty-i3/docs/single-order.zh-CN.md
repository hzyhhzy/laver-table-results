# 用一个原始递归序检验 LTY_1 的存在性

[主定理](../bridge/YarnBridge/Conclusion.lean) · [迹链方案](trace.zh-CN.md) · [严格比较](comparison.zh-CN.md)

[SingleSound](../YarnI3/SingleSound.lean) 的 `test_linear` 无条件证明 `Bounded.KB.Series.test` 是原始递归子域上的严格线性序。记它为 $E$。下面四个命题在 Lean 元理论中等价。

1. $E$ 良基。
2. 第一行周期无界，且由稳定行构成的直极限良基。即 $\mathrm{LTY}_1$ 存在。
3. $T_1$ 对原始递归良序断言可靠。换成 $T_{\rm seg}$ 得到等价条件。
4. $\mathrm{LTY}_1$ 与 $\mathrm{PTO}(\mathrm{ZFC}+I3)$ 均存在，且前者严格大于后者。

第 4 项到第 2 项可以直接取出见证。反向需要严格比较的证明。`LTY₁_gt_PTO_ZFC_I3_iff_WF` 给出了第 4 项与第 1 项的等价性。等价定理本身没有额外假设，仍须证明或假设其中一项才能推出其余各项。

## 检验序是怎样构造的

用 $W_k$ 表示起点小于 $k+1$ 的有限下降记录序，用 $B_k$ 表示尚未找到第 $k$ 个首次命中证书的预算组成的逆自然数序。两者的定义见[迹链检验](trace.zh-CN.md)。令 $+$ 和求和号表示有序和，$1$ 表示额外的最大点。构造

$$
R=\left(\sum_{k<\omega} W_k\right)+1,\qquad
E=\left(R+\sum_{k<\omega} B_k\right)+1.
$$

- [WordSum](../YarnI3/WordSum.lean) 把区块编号 $i$ 和块内元素 $x$ 编成正自然数。先比较区块编号，同一区块内用该块自己的序。编码 $0$ 专作最大点。定义域与比较关系都由有界公式编译为原始递归表达式。
- [SumExternal](../YarnI3/SumExternal.lean) 证明这个有序和良基当且仅当每块都良基。[SingleTest](../YarnI3/SingleTest.lean) 将 $R$ 放在 $E$ 的第零块，将 $B_k$ 放在第 $k+1$ 块。
- 如某次搜索永不成功，该块给出无限下降列。各搜索都成功后，$W_k$ 的良基性排除从有界起点出发的任意跳步下降。由此得到第 1 项和第 2 项的等价性。构造 $E$ 时无需预先给出理论可靠性或 $\mathrm{LTY}_1$。

## 一个固定宽度什么时候够用

迹链方案与分段方案都以 ZF 为底。代码中的下标 $k$ 对应实际宽度 $k+1$。每份证明只使用有限多个标准宽度。[TraceWidths](../YarnI3/TraceWidths.lean) 和 [SegmentWidths](../YarnI3/SegmentWidths.lean) 允许只保留其中的最大宽度。

固定宽度后，[SentenceBound](../YarnI3/SentenceBound.lean) 把全部可证良序一起限制在直极限的同一个真初段内。[TraceStrict](../YarnI3/TraceStrict.lean) 和 [SegmentStrict](../YarnI3/SegmentStrict.lean) 因此给出每个固定宽度的严格上界。每个宽度后面都有某个更强的宽度。这里没有证明每增加一层都严格变强，也没有给出第一次超过 ZFC + I3 的具体宽度。

在第 3 项前提下，[WordSpectrum](../YarnI3/WordSpectrum.lean) 得到

$$
\operatorname{ot}(W_k)<\mathrm{LTY}_1,\qquad
\sup_{k<\omega}\operatorname{ot}(W_k)=\mathrm{LTY}_1.
$$

$W_k$ 的序型单调不减，故从某一固定的 $k$ 起总有

$$
\mathrm{PTO}(\mathrm{ZFC}+I3)<\operatorname{ot}(W_k)<\mathrm{LTY}_1.
$$

[FiniteWidths](../bridge/YarnBridge/FiniteWidths.lean) 的 `single_order` 给出同一宽度下两种理论的良序证明，且 $W_k$ 的一个真初段已经容纳了所有通过 ZFC + I3 检查的良序。[OneOrder](../bridge/YarnBridge/OneOrder.lean) 的 `separating_order` 还给出了不可证性。

## 公理方案和单个全称句

公理方案逐个加入每个标准宽度的公理。把它改成一条对所有内部正整数宽度量化的全称句后，非标准模型还必须在非标准宽度满足相应要求。两个版本的精确定义见 [UniformTheories](../YarnI3/UniformTheories.lean)。

[SingleValidity](../YarnI3/SingleValidity.lean) 证明两种全称句版本分别都能证明 $E$ 为良序。在对应方案可靠的前提下，由 $R$ 中的额外最大点得到

$$
\mathrm{LTY}_1<\operatorname{ot}(R)<\operatorname{ot}(E).
$$

因此两种原方案都不能证明 $E$ 是良序。若进一步假设相应的全称句理论对原始递归良序断言可靠，则它的证明论序数严格大于 $\mathrm{LTY}_1$。见 [SingleStrength](../YarnI3/SingleStrength.lean) 和 [OneOrder](../bridge/YarnBridge/OneOrder.lean)。
