# 首行周期与有限阶算术 · [English](README.md)

记 $p_m$ 为 $2^m$ 元普通二进制 Laver 表中第 1 行的最小正周期。则

$$
\boxed{Z_\omega\nvdash\forall x\,\exists m\;(p_m>x).}
$$

[完整中文证明](proof.zh-CN.md) · [英文证明](proof.md) · [Lean 入口](lean/Main.lean) · [重放记录](lean/verification.txt) · [仓库总览](../README.zh-CN.md)

**加强结论。** 即使给 $Z_\omega$ 加上标准自然数中所有真的 $\Pi^0_1$ 算术句，仍然无法证明该命题。还能构造满足这一加强理论的模型，其中每个阶数都有表，表项由两条定义等式唯一确定，且所有表的第一行都有同一个正周期 $P$。

$$
 \exists P>0\ \forall m\,\forall b\qquad
 1*_m(P+b)=1*_m b.
$$

上式的量词都在反模型内部取值。若标准表的首行周期的确无界，那么这个 $P$ 必定不等于任何标准自然数。这一结论没有判定标准表的首行周期是否无界，也没有判定 $q(5)$ 是否存在。

## 固定周期的证明长度

在同一加强理论下，按[纸面证明中的演算](proof-length/README.zh-CN.md)计，证明 $q(5)$ 存在需要超过 $2\uparrow\uparrow250$ 个符号，远大于 $10^{10^{100}}$。这个篇幅下界已经适用于承载 25 行 BLP 的更小端点。[Lean 重放记录](proof-length/verification.txt)覆盖到第 4.1 节的有限表构造，第 4.2 至 9 节的证明长度论证为纸面证明。

## 理论的范围

这里 $Z_\omega=\bigcup_{n\ge1}Z_n$。从自然数出发，向上依次是数集、数集的集合，依此类推。每份证明有限，任意公式均可用于概括和数归纳，允许任意有限阶的量词和参数，所有正阶都有外延性。没有额外的选择模式或 $\omega$ 规则。

可直接查看[语法](lean/Language.lean)、[有限推导](lean/Calculus.lean)和独立于推理规则的[模型公理](lean/Model.lean)。[高阶等号和数值项](lean/FullLanguage.lean)中还核对了常用的另一种语法。$\Pi^0_1$ 在这里指一段自然数全称量词加上有界算术矩阵，允许幂、商和余数。

## 从三阶到任意有限阶

1. 假设有证明。由它在标准模型中的可靠性，可以从投影相容的各行构造自然数上的严格递增映射。对首行给出的映射 $j$，$j(x)+1$ 恰好是第 $2^x$ 列第一次非零的阶数。
2. 在有限列链上再次解释证明。**输入每升一阶，成员关系多保留五个可对齐的位置**。读回一次概括的结果时，两个作用分别搬运改变后的输入和原输入的合法性。这样可分别与原输入比较。概括公式本身可以量化比结果更高的阶。
3. 将能获得的单调见证下界 $f$ 通过数归纳提升到 $D(f)(x)=f^{\circ x}(x)$。对 $j$ 连用两次至少需要 $x^2$ 次迭代，同一套有限表构造的固定高度、固定长度列链只需关于 $x$ 的线性次数。选足够大的 $x$ 产生矛盾。

证明不需要 BMS、证明论序数的计算或 $I3$。这次新增的关键步骤是[加强列之间的条件](lean/Columns.lean)、[各阶成员的读数](lean/Hierarchy.lean)、[比较的统一界](lean/Coherence.lean)、[两种对齐](lean/Aligned.lean)和[概括](lean/Comprehension.lean)。最后的[对角论证](lean/Obstruction.lean)沿用[三阶版本](../third-order/README.zh-CN.md)。

## Lean 核验范围

| 定理 | 内容 |
| --- | --- |
| [ZOmega.firstRow_unprovable](lean/Unprovable.lean#L103) | 直接排除 $Z_\omega$ 的有限证明 |
| [ZOmega.unbounded_iff](lean/Main.lean#L66) | 算术句的标准语义恰好为最小正周期无界，见[周期定义](lean/LeastPeriod.lean) |
| [ZOmega.common_period_model](lean/CommonShift.lean#L155) | 构造模型，证明每个阶数都有表、表项唯一、所有首行共用正周期 |
| [ZOmega.LT.nonstandard](lean/StandardCuts.lean#L98) | 若标准周期无界，则模型的公共周期不等于任何标准自然数 |
| [ZOmega.firstRow_unprovable_with_truePiOne](lean/Main.lean#L51) | 排除加入所有真 $\Pi^0_1$ 句后的证明 |
| [ZOmega.Model.sound](lean/Soundness.lean#L59) | 普通推理演算在所有满足所列公理的模型中可靠 |

## 独立复核

使用 Python 3.9 或更高版本及 Lean 4.33.1，在仓库根目录执行

~~~sh
cd finite-order/lean
python -X utf8 check.py --replay
~~~

[复核脚本](lean/check.py)默认通过 Elan 定位编译器，也可用 `--lean-bin PATH` 指定含 `lean` 和 `leanchecker` 的目录。脚本从空目录开始，依次编译本项目的 55 个模块和[共用的 8 个有限表模块](../laver_table_lower_bounds/lean/LaverLowerBounds)，再执行 `leanchecker --fresh Main`。除 Lean 标准发行版外无需其他数学库。

[重放记录](lean/verification.txt)末尾为 `Verified Main`。主定理使用的元理论公理只有 `propext`、`Classical.choice` 和 `Quot.sound`。
