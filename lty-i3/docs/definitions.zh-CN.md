# 与稿件中的定义逐项核对

[Manuscript.lean](../bridge/YarnBridge/Manuscript.lean) 的 `manuscript` 只取一个前提 `R : Traces.Reliable`。其结论同时给出第一行周期无界、逐点稳定的转移行、直极限良序、临界序列版 ZFC + I3 对所用良序断言的可靠性、分段方案对应的可靠性以及

$$
|\mathrm{ZFC}+I3|<\operatorname{ot}(L_1)=|T_1|=|T_{\mathrm{seg}}|.
$$

`manuscript_iff_sound` 的左边只保留直极限与 ZFC + I3 这两个序数存在且满足严格比较。右边是 $T_1$ 对原始递归良序断言可靠。两边等价。等价性本身没有可靠性前提。

## LTY_1 的定义

- [LiteralTables](../YarnI3/LiteralTables.lean) 的 `table_eq` 对所有合法行列证明，v30 的算术关系所确定的表与它另附的可执行程序 `F1.table` 一致。这里表的末项 $2^z$ 代表零。`concrete_first` 还核验了两个首命中定义。
- [ZeroTables](../YarnI3/ZeroTables.lean) 的 `table_mod` 用取余把它转成 Hu 的表 `Laver.table`。对第 $i$ 个右幂、输入 $b$，从表高超过稳定值起，`Laver.act z (Laver.R z 1 i) b` 恰好等于 `Dyadic.row H i b`。$R_0$ 是生成元，递推为 $R_{i+1}=1\mathbin{\triangleright}R_i$。
- [PeriodIdentity](../YarnI3/PeriodIdentity.lean) 证明 `Periods ↔ Laver.LT`，以及
  $$
  \operatorname{row}(0,b)<z\quad\Longleftrightarrow\quad
  2^{b+1}\le \operatorname{period}(z).
  $$
  因此生成元作用值比周期第一次达到该门槛时的表高恰少一。
- [StableYarn](../YarnI3/StableYarn.lean) 从逐点稳定这一条性质唯一确定整个转移系统。存在这样的转移系统当且仅当第一行周期无界。另由 `terms_eq` 证明它等于 v30 里 `F1.Finite.Family.action U (F1.right i)` 给出的系统。`v30_comparison` 是直接接受该系统的比较定理。

[Limit](../YarnI3/Limit.lean) 在各层的自然数上取等价类。将两个代表元推到任意共同后层，等号和严格次序的判断均与所选后层无关。这里使用商类型，无须选择最小编码代表元。

## I3

曹知秋的《T_seg 和 T_m 的证明论强度》第 4 页要求 $\lambda=\sup_i\kappa_i$。三个版本都在集合论对象语言中量化图和真值表。证明对每个纯 ZF 模型有效。

1. [SelfEmbedding](../YarnI3/SelfEmbedding.lean) 证明，存在非恒等的极限秩自嵌入等价于存在移动序数的这种嵌入。若所有序数都固定，则内部秩归纳给出全部元素都固定。用正则公理在移动序数中取最小元。每个内部自然数都固定，故高度超过 $\omega$。
2. [SelfIterates](../YarnI3/SelfIterates.lean) 和 [SelfOrbit](../YarnI3/SelfOrbit.lean) 对模型自己的全部自然数构造临界序列，并取其上确界 $d$。仅在标准位置定义序列不够。
3. 若 $d$ 低于原高度，整个序列图属于原秩段。嵌入固定 $\omega$，将序列图送到去掉首项的尾列。[SelfRestriction](../YarnI3/SelfRestriction.lean) 用覆盖性质证明 $j(d)=d$，再把嵌入限制到 $V_d$，得到所需的共尾版本。若原高度就是 $d$，直接使用原图。
4. [SelfFormulas](../YarnI3/SelfFormulas.lean) 把两种附加约定也编成纯集合论句子。对任意原始递归表示，`Normal.Convention.same` 证明相应的良序断言有证明码当且仅当原版本有证明码。`equal_PTO` 给出序数相等。

## 证明系统

见[证明检查器的比较](comparison.zh-CN.md#更换证明检查器时怎样复核)。`Hilbert.checker_iff` 包括所有自然数公式码。`ManuscriptTarget` 使用临界序列版 I3 和真实证明带的存在性。其与原目标的等价关系由 `YarnBridge.manuscript_iff` 验证。

## 原始递归和良序

[OrdinaryPR](../YarnI3/OrdinaryPR.lean) 直接从零函数、后继、投影、复合和原始递归定义多元函数。`Scheme.eval_compile` 证明把这种语法编译到工程中的循环表达式保持取值。反过来也有精确的语法等式 $\operatorname{compile}(\operatorname{expand}(p))=p$。这一步使每个原有公式原样落在新表示的范围内，无须假设标准自然数上的函数相等会被非标准模型认出。

[OrderMinimum](../YarnI3/OrderMinimum.lean) 在纯 ZF 中证明无无限降链的定义和非空子集有最小元的定义等价，两种定义均要求线性。若一个非空子集没有最小元，从任意初始元素起，每次在所有可选的更小元素中取**自然数编号**最小的一个。用替换公理构造模型内部的整个序列。这一论证允许空定义域，且无需对象理论中的可数选择。

[LeastFormula](../YarnI3/LeastFormula.lean) 把最小元条件编成真正的集合论公式，证明两种良序断言的可证性等价。[OrdinaryPTO](../YarnI3/OrdinaryPTO.lean) 对普通原始递归语法的全部可证表示重新取上确界，由 `Ordinary.ordinal_eq` 证明其等于本工程原定义。最终比较见 [Ordinary](../bridge/YarnBridge/Ordinary.lean) 的 `ordinary_comparison`。

## 从模型出发

[Models](../YarnI3/Models.lean) 的两个充分条件分别要求每个标准正宽度有一个纯 ZF 迹链模型或分段模型，且其内部序数在外部良基。各宽度的模型可不同。若有同一个外部良基模型满足所有宽度，则自动满足相应条件。

[PartialLabels](../YarnI3/PartialLabels.lean)、[TotalLabels](../YarnI3/TotalLabels.lean) 和 [OrdinalLabels](../YarnI3/OrdinalLabels.lean) 在模型内部给良序递归赋值。每个点的标号是所有前驱标号组成的集合。先证明部分赋值在公共定义域上一致，再用替换公理得到全域标号。内部序数外部良基时，拉回到标准自然数即得真正的良序。对两族搜索和有限记录序使用这一事实，得到 $T_1$ 可靠性和完整比较。相应入口为 [FromModels](../bridge/YarnBridge/FromModels.lean)。工程没有证明这些模型的存在。
