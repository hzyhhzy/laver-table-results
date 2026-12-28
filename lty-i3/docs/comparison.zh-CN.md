# 严格比较的结论与读法

[Comparison.lean](../bridge/YarnBridge/Comparison.lean) 从周期无界和直极限良基推出 $\mathrm{LTY}_1$ 严格大于 $\mathrm{PTO}(\mathrm{ZFC}+I3)$。核查时可在 `bridge` 中导入 `YarnBridge.Comparison`。

```lean
import YarnBridge.Comparison

#check YarnBridge.LTY_gt_PTO
#check YarnBridge.strict
#check YarnBridge.target_iff
#print axioms YarnBridge.LTY_gt_PTO
#print axioms YarnBridge.target_iff
```

## 定义

- [Laver](../YarnI3/Laver.lean) 的 `Periods` 对每个自然数 $b$ 要求某一高度 $z\ge b$ 使第一行在 $2^b$ 处未饱和。此处表用 $2^z$ 表示末元素。[Limit](../YarnI3/Limit.lean) 把各层自然数按转移映射取直极限。第 $i$ 张转移行由 $K_0=1,\ K_{i+1}=1\star K_i$ 决定。`WellFounded (yarn H).lt` 要求整个极限良基。
- [Theory](../YarnI3/Theory.lean) 定义对象理论的选择公理和 I3。I3 使用非平凡初等自嵌入 $V_\lambda\to V_\lambda$，其中 $\lambda>\omega$ 是极限序数。初等性使用内部满足关系。
- [Comparison](../YarnI3/Comparison.lean) 的 `Checked` 包括原始递归表示、证明码及通过检查的证据。`Sound` 要求每一个这样的表示确实是良序。`PTO S` 用全部这些表示的序型取上确界。`S` 只用来提供良基性与线性，不用来筛掉错的证明。[Supremum](../YarnI3/Supremum.lean) 和 `PTO_le_iff` 给出上确界的泛性质。
- `LTY_gt_PTO` 以 `sound wf` 作为上确界所需的可靠性证明。`strict` 对任意同类型证明给出相同结论。`target_iff` 的左式把 $H$、良基性和可靠性全部存在量化，故由左至右是取出见证。右至左才是实质证明。

## 严格性与可靠性为何一起成立

1. [strict_iff_anchor](../YarnI3/Comparison.lean) 说明严格性等价于有同一个临界轨道位置，其下方初段足以容纳所有通过检查的良序。这一步保证严格性，排除了逐项小于却上确界相等的可能。
2. [UniformTrials](../YarnI3/UniformTrials.lean) 和 [Growth](../YarnI3/Growth.lean) 将缺乏统一界或存在下降列转化为可以满足任意给定增长要求的有限反例。选取大跳步以给每个已出现的下标预留其整份计算证书。另用自环测试和纯 ZF 完备性处理线性。
3. [SegReduction](../YarnI3/SegReduction.lean) 的 `countermodel` 将这种反例与直极限良基性合成一个模型，其中同时有宽度一见证和坏实数。坏实数记录的是模型整个 $\omega$ 上的反例与证书。降到可数初等子模型时保持这两个性质。有限表到集合模型的细节见 [宽度一](width-one.zh-CN.md)。
4. [ChoiceI3](../bridge/YarnBridge/ChoiceI3.lean) 在宽度一见证下取得能读反例的 ZFC + I3 秩段。坏实数将违反其内部证明的结论。这里要同时处理对象选择公理和非标准证明行。详见 [有限初段与树秩](finite-ranks.zh-CN.md)。
5. 于是任意增长反例不可能存在。由第 2 步推出可靠性和第 1 步所需的同一个真初段，从而完成严格比较。

## 更换证明检查器时怎样复核

[PlainTruth](../YarnI3/PlainTruth.lean) 分别证明了纯 ZF 的数值证明检查器对通常的一阶语义可靠与完备。`i3_iff` 将精确的目标码与相应语义后承双向等同。[Logical](../bridge/YarnBridge/Logical.lean) 的 `full_bound` 给出原检查器的 PTO 小于等于纯检查器的 PTO，后者又严格小于 $\mathrm{LTY}_1$。`pure_eq_logical` 说明纯检查器所得的上确界等于所有一阶语义后承所得的上确界。

[TapeCompleteness](../YarnI3/TapeCompleteness.lean) 进一步证明两种检查器对每个自然数公式码给出同一可证性判断，即
```lean
theorem checker_iff (q : Nat) :
    (∃ d, Prf .zf d q = true) ↔ TheoremAt plain q
```
两个方向用到不同构造。

1. 由 Hilbert 证明带得到数值证明，使用 Hilbert 检查器的语义可靠性和数值证明的纯 ZF 完备性。
2. [TapeTranslate](../YarnI3/TapeTranslate.lean) 对数值证明的行号作归纳。每个已经证明的公式码都能解码回原码，并有一张被 Hilbert 检查器接受的证明带。辅助行分别提供作用域上界、自由变量不出现、代入安全、以及对全称闭包的推导。[TapeFixed](../YarnI3/TapeFixed.lean) 处理两版固定公理中的变量改名和合取顺序。[TapeSchemes](../YarnI3/TapeSchemes.lean) 处理分离和替换，允许行中所给变量上界大于最小上界。

由 `PTO_eq_logical` 得到两个检查器及所有一阶语义后承给出的序数相等。结论允许两边证明码不同。对于同一套原始递归表示、相同的 WO 和对象理论语义，任意可靠的检查器均满足这个严格界，见 `any_checker`。

## 与原文的范围差异

2230 第 1 节的假设是 $T_1$ 对原始递归良序断言可靠。第 25–26 节用这个假设推出周期无界及整个直极限良基。上述比较定理直接以这两个结论为输入。[迹链证明](trace.zh-CN.md) 已从该稿的可靠性前提推出这两个结论。[分段方案的推导](upper.zh-CN.md) 另从无 AC 的第一阶分段方案对原始递归良序断言的可靠性证明这两个结论。[反向证明](trace.zh-CN.md#从直极限良序返回迹链理论) 从周期无界及直极限良基推出 $T_1$ 可靠性，并证明 $\lambda_1=|T_1|$。这些推导都不以 ZFC + I3 的可靠性为输入。一般的强迫转换（2237 附录 B）仍未在这里证明。使用其他文献的证明系统、I3 公式或原始递归表示时，应另核对相应的换码和定义。
