# LTY_1 与 I3 的证明路线

**纸面证明由曹知秋完成，Lean 4 形式化由曹知秋与 hzyhhzy 共同完成。**

记 $\mathrm{LTY}_1 = \lambda_1$，把 $|T|$ 理解为 $T$ 所证明良基的原始递归线性序的序型上确界。允许原始递归子域。不同层次的可迭代性假设、是否加入选择公理、逐数码公理方案与内部全称句都需要区分。

## 对应的三份稿子

| 文献 | 主张与用途 | 范围 |
|---|---|---|
| [2234，F₁ 全性推出分段迭代反射的证明核验](https://github.com/ZhiqiuCao/AI-for-googology/blob/main/googology-related-zh/LTY-F1函数完全性的证明论强度.pdf)，第 1、32、34 页 | 在 PA 中比较 $\mathrm{Tot}(F_1)$ 与 $T_{\rm seg}$ 的统一算术 $\Sigma^0_1$ 反射 | 与 v30 直接对应。反射推出全性已有无额外假设的 Lean 证明。v30 的另一方向需要提供 $\mathrm{FromColumns}$ |
| [2230，高阶 Laver 表纱线序型与迹链理论的证明论序数](https://github.com/ZhiqiuCao/AI-for-googology/blob/main/googology-related-en/02_Yarn_Order_Types_and_Trace_Chain_Ordinals.pdf)，§§1–3、6、8、10、16–23 | 在 $T_1$ 对原始递归良序断言可靠的假设下主张 $\lambda_1=\lvert T_1\rvert$。该稿的新任务是把任意下降列变成解释模型内的总函数 | $T_1=\mathrm{ZF}+\{\mathrm{Tr}_1(\bar m):m\ge1\}$。必须处理非标准自然数。稿件自述尚待核验 |
| [2237，T_seg 和 T_m 的证明论强度](https://github.com/ZhiqiuCao/AI-for-googology/blob/main/googology-related-zh/T_seg和T_m的证明论强度.pdf)，第 12、14、26–28 页 | 第 14 页主张 $\lvert \mathrm{ZFC}+I3\rvert<\lvert \mathrm{Ex}\rvert<\lvert T_{\rm seg}^{+}\rvert=\lvert T_1^{+}\rvert$。附录 B 区分有无选择公理的版本 | 附录给出一条待核验的强迫路线。第 26 页的 (B1) 是条件，(B2) 依赖它。正文的 ZFC 结论没有使用 (B1) |

这里使用的 2234、2237 中文版分别为 35 页与 29 页。它们的 SHA256 分别为
`326fb6223688af9a2816197fa59263263443e0c477935e788e7b2dc7ea936bfc`
和 `9520fbdf2aca2731bbec4a0394f1989cd7701d66cb9e4272d148ffd2cc24e577`。

## 不能直接把两个不等式拼接

仅由 $|T_1|\le |T_1^+|$ 和 $|\mathrm{ZFC}+I3|<|T_1^+|$，推不出 $|\mathrm{ZFC}+I3|<|T_1|$。第 26 页额外要求在 ZF 里统一证明

$$
 \mathrm{Seg}_m(r+3)\ \Longrightarrow\
 \mathrm{TM}(\mathrm{ZFC}+\mathrm{Tr}_m(r)).
$$

其中 $\mathrm{TM}$ 表示存在传递集合模型。该稿将这个条件称为 $\mathcal C_m$。如果采用 2230 和 2237 的论证，且补齐 $\mathcal C_1$ 与相关可靠性假设，就可以得到目标不等式。这是对稿件依赖关系的分析，没有把全部引用结果当成已验证的 Lean 定理。

## 目标只需要较弱结论

一种充分路线是在某个固定的正整数 $s$ 处，证明

$$
 \mathrm{ZF}+\mathrm{Tr}_1(\bar s)\vdash\mathrm{TM}(\mathrm{ZFC}+I3).
$$

这足以在该迹理论内统一处理所有通过检查的 $\mathrm{ZFC}+I3$ 良序证明。传递模型采用同一套自然数。每个良序在模型中都有映到序数的保序同构，能排除外部下降列。按证明码与良序表示码的配对次序作序数和，再添最大点，所得良序严格超过原上确界。必须验证该统一构造有原始递归副本，且能在较强理论中证明它良基。仅仅对每个外部固定证明逐个给出上界，可能仍使两个上确界相等。也不能把算术一致性代替统一的良序反射。

更具体地，若能独立核对附录 B 的 $m=1,r=1$ 实例，则由稿中 $\mathrm{Tr}_1(5)\Rightarrow\mathrm{Seg}_1(4)$，可取到 $\mathrm{ZFC}+\mathrm{Tr}_1(1)$ 的传递模型。第 5 节用这一条迹公理恢复 I3 见证。这里仍要核查恢复公式与内部编码，以及传递模型能验证的证明范围。没有必要先处理一般高阶的全部迭代比较。

## 附录 B.1 的局部核验

[Hu 的论文](https://hexagonmath.org/pdf/2612.03816v1) §16.1 允许用更强的前缀替换原前缀。引理 16.1 把有向尾条件族的共同下界做成一个地面尾条件。关键在于支撑并合法、每一坐标的值的数目严格受界，以及越界时以空值补全名字。§16.4 的单步论证从任意已经迫使前一项包含的条件出发。

[Hu 的 Lean 源码](https://github.com/Rogerhu12/laver-reflection/tree/90b46bfe40481994ea73a3d79de9dd3b9ff8423b/LTF/CHOICE) 中的 `LiftMasterStep.lean` 在相应假设下给出
$$
 \forall p\;(\operatorname{Aligned}_i(p)\to
     \exists q\;(\pi_{i+1}(q)=p\ \land\ \operatorname{Aligned}_{i+1}(q))).
$$
这里的精确前缀等式很重要。若只知道每个有限长度上存在某个对齐的末条件，无法推出从已选条件能继续延长。

外层条件可取为末层下标 $n$ 和条件 $p$，要求所有较早的相邻投影均对齐。逐步延长时保留旧投影。将较强前缀拼回原条件后，由对齐的单调性，旧要求依然成立。因此指定层的稠密要求可以拉回外层。同一个外层滤子在各层的投影相容。用相应的主下集稠密性，可把强迫的包含变成实际的像包含。

以上推理排除了一个逻辑跳步。它仍要求实际的强迫迭代、各层映射和支撑界满足 Hu 的局部前提。将所有层统一放进相容的迭代、构造提升并核查稳定性、传递模型及其向下绝对性，属于额外证明义务。外部可数模型上的构造不能自动换成内部 ZF 的定理。

## 本工程实际采用的证明

[严格比较](comparison.zh-CN.md) 只需 `HasSeg 1` 与坏实数不能共存。联合工程直接构造第一扩张内的 ZFC + I3 秩段，在模型内统一读证书。上面讨论的 (B1)、完整相容泛型族和先证明两套理论序数相等都没有作为前提。[迹链证明](trace.zh-CN.md) 则直接从 2230 第 1 节的可靠性假设推出这条比较所需的周期无界及良基性。[TraceEquality](../YarnI3/TraceEquality.lean) 还从良基性与周期无界得到反向的可靠性及 $\mathrm{LTY}_1=\lvert T_1\rvert$。以上定理都在 Lean 的元理论中陈述。不能据此宣称已在 ZF 内证明附录 B 的 (B1)。

## 如何区分已证与未证

F1Segments v30 关注 PA 句子的反射等价。新工程使用 Lean 元理论的良序、上确界和显式的 Hilbert 证明检查器。它把 $\mathrm{AC}$ 和 $I3$ 作为纯 ZF 结论的前件。新的证明路线和原来的 PA 目标各自需要独立核查。

Lean 审计可以排除占位证明和自设公理。若定理仍带有模型、几何、可靠性、适用性等条件，审计不会消去这些前提。尤其 Lean 元理论的 `Classical.choice` 不同于对象模型里满足 `ChoiceIn`。
