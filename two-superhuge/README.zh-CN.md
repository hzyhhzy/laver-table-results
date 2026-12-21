# 真类多个 2-superhuge 基数下的 Laver 表短证明下界

[English](README.md) · [Lean 主定理](lean/SuperConclusion.lean) · [证明导读](PROOF.zh-CN.md) · [核验记录](VERIFICATION.md)

令 $T=\mathrm{ZFC}+\text{存在真类多个 2-superhuge 基数}$。**若普通二进制 Laver 表的首行周期能达到 32，则**

$$
\max\{W_T(d_4), W_T(f_{\varepsilon_0}(2^{2046}))\}
<d_{64}-1<d_{64}<q_{13}(17)<q_{11}(5)<q(5).
$$

**一个 3-huge 基数足以保证所有端点存在。** [`witness_chain`](lean/SuperConclusion.lean) 给出两个预算下的严格界。每个预算都适用于证明树，也适用于可免费引用旧行的逐行证明。第一个预算 $d_4$ 取自 Laver 表本身。[`super_two_and_three_huge`](lean/Combined.lean) 把存在性结论和 $d_4$ 这一预算的下界合在了一起。

## 同一行的两列

用 $A_d$ 表示有 $2^d$ 个元素的普通二进制 Laver 表，零表示末元素。把同一张表中的乘法记为 $\ast_d$。定义

$$
B_d=((13\ast_d 14)\ast_d 12)\ast_d 7,\qquad
d_j=\min\{d:B_d\ast_d j\ne 0\}.
$$

记 $q_a(k)$ 为第 $a$ 行的周期首次达到 $2^k$ 的表阶，$q(5)=q_1(5)$。这五个端点可由[同一个有限表](lean/CertEndpoints.lean)中的二进赋值来读。例如 $q_{13}(17)-1$ 是 $13\ast 2^{16}$ 的二进赋值。[小表证书](lean/Two/A17.lean) 在 Lean 内核中验证了 $13\ast_{17}4=65536$。

对有界算术公式 $\delta$，考虑在 $T$ 中有成本至多 $L$ 的证明的句子 $\exists n\,\delta(n)$。在下文的假设和预算内，每条这样的句子都有标准自然数见证。对每条取最小见证，再对所有最小见证及零取最大值。分别按证明树与逐行证明计费后，两个最大值中较大的记作 $W_T(L)$。[`print_pure`、`tree_subset_lines` 和 `Below.guarantee`](lean/SuperConclusion.lean) 证明，任何一棵证明树都能等成本打印成逐行证明。因此 $W_T$ 就是逐行证明对应的最大值，Lean 同时验证了它确实取到。

## 三条具体句子的短证障碍

[三个闭句](lean/CertCases.lean) 分别表示某张表中 $B_d\ast_d64\ne 0$、第 13 行周期达到 $2^{17}$、首行周期达到 32。它们的[集合论语义](lean/CertMembershipSemantics.lean) 已逐一核对。**只要第一件事发生**，[`at_column64`](lean/SuperConclusion.lean) 就同时给出

- 一个 $c$，使得 $d_4<c<d_{64}-1$，且 $W_T(d_4)$ 与 $W_T(f_{\varepsilon_0}(2^{2046}))$ 都小于 $c$。
- 这三条句子的每个 $T$ 证明，其成本都严格大于 $d_4$，也严格大于 $f_{\varepsilon_0}(2^{2046})$。这里无需预设后两件事发生，也没有使用两个预算之间的大小关系。

[`proof_to_table`](lean/CertNatural.lean) 还给出一个直接的推论。在 $q(5)$ 存在的前提下，如果首行周期达到 32 的句子有一个成本为 $k$ 的证明，那么 $B_{k-1}\ast_{k-1}4\ne 0$。若改在外部假设真类多个 2-superhuge 基数，`proof_to_table_in_sets` 由可靠性得到相同结论，`three_in_sets` 也给出了三条句子的数值下界。

[Hilbert 证明树](lean/CertMembershipCost.lean) 和[逐行证明](lean/CertMembershipLines.lean) 都按展开后的隶属语言计费，计入规则、上下文、结论和指定的代入数据。变量采用一元 de Bruijn 下标。三条句子本身都[短于 $2^{64}$ 个符号](lean/CertCosts.lean)。这里限制的是指定演算下的证明长度，更长的证明仍有可能存在。

[层级约定](lean/Q5Bounds/Q5/Lower/Cantor.lean) 为 $f_0(n)=n+1$，后继层迭代 $n+1$ 次，$\omega[n]=n+1$，$\varepsilon_0[0]=1$，$\varepsilon_0[n+1]=\omega^{\varepsilon_0[n]}$。

## 怎样核对“真类多个 2-superhuge”

[`Pair`](lean/SuperReading.lean) 要求 $\kappa<\mu<\tau$ 为不可数基数，且 $\mathcal P(\tau)$ 上存在正规、精细、$\kappa$-完备的超滤，几乎处处满足

$$
\operatorname{otp}(x\cap\mu)=\kappa,\qquad \operatorname{otp}(x)=\mu .
$$

对应第一像 $\mu=j(\kappa)$ 和第二像 $\tau=j^2(\kappa)$。[`ManyFirst`](lean/SuperReading.lean) 的量词次序是

$$
\forall\alpha\ \exists\kappa>\alpha\ \forall\beta\ \exists\mu>\beta\ \exists\tau\;\operatorname{Pair}(\kappa,\mu,\tau).
$$

临界点 $\kappa$ 在选取 $\beta$ 之前固定。这里采用 [Tsaprounis 的 super $n$-huge 约定](https://myria.math.aegean.gr/~ktsap/ultrahuge_cardinals.pdf#page=2) 所对应的测度定义。Lean 的对象是超滤及序型等式，全宇宙上的类嵌入只用来解释记号。

[实际公理](lean/Two/Theory.lean) 直接让第二像无界。[`first_iff_last`](lean/SuperTwo.lean) 已证明对同一个 $\kappa$，第一像无界与第二像无界等价。[`theory_in_sets`](lean/CertMembershipSemantics.lean) 由此证明，标准集合宇宙满足[纯隶属公理集 `Theory2`](lean/CertMembershipTheory.lean) 当且仅当 `ManyFirst` 成立。这个语义定理与有限表推出的数值下界可以分别核验。

| 想核对的内容 | Lean 入口 |
| --- | --- |
| 纯隶属语言中的整条下界 | [`witness_chain`、`super_two_lower_bound`](lean/SuperConclusion.lean) |
| 只假定第 64 列非零的三个障碍 | [`at_column64`](lean/SuperConclusion.lean) |
| 有界反射和见证提取 | [`bounded_reflection`、`witness_budget`](lean/Q5Bounds/Q5/Lower.lean) |
| 两种无界性及两层量词 | [`Pair.repeatTarget`、`Last.first`、`super_models_iff`](lean/SuperTwo.lean) |
| 3-huge 给出首行周期 32 | [`ThreeHuge.three_huge_q5`](lean/ThreeHuge.lean) |
| 两端共用同一份乘法与周期定义 | [`SameThreshold`](lean/CombinedBase.lean) |

## 来源

证明沿用并修改了 [Adam P. Goucher 的 q5_bounds](https://github.com/apgoucher/q5_bounds/tree/4997b0cf25f2ae8cf2633c07cab80b379aacd09c) 中的 Hilbert 编码、内部反射、强迫与有限表计算。原项目的目标理论是 ZFC 加真类多个 1-superhuge 基数。这里重新构造了双步像及其强迫证明，并把有限表入口往下压到了上述闭项。`Hub` 中合并了许多短模块，保留了原模块名作为分隔注释。

一阶逻辑基础来自 [BMS-Well-Ordering-Lean](https://github.com/EgoFakeFantasy/BMS-Well-Ordering-Lean) 所收录的 YesMetaZFC 片段，见[版权说明](lean/Q5Bounds/Foundation/NOTICE)和[许可证](lean/Q5Bounds/Foundation/LICENSE)。3-huge 一侧采用 [laver-table-results 中的证明](https://github.com/hzyhhzy/laver-table-results/tree/87ce95c095c13f36979001b8568db7c0a72a6381/three-huge)。
