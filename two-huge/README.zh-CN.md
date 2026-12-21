# Laver 表的 2-huge 下界与 3-huge 存在性定理

[English](README.md) · [Lean 总入口](lean/Combined.lean) · [证明导读](PROOF.zh-CN.md) · [核验记录](VERIFICATION.md)

令 $T=\mathrm{ZFC}+\text{存在一个 2-huge 基数}$。考虑形如 $\exists n\,\delta(n)$ 的算术句，其中 $\delta$ 只含有界量词。对每个在 $T$ 中有长度至多 $L$ 的证明的此类句子，取其最小自然数见证，再对这些最小见证取最大值，记作 $W_T(L)$。空集的值取零。

**若某张普通二进制 Laver 表的首行周期达到 32，则**

$$
W_T(d_4)<d_{64}-1<d_{64}<q_{13}(17)<q_{11}(5)<q(5).
$$

这里的证明长度预算直接取自有限表本身。写 $B_d=((13\ast_d14)\ast_d12)\ast_d7$，$d_j$ 为 $B_d\ast_d j$ 首次非零的阶。下文的 $i$ 就是 $d_{64}$。证明树和逐行证明都可用同一个预算 $d_4$，本节取两个最大值中较大的一个作为 $W_T$。符合预算的每条句子均有标准自然数见证。**一个 3-huge 基数足以保证这些有限表端点存在。**

[`table_only`、`table_barrier` 和 `high_barrier`](lean/CertNatural.lean) 给出表内预算、三个具体闭句的短证障碍和首行闭句的数值下界。事实上，`table_and_hierarchy` 同时允许 $d_4$ 与 $f_{\varepsilon_0}(2^{2046})$ 两个预算，无需比较它们的大小。`proof_to_table` 还证明，若 $q(5)$ 存在且首行闭句有一个成本为 $k$ 的证明，则 $B_{k-1}\ast_{k-1}4\ne0$。

[旧预算的完整不等式](lean/Combined.lean) 见 `pure_ordered_crossings`。两种成本下的最大值都小于同一个 $c<i-1$。3-huge 存在性定理见 [ThreeHuge](lean/ThreeHuge.lean)。[CombinedBase](lean/CombinedBase.lean) 核对了两套 Laver 表定义的对应。

## 下界实际落在哪里

普通二进制 Laver 表 $A_d$ 有 $2^d$ 个元素，用零表示末元素。$q_a(k)$ 是第 $a$ 行的周期首次达到 $2^k$ 的表阶 $d$，$q(5)=q_1(5)$。$i$ 是下式第一次取非零值的表阶，所有乘法都在同一张表中计算。

$$
w_d=\bigl(\bigl((13 \ast_d 14) \ast_d 12\bigr) \ast_d 7\bigr) \ast_d 64.
$$

[纯语言定理](lean/CertNatural.lean) `Membership.table_and_hierarchy` 和[工作语言定理](lean/Two/SmallResult.lean) `entry_twohuge` 甚至只要求某个 $d$ 满足 $w_d\ne0$。它给出一个与具体证明无关的 $c$，使得 $W_T(f_{\varepsilon_0}(120))<c<d-1$，而且每个符合长度限制的证明都能得到小于 $c$ 的标准见证。只假设第 13 行周期达到 $2^{17}$ 也可以单独启动证明，见 `q13_17_bound`。

在 $A_{q(5)}$ 中记 $J_a(t)$ 为 $a\ast 2^t$ 的二进赋值，零的赋值截在表阶。相应的端点是

$$
i-1=J_{((13\ast 14)\ast 12)\ast 7}(6),\quad
q_{13}(17)-1=J_{13}(16),\quad
q_{11}(5)-1=J_{11}(4),\quad
q(5)-1=J_1(4).
$$

[表阶与作用下标的换算](lean/CertEndpoints.lean) 见 `first_actions`。[小表证书](lean/Two/A17.lean) 单独在内核中验证 $13\ast_{17}4=65536$，用于把第 13 行接到首行。

## 短证明究竟有多短

[三条具体算术公式](lean/CertCases.lean) 分别表示首行周期达到 32、第 13 行周期达到 $2^{17}$、以及 $w_d$ 非零。它们用有界量词检验有限表证书。每个证书都给出一个不超过证书外层见证的表阶，每张满足目标的表也都能编码成证书。[集合论语义](lean/StandardTranslation.lean) 再验证翻译后的三个闭句与三个有限表事件逐一等价。
下面另列三个事件各自单独成立时的保守下界。

| 计量方式 | 对每个已发生的事件，$T$ 中相应公式的证明成本 |
| --- | --- |
| [Hilbert 证明树](lean/Q5Bounds/Q5/Lower/Request.lean) | $>f_{\varepsilon_0}(120)$ |
| [允许任意复用旧行的逐行证明](lean/CertShared.lean) | $>f_{\varepsilon_0}(119)>2\uparrow\uparrow10$ |

[层级约定](lean/Q5Bounds/Q5/Lower/Cantor.lean) 为 $f_0(n)=n+1$，后继层迭代 $n+1$ 次，$\omega[n]=n+1$，$\varepsilon_0[0]=1$，$\varepsilon_0[n+1]=\omega^{\varepsilon_0[n]}$。

逐行版本每行只付一次费用，引用以前的行免费。成本 $k$ 的逐行证明可以展开为成本严格小于 $2^k$ 的证明树。[层级估计](lean/CertGrowth.lean) 证明了 $2^{f_{\varepsilon_0}(x)}\le f_{\varepsilon_0}(x+1)$，其中 $x\ge2$。三条闭句本身按完全展开后的集合论语法计都[短于 $2^{64}$ 个符号](lean/CertCosts.lean)。

证明所用的工作语言 $T^+$ 允许在推导中使用一个没有公理的一元函数符号，公理与结论都只用隶属和等号。对工作语言，记逐行证明对应的最大最小见证为 $W_{T^+}^{\mathrm{line}}$。[CertMaxima](lean/CertMaxima.lean) 与 `maxima_at_word` 还验证了两个方向的转换和下列不等式。三个最大值均在加入零后取到。

$$
W_{T^+}(f_{\varepsilon_0}(119))\le W_{T^+}^{\mathrm{line}}(f_{\varepsilon_0}(119))\le W_{T^+}(f_{\varepsilon_0}(120))<i-1.
$$

每个节点或每一行都计入上下文的长度、规则、完整结论和指定的代入数据。变量采用一元 de Bruijn 下标。数值界适用于这里明确给出的演算、句子和成本。该结论允许更长的证明，因而不蕴含在 $T$ 中不可证。

[纯语言结论](lean/CertMembershipResult.lean) 有两种使用方式。相应的工作语言版本见 [CertResults](lean/CertResults.lean)。

- `Membership.first`、`Membership.thirteen`、`Membership.closed_word` 分别只假设对应的有限表事件发生。
- `Membership.no_short_proofs` 仅在外部假设存在一个 2-huge 基数。若给出所计量的证明，可靠性就先推出对应的有限表事件发生，因而无需单独假设 $q(5)$ 存在。

## 如何核对理论

- [纯语言](lean/CertMembership.lean) 的函数符号类型为 `Empty`。它的[公理集](lean/CertMembershipTheory.lean) `Theory2` 逐条列出六条固定公理、分离与收集模式、选择以及 2-huge。定理 `theory_image` 证明工作语言的公理集恰为它的像。[证明树](lean/CertMembershipCost.lean)与[逐行证明](lean/CertMembershipLines.lean)的翻译精确保留费用。[语义核验](lean/CertMembershipSemantics.lean)中的 `theory_in_sets` 证明标准集合宇宙满足这套公理当且仅当该宇宙中存在 2-huge。合并结论见 `three_huge_pure`。
- [Two.Theory](lean/Two/Theory.lean) 给出实际的对象语言公理。它以 $\kappa<\tau$ 和一个正规、精细、$\kappa$-完备的超滤为参数。$\kappa,\tau$ 都是不可数基数。超滤的定义域由满足以下条件的 $s\subseteq\tau$ 构成。存在 $\lambda\in s$ 和递增双射 $e:\lambda\to s$，且 $e(\kappa)=\lambda$。
- [StandardMeasure](lean/StandardMeasure.lean) 与 [MeasurePresentation](lean/MeasurePresentation.lean) 在 Lean 的集合宇宙中证明这条句子等价于通常的两个序型条件。存在 $\kappa<\mu<\tau$，使得一个定义在 $\mathcal P(\tau)$ 上的正规、精细、$\kappa$-完备超滤集中在 $\operatorname{otp}(s\cap\mu)=\kappa$ 和 $\operatorname{otp}(s)=\mu$ 上。
- [StandardSchemes](lean/StandardSchemes.lean) 检查六条固定 ZF 公理、带任意参数的分离和收集模式以及选择公理。[StandardLogic](lean/StandardLogic.lean) 检查实际 Hilbert 演算的可靠性。[StandardProjection](lean/StandardProjection.lean) 把 3-huge 测度投影到 2-huge 测度。
- [反射推导](lean/Q5Bounds/Q5/Lower.lean) 中的 `bounded_reflection` 是固定的有界成本证明。`witness_limit_of_funded` 把它同[有限表图式](lean/Two/Endpoint.lean)连接起来。`pure_ordered_crossings` 与 `ordered_crossings` 都只使用有限表前提。外部大基数假设用于 [Combined](lean/Combined.lean) 中的存在性和标准模型结论。

## 来源

证明沿用并修改了 [Adam P. Goucher 的 q5_bounds](https://github.com/apgoucher/q5_bounds/tree/4997b0cf25f2ae8cf2633c07cab80b379aacd09c) 中的 Hilbert 编码、内部反射、强迫与有限表计算。原项目的目标理论是 ZFC 加真类多个 1-superhuge 基数。这里重新构造了双步像及其强迫证明，并把有限表入口往下压到了上述闭项。`Hub` 中合并了许多短模块，保留了原模块名作为分隔注释。

一阶逻辑基础来自 [BMS-Well-Ordering-Lean](https://github.com/EgoFakeFantasy/BMS-Well-Ordering-Lean) 所收录的 YesMetaZFC 片段，见[版权说明](lean/Q5Bounds/Foundation/NOTICE)和[许可证](lean/Q5Bounds/Foundation/LICENSE)。3-huge 一侧采用 [laver-table-results 中的证明](https://github.com/hzyhhzy/laver-table-results/tree/87ce95c095c13f36979001b8568db7c0a72a6381/three-huge)。
