# 从两次反射到真类多个 2-superhuge 的见证界

[English](PROOF.md) · [主结论](README.zh-CN.md) · [Lean](lean/Combined.lean)

从 [SuperConclusion](lean/SuperConclusion.lean) 可直接核对数值下界。第 3 节在标准集合宇宙中识别公理，第 4 节解释有限图式如何处理带这一公理的短证明。两处用到的反射分别在不同环境中证明。

## 1. 为什么可以从一个更小的端点开始

所有运算都在有限表中进行。设 $A_m$ 有 $2^m$ 个元素，$\sigma_m(x)=\min(v_2(x),m)$，其中 $\sigma_m(0)=m$，并记 $J_a(t)=\sigma_m(a\ast 2^t)$。对 $d\le m$，投影给出

$$
d\le J_a(t) \quad\Longleftrightarrow\quad a\ast_{d}2^t=0.
$$

只要 $J_a(t)<m$，右边第一次失效的阶数就恰好是 $J_a(t)+1$。第 $a$ 行的周期是二的幂，所以这个阶数也恰是 $q_a(t+1)$。[`cross_action`](lean/CertEndpoints.lean) 还验证了该阶的周期恰为 $2^{t+1}$。这一步解释了表阶与作用下标相差一的原因。

令 $P=(13\ast 14)\ast 12$，$B=P\ast 7$，$\mu=J_7(2)$。由低阶同余与作用恒等式 $J_{a\ast b}(J_a(t))=J_a(J_b(t))$，在 $m\ge 9$ 时有

$$
\sigma_m(P)=2,\qquad J_P(2)=\mu,\qquad
J_P(\mu)=J_B(\mu)=J_{13}(J_{13}(2)).
$$

[`entrance` 和 `lower`](lean/Two/LowCap.lean) 证明上述等式，并利用 $6<\mu$ 和低于表阶时的严格单调性得到 $J_B(6)<J_{13}(J_{13}(2))$，前提是右边小于 $m$。[`fromFirstRow`](lean/Two/SmallGate.lean) 从首行周期至少为 32 推出

$$
J_B(6)<J_{13}(J_{13}(2))<J_{11}(4)<J_1(4)<m.
$$

[`A17.thirteen`](lean/Two/A17.lean) 认证 $13\ast_{17}4=2^{16}$。表间投影给出 $J_{13}(2)=\min(m,16)$。上式的严格性迫使这里取到 16，故中间项恰为 $J_{13}(16)$，见 [`thirteenChain`](lean/Two/SmallThreshold.lean)。首行下界的直接证明 [`q5_theory_bound`](lean/Q5Bounds.lean) 本身无需这个证书。

对于跨表变化的乘积 $B$，先用 [`word_projection`](lean/Two/SmallLiteral.lean) 逐层投影，得到 $w_d=B\ast_{d}64$。设 $i$ 为 $w_d$ 首次非零的阶。取 $m=q(5)$ 得出

$$
i=J_B(6)+1 < q_{13}(17)<q_{11}(5)<q(5).
$$

## 2. 一个统一的有限表阶足以处理所有短证明

[`Two.Funded c`](lean/Two/Endpoint.lean) 要求对所有 $n\le\mathrm{gridLimit}$ 及 $2\le s<n$，在同一张表 $A_c$ 中存在 [`Two.Diagram`](lean/Two/Diagram.lean) 所规定的数据。表阶 $c$ 在选择算术公式和证明以前就已固定。

图式包含递增网格 $z$、两个表元素 $Y,G$，以及

$$
0<v<q<w<\tau<r<z(0),\quad
J_Y(0)=q,\quad J_Y(v)=w,\quad J_Y(q)=\tau,\quad J_Y(w)=r.
$$

另有 $J_Y(r)=J_G(r)=z(0)$。在全部 $j<s$ 上，
$J_{G\ast Y}(z(j))=J_{G\ast G}(z(j))=J_G(z(j))<z(s)$。这些等式在同一个网格前段同时成立，使两个像点在后面的推导中都能保留。

1. [LowBase](lean/Two/LowBase.lean) 和 [LowCap](lean/Two/LowCap.lean) 从 $J_B(6)<m$ 与 $9\le m$ 提取 `Core`。更高的作用值允许等于表阶。
2. [SmallLine](lean/Two/SmallLine.lean)、[SmallScale](lean/Two/SmallScale.lean) 和 [SmallSeed](lean/Two/SmallSeed.lean) 构造长度为 $2^{2048}-1$ 的插值链。令 $r_0=J_B(2)+1$。变量 $\xi$ 就是 $J_B(2)$，在插值时保留 $r_0\le x_2$，因此长度预算可以直接用列 4 的首次非零阶。
3. [SmallRelay](lean/Two/SmallRelay.lean) 与 [SmallGrid](lean/Two/SmallGrid.lean) 完成两组等式，并用 [SmallProject](lean/Two/SmallProject.lean) 向下投影。取 `roof` 为 $c$，有 $r_0<c<J_B(6)$。这个 $c$ 与证明、矩阵和抽取网格的尺寸无关。
4. 只假设第 64 列的乘积在某个 $d$ 非零。把表升到 $m=d+9$，则 $J_B(6)<d$，可用前面的构造。[`scales_of_word`](lean/Two/Natural.lean) 把两列的投影和统一上界合并，得到 $r_0=d_4$ 和 $c+1<d$。取最小的 $d=d_{64}=i$ 即可。

### 为什么两种证明计量可以用同一个预算

取 $h=2^{2046}$，令 $L_0=\max(2^{257},f_{\varepsilon_0}(120))$。本节的实际预算是

$$
L(r_0)=\max\{L_0,r_0,\operatorname{level}_h(\max(h,r_0))\}.
$$

其中 `level` 是 [FiniteTypes](lean/Q5Bounds/Q5/Lower/FiniteTypes.lean) 定义的函数。[Cantor](lean/Q5Bounds/Q5/Lower/Cantor.lean)  证明了对角恒等式 $\operatorname{level}_h(h)=f_{\varepsilon_0}(h)$。由 [`mono_level`](lean/CertGrowth.lean)，$L(r_0)$ 同时覆盖 $r_0$ 和 $f_{\varepsilon_0}(h)$。不需要先比较这两个数。

[`Core.seedAt`](lean/Two/SmallSeed.lean) 取 $j=\operatorname{idx}(h+2)$，先证 $j+32\le 2^{2048}-1$，并由插值链的间距得 $h<x_{124}$。因为 $r_0\le x_2<x_{124}$，层级估计给出 $L(r_0)<x_j$。再跨两个位置得到 $2^{L(r_0)}\le x_{j+2}$，连同构造网格和解码的开销都不超过 $x_{j+18}$。

[逐行证明转树](lean/CertShared.lean) 的代价严格小于 $2^k$，其中 $k$ 是逐行证明的成本。有限图式已为这一层指数预留空间，故两种证明都能使用原预算 $L(r_0)$。见 [`both_of_bound` 与 `table_and_hierarchy`](lean/CertNatural.lean)。

## 3. 识别真类多个 2-superhuge 这一公理

[Two.Theory](lean/Two/Theory.lean) 中的二元关系 `hugeAt` 要求 $\kappa<\tau$ 都是不可数基数，且存在一个正规、精细、$\kappa$-完备的超滤，定义域为

$$
D_{\kappa,\tau}=\{s\subseteq\tau \mid
\exists\lambda\in s\ \exists e:\lambda\overset{\sim}{\longrightarrow}s
\text{ 严格递增且 }e(\kappa)=\lambda\}.
$$

这里的等式指定了递增枚举在 $\kappa$ 处的值，因而 $\operatorname{otp}(s\cap\lambda)=\kappa$。[AxiomReading](lean/AxiomReading.lean) 在任意隶属结构中读出实际编码的公理。[StandardMeasure](lean/StandardMeasure.lean) 在 `ZFSet` 的标准隶属结构中把编码还原为上述测度条件。

[`measure_iff`](lean/MeasurePresentation.lean) 用正规性把所选的 $\lambda\in s$ 在测度一集合上固定为 $\mu$，并证明 $\mu$ 是初始序数。所得等价条件是存在 $\kappa<\mu<\tau$ 和 $\mathcal P(\tau)$ 上的正规、精细、$\kappa$-完备超滤，几乎处处满足

$$
\operatorname{otp}(s\cap\mu)=\kappa,\qquad \operatorname{otp}(s)=\mu.
$$

### 3.1 为什么让第二像无界就够了

把满足上述两个等式的测度记作 $P(\kappa,\mu,\tau)$。[对象语言](lean/Two/Theory.lean) 写的是

$$
\forall\alpha\ \exists\kappa>\alpha\ \forall\beta\ \exists\tau>\beta\ \exists\mu\ P(\kappa,\mu,\tau).
$$

[`last_iff`](lean/SuperReading.lean) 核对了这条句子的真值。通常的 super 2-huge 条件把 $\tau>\beta$ 换成 $\mu>\beta$，显然蕴含原来的要求。反向需要保留同一个 $\kappa$。下面给出 Lean 采用的完整论证脉络。

对一个上界 $\theta$，定义

$$
R_\theta(a,b)\iff\exists y,t<\theta\ (b<y\ \land\ P(a,y,t)),
\qquad S_\theta(a)\iff\forall b<\theta\ R_\theta(a,b).
$$

这里 $P$ 在任意良序线上先表示一个局部条件，即位置 $a<y<t$，并且在 $t$ 的前段上有相应的超滤及两个序型等式。局部条件只提及这条前段的序关系。当 $a$ 为不可数初始序数时，正规性迫使 $y,t$ 也是初始序数。[`imageInitial`](lean/SuperDuo.lean) 的论证如下。若某个像段能单射到自己更短的前段，正规对角交就使该单射在几乎每个抽样上都把所选点送回所选点。由精细性可同时选入那个较短前段的端点。把单射沿枚举拉回，就把原初始序数单射到自己的真初段，矛盾。两方向的测度搬运以及序型核对见 [SuperView](lean/SuperView.lean)。

**反射引理。** 若 $P(\kappa,\mu,\tau)$，则对 $a,b<\mu$ 有

$$
R_\tau(a,b)\iff R_\mu(a,b),\qquad S_\tau(a)\iff S_\mu(a).
$$

1. 设 $U$ 为这份测度，$D_i$ 为第 $i$ 个所选集合，$\pi_i$ 把所选点送到它在 $D_i$ 中的秩。几乎处处有 $\pi_i[D_i]=\mu$、$\pi_i[D_i\cap\mu]=\kappa$。每个固定 $x<\kappa$ 满足 $\pi_i(x)=x$ 几乎处处，因为精细性和 $\kappa$-完备性允许把 $x$ 和所有更小点同时选入。见 [SuperRank](lean/SuperRank.lean)。
2. 对 $t<\tau$，$t$ 的各点借 $\pi_i$ 对应于局部前段 $\pi_i(t)$ 的超积。不同点由精细性分离。从局部前段任取一个变动点，先在抽样中取原像，再用正规性把原像固定为一个外部点。这说明该表示满射。见 [SuperLocal](lean/SuperLocal.lean)。
3. 传递“有一份测度”需要对函数和集合量化。[SuperTransfer](lean/SuperTransfer.lean) 证明一个一般的函数空间引理。若 $A,C$ 都已表示为相应的整个超积，且 $A$ 可正规抽样，则 $A\to C$ 也可以。对固定函数，用二元对角交保证每个抽样上所选自变量的像两两不同，再逐点指定函数值。反之，对变动的局部函数，在每个固定自变量处用 $C$ 的满射性选出一个外部值。若所构造的函数仍在正测度集合上与原函数不等，选取差异点，用 $A$ 的满射性将它固定，得到矛盾。
4. [SuperDuo](lean/SuperDuo.lean) 从同一份测度推出最后一段是正则强极限。因此 $t$、$\mathcal P(t)$、$\mathcal P(\mathcal P(t))$ 都可单射到 $\tau$ 中，正规抽样随单射拉回。[SuperData](lean/SuperData.lean) 与 [SuperWindow](lean/SuperWindow.lean) 显式传递序型、超滤、精细性、正规性和完备性。这样 $P$ 在所需局部高度上得以传递。
5. 对 $F=R$ 或 $S$，用同一组 $\pi_i$ 分别把 $\tau$ 降到 $\mu$、把 $\mu$ 降到 $\kappa$。先取小于 $\kappa$ 的固定参数，得到 $F_\mu\iff F_\kappa$。再取任意小于 $\mu$ 的参数，两次传递得到的参数相同且几乎处处小于 $\kappa$，故 $F_\tau\iff F_\mu$。这是 [`Ranks.bounce`](lean/SuperReflect.lean)。只传递这里列出的公式。

**同一第一像出现两次。** 设 $P(\kappa,\mu,\rho)$、$P(\kappa,\mu,\tau)$ 且 $\rho<\tau$。对每个 $b<\mu$，前一份测度见证 $R_\tau(\kappa,b)$。反射到 $\mu$，再对 $b$ 全称量化得到 $S_\mu(\kappa)$。把这条全称命题传回去，得到 $S_\tau(\kappa)$。因此任意 $\beta<\tau$ 都有 $\beta<\mu'<\tau'<\tau$ 且 $P(\kappa,\mu',\tau')$。见 [`Pair.repeatTarget`](lean/SuperTwo.lean)。

**从第二像无界到第一像无界。** 固定 $\beta$。对所有曾出现的 $\mu\le\beta$ 各选一个第二像 $\rho_\mu$。它们组成集合。取第二像 $\tau$ 超过 $\beta$ 和所有这些 $\rho_\mu$ 的上确界。若它的第一像已超过 $\beta$ 就完成了。否则第一像与某个 $\rho_\mu$ 的第一像相同，由上一段即可。全过程固定 $\kappa$。见 [`Last.first` 和 `first_iff_last`](lean/SuperTwo.lean)。

[`super_models_iff`](lean/SuperTwo.lean) 将上述结果接到六条固定公理、含任意参数的分离与收集以及选择公理。这里采用[第一像无界的约定](https://myria.math.aegean.gr/~ktsap/ultrahuge_cardinals.pdf#page=2)，形式化直接使用相应的测度定义。

### 3.2 从工作语言回到纯隶属语言

[CertMembershipTheory](lean/CertMembershipTheory.lean) 还在完全没有函数符号的语法中重新定义了这套公理和三条算术句。公理逐条映入工作语言，且每一条工作语言的公理都有原像。[CertMembershipCost](lean/CertMembershipCost.lean) 核对了全部逻辑公理、代入和推理规则。[CertMembershipLines](lean/CertMembershipLines.lean) 核对了允许免费引用旧行的版本。两种翻译都不增加费用。最后，[CertMembershipSemantics](lean/CertMembershipSemantics.lean) 证明去掉工作语言中未使用的一元函数符号后，公理与三个目标句的真值不变。

## 4. 双步像如何进入有界反射

[`cardinal_axiom_cost`](lean/SuperConclusion.lean) 在内核中直接核对了两条公理的句长。按纯隶属演算计量，存在一个 2-huge 的公理长 12,478，真类多个 2-superhuge 的公理长 12,644，净增 166。这个差值只比较公理本身。两种理论使用该公理的推导可以很不同。

下界沿用 Goucher 的有限反射方法。关键修改是在构造和送回测度时保留中间像。

- [`twoStep`](lean/Two/Pair.lean) 在纯集合论语言中用一个存在量词定义二次作用。[图公式](lean/Hub/GraphNameSet.lean) 和 [`withSaddle`](lean/Q5Bounds/Q5/Lower/Frontend/ForcingSaddle.lean) 使内部关系 $E$ 同时提供 $E\kappa=\lambda$、$Ez=Y$、$E\lambda=\tau$、$Eu=v$、$Ea=b$。推导用到 $\kappa<z<\lambda<Y<\tau$ 和 $\lambda<u<\tau<a<v<b$，无需比较 $Y$ 和 $u$。
- [主条件的四步传递](lean/Hub/CodeSiteWalkNext.lean) 从空条件开始，依次经过 $(\kappa,\lambda)$、$(z,Y)$、$(\lambda,\tau)$、$(u,v)$、$(a,b)$。每一步都要在内部证明新的条件有效。`Five.Mixing.assemble` 给出最后两个检验。
- [中间像的名字](lean/Hub/CodeSiteRankCollection.lean) 和 [带指定点的枚举](lean/Hub/CodeSiteMeasureRegressionRows.lean) 使目标中的种子具有序型 $\tau$，包含 $\tau$，且其枚举把 $\lambda$ 送到 $\tau$。这就是对象公理要求的额外等式。
- [`conclusion_exact`](lean/Hub/CodeForcedFinish.lean) 的等式右边恰为 `Two.unbounded` 的相对化。记 `big` 为前述二元关系。给定内部推导中的 $k<l$ 和 $\operatorname{big}(k,l)$，对任意 $b<k$，先在 $l$ 以下用 $k$ 作见证，沿 `first` 反射得到 $b<a<k$ 且 $\operatorname{big}(a,k)$。固定这个 $a$，对每个 $g<k$ 再沿 `next` 反射，得到 $g<t<k$ 且 $\operatorname{big}(a,t)$。最后用 `down` 把关系传入指定秩段，见 [`Ready.source`、`Ready.target` 和 `ordinary`](lean/Hub/CodeSetNumeral.lean)。`first` 与 `next` 是这一段推导的输入，完整的内部反射证明要逐项提供它们。
- [`scanTables`](lean/Hub/CodeSiteNumericQuantMeaningChildren.lean) 完成数值解码。[`bounded_reflection`](lean/Q5Bounds/Q5/Lower.lean) 把图公式、解码和强迫推导合并成一份固定推导，两个费用参数均为 $2^{256}+101$。加入五个单位后仍不超过 $2^{257}$。

[`positiveBudget`](lean/Two/Endpoint.lean) 将内部推导交给有限表解释，从每个合格证明取出标准见证。设 $M=2^{L(r_0)}$，其中 $L$ 见第 2 节。关键接口为

```lean
theorem witness_budget {m B : Nat} (h : Two.Pays m B) (rise : allowance ≤ B) :
    WitnessBound ZFCsuperTwo m B
```

取 $m=c$ 和 $B=M$。[`WitnessBound`](lean/Q5Bounds/Q5/Lower/Request.lean) 量化于所有有界算术矩阵及长度至多 $M$ 的 Hilbert 树证明，给出小于 $c$ 的标准自然数见证。预算中 $2^{257}$ 一项足以支付固定推导费用。

## 5. 从见证界到不能有短证明

[CertFinite](lean/CertFinite.lean) 用哥德尔 $\beta$ 函数读表。[CertCheck](lean/CertCheck.lean) 检验表的大小、后继规则与左自分配律。[CertCases](lean/CertCases.lean) 给出三个具体矩阵，并证明每个成功的外层见证 $n$ 都能产生一个满足目标的阶 $d\le n$，反过来每张合格的表也都能编码。

若 $i=d_{64}$ 存在，成本至多 $L(d_4)$ 的乘积句证明给出 $n<c<i$ 和 $d\le n$ 使 $w_d\ne0$，与 $i$ 的最小性矛盾。第 13 行和首行的成功见证同样给出一个 $d\le n$。若该行事件发生，由第 1 节的有序关系可知 $i<d$，亦矛盾。

[`at_column64`](lean/SuperConclusion.lean) 将这三个障碍同时从乘积事件推出。如果只假设外部宇宙中有真类多个 2-superhuge，则 [`three_in_sets`](lean/SuperConclusion.lean) 先由可靠性把给定的证明变成对应的真实事件，再推出乘积事件。另一方面，一个 3-huge 基数由 [`three_huge_q5`](lean/ThreeHuge.lean) 直接保证首行事件发生。[`super_two_and_three_huge`](lean/Combined.lean) 走这条有限表路线，并单独陈述公理的语义等价。
