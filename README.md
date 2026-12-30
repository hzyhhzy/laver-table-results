# [Laver Table Results](https://github.com/hzyhhzy/laver-table-results) · [中文版](README.zh-CN.md)

GPT Astra obtained most of the results in this repository. The lower-bound arguments draw on the Basic Laver Pattern (BLP) construction that `@test_alpha0` introduced in [*Notes on Laver Tables*](https://arxiv.org/abs/2501.06733).

## Results at a glance

- **Offset Laver Scan (OLS) and Branching Laver Table Yarn (BLTY) lie between I1 and I0 in totality strength.** Totality of OLS or of BLTY at mark 1 implies uniform $\Sigma^0_1$ reflection for $\mathsf{ZFC}+I1$. Under I0 there is a transitive model of $\mathsf{ZFC}+I1$ in which OLS and BLTY at every finite mark are total. [Programs and paper proofs](blty/README.md)

- **$\mathrm{LTY}_1 > \mathrm{PTO}(\mathrm{ZFC}+I3)$**, assuming the first-order trace scheme is sound for primitive recursive well-orders. **Paper proof by [Zhiqiu Cao (曹知秋)](https://github.com/ZhiqiuCao). Lean 4 formalization by Zhiqiu Cao and [hzyhhzy](https://github.com/hzyhhzy).** [Statement and verification](lty-i3/README.md) · [Main theorems](lty-i3/bridge/YarnBridge/Conclusion.lean)

- **An almost 3-huge cardinal suffices for $q(8)$ to exist.** If $s=q(5)$ exists, then $q(6)=2s-1$, $q(7)=4s-3$ and $q(8)=8s-7$. [Three doublings and Lean audit](three-huge-boundary/doubling/README.md) · [Strict cardinal comparison](three-huge-boundary/DESCENT.md)

- **Even 3-huge faces a proof-length barrier at $q(9)$.** Assume a 3-huge cardinal exists or a first row attains period 512. In the specified calculus for ZFC plus a 3-huge cardinal, every proof that $q(k)$ exists for any fixed $k\ge9$ exceeds the budgets below. [Proof and Lean formalization](three-huge-boundary/README.md)

- **If $q(5)$ exists, even ZFC plus a proper class of super-2-huge cardinals has no short proof of its existence.** Every proof in the specified calculus costs more than $f_{\varepsilon_0}(2^{2046})$. [Witness bound and Lean proof](two-superhuge/README.md)

- **Lower bounds in Laver tables**

  - Under I3, writing $J_{13}(\gamma_{16})=\gamma_N$, we have $q(5)>N>F_{\varepsilon_{\lim(\mathrm{BMS})+1}}(6)$. [BMS tower and endpoint comparisons](endpoints/README.md)
  - Under I3, the 25-row BLP $P_{25}$ is realized below $J_{13}(\gamma_{16})$, giving $q(5)>2^{f(P_{25},8)}$. [25-row BLP proof](laver_table_lower_bounds/lower_endpoints/blp.md)
  - Whenever row 11, column 16 is nonzero, its 2-adic valuation exceeds $F_{\lim(\mathrm{BMS})+1}(120)$. [Finite-table theorem in Lean](laver_table_lower_bounds/lower_endpoint_lean/README.md)
  - Under I3, the first order at which row 17 has period 16 satisfies $q(17,4)>q(q(q(5)))$. [Lean theorem](period-thresholds/row-17/Row17.lean#L251) · [Bounds for periods 16 and 32](period-thresholds/row-17/proof.md)

- **Zermelo set theory cannot prove that the first-row periods of Laver tables are unbounded**, even with all true $\Pi^0_1$ sentences of arithmetic. [Proof and Lean formalization](zermelo/README.md)

- **Exact values in Laver tables**

  - Under I3, $J_{11}(\gamma_3)=\gamma_{2^{2048}}$. [Exact value and proof](exact-values/j11-gamma3/README.md)

- **Busy Beaver bounds under I3.** $BB(s,k)$ is the maximum halting time for $s$ states and $k$ symbols. For two symbols we write $BB(s)$. Here $\mathrm{idx}(\gamma_i)=i$ and $C=\varepsilon_{\lim(\mathrm{BMS})+1}$. [Machines and proofs](busy-beaver/README.md)

  - **$BB(37)>q^{\circ q(5)}(5)$**. The stronger bound iterates $q$ more than $q(5)$ times starting from 5. [37-state machine and stronger bound](busy-beaver/critical-sequence-iterates/bb37/README.md) · [Transition table](busy-beaver/critical-sequence-iterates/bb37/transitions.txt)
  - $`BB(34)>\#\{i\in\omega\mid\gamma_i\le\kappa_{128}\}=q^{\circ125}(5)`$ [34-state entry](busy-beaver/critical-sequence-iterates/bb34/README.md) · [Transition table](busy-beaver/critical-sequence-iterates/bb34/transitions.txt)
  - $BB(34+n)>q^{\circ(2^{7+n}-3)}(5)$ for every integer $n\ge0$. [Family and proof](busy-beaver/critical-sequence-iterates/family/README.md) · [Table generator](busy-beaver/critical-sequence-iterates/family/generate.py)
  - $`BB(30)>\#\{i\in\omega\mid\gamma_i\le\kappa_{32}\}=q^{\circ29}(5)`$ [30-state table](busy-beaver/critical-sequence-iterates/markerless/R33-30.txt) · [Proof](busy-beaver/critical-sequence-iterates/markerless/README.md)
  - $`BB(29)>\#\{i\in\omega\mid\gamma_i\le\kappa_{16}\}=q^{\circ13}(5)`$ [29-state table](busy-beaver/critical-sequence-iterates/markerless/R17-29.txt) · [Proof](busy-beaver/critical-sequence-iterates/markerless/README.md)
  - $`BB(27)>\#\{i\in\omega\mid\gamma_i\le\kappa_{8}\}=q^{\circ5}(5)`$ [27-state table](busy-beaver/critical-sequence-iterates/markerless/R9-27.txt) · [Proof](busy-beaver/critical-sequence-iterates/markerless/README.md)
  - $BB(26)>q(17,5)=1+\mathrm{idx}(J_{17}(\gamma_4))\in\bigl(q^{\circ3}(16),q^{\circ3}(257)\bigr)$
  - $BB(25)>q(6,3)>\mathrm{idx}(J_6(\gamma_2))>F_C(6)$
  - $BB(15,3)>q(5)>F_C(6)$
  - $BB(10,4)>q(5)>F_C(6)$

- **IBLP at $D=I[0][3][0]$.** Lean proves that the standard patterns through $D$ form a well-order without assuming large cardinals. A separate paper identifies the order type strictly below $D$ with the proof-theoretic ordinal of $Z_3$. [Paper and Lean proofs](iblp/030/README.md) · [IBLP research guide](iblp/README.md)

## At what order does the first row reach period 32?

Write $q_a(k)$ for the first order at which row $a$ of a classical binary Laver table has period $2^k$. The table of order $d$ has $2^d$ elements, and $q(5)=q_1(5)$.

**The super-2-huge lower bound.** Let $T$ be ZFC plus a proper class of super-2-huge cardinals. For each arithmetic sentence $\exists n\,\delta(n)$ with bounded $\delta$ and a $T$-proof of cost at most $L$, take its least witness. Write $W_T(L)$ for the maximum of these witnesses and zero. If $q(5)$ exists, then

$$
\max\{W_T(d_4),W_T(f_{\varepsilon_0}(2^{2046}))\}
<d_{64}-1<d_{64}<q_{13}(17)<q_{11}(5)<q(5).
$$

Both $d_4$ and $d_{64}$ come from the same row. Put $B_d=((13\ast_d14)\ast_d12)\ast_d7$ and let $d_j$ be the first order $d$ with $B_d\ast_d j\ne0$. Any $T$-proof of the encoded period-32 assertion must cost more than **both** $d_4$ and $f_{\varepsilon_0}(2^{2046})$. Lean verifies this for proof trees and for proofs with reusable lines. [Definitions](two-superhuge/README.md) · [Proof](two-superhuge/PROOF.md) · [Lean theorems](two-superhuge/lean/SuperConclusion.lean) · [Verification](two-superhuge/VERIFICATION.md) · [Earlier result for one 2-huge cardinal](two-huge/README.md)

**The step from period 256 to period 512.** An almost 3-huge cardinal gives a coherent tower of measures and hence a finite table with $A_m(1,16)\ne0$. This gives $q(5)$. The [AstraDoubling proof on Discord](https://discord.com/channels/960643023006490684/1587253080695509295/1587940418195038420) then gives three exact doublings of $q(k)-1$, up to $k=8$. Below every 3-huge cardinal there are unboundedly many almost 3-huge cardinals. [Tower proof](three-huge-boundary/ALMOST.md) · [Reflection](three-huge-boundary/DESCENT.md) · [Earlier full-measure proof](three-huge/README.md)

Assume a 3-huge cardinal exists or a first row attains period 512. In ZFC plus a 3-huge cardinal, the designated sentence asserting the existence of $q(9)$ requires proof-tree cost greater than $f_{\varepsilon_0}(120)$ or written cost greater than $f_{\varepsilon_0}(119)>2\uparrow\uparrow10$ when earlier lines can be reused. This bound permits longer proofs. The positive result for $q(8)$ does not estimate its proof length in this calculus. [Proof lengths](three-huge-boundary/NINE.md) · [Joint Lean theorem](three-huge-boundary/doubling/EightNine.lean) · [Verification](three-huge-boundary/doubling/README.md)

## Zermelo set theory cannot prove that first-row periods are unbounded

Let $p_m$ be the least positive period of row 1 in the classical Laver table of size $2^m$. Even after adding all true $\Pi^0_1$ sentences of arithmetic, we have

$$
\boxed{Z+\mathrm{Th}_{\Pi^0_1}(\mathbb N)\nvdash\forall x\,\exists m\;(p_m>x).}
$$

Here $Z$ is Zermelo set theory with full Separation. In order of [consistency strength](zermelo/README.md#theory), $Z>Z_\omega>Z_2$.

The proof constructs a model in which **one positive period works for every first row**. It uses finite Laver tables to control the model’s arithmetic and well-founded graphs to interpret sets, including power sets. The proof requires neither I3 nor a comparison with BMS. [Proof guide](zermelo/README.md) · [Lean theorems](zermelo/lean/ZConclusion.lean) · [Kernel replay](zermelo/lean/verification.txt)

## BMS gives an extremely loose lower bound for $q(5)$. Long before the first row reaches period 32, $J_{13}(\gamma_{16})$ already supports growth far beyond BMS.

Here $F$ denotes the FGH (fast-growing hierarchy) and $\lim(\mathrm{BMS})$ is the limit of BMS (Bashicu matrix system). Enumerate the generated critical points in increasing order as $\gamma_0,\gamma_1,\ldots$ and write $J_a$ for the $a$-th left power of $j$. Put $J_{13}(\gamma_{16})=\gamma_N$. In ZFC + I3,

$$
\boxed{\displaystyle q(5)>N>F_C(6),\qquad C=\varepsilon_{\lim(\mathrm{BMS})+1}.}
$$

Since $\varepsilon_{\lim(\mathrm{BMS})}=\lim(\mathrm{BMS})$, $C$ is the first epsilon number above the BMS limit. The function $F_C$ uses the fundamental sequences of the tower proof. The endpoint realizing this bound lies lower still, at $b(\gamma_3)$ where $b=(J_{11}(J_3))(J_7)$. [FGH bound](laver_table_lower_bounds/lower_endpoints/bms.md)

Let $\kappa_i$ be the critical sequence of $j$, with **$\kappa_2=\gamma_2$ and $\kappa_3=\gamma_4$**. Starting at the critical point for $q(5)$ gives the chain

$$
\begin{aligned}
\gamma_{q(5)-1}=\kappa_4
 &>J_5(\kappa_2)>J_7(\gamma_{256})>J_7(\kappa_3)\\
 &>J_9(\kappa_3)>J_{11}\bigl(J_{11}(\kappa_3)\bigr)>J_{10}(\kappa_3)\\
 &>J_{11}(\kappa_3)>J_{13}(\gamma_{16})\\
 &>b(\kappa_3)>b(\gamma_3)>\gamma_{F_C(6)} .
\end{aligned}
$$

The full chain with its FGH bound is a paper result in ZFC + I3. Several comparisons in its upper part also have finite-table Lean proofs. [Proof of the smaller endpoints](laver_table_lower_bounds/lower_endpoints/endpoints.md) · [Bound at the last endpoint](laver_table_lower_bounds/lower_endpoints/bms.md)

### The BLP lower bound

Put $e=b(j)$. Below $b(\gamma_3)$ there is a second chain of realized basic Laver patterns.

$$
\begin{aligned}
b(\gamma_3)
 &>\underbrace{b(\kappa_2)}_{25\text{ rows}}
  >\underbrace{e(\gamma_{1024})}_{7\text{ rows}}
  >\underbrace{e(\gamma_{513})}_{4\text{ rows}}\\
 &>\underbrace{e(\gamma_{512})}_{3\text{ rows}}
  >J_{11}(\gamma_3)=\gamma_{2^{2048}} .
\end{aligned}
$$

The index of the 25-row endpoint is at least $2^{f(P_{25},8)}$ for the ordinary BLP recursion, including completion. We conjecture that completion can make BLP grow far faster than BMS. Comparing these numerical bounds requires an estimate of how much the new rows contribute through later copies and modifications. [25-row BLP proof](laver_table_lower_bounds/lower_endpoints/blp.md) · [Smaller patterns](endpoints/lower-blp-points.md)

## An exact value in row 11, column 8

Under I3, $\displaystyle J_{11}(\gamma_3)=\gamma_{2^{2048}}$. Writing $11_{2.5}$ for this point's index gives $11_{2.5}=2^{2048}$. With the residue convention modulo $2^m$, **row 11, column 8 first becomes nonzero at order $2^{2048}+1$**. The equality has been verified in Lean. [Paper proof](exact-values/j11-gamma3/proof.md) · [Lean theorem](exact-values/j11-gamma3/lean/RankSteelEndpoint.lean)

## Related results

- **Row 11, column 16.** If this entry is nonzero at order $m$, then $F_{\lim(\mathrm{BMS})+1}(120)<v_2(A_m(11,16))<m$. [Finite-table Lean theorem](laver_table_lower_bounds/lower_endpoint_lean/README.md)
- **Larger inputs and supporting lemmas.** The paper proofs also cover large inputs at level $\lim(\mathrm{BMS})+\omega+1$ and lower bounds on the number of fixed-index BMS expansions. [Dynamic BMS proof](laver_table_lower_bounds/02-bms-feedback.md) · [Fixed-index lemma](laver_table_lower_bounds/common/bms-fixed-index.md)

The lower-bound papers and original Lean projects come from one revision of the ordinal-notations repository. This repository contains English and Chinese editions of the papers, the smaller-endpoint PDFs and the supporting notes. [Collection index](laver_table_lower_bounds/README.md) · [Smaller-endpoint PDFs](laver_table_lower_bounds/lower_endpoints/README.md) · [Source revision](https://github.com/hzyhhzy/column-ordinal-notations-hzy/tree/dd652aea4ac52d901b22eeff83b4196f9e5f6312/laver_table_lower_bounds)
