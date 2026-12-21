# From a five-factor product to the 2-huge witness bound

[中文](PROOF.zh-CN.md) · [Main results](README.md) · [Lean](lean/Combined.lean)

This guide follows the dependencies of the formal proof. Start with [`pure_ordered_crossings` / `ordered_crossings`](lean/Combined.lean) and [`entry_twohuge`](lean/Two/SmallResult.lean) for the statements. Section 3 explains the link between the object theory and ordinary set theory.

## 1. Finding a smaller starting point

The arithmetic takes place in finite tables. Let $A_m$ have $2^m$ elements. Put $\sigma_m(x)=\min(v_2(x),m)$ with $\sigma_m(0)=m$, and write $J_a(t)=\sigma_m(a\ast 2^t)$. For $d\le m$, projection gives

$$
d\le J_a(t) \quad\Longleftrightarrow\quad a\ast_{d}2^t=0.
$$

If $J_a(t)<m$, the first failure on the right is at order $J_a(t)+1$. Row periods are powers of two, so this is precisely $q_a(t+1)$. [`cross_action`](lean/CertEndpoints.lean) also proves that the period there is exactly $2^{t+1}$. This accounts for the shift by one between the action coordinate and the table order.

Write $P=(13\ast 14)\ast 12$, $B=P\ast 7$ and $\mu=J_7(2)$. Low congruences and the action identity $J_{a\ast b}(J_a(t))=J_a(J_b(t))$ give, for $m\ge9$,

$$
\sigma_m(P)=2,\qquad J_P(2)=\mu,\qquad
J_P(\mu)=J_B(\mu)=J_{13}(J_{13}(2)).
$$

[`entrance` and `lower`](lean/Two/LowCap.lean) prove these identities and use $6<\mu$ and strict monotonicity below the cap to infer $J_B(6)<J_{13}(J_{13}(2))$ whenever the right side is below $m$. [`fromFirstRow`](lean/Two/SmallGate.lean) derives the following chain from a first-row period of at least 32.

$$
J_B(6)<J_{13}(J_{13}(2))<J_{11}(4)<J_1(4)<m.
$$

[`A17.thirteen`](lean/Two/A17.lean) certifies $13\ast_{17}4=2^{16}$. Projection gives $J_{13}(2)=\min(m,16)$. The strict inequalities force the minimum to be 16, giving $J_{13}(16)$ as the middle term. See [`thirteenChain`](lean/Two/SmallThreshold.lean). The direct first-row theorem [`q5_theory_bound`](lean/Q5Bounds.lean) works independently of this certificate.

The left operand $B$ also varies with the table. [`word_projection`](lean/Two/SmallLiteral.lean) projects each of its products, yielding $w_d=B\ast_{d}64$. Let $i$ be the first nonzero order of the word. Taking $m=q(5)$ gives

$$
i=J_B(6)+1 < q_{13}(17)<q_{11}(5)<q(5).
$$

## 2. A single order for every short proof

[`Two.Funded c`](lean/Two/Endpoint.lean) requires a [`Two.Diagram`](lean/Two/Diagram.lean) in $A_c$ for every $n\le\mathrm{gridLimit}$ and $2\le s<n$. The order $c$ is fixed before the formula and proof are chosen.

The diagram has a strictly increasing grid $z$, two table elements $Y,G$, and data satisfying

$$
0<v<q<w<\tau<r<z(0),\quad
J_Y(0)=q,\quad J_Y(v)=w,\quad J_Y(q)=\tau,\quad J_Y(w)=r.
$$

It also has $J_Y(r)=J_G(r)=z(0)$. For every $j<s$,
$J_{G\ast Y}(z(j))=J_{G\ast G}(z(j))=J_G(z(j))<z(s)$. The two agreements on one common grid prefix keep both image coordinates available in the reflection argument.

1. [LowBase](lean/Two/LowBase.lean) and [LowCap](lean/Two/LowCap.lean) extract `Core` from $J_B(6)<m$ and $9\le m$. Higher action values may reach the cap.
2. [SmallLine](lean/Two/SmallLine.lean), [SmallScale](lean/Two/SmallScale.lean) and [SmallSeed](lean/Two/SmallSeed.lean) provide an interpolation chain of length $2^{2048}-1$. Write $r_0=J_B(2)+1$. The coordinate $\xi$ is $J_B(2)$ and the interpolation keeps $r_0\le x_2$. This makes the first nonzero order for column 4 available as a proof budget.
3. [SmallRelay](lean/Two/SmallRelay.lean) and [SmallGrid](lean/Two/SmallGrid.lean) establish the agreements. [SmallProject](lean/Two/SmallProject.lean) projects the diagram down. The value `roof` gives a common $c$ with $r_0<c<J_B(6)$, independent of the proof, the arithmetic matrix and the grid size.
4. Now assume only that the word ending in column 64 is nonzero at order $d$. Lift to $m=d+9$. Then $J_B(6)<d$, so the construction applies. [`scales_of_word`](lean/Two/Natural.lean) combines the projections for the two columns with the common cutoff to obtain $r_0=d_4$ and $c+1<d$. Take the least $d=d_{64}=i$.

### Why the proof budgets agree for both conventions

Put $h=2^{2046}$ and $L_0=\max(2^{257},f_{\varepsilon_0}(120))$. The actual budget is

$$
L(r_0)=\max\{L_0,r_0,\operatorname{level}_h(\max(h,r_0))\}.
$$

Here `level` is defined in [FiniteTypes](lean/Q5Bounds/Q5/Lower/FiniteTypes.lean). [Cantor](lean/Q5Bounds/Q5/Lower/Cantor.lean) proves $\operatorname{level}_h(h)=f_{\varepsilon_0}(h)$. By [`mono_level`](lean/CertGrowth.lean), $L(r_0)$ covers both $r_0$ and $f_{\varepsilon_0}(h)$ without requiring a comparison between them.

[`Core.seedAt`](lean/Two/SmallSeed.lean) sets $j=\operatorname{idx}(h+2)$ and checks $j+32\le 2^{2048}-1$. The gaps on the interpolation chain give $h<x_{124}$. Since $r_0\le x_2<x_{124}$, the hierarchy estimate gives $L(r_0)<x_j$. Two additional positions give $2^{L(r_0)}\le x_{j+2}$. The grid and decoding costs fit below or at $x_{j+18}$.

[Expanding a line proof](lean/CertShared.lean) of cost $k$ into a tree costs strictly less than $2^k$. The finite diagram pays for that exponential in advance, so both proof conventions can use the original budget $L(r_0)$. See [`both_of_bound` and `table_and_hierarchy`](lean/CertNatural.lean).

## 3. Identifying the 2-huge axiom

[Two.Theory](lean/Two/Theory.lean) adds one sentence to set theory. It asserts that for some uncountable cardinals $\kappa<\tau$ there is a normal fine $\kappa$-complete ultrafilter on

$$
D_{\kappa,\tau}=\{s\subseteq\tau \mid
\exists\lambda\in s\ \exists e:\lambda\overset{\sim}{\longrightarrow}s
\text{ strictly increasing with }e(\kappa)=\lambda\}.
$$

The equality pins down the value of the increasing enumeration at $\kappa$, so $\operatorname{otp}(s\cap\lambda)=\kappa$. [AxiomReading](lean/AxiomReading.lean) interprets the actual syntax in an arbitrary membership structure. [StandardMeasure](lean/StandardMeasure.lean) recovers the displayed measure condition in the standard membership structure of `ZFSet`.

[`measure_iff`](lean/MeasurePresentation.lean) uses normality to make the selected $\lambda\in s$ constant on a set of measure one. It also proves that this constant $\mu$ is an initial ordinal. Equivalently, there exist $\kappa<\mu<\tau$ and a normal fine $\kappa$-complete ultrafilter on $\mathcal P(\tau)$ for which almost every $s$ satisfies

$$
\operatorname{otp}(s\cap\mu)=\kappa,\qquad \operatorname{otp}(s)=\mu.
$$

Both implications are formalized. [`models_iff`](lean/StandardSchemes.lean) extends the equivalence to all axioms, including separation and collection with parameters, and choice. [`h2_of_h3`](lean/StandardProjection.lean) projects a three-step measure to a two-step measure. The formalization uses measure definitions of the large cardinals throughout.

[CertMembershipTheory](lean/CertMembershipTheory.lean) also defines all these axioms and all three arithmetic statements in a signature without any function symbols. The translations take the pure axioms onto the full working axiom set. [CertMembershipCost](lean/CertMembershipCost.lean) handles every logical axiom, substitution and inference rule. [CertMembershipLines](lean/CertMembershipLines.lean) handles lines with free references. Both translations preserve costs. Finally [CertMembershipSemantics](lean/CertMembershipSemantics.lean) shows that dropping the unused unary function from the working structure preserves truth of all axioms and target sentences.

## 4. Retaining two successive images during reflection

The proof adapts Goucher's finite reflection method. The main change keeps the intermediate image available both when constructing the measure and when transporting it back.

- [`twoStep`](lean/Two/Pair.lean) expresses a second application in the pure language of sets with one existential quantifier. The [graph sentence](lean/Hub/GraphNameSet.lean) and [`withSaddle`](lean/Q5Bounds/Q5/Lower/Frontend/ForcingSaddle.lean) provide $E\kappa=\lambda$, $Ez=Y$, $E\lambda=\tau$, $Eu=v$ and $Ea=b$ simultaneously for the internal relation $E$. The argument uses $\kappa<z<\lambda<Y<\tau$ and $\lambda<u<\tau<a<v<b$, leaving $Y$ and $u$ unordered relative to each other.
- [Four master-condition steps](lean/Hub/CodeSiteWalkNext.lean) start from the empty condition and pass through $(\kappa,\lambda)$, $(z,Y)$, $(\lambda,\tau)$, $(u,v)$ and $(a,b)$. Each step has an internal proof of validity of the next condition. `Five.Mixing.assemble` yields the final two tests.
- The [name of the middle image](lean/Hub/CodeSiteRankCollection.lean) and the [pointed enumeration](lean/Hub/CodeSiteMeasureRegressionRows.lean) give a target seed of order type $\tau$ containing $\tau$, whose enumeration sends $\lambda$ to $\tau$. This provides the extra equality required by the object axiom.
- [`scanTables`](lean/Hub/CodeSiteNumericQuantMeaningChildren.lean) finishes the numerical decoder. [`bounded_reflection`](lean/Q5Bounds/Q5/Lower.lean) combines the graph, decoder and forcing derivations into one fixed deduction. Both cost parameters are $2^{256}+101$, leaving room for five more units within $2^{257}$.

[`positiveBudget`](lean/Two/Endpoint.lean) passes the internal deduction to the finite-table interpretation and extracts a standard witness for every eligible proof. For $M=2^{L(r_0)}$ with $L$ from Section 2 the interface is

```lean
theorem witness_budget {m B : Nat} (h : Two.Pays m B) (rise : allowance ≤ B) :
    WitnessBound ZFCtwoHuge m B
```

Set $m=c$ and $B=M$. [`WitnessBound`](lean/Q5Bounds/Q5/Lower/Request.lean) quantifies over all bounded arithmetic matrices and actual Hilbert trees of cost at most $M$. It supplies a standard natural witness below $c$. The term $2^{257}$ in the budget covers the fixed deduction.

## 5. From a witness bound to a proof-length obstruction

[CertFinite](lean/CertFinite.lean) reads the table via Gödel's $\beta$ function. [CertCheck](lean/CertCheck.lean) verifies the size, successor rule and left self-distributivity. [CertCases](lean/CertCases.lean) supplies three concrete matrices and proves that an accepted outer witness $n$ yields a qualifying order $d\le n$. Conversely, every qualifying table admits a certificate.

If $i=d_{64}$ exists, a proof of the word sentence of cost at most $L(d_4)$ would give $n<c<i$ and $d\le n$ with $w_d\ne0$, contradicting minimality. A successful witness for either of the other two sentences also yields an order $d\le n$. Its row event would imply $i<d$ by Section 1, again a contradiction.

For a proof-length obstruction one can instead assume a 2-huge cardinal in the ambient universe. [StandardLogic](lean/StandardLogic.lean) proves soundness and [StandardTranslation](lean/StandardTranslation.lean) proves the semantic equivalences. Any proposed proof therefore entails its own finite event, and the preceding argument applies. Under an ambient 3-huge cardinal, [`three_huge_q5`](lean/ThreeHuge.lean) guarantees the first-row event. [`three_huge_pure`](lean/Combined.lean) gives the standard model, the three true statements and their proof-length bounds together.
