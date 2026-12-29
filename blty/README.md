# Branching Laver Table Yarn (BLTY) · [中文](README.zh-CN.md)

[Results](../README.md) · [Python definition](blty.py) · [Bounded checks](check.py) · [Lower bound](finite.md) · [Upper bound](upper.md)

**A short search through ordinary finite Laver tables has a totality statement strictly between I1 and I0 in the sense below.** The search keeps a list of rows. A mark on each row determines how it branches. Even the fixed initial mark $3$ suffices for the lower bound. The upper bound covers all finite initial marks simultaneously.

## The program

For natural numbers $n,x$, let $\mathrm{BLTY}_n(x)$ be the first successful order $s=x+1,x+2,\ldots$ in the following experiment. Use the binary Laver table of size $2^s$, with row and column numbers taken modulo $2^s$ and the final index written as $0$. At each new order start with one cell $(1,n)$ and a main value $y=2^x$.

While $y$ is positive and even, perform one round.

1. **Split.** Replace every $(a,d)$ of positive mark by $(a,d-1),(a,d)$. Leave each $(a,0)$ alone. Do this simultaneously.
2. **Scan.** Read the resulting list from left to right. At $(a,d)$ compute $r=a\star((a\star a)-1)$. Replace $y$ by $r\star y$ and each entry $u$ at or to the right of this cell by $r\star u$. Keep the marks. Use the updated entries for the rest of the scan.
3. **Halve.** Divide $y$ by two just once.

An odd $y$ succeeds. Zero means try the next order. For example, starting at mark 3, the marks after two splits are $1,2,2,3$. After five splits the numbers of cells at marks $3,2,1,0$ are $1,5,10,10$. At most $2s$ rounds are needed to decide one order. The issue is whether an order succeeds.

In [blty.py](blty.py), `BLTY(n, x)` is $\mathrm{BLTY}_n(x)$ and `BLTY(x)` is the diagonal $B(x)=\mathrm{BLTY}_x(x)$. The recursion gives a mathematical definition. Direct execution can exhaust the Python stack even on small inputs.

## What is proved

Write $\operatorname{Tot}(f)$ for “$f$ halts on every natural number”. Let $L=\mathsf{ZFC}+I1$ and $H=\mathsf{ZFC}+I0$. The embeddings and the set restrictions used for I0 are specified in [the upper bound](upper.md). The lower bound is uniform $\Sigma^0_1$ reflection, meaning that every existential arithmetic conclusion of $L$ with a bounded verifier has a finite witness.

$$
 \mathsf{PA}\vdash
 \operatorname{Tot}(\mathrm{BLTY}_3)
 \quad\longrightarrow\quad
 \operatorname{RFN}_{\Sigma^0_1}(L).
$$

The same implication holds at every fixed $n\ge3$ and for $B$. In PA totality of $B$ is equivalent to totality for **all** pairs $(n,x)$. The proof leaves the I1 lower bound open at marks $0,1,2$.

For the upper bound we give a single set-theoretic sentence $S_{\rm crit}$ about moving a hierarchy of truth predicates. For $S=\mathsf{ZFC}+S_{\rm crit}$,

$$
 S\vdash I1\ \land\ \forall n\ \operatorname{Tot}(\mathrm{BLTY}_n),
 \qquad
 H\vdash \text{there is a transitive set model of }S.
$$

Thus for any one of the totality statements $P$ above with the lower bound, $L+P$ proves $\operatorname{Con}(L)$, while $H$ proves that $L+P$ has a transitive set model. In particular, if $L$ is consistent, $L$ cannot prove $P$. These are comparisons of theories. The arithmetic assertion $P$ alone is not being used to assert the existence of an I1 embedding. The order $\omega^n$ of the cells describes the scan schedule and gives no such strength comparison by itself.

## How the lower bound fits together

1. [Finite comparisons](finite.md) give a way to skip cells and replace reads by weaker ones. They prove monotonicity in both inputs and compare mark 1 with the numerical searches for all finite orders of Laver Table Yarn.
2. [Synchronization](synchronization.md) embeds a fixed stream $D$ in mark 3. One list supplies rows indexed by pairs. A second list makes every subterm in a round compatible with the same critical-orbit shift.
3. [Arithmetic reflection](reflection.md) adapts Zhiqiu Cao's finite model construction to this stream. In PA it gives reflection for $T=\mathsf{ZF}+\operatorname{Tr}(D,1)$ from totality of $D$. The extra sentence asks for one backwards chain of traces.
4. [Extracting a cone](cones.md) works in $T$. It turns the traces into compatible elementary maps on actual rank segments.
5. [Recovering choice](choice.md) lifts all these maps through one forcing construction. This puts the calculation in a transitive model of ZFC without changing its natural numbers.
6. [Lifting lemmas](lifting.md) and [the triangular array](triangle.md) use the maps at successive cuts to gain two levels of second-order elementarity at a time, yielding I1. The last section of [Recovering choice](choice.md) then gives $T\vdash\operatorname{RFN}_{\Sigma^0_1}(L)$.

Here is the final arithmetic step. Fix the proof in $T$ from step 6 and the verifier $V$ of [the reflection chapter](reflection.md). Given an $L$-proof of an instance coded by $(b,a)$, compile a $T$-proof of the arithmetic sentence $\exists w,c\,V(\bar b,\bar a,w,c)$. Instantiate the fixed reflection proof with the numerals for the formula, assignment and proof. Supply the proofs of the positive syntax and proof checks by recording their finite computations. This compilation is primitive recursive, and PA verifies it by induction on those computations. Step 3 reflects **this fixed verifier formula** with its numerical parameters, which yields the required witness in PA under the totality assumption. The verification uses only one reflection step for $T$.

The [upper bound](upper.md) is independent of this argument. It also explains why going from finite marks to effective ordinal marks such as $\varepsilon_0$ still leaves the program under the same upper bound.

## Sources and checks

This is a **paper proof**, open to review. It relies on the indicated parts of [Zhiqiu Cao's manuscript on Yarn totality and reflection](https://github.com/ZhiqiuCao/AI-for-googology/blob/main/googology-related-en/09_Yarn_Function_Totality_and_Uniform_Arithmetical_Reflection.pdf), especially §§10–22 and 25–27. The reflection chapter specifies which arguments are used and what changes for BLTY. The original Yarn definitions are in [*Notes on Laver Tables*, Definitions 4.13–4.14](https://arxiv.org/pdf/2501.06733#page=39). The choice argument builds on [Boyang Hu, §§15–16](https://hexagonmath.org/pdf/2612.03816v1#page=41), and the lifting argument draws on [Dimonte, §6](https://arxiv.org/pdf/1707.02613#page=25). BLTY has no Lean formalization here.

Run `python blty/check.py` from the repository root. The bounded checks cover orders 1–16, marks 0–6, every position below the order, and the synchronization identities on a finite schedule. For instance $\mathrm{BLTY}_0(1)=3$. These tests check the finite rules only.
