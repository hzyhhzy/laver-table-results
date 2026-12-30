# Offset Laver Scan (OLS) and Branching Laver Table Yarn (BLTY) · [中文](README.zh-CN.md)

[Results](../README.md) · [OLS program](ols.py) · [BLTY program](blty.py) · [Comparison](ols.md) · [I1 lower bound](one-row.md) · [OLS upper bound](ols-upper.md) · [BLTY upper bound](upper.md)

**Two searches through ordinary finite Laver tables have totality statements between I1 and I0.** OLS keeps a single list of numbers. BLTY uses a mark on each cell to decide how the list grows. Mark 1 already gives the reflection lower bound. Two rounds of OLS can simulate one round of mark 1.

## Offset Laver Scan

For input $n\ge0$, try orders $s=n+1,n+2,\ldots$ in turn. In each ordinary table of size $2^s$ start with working cells $3,3$ and a main value $y=2^n$. While $y$ is positive and even, do the following.

1. Scan the cells from left to right. At the current value $a$ set $r=a\star(a-2)$. Replace every value $u$ from this cell onward by $r\star u$, and replace $y$ by $r\star y$. Use the updated values at the next step.
2. Append a copy of the updated last cell and divide $y$ by two.

Return $s$ if $y$ is odd. Try the next table if $y=0$. The first three values of [OLS](ols.py) are $1,2,5$. [Already at input 3](ols.md#7-why-input-3-already-reaches-a-large-threshold), a successful order exceeds $q(q(5))$, where $q(k)$ is the first order with row-1 period $2^k$.

## Branching Laver Table Yarn

For natural numbers $n,x$, let $\mathrm{BLTY}_n(x)$ be the first successful order $s=x+1,x+2,\ldots$ in the following experiment. Use the binary Laver table of size $2^s$, with row and column numbers taken modulo $2^s$ and the final index written as $0$. At each new order start with one cell $(1,n)$ and a main value $y=2^x$.

While $y$ is positive and even, perform one round.

1. **Split.** Replace every $(a,d)$ of positive mark by $(a,d-1),(a,d)$. Leave each $(a,0)$ alone. Do this simultaneously.
2. **Scan.** Read the resulting list from left to right. At $(a,d)$ compute $r=a\star((a\star a)-1)$. Replace $y$ by $r\star y$ and each entry $u$ at or to the right of this cell by $r\star u$. Keep the marks. Use the updated entries for the rest of the scan.
3. **Halve.** Divide $y$ by two just once.

An odd $y$ succeeds. Zero means try the next order. For example, starting at mark 3, the marks after two splits are $1,2,2,3$. After five splits the numbers of cells at marks $3,2,1,0$ are $1,5,10,10$. At most $2s$ rounds are needed to decide one order. The issue is whether an order succeeds.

In [blty.py](blty.py), `BLTY(n, x)` is $\mathrm{BLTY}_n(x)$ and `BLTY(x)` is the diagonal $B(x)=\mathrm{BLTY}_x(x)$. Both Python files are mathematical definitions. Direct recursion can exhaust the Python stack even on small inputs.

## What is proved

Write $\operatorname{Tot}(f)$ for “$f$ halts on every natural number”. Let $L=\mathsf{ZFC}+I1$ and $H=\mathsf{ZFC}+I0$. The embeddings and the set restrictions used for I0 are specified in [the upper bound](upper.md). The lower bound is uniform $\Sigma^0_1$ reflection, meaning that every existential arithmetic conclusion of $L$ with a bounded verifier has a finite witness.

$$
 \mathsf{PA}\vdash
 \operatorname{Tot}(\mathrm{OLS})
 \ \longrightarrow\ \operatorname{Tot}(\mathrm{BLTY}_1)
 \ \longrightarrow\ \operatorname{RFN}_{\Sigma^0_1}(L).
$$

The reflection implication holds for BLTY at every fixed mark $n\ge1$ and for $B$. PA proves that totality of $B$ is equivalent to totality on all pairs $(n,x)$. Mark 0 remains open for this lower bound.

The [comparison proof](ols.md#5-matching-histories-and-decrements) embeds the position order of mark 1 into that of OLS. For the returned orders it gives $\mathrm{BLTY}_1(n)\le\mathrm{OLS}(\ell(n)+1)$ where $\ell(n)$ is the stable number of trailing zeroes of $2\star 2^n$. This shift matters even on small inputs. The comparison leaves open whether the position orders are equal, and how OLS compares with the higher marks.

The joint upper bound has the following model-theoretic form.

$$
 H\vdash \exists M\ \bigl(M\text{ is a transitive set model of }
 L+\operatorname{Tot}(\mathrm{OLS})+\forall n\in\omega\ \operatorname{Tot}(\mathrm{BLTY}_n)\bigr).
$$

[The BLTY argument](upper.md) proves BLTY totality in a set theory with a single additional truth-hierarchy axiom and constructs a transitive model of it under I0. [The OLS argument](ols-upper.md) treats the extra subtraction in the lookup. Since totality is arithmetic, both conclusions hold in the same transitive model.

For each totality statement $P$ with the lower bound, $L+P$ proves $\operatorname{Con}(L)$, while $H$ proves that $L+P$ has a transitive set model. Thus if $L$ is consistent it cannot prove $P$. These comparisons concern theories. The arithmetic assertion alone does not assert that an I1 embedding exists.

## How the lower bound fits together

1. [Pair two OLS scans](ols.md) to recover the BLTY read at mark 1. The spacing of the position map of row 2 pays for the extra division.
2. [Select one list inside mark 1](one-row.md). Each new cell squares its entry for its first two reads. This bounds the depth of the formal expressions used in the next step.
3. [Arithmetic reflection](reflection.md) adapts Zhiqiu Cao's finite model construction to a synchronized stream $D$. It gives uniform reflection for $T=\mathsf{ZF}+\operatorname{Tr}(D,1)$ from totality of the stream.
4. [Extract the maps at each finite cut](one-row.md#3-elementary-maps-for-all-finite-cuts) and lift them together using [the forcing construction](choice.md).
5. [The adjacent-cut lemma](adjacent.md) gains two levels of second-order elementarity at a time. Induction yields I1. [The final proof-code argument](one-row.md#6-the-last-two-steps) combines the two reflections in PA.

The original proof at **mark 3** is preserved as a second route. It uses a [separate synchronization list](synchronization.md), [one cone of actual ranks](cones.md), [lifting lemmas](lifting.md) and a [triangular array](triangle.md). The [finite comparisons](finite.md) also compare mark 1 with the numerical searches for all fixed finite orders of Laver Table Yarn.

## Sources and checks

This is a **paper proof**, open to review. It relies on the indicated parts of [Zhiqiu Cao's manuscript on Yarn totality and reflection](https://github.com/ZhiqiuCao/AI-for-googology/blob/main/googology-related-en/09_Yarn_Function_Totality_and_Uniform_Arithmetical_Reflection.pdf), especially §§10–22 and 25–27. The reflection chapter specifies which arguments are used and what changes for BLTY. The original Yarn definitions are in [*Notes on Laver Tables*, Definitions 4.13–4.14](https://arxiv.org/pdf/2501.06733#page=39). The choice argument builds on [Boyang Hu, §§15–16](https://hexagonmath.org/pdf/2612.03816v1#page=41), and the lifting argument draws on [Dimonte, §6](https://arxiv.org/pdf/1707.02613#page=25). Neither totality proof has a Lean formalization here.

Run these bounded checks from the repository root.

```sh
python blty/check.py
python blty/check_ols.py
```

Both scripts cover orders 1–16 and all positions below each order. The first tests marks 0–6 and the mark-3 schedule. The second checks the OLS rule, 26,745 paired-read factorizations, 3,906 moving-generator factorizations and 80 rounds of the depth estimate. These are checks of finite computations only.
