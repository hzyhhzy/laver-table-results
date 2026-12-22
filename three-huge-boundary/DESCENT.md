# Reflecting an almost 3-huge tower below a 3-huge cardinal · [中文版](DESCENT.zh-CN.md)

**Theorem.** Suppose $U$ witnesses the full 3-huge measure condition at cardinals $\kappa<\mu<\nu<\tau$. For every cardinal $\xi<\kappa$ there are a cardinal $\delta$ and a tower $W$ such that

$$
 \xi<\delta<\kappa,\qquad
 W\text{ witnesses the almost 3-huge condition at }(\delta,\kappa,\mu,\nu).
$$

All four parameters of $U$ are strongly inaccessible. In particular the reflected tower fits strictly below an inaccessible cardinal. See [the formal statement and proof](lean/Boundary/Descent.lean) and [the comparison of least critical points](lean/Boundary/Minima.lean).

The usual ultrapower explanation is short. Project $U$ to all ordinals less than $\tau$. Each projected measure belongs to $V_\tau$. Closure under sequences of length $\tau$ puts the full projected tower in the target of the embedding. The target sees this tower below the images of the old cardinals. Elementarity reflects a tower down. Below is the direct proof in Lean. It constructs the filters on the smaller index set explicitly and avoids quantifying over elementary embeddings of the universe.

## 1. The seed and its enumeration

Use initial ordinals for cardinals. Write $\forall^U x$ for “for $U$-almost all $x$”. The [full measure](lean/ThreeHuge/Standard.lean) is normal, fine and $\kappa$-complete on $\mathcal P(\tau)$ and satisfies

$$
 \forall^U x\quad
 \big(\operatorname{otp}(x\cap\mu),\operatorname{otp}(x\cap\nu),\operatorname{otp}x\big)
   =(\kappa,\mu,\nu).
$$

[FullLimit](lean/Almost/FullLimit.lean) proves inaccessibility of all four cardinals. For a typical $x$, let $e_x:\nu\to x$ be its increasing enumeration, $p_x$ the inverse on $x$, and $T_x(a)=e_x^{-1}[a]$. Extend these functions arbitrarily off the sets on which they are needed. Fineness ensures that any fixed $i<\tau$ is in $x$ almost everywhere.

Every section $f(x)<\nu$ agrees almost everywhere with $p_x(i)$ for some fixed $i<\tau$. Apply normality to $e_x(f(x))\in x$. Thus, to establish $\forall^U x\ \forall z<\nu\ P(x,z)$, it is enough to prove $\forall^U x\ P(x,p_x(i))$ for each fixed $i<\tau$. Otherwise choose a section of counterexamples. The same test works below $p_x(d)$ by restricting to fixed $i<d$. See [Section](lean/Boundary/Section.lean).

For a fixed $a\subseteq\tau$ of order type $i<\tau$,

$$
 \forall^U x\quad \operatorname{otp}T_x(a)=p_x(i).
$$

Indeed normality makes $x$ closed under the increasing bijection $i\to a$ and its inverse. Hence $x\cap i$ and $x\cap a$ have the same order type. In particular $p_x(\mu)=\kappa$ and $p_x(\nu)=\mu$ almost everywhere.

Set $\delta_x=p_x(\kappa)$. For every fixed $i<\kappa$, completeness and fineness give $p_x(i)=i$ almost everywhere. Given such an $i$, choose $j<\kappa$ with $|i|<|j|$. Then $|p_x(i)|<|p_x(\kappa)|$ almost everywhere. Applying the section test below $p_x(\kappa)$ proves that $\delta_x$ is an initial ordinal almost everywhere. It is uncountable and greater than any prescribed cardinal below $\kappa$ on a set of full measure, and $\delta_x<p_x(\mu)=\kappa$. See [Orders](lean/Boundary/Orders.lean).

## 2. A filter for every collapsed level

We need filters $W_{x,i}$ on $\mathcal P(\nu)$ for $i<\nu$, concentrated on subsets of $i$. The critical identity is the following one. For fixed $d<\tau$ and **arbitrary varying** predicates $P_x$ on $\mathcal P(\nu)$,

$$
 \left(\forall^U x\quad P_x\in W_{x,p_x(d)}\right)
 \iff
 \left(\forall^U y\ \forall^U x\quad P_x(T_x(y\cap d))\right). \tag{1}
$$

The order of the two quantifiers matters. In particular one cannot just restrict $U$ to each seed.

Fix $d$. Choose injections $c_d:\mathcal P(d)\to\tau$ and $b_d:\mathcal P(\mathcal P(d))\to\tau$. They exist since $\tau$ is a strong limit. Accept a local test $P$ at $i=p_x(d)$ if there is some $B\subseteq\mathcal P(d)$ satisfying

1. $b_d(B)\in x$,
2. $\forall^U y\ (y\cap d\in B)$,
3. for every $a\subseteq d$ with $c_d(a)\in x$, one has $P(T_x(a))\iff a\in B$.

The definition at $i$ uses $d=e_x(i)$, so it is simultaneous in $i$.

For the forward implication of (1), choose a successful $B_x$ on a set of full measure. Normality makes $b_d(B_x)$ constant almost everywhere, hence also $B_x=B$. For almost every $y$ the set $a=y\cap d$ belongs to $B$. Fix such a $y$. Fineness puts its input code into almost every $x$, and condition 3 gives the right side of (1).

For the converse let $B=\{a\subseteq d:\forall^U x\ P_x(T_x(a))\}$. The right side gives condition 2. Fineness gives condition 1 almost everywhere. For each $a$, the ultrafilter decides $P_x(T_x(a))$, so condition 3 holds almost everywhere for that $a$. Diagonal intersection over the codes gives it simultaneously for all inputs coded in $x$.

The rule is a proper ultrafilter almost everywhere. For instance, if closure under intersection failed on a set of positive measure, choose the two offending tests there. Apply (1) to both and their intersection. The iterated ultrafilter on the right preserves intersections, a contradiction. The other laws follow by the same quantifier argument. Use the section test to obtain the laws for all levels at once. Fill exceptional cases by a principal ultrafilter. Equation (1) is unchanged. See [Votes](lean/Boundary/Votes.lean).

## 3. The tower laws

We check the [tower definition](lean/Almost/Measure.lean). Each check is an almost-everywhere statement about $x$.

- **Concentration and coherence.** For fixed $d\le t$ the identity $T_x((y\cap t)\cap d)=T_x(y\cap t)\cap p_x(d)$ holds almost everywhere. Apply (1) to arbitrary sections of tests at the lower level. Taking $y\cap d$ also proves concentration. Fineness follows from $i\in y$ almost everywhere for each fixed $i<d$.
- **Normality.** For tests $A_{x,z}$ large at level $p_x(d)$ for every $z<p_x(d)$, apply (1) at $z=p_x(i)$ for each $i<d$. Normality in the outer variable $y$ gives the desired inner statement for all $i\in y\cap d$ simultaneously. For that fixed $y$, the section test in $x$ gives it for all $z\in T_x(y\cap d)$. Apply (1) backwards.
- **Completeness.** For a family indexed below $p_x(a)$ with fixed $a<\kappa$, replace the preceding diagonal step by $\kappa$-completeness over $i<a$. The section test below $\delta_x$ handles every smaller initial segment. Any index type of size less than $\delta_x$ is in bijection with one such segment.

These arguments are in [Mass](lean/Boundary/Mass.lean).

At the collapsed level $p_x(\nu)=\mu$, the required order types of $z\cap\kappa$ and $z$ are $\delta_x$ and $\kappa$. In (1), use $z=T_x(y\cap\nu)$ and the order types $\kappa,\mu$ of $y\cap\mu,y\cap\nu$. For the size condition at any fixed $d$, fineness gives $d\in y$, so $\operatorname{otp}(y\cap d)<\nu$. The transferred order type is below $p_x(\nu)=\mu$.

For the last condition take any section of functions $f_x:\mathcal P(\nu)\to\mu$ at level $p_x(d)$. For each $y$ choose $b_y<\nu$ representing $f_x(T_x(y\cap d))$ as $p_x(b_y)$ almost everywhere in $x$. Since $\operatorname{otp}y=\nu$ almost everywhere, there is an element of $y$ in position $b_y$. Normality chooses a single such element $i$ on a set of full measure. Choose $t>\max(i,d)$. For almost all $y$,

$$
 b_y<\operatorname{otp}(y\cap t)<\nu.
$$

Transfer this inequality in $x$ and apply (1) at $t$. Thus level $p_x(t)$ works for the given section of functions. The section test gives the assertion for all functions. This proves the last three clauses in [Levels](lean/Boundary/Levels.lean).

## 4. Strictness

Intersect these finitely many sets of full measure with $\{x:\xi<\delta_x<\kappa\}$. Picking one $x$ proves the theorem. Taking the least critical points gives the strict inequality formalized in [Minima](lean/Boundary/Minima.lean).

For the usual consistency-strength reading, take the rank segment $V_\tau$. It satisfies ZFC by inaccessibility. The lower tower on $\nu$, all sets and functions needed to test its clauses, and the relevant orders on the smaller cardinals have rank below $\tau$. In the completeness clause one can reindex any small family by an ordinal below $\delta$. Thus $V_\tau$ satisfies the almost 3-huge tower assertion. The Lean theorem supplies the smaller tower and the inaccessible bound. This last rank-model argument is the set-theoretic interpretation on paper.

[Overview](README.md) · [The period-32 theorem](ALMOST.md)
