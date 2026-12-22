# An almost 3-huge cardinal suffices for q(5) · [中文版](ALMOST.zh-CN.md)

Let $A_s$ be the ordinary binary Laver table of size $2^s$, with its last element written 0. Write $\pi_s(1)$ for the least positive period of its first row. Put $q(k)=\min\{s:\pi_s(1)=2^k\}$ when this set is nonempty.

**Theorem.** In ZFC, the existence of an almost 3-huge cardinal implies the existence of $q(5)$.

The embedding formulation uses a transitive target class and

$$
 j:V\longrightarrow M,\qquad
 \kappa_0=\operatorname{crit}j,\quad\kappa_{i+1}=j(\kappa_i),\qquad
 {}^{<\kappa_3}M\subseteq M .
$$

For terminology see [Bagaria and Lücke, *Huge Reflection*, p. 20, footnote 6](https://www.math.uni-hamburg.de/personen/luecke/publications/HugeRefl_correction.pdf#page=20). We work with the set-sized tower in §1. Section 6 explains how a full 3-huge measure gives a transitive set model of this hypothesis.

The [full-measure proof](../three-huge/proof.md) used a tree algebra with a complete table of branches for the generator in the target model. Here we choose a witness continuous at $\lambda=\kappa_3$ and add two elements externally. One old tree moves only the final point. Its action on the new generator explains why a second external element is needed.

## 1. A coherent tower and a continuous witness

Take uncountable cardinals $\kappa_0<\kappa_1<\kappa_2<\lambda$ with $\lambda$ strongly inaccessible. For every ordinal $\kappa_2\le\rho<\lambda$ take a proper normal fine $\kappa_0$-complete ultrafilter $U_\rho$ on $\mathcal{P}(\rho)$. Impose three conditions.

1. For $\rho\le\tau<\lambda$, the map $x\mapsto x\cap\rho$ pushes $U_\tau$ forward to $U_\rho$.
2. For $U_\rho$-almost every $x$,

   $$
   \operatorname{otp}(x\cap\kappa_1)=\kappa_0,\qquad
   \operatorname{otp}(x\cap\kappa_2)=\kappa_1,\qquad
   \operatorname{otp}(x)<\kappa_2.
   $$

3. For each $f:\mathcal{P}(\rho)\to\kappa_2$ there is a $\rho\le\tau<\lambda$ such that

   $$
   f(x\cap\rho)<\operatorname{otp}(x)\quad\text{for }U_\tau\text{-almost every }x.
   $$

From an embedding as above derive $U_\rho$ by $A\in U_\rho$ iff $j''\rho\in j(A)$. The seed uses closure at length $\rho<\lambda$. Projection and order types of the seeds give the first two conditions. For the third, choose $\tau$ above $j(f)(j''\rho)<j(\kappa_2)=\lambda$, with $\tau\ge\rho$. The critical point is measurable. Successive applications of elementarity and short-sequence closure give inaccessibility through $\lambda$. An external cofinal sequence of smaller length would belong to the target. For the strong limit property every subset of each smaller ordinal belongs to the target, as does an injection of that power set into a smaller ordinal.

Conversely, form the direct limit of the ultrapowers by these ultrafilters and collapse it to obtain $j:V\to M$. Write representatives as $[\rho,f]$. Pull finitely many representatives up to any common higher level. Coherence makes comparisons independent of this choice, and Łoś's theorem at that level gives elementarity. A countable descending chain could be lifted to a single level below $\lambda$, contradicting countable completeness. The relation is set-like since at each higher level representatives of predecessors can have their ranges restricted to the union of the values of the given representative together with a default value.

Normality and fineness give $[\rho,\mathrm{id}]=j''\rho$. At a higher level a function picking a point in $x\cap\rho$ also picks a point of $x$, so normality still applies. Completeness fixes all ordinals below $\kappa_0$. Reading the order-type conditions yields

$$
 j(\kappa_0)=\kappa_1,\qquad j(\kappa_1)=\kappa_2,\qquad
 \rho<j(\kappa_2)\quad(\kappa_2\le\rho<\lambda).
$$

Any $\alpha<j(\kappa_2)$ has a representative with values in $\kappa_2$. Condition 3 gives $\alpha<\tau<\lambda$. Thus $j(\kappa_2)=\lambda$.

For an external sequence $\langle y_i:i<\eta\rangle$ of elements of $M$ with $\eta<\lambda$, push all representatives to one $\rho\ge\eta$. Write $y_i=j(f_i)(j''\rho)$. In $M$ recover the sequence using $j(\langle f_i:i<\eta\rangle)$, the seed and the increasing enumeration of its initial segment $j''\eta$. This gives closure under sequences of length less than $\lambda$. In particular $V_\lambda\subseteq M$ by hereditary size.

Set $\mu=j(\lambda)$. The direct limit has the extra property

$$
 \boxed{\displaystyle\mu=\sup_{\rho<\lambda}j(\rho).}
$$

Indeed a representative for $\alpha<\mu$ can be taken with domain $\mathcal{P}(\rho)$ and values in $\lambda$. Its domain has size less than $\lambda$ and its range is bounded by regularity. We use this new continuous witness even when the embedding that produced the tower was discontinuous.

## 2. The tree algebra

At height $\theta$ write $X_\theta$ for the algebra constructed in Appendix A. The unit $I$ is a left identity and a right zero. A nonunit $x$ has a strictly increasing label $f_x:d_x\to\theta$ with $d_x<\theta$ and a table of subtrees $\Phi_x:X_{d_x}\to X_\theta$. Extend its label by the saturation value $\theta$ off its domain. Starting at the first moved point $c(x)$, finitely many iterations reach saturation. If $c(x)=d_x$, the subtree table must be the inclusion. Write $r_\xi$ for projection to height $\xi$. A lower tree keeps its code at higher levels.

- For $x\ne I$, $x*y=\Phi_x(r_{d_x}y)$ has smaller tree rank than $x$.
- Projections are coherent homomorphisms, and multiplication is left distributive.
- Projecting to or below $c(x)$ gives $I$. Higher projections preserve $c(x)$.
- For inaccessible $\rho$, $|X_\xi|<\rho$ for $\xi<\rho$ and $X_\rho\subseteq V_\rho$. If $M$ shares $V_\rho$ with the universe and both see $\rho$ as inaccessible, then $X_\xi^M=X_\xi$ for $\xi\le\rho$ and $X_{\rho+1}^M\subseteq X_{\rho+1}$. The inclusion respects products and projections.

We use the last assertion at $\rho=\lambda$ only. There is no assumption of agreement on $V_\mu$ or of external regularity of $\mu$.

## 3. The truncations strictly below μ

For $\xi<\mu$ put $d_\xi=\min\{\alpha:j(\alpha)\ge\xi\}$. Continuity gives $d_\xi<\lambda$. For $\xi\le\kappa_0$ put $a_\xi=I$. Otherwise set

$$
 a_\xi=\big(j\upharpoonright d_\xi,\quad
               B\mapsto r_\xi^M j(B)\quad (B\in X_{d_\xi}^M)\big).
$$

The orbit $\kappa_0,\kappa_1,\kappa_2,\lambda,\mu$ shows that $d_\xi<\xi$. All inputs are in the external $X_{d_\xi}$. Each graph has size strictly less than $\lambda$ and all entries lie in $M$, so both graphs are in $M$.

Appendix B proves by induction that

$$
 a_\xi\in X_\xi^M,\qquad r_\zeta^M a_\xi=a_\zeta\quad(\zeta\le\xi<\mu).
$$

The crucial inequality $\zeta\le j(d_\zeta)$ lets us truncate an input to $d_\zeta$ before applying $j$. For $\zeta\le\kappa_0$ the codes lie in $V_{\kappa_0}$ and are fixed.

## 4. Two external elements

In the ambient universe form the set

$$
 S=X_{\mu+1}^M\ \sqcup\ \{b,g\}.
$$

Use the old projections $P_\xi=r_\xi^M$ on old elements, and declare

$$
 P_\xi b=P_\xi g=a_\xi\quad(\xi<\mu),\qquad
 P_\mu b=P_\mu g=b .
$$

The projections are coherent. Regard $X_\mu^M\sqcup\{b\}$ as a subset of $S$.

**The exceptional row.** Exactly one old nonunit $T$ has $d_T=\mu$. Since $\mu$ is a limit ordinal, a strictly increasing map $\mu\to\mu+1$ cannot hit $\mu$. Starting at a moved point below $\mu$ it could never reach saturation. Hence $c(T)=d_T=\mu$, its label is $\mathrm{id}_\mu$ and its table is inclusion. These data satisfy the node conditions directly. This argument needs no external regularity of $\mu$.

Define multiplication on $S$ for arbitrary right argument $y$ by

$$
\begin{aligned}
 I\star y&=y,\\
 T\star y&=P_\mu y,\\
 x\star y&=x*^M P_{d_x}y
       &&(x\text{ any other old nonunit}),\\
 b\star y&=j(P_\lambda y),\\
 g\star y&=j(P_{\lambda+1}y).
\end{aligned}
$$

Old products are unchanged. Since $\lambda+1<\mu$, the last two arguments of $j$ belong to the external $X_\lambda$ and $X_{\lambda+1}$ respectively. The products lie in $X_\mu^M$ and $X_{\mu+1}^M$. We apply $j$ to one set at a time.

### Projections preserve multiplication

First take $\xi<\mu$. We claim $P_\xi(x\star y)=(P_\xi x)*^M(P_\xi y)$. This is immediate for $I,T$. For any other old nonunit $x$, use the old homomorphism law. When $\xi\le d_x$, $r_\xi^M P_{d_x}y=P_\xi y$. When $\xi>d_x$, the projected left factor reads its right input only up to a level at most $d_x$.

For $x=b,g$ take $e=\lambda,\lambda+1$ respectively. If $\xi>\kappa_0$, then $d_\xi<\lambda\le e$ gives

$$
 r_\xi^M j(P_e y)
 =r_\xi^M j(P_{d_\xi}y)
 =a_\xi*^M P_\xi y.
$$

The first equality uses $\xi\le j(d_\xi)$ and projection coherence. The second uses §3. For $\xi\le\kappa_0$, truncate to $\xi$ first and use fixation.

Finally $P_\mu(x\star y)=P_\mu x\star P_\mu y$. The ordinary old rows only read $d_x<\mu$. The cases $I,T$ follow from the definition. For either new row the left side is $j(P_\lambda y)=b\star P_\mu y$. In particular the image of $P_\mu$ is closed.

### Left distributivity and termination

All left translations are homomorphisms. For $I,T$ use the identity and $P_\mu$. For another old nonunit use $P_{d_x}$ followed by the old left translation. For a new row use the low projection, the inclusion of §2 and elementarity of $j$. Thus $\star$ is left distributive and $I$ remains a right zero.

The rank of $x\star y$ is strictly smaller than that of $x$ whenever $x\ne I$, using the following lexicographic rank.

| Element | Class | Rank within class |
| --- | ---: | --- |
| $X_\mu^M$ | 0 | Old tree rank |
| $b$ | 1 | 0 |
| $T$ | 2 | 0 |
| Remaining old trees | 3 | Old tree rank |
| $g$ | 4 | 0 |

Low old nonunits remain low and descend in tree rank. Products from $b$ are low. Products from $T$ are in class 0 or 1. Other old rows give old subtrees, and the $g$ row always gives old elements. Repeated **right** multiplication of $g$ by $g$ therefore reaches $I$ in finitely many steps.

## 5. Reading off period 32

For the other direction of multiplication put $u_0=g$ and $u_{i+1}=g\star u_i$. Then $u_1=j(a_{\lambda+1})$ has first moved point $\kappa_1$. The first moved points of $u_1,u_2,u_3$ are successively $\kappa_1,\kappa_2,\lambda$. Each is below $\lambda+1$, hence survives projection before the next application of $j$. Consequently

$$
 c(u_4)=\mu<\mu+1,\qquad u_4\ne I .
$$

This is where retaining the extra position in $\lambda+1$ matters.

By Appendix C the subalgebra generated by $g$ is an ordinary $A_s$ with generator 1. The term $u_3$ is 0 in $A_4$. If $s\le4$, projection would give $u_4=0$. For $s>4$, the value of $u_3$ is divisible by 16, so a first-row period dividing 16 would again give $u_4=0$. As the period can only stay the same or double with each step in order, it must attain exactly 32. See [Falling.period32](lean/ThreeHuge/Finite.lean) and the [canonical table](lean/ThreeHuge/Canonical.lean).

## 6. Consistency strength

From a full 3-huge measure take the usual ultrapower $i:V\to N$ with $\lambda=i^3(\operatorname{crit}i)$. The target is closed under external sequences of length $\lambda$. Project the measure to each $\rho<\lambda$ to obtain the tower of §1. The individual measures lie in $V_\lambda\subseteq N$ and the length-$\lambda$ tower belongs to $N$ by closure.

The three clauses of §1 are still true in $N$, since the relevant lower sets, functions and witnesses agree. In $N$, $i(\lambda)>\lambda$ is inaccessible. Thus

$$
 V_{i(\lambda)}^N\models\mathrm{ZFC}+\text{“there is an almost 3-huge cardinal”}.
$$

The continuous witness in §1 is obtained anew from the tower. The [descent proof](DESCENT.md) gives the stronger comparison inside the original universe, with unboundedly many smaller critical points.

## 7. Formalization

[Almost](lean/Almost.lean) gives the following implications.
~~~lean
theorem ThreeHuge.q5_of_AH3 (h : ThreeHuge.AH3.{u}) :
    ∃ n, ThreeHuge.Q5 n

theorem ThreeHuge.H3_implies_AH3 (h : ThreeHuge.H3.{u}) :
    ThreeHuge.AH3.{u}
~~~
The [tower](lean/Almost/Measure.lean) uses all $\rho<\lambda$, projecting the measure at $\kappa_2$ for smaller indices. Each measure is on $\mathcal{P}(\lambda)$ and concentrates on $\mathcal{P}(\rho)$. Coherence propagates the two fixed order types from level $\kappa_2$. The third clause, called `catchUp`, extends to lower levels by composing with projection to them.

- [Amalgamation](lean/Almost/Family.lean) gives an ultrafilter with prescribed projections. The construction uses only bounded initial segments for its [representatives](lean/Almost/Seed.lean). The [ordinal coordinates](lean/Almost/Tower.lean) and [small objects](lean/Almost/Reify.lean) implement the required direct-limit operations.
- [Local generators](lean/Almost/Actor.lean), [multiplication](lean/Almost/Star.lean) and [descent in rank](lean/Almost/Stop.lean) implement §§3–4. [Period](lean/Almost/Period.lean) and [Conclusion](lean/Almost/Conclusion.lean) prove §5. [Periods](lean/Boundary/Periods.lean) identifies the table with the one used for the lower bound at 512.
- [Projection](lean/Almost/Projection.lean) derives a tower at the original four cardinals from a [full measure](lean/ThreeHuge/Standard.lean). [Descent](lean/Boundary/Descent.lean) gives the smaller parameters and inaccessible bound. The class-embedding interpretation and the passage to a transitive rank model are paper arguments. The Lean theorems begin with set-sized hypotheses and give no exact symbol count for a positive proof.

## Appendix A. Tree codes

### A.1. Definition by levels

Each $X_\theta$ carries ordinal actions $F_A^\theta:\theta+1\to\theta+1$, first moved points $c^\theta(A)$, projections $r_\xi A$ for $\xi\le\theta$ and multiplication $*_\theta$. The empty code $I$ has identity action, $c^\theta(I)=\theta$, $r_\xi I=I$ and $I*B=B$. A nonempty code has a separate tag and **does not store its ambient height**. This lets a tree at a lower level persist verbatim at a higher one.

At height $\theta$ a nonempty node consists of

$$
 A=(f,\Phi),\qquad f:d\longrightarrow\theta,\qquad
 \Phi:X_d\longrightarrow X_\theta,\qquad d<\theta . \tag{1}
$$

Here $f$ increases strictly, and $\Phi$ takes values in already constructed subtrees. Extend $f$ to $F_A^\theta$ by sending all $\alpha\ge d$ to $\theta$. Let $c\le d$ be the first moved point and require that its orbit reaches $\theta$ in finitely many steps. If $c=d$, require $\Phi(B)=B$ on $X_d$. Define

$$
 A*_\theta B=\Phi(r_d B). \tag{2}
$$

The projection to height $\theta$ is the identity. At $\xi<\theta$ let $e=f^{-1}[\xi]$, an initial segment of $d$. When $\xi\le c$ set $r_\xi A=I$. Otherwise the finite orbit ensures $e<\xi$, and we set

$$
 r_\xi A=(f\upharpoonright e,\ \ B\mapsto r_\xi(\Phi(B))\quad(B\in X_e)). \tag{3}
$$

Require these projections to belong to $X_\xi$ and be coherent. Their actions are the original ones truncated at $\xi$.

The remaining tests are $\Phi(I)=I$ and the following equations for $B,C\in X_d$, $\alpha\le d$ and $\xi<\theta$ at the indicated levels. When $\xi\ge d$, the projection of $B$ to $\xi$ is $B$ itself.

$$
 \Phi(B*_d C)=\Phi(B)*_\theta\Phi(C). \tag{4}
$$

$$
 c^\theta(\Phi(B))=F_A^\theta(c^d(B)),\qquad
 F^\theta_{\Phi(B)}(F^\theta_A(\alpha))=F^\theta_A(F^d_B(\alpha)). \tag{5}
$$

$$
 r_\xi(\Phi(B))=(r_\xi A)*_\xi(r_\xi B). \tag{6}
$$

At a fixed level the well-founded trees with these labels form a set. Their finite paths use letters from $\bigcup_{d<\theta}X_d$ and the node labels range over a set of functions. Decode well-founded labelled trees recursively to (1). The right side of (4) only needs two existing children. Equation (2) selects a child of the left one unless the left one is $I$. Equation (5) reads labels, and the right side of (6) is evaluated at a lower level. All tests are thus determined before the new root is admitted. A family of accepted subtrees joined at a new root yields a well-founded tree. In particular $X_0=\{I\}$.

**Nesting.** For $\beta<\theta$ one has $X_\beta\subseteq X_\theta$, preserving products and projections through $\beta$. Higher projections return the same code. Induct on $\theta$, then on the rank of the code. The old label and domain persist and the old saturation value $\beta$ becomes $\theta$. This preserves finite saturation. Children persist by induction. Equations (2) and (4) give the same products. In (5) the first moved point of the unit changes with the saturation value. For $\alpha<d$ both sides make the same replacement of any saturated output, and for $\alpha=d$ both saturate. Formula (3) below $\beta$ is unchanged. At or above $\beta$ it has $e=d$ and returns the old root, so (6) follows there from $r_d B=B$. These formulas also give coherence.

### A.2. Identities

Each $r_\xi$ is a homomorphism. For $A\ne I$ apply (6) to $r_dB$ to get

$$
 r_\xi(A*B)=(r_\xi A)*_\xi r_\xi(r_dB).
$$

If $\xi\le d$, use coherence. Otherwise the remaining domain of the left factor is at most $d$, so the right inputs $r_dB$ and $r_\xi B$ have the same effect. The unit case is immediate. Equations (4), (2) and (5) now give $A*I=I$ and

$$
\begin{aligned}
 A*(B*C)&=(A*B)*(A*C),\\
 c(A*B)&=F_A(c(B)),\\
 F_{A*B}(F_A(\alpha))&=F_A(F_B(\alpha)).
\end{aligned} \tag{7}
$$

In the last equation indices at or above $d$ saturate. The product with a nonunit on the left is a proper subtree, hence

$$
 \operatorname{rank}(A*B)<\operatorname{rank}(A)\qquad(A\ne I). \tag{8}
$$

### A.3. Inaccessibility and absoluteness

Suppose $\rho$ is strongly inaccessible. For $\beta<\rho$ the path sets, labelled trees, power sets and well-founded decoding used above lie in $V_\rho$, by induction on $\beta$. Each tree has size less than $\rho$. A well-founded tree has a ranking below $\rho$, and an ill-founded tree has a countable descending path, still in $V_\rho$. Hence $X_\beta\in V_\rho$. At height $\rho$ each nonempty node has $d<\rho$. Its label and $X_d$ belong to $V_\rho$. By rank induction the children lie there as well, with ranks bounded below $\rho$ by regularity. Thus $X_\rho\subseteq V_\rho$.

Also $|X_{\rho+1}|\le\rho$. As in §4 there is at most one node of domain $\rho$. Collapse its first occurrences to a distinguished leaf. Each remaining node has fewer than $\rho$ children and there are at most $\rho$ choices for any label. Each finite depth and the entire collapsed tree have size less than $\rho$. There are at most $\rho^{<\rho}=\rho$ such trees, and restoring each special leaf recovers the code.

Suppose $M$ is a transitive inner model seeing $\rho$ as inaccessible and sharing $V_\rho$. The construction below $\rho$ agrees in both models. At $\rho$ every candidate lies in the common $V_\rho$. Rank induction compares its children and all tests on the same lower inputs. Hence the algebras agree through $\rho$. At $\rho+1$ we need only the outward inclusion. For a code in $M$, all domains $X_d$ agree as $d\le\rho$. Induct on its rank and use (4)–(6) with those same inputs. This gives $X_{\rho+1}^M\subseteq X_{\rho+1}$ with products and projections preserved.

## Appendix B. Truncation induction

Let $\kappa=\kappa_0$. At $\kappa<\theta<\mu$ write $d=d_\theta$ and $\Phi_\theta(B)=r_\theta^M j(B)$. We verify $a_\theta\in X_\theta^M$ and $r_\xi^M a_\theta=a_\xi$ by induction on $\theta$, with the unit cases through $\kappa$ immediate.

1. The label increases strictly, has first moved point $\kappa$ and saturates in at most four moves from there. If $d=\kappa$, all $B\in X_\kappa$ lie in $V_\kappa$ and are fixed. This gives the required inclusion table.
2. By Appendix A.3, $X_d^M$ agrees with the external algebra. Elementarity sends $B$ to $j(B)$ homomorphically into $X_{j(d)}^M$ and preserves $I$. Projecting gives (4).
3. The first moved point becomes $\min(j(c^d(B)),\theta)$. For $\alpha<d$ one has $j(\alpha)<\theta$, so

   $$
   F^\theta_{\Phi_\theta(B)}(j(\alpha))
    =\min\{j(F^d_B(\alpha)),\theta\}
    =F^\theta_{a_\theta}(F^d_B(\alpha)).
   $$

   At $\alpha=d$ both sides equal $\theta$. This gives (5).
4. For $\kappa<\xi<\theta$, (3) uses $e=d_\xi$. On $C\in X_e^M$ the projected branch equals $r_\xi^M j(C)=\Phi_\xi(C)$, giving $a_\xi$ by induction. For general $B\in X_d^M$ we use $\xi\le j(e)$ to get

   $$
   r_\xi^M\Phi_\theta(B)
   =r_\xi^M j(B)=r_\xi^M j(r_eB)
   =\Phi_\xi(r_e B)=a_\xi *_\xi r_\xi B.
   $$

   For $\xi\le\kappa$, $r_\xi a_\theta=I$ and $r_\xi B\in V_\kappa$. Truncate before applying $j$ to obtain $r_\xi^M j(B)=r_\xi B$. This proves (6) and coherence.

Each child is already an element of $X_\theta^M$. The checks admit the root.

## Appendix C. The finite table on one generator

Here write $A=g$, $a_1=A$ and $a_{k+1}=a_k*A$, using $*$ for $\star$. These powers are separate from the truncations of §3. Rank descent gives a first $a_L=I$. Their ranks drop strictly up to that point, so $a_1,\ldots,a_L$ are distinct, with subsequent terms periodic of period $L$.

The last row is the identity. For $i<L$ the first entry is $a_{i+1}$ and left distributivity gives

$$
 a_i*a_{k+1}=(a_i*a_k)*a_{i+1}. \tag{9}
$$

Induct downwards on $i$ and forwards on $k$. The values in row $i$ stay among $a_{i+1},\ldots,a_L$ and move strictly forward until the last element, after which they start again at $a_{i+1}$. The first cycle ends at $a_L$ because $a_i*I=I$. Its length divides $L$. This proves closure and uniqueness of the numbered multiplication.

Let $H=2^{v_2(L)}$. If $L\ne H$ then $L\ge3H$. Set $b=L-2H>0$. The nonfinal rows on the last $2H$ elements agree with those of the ordinary $A_{1+\log_2 H}$ with outputs shifted by $b$ and right arguments read as positive integers. Indeed the nonfinal rows of that ordinary table have periods dividing $H$. Thus the right arguments $b+i+1$ and $i+1$ in (9) have the same effect, and a visit to the last element restarts at the shifted first entry. Downward induction proves the correspondence.

Row $b$ starts at $b+1$ and repeatedly multiplies on the right by $b+1$. On every nonfinal row of the tail this is equivalent to multiplying by 1. Its first cycle traverses exactly the last $2H$ elements. Thus $2H$ divides $L$, contradicting the definition of $H$. Therefore $L=2^s$ and (9) gives the ordinary $A_s$ with generator 1.

[Overview](README.md) · [Verification](VERIFICATION.md)
