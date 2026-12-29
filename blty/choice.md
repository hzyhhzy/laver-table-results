# Lifting a countable cone while recovering choice

[Ground-model construction](cones.md) · [Use of the lifted cone](triangle.md) · [Overview](README.md)

We work in ZF, given the conclusion of [the preceding chapter](cones.md). This chapter uses the column collapse and the iteration in Boyang Hu, [*Classical Laver tables and the Wholeness Axiom*, §§15–16](https://hexagonmath.org/pdf/2612.03816v1#page=41). We spell out the extension needed here. We have to lift infinitely many restrictions coherently and then lift a whole cone, preserving **application** of embeddings.

## 1. Statement

Write $U=V_\Theta$. We have
$$
 V_\lambda\prec V_\sigma\prec V_\delta\prec U,\qquad
 \lambda<\sigma<\delta<\Theta,
$$
where $\delta,\Theta$ are strongly inaccessible in the sense of [§1](cones.md). Each such rank is a transitive model of ZF. For Replacement a family of ranks indexed by a set in a lower rank is bounded by strong inaccessibility. The same argument with set satisfaction covers all scheme codes.

We are given the following sets in $U$.

* $j\colon V_\lambda\prec V_\lambda$, with critical point $\kappa$ and critical sequence $\kappa_i=j^i(\kappa)$ cofinal in $\lambda$.
* Cofinal elementary maps $d_t\colon V_\lambda\to V_\sigma$ with $d_t=d_{t+1}A_t(j)$, where each $A_t$ is a finite application and composition word.
* Increasing $\rho_t$ cofinal in $\lambda$ with $d_t$ fixing $V_{\rho_t}$ pointwise and $\mu_t=d_t(\rho_t)>\lambda$.

The heights $\kappa_i,\rho_t,\mu_t,d_t(\kappa_i)$ are strongly inaccessible and their ranks are elementary in $U$. Indeed all these heights are among the marked heights in [equation (6)](cones.md). Put $\mu=\min_t\mu_t$.

**Proposition.** Some condition in a set forcing over $U$ forces that its extension up to rank $\delta$ satisfies ZFC and has the same system of equations for the given words, with true ranks at the indicated heights. The lifted maps have the same action on ordinals and $d_t^\uparrow$ fixes the new $V_{\rho_t}$ pointwise.

Generic extensions below abbreviate statements using the forcing relation. All uses of arbitrary formula codes over set structures can be made with one set satisfaction formula. The argument does not require an external generic filter for an uncountable ground model.

## 2. Forcing facts used

Use Hu's parameter-free recursion to length $\delta$ in $U$. Denote the forcings by $Q_\xi$, the ground heights by $\gamma_\xi$ and the collapse cardinals in prefix extensions by $c_\xi$ (Hu's $d_\xi$). This notation is local to the chapter. Write $G_\xi$ for the prefix generic, $W_\xi=V_\xi^{U[G_\delta]}$.

Start at $\gamma_0=c_0=\omega$. Each successor uses the column collapse of Hu §15.1 with the least sufficient next height as in Lemma 15.1. At a limit take the supremum of previous heights. Use a direct limit at ground strongly inaccessible limit heights and an inverse limit otherwise. Conditions at a direct limit have bounded support there. At each stage the prefix forces regularity of $c_\xi\ge\gamma_\xi$ and dependent choice at lengths below $c_\xi$.

Here is why Hu's supply of successor stages applies in this ambient model. In the proof of Lemma 15.1 use
$$
 V_\kappa\prec V_{\kappa_1}\prec V_{\kappa_2},\qquad
      j\restriction V_{\kappa_1}\colon V_{\kappa_1}\prec V_{\kappa_2}.
$$
The indicated restriction belongs to $V_{\kappa_2}$ by the bound on its image ranks from strong inaccessibility of $\kappa_2$. For parameters below $\kappa$ the proof gives $\kappa$ as a candidate in $V_{\kappa_1}$. Reflecting existence to $V_\kappa$ and then using $V_\kappa\prec U$ gives the universally quantified supply assertion in $U$. The argument does not require $j$ itself to have target $U$.

Call $\xi\le\delta$ a closure point in this chapter if it is strongly inaccessible and $V_\xi\prec U$. Elementarity makes all shorter parts of the recursion agree in these two ranks. In particular $Q_\theta\in V_\xi$ and $\gamma_\theta<\xi$ for $\theta<\xi$. The following are the facts from [Hu §§16.1–16.4](https://hexagonmath.org/pdf/2612.03816v1#page=44) we use.

1. At a closure point $\xi$ the iteration takes a direct limit, $Q_\xi\subseteq V_\xi$, and $\gamma_\xi=c_\xi=\xi$. The prefix recursion and the restriction of a condition are preserved by the embeddings used here.
2. The tail closure and stabilization arguments of §16.2 and Lemma 16.2 give
$$
       W_\xi=V_\xi^{U[G_\xi]},\qquad W_\xi\models\mathsf{ZFC}.
$$
Each rank below $\xi$ stabilizes at an earlier successor stage and is well-orderable there of size less than the corresponding collapse cardinal. In particular each ground $V_\beta$, $\beta<\xi$, has size less than $\xi$ in the prefix extension. To apply the cited argument simultaneously at these points, use the same iteration to $\delta$. Closure after each prefix preserves the shorter sequences. At a successor rank use the characteristic function on the previous well-ordered rank, then a later collapse. At a limit rank below $\xi$ take the supremum of the least witnessing stages, which is below $\xi$ by preserved regularity. This is exactly the closure requirement on the heights in Hu's stabilization proof.
3. For $\alpha<\eta\le\delta$ compare ground tails over $G_\alpha$ by the existence of a prefix in $G_\alpha$ witnessing the comparison. By Hu's Lemma 16.1, suppose $r\in Q_\alpha$ forces a family of tails to be downward directed. Suppose the union of the supports of all possible tails under $r$ is legal. Suppose at each coordinate $\alpha\le\nu<\eta$, in every pertinent $Q_\nu$ extension, the family yields fewer than $c_\nu$ distinct coordinate values. Then there is a ground tail forced by $r$ to extend them all in the tail preorder. One may **keep the given prefix** $r$. Moreover the construction is definable. Use the specified support and, at each coordinate, the bounded name for the union of the specified values with empty default in the cases where the specification fails. As in Hu §15.1, for a uniquely specified set of bounded rank take all pairs of a lower name and a condition forcing membership. This detail lets us iterate the construction in ZF.

All supports and comparisons use the original ground conditions, with missing coordinates understood to be empty. In particular, when using the last fact, if a condition's prefix is in $G_\alpha$ and the new tail extends its tail in the quotient, the generic containing the new condition contains the original one. Use a common strengthening with the prefix witnessing the comparison. Membership of all shorter projections alone would not suffice.

## 3. One condition for all levels of the generator

Write $G_{<\lambda}=\bigcup_i G_{\kappa_i}$, identifying prefix conditions with empty-tail extensions. We first construct $r_\lambda\in Q_\lambda$ forcing

$$
             j\,''G_{\kappa_i}\subseteq G_{\kappa_{i+1}}
                    \qquad (i<\omega).
             \tag{1}
$$

The base case holds at the top condition since $Q_\kappa\subseteq V_\kappa$ is fixed pointwise. Suppose $r\in Q_\beta$, $\beta=\kappa_{i+1}$, already forces the inclusion at $i$. Put $\eta=\kappa_{i+2}$. For $p\in G_\beta$,

$$
         j(p)\restriction\beta=j(p\restriction\kappa_i)\in G_\beta .
$$

The tails of the images from $\beta$ to $\eta$ are downward directed over $G_\beta$ by taking a common stronger source condition in the filter. We verify the two bounds of §2, as in Hu §16.4.

* At any direct limit $\beta<\chi\le\eta$, the ground function sending $p\in Q_\beta$ to a bound on the support of $j(p)$ below $\chi$ has bounded range, since $Q_\beta\subseteq V_\beta$ and $\chi$ is strongly inaccessible in the ground model.
* If $\beta\le\nu<\sup j\,''\beta$, choose $\theta<\beta$ with $\nu<j(\theta)$. The name at $\nu$ is determined by $p\restriction\theta$. The set $Q_\theta\in V_\beta$ already has size below $\beta$ in $U[G_\beta]$, so the number of values is below $c_\nu$. At or above $\sup j\,''\beta$ every image has empty support, by the direct limit at $\beta$.

Extend $r$ keeping its prefix by the definable tail just described. This forces the next instance of (1). Recursion gives a sequence with exactly coherent prefixes. At $\lambda$ take their union. This is legal since $\lambda$ has countable cofinality and is an inverse limit here. Every lower direct-limit support requirement is already satisfied by a prefix. This constructs $r_\lambda$ without invoking countable choice or applying $j$ to $Q_\lambda$.

## 4. Lifts on bounded ranks and preservation of application

Say a ground cofinal elementary self-embedding $f$ of $V_\lambda$ respects the prefixes if $f\,''G_{<\lambda}\subseteq G_{<\lambda}$. This implies $f\,''G_\xi\subseteq G_{f(\xi)}$ for $\xi<\lambda$ by projection. In particular $j$ respects the prefixes under $r_\lambda$.

For a closure point $\xi<\lambda$, $f(\xi)$ is another such point. Indeed $V_\xi\prec V_\lambda$ and relativizing any fixed formula below $\xi$ and transferring by $f$ gives $V_{f(\xi)}\prec V_\lambda$. Strong inaccessibility is tested using bounded extra rank. Use set forcing on the two sides to lift $f$ to

$$
 f_\xi\colon V_\lambda[G_\xi]\prec V_\lambda[G_{f(\xi)}],\qquad
 \tau^{G_\xi}\longmapsto f(\tau)^{G_{f(\xi)}} .
$$

The forcing theorem for equality and for each formula and its negation proves this claim. Projection names for the earlier generics give $f_\xi(G_\theta)=G_{f(\theta)}$ for $\theta\le\xi$. Prefix translation of names commutes with $f$, so the maps agree on earlier names.

We specify what is required of the name bounds. In $V_\lambda$ the forcing $Q_\xi$ is a set. For each rank up to $\xi$ build a set of names, beginning with the empty set, taking at a successor the power set of pairs from the previous set of names and $Q_\xi$, and at limits taking unions. By the membership construction of §2, the resulting ground set $S$ of names covers $W_\xi$ on evaluation in $G_\xi$. The recursion is absolute here since $V_\lambda\prec U$. Thus the rank $\xi$ of $V_\lambda[G_\xi]$ is exactly $W_\xi$. The same statement holds on the target side. Moreover any given member of $W_\xi$ has some name **in** $V_\xi$, since its rank stabilizes at an earlier prefix, where we can use this recursion below $\xi$.

The union of the restrictions $f_\xi\restriction W_\xi$ will be denoted $f^\uparrow$. For $j$, the restriction at $\kappa$ is the identity on $W_\kappa$ by the earlier names. Thus $W_\kappa\prec W_{\kappa_1}$. Transferring this inclusion by the next lift, using set satisfaction of the stabilized ranks, gives $W_{\kappa_1}\prec W_{\kappa_2}$ and successively the whole elementary chain. For a general $f$ respecting prefixes, transfer the consecutive inclusions by $f_{\kappa_{i+1}}$. The target ranks again form an elementary chain. Cofinality gives $f^\uparrow\colon W_\lambda\prec W_\lambda$ by union. Ground ordinals have the original action.

The prefix property and the lift commute with composition by using the same name in the three successive prefixes. We verify the less immediate assertion for application. Suppose $f,g$ respect the prefixes. For a closure point $\xi<\lambda$ consider the ground graph $g\restriction V_\xi$. At a longer closed prefix above $\xi,g(\xi)$ we have

$$
              (g\restriction V_\xi)\,''G_\xi\subseteq G_{g(\xi)}.
$$

Transport this assertion by the corresponding lift of $f$. The ground graph becomes $f(g\restriction V_\xi)$ and the two generics become the prefixes at $f(\xi),f(g(\xi))$. Since closure points are cofinal, $f\triangleright g$ respects the prefixes.

We need, in addition, equality on all inputs after lifting. Choose a ground bound $\chi<\lambda$ above $\xi,g(\xi)$ with the set of names $S$ from above contained in $V_\chi$. Work at a closure point $\nu<\lambda$ above $\chi,g(\chi)$, with all these ground sets as parameters. In $V_\lambda[G_\nu]$ form

$$
 E=\{(\tau^{G_\xi},g(\tau)^{G_{g(\xi)}}):
                 \tau\in S,\ \tau^{G_\xi}\in W_\xi\}.
$$

This is $g^\uparrow\restriction W_\xi$ and belongs to $W_\nu$ by its bounded domain and range. The definition uses only the ground restriction $g\restriction V_\chi$. Under $f_\nu$ the name set becomes $f(S)$ and that restriction becomes $f(g\restriction V_\chi)$, the ground graph of $f\triangleright g$ up to $V_{f(\chi)}$. Each pair of $f_\nu(E)$ is therefore a pair of the lift of $f\triangleright g$. Its domain is the entire $W_{f(\xi)}$ by elementarity, including elements outside the range of $f^\uparrow$. No assertion $f\,''S=f(S)$ is needed. Taking unions yields

$$
                 (f\triangleright g)^\uparrow
                       = f^\uparrow\triangleright g^\uparrow .
                 \tag{2}
$$

Consequently all $A_t(j)$ respect the prefixes, and they lift precisely to $A_t(j^\uparrow)$. This is a uniform induction on finite words with the lifts defined by bounded names.

## 5. A single tail for the entire cone

Extend $r_\lambda$ trivially to $Q_\mu$, where $\mu>\lambda$ is as in §1. For $p\in G_{<\lambda}$,

$$
       d_t(p)\restriction\mu_t=d_t(p\restriction\rho_t)
                              =p\restriction\rho_t .
$$

The last equality uses bounded support at the direct limit $\rho_t$ and pointwise fixation of $V_{\rho_t}$. Prefixes are compared with empty tails added. In particular $d_t(p)\restriction\mu$ belongs to $G_\mu$. Consider the tails above $\mu$ of the following family.

$$
                   \bigcup_{t<\omega}d_t\,''G_{<\lambda}.
$$

Each image is directed because any two source conditions lie in one longer bounded prefix filter. The images are nested since

$$
 d_t(p)=d_{t+1}\big(A_t(j)(p)\big)\in d_{t+1}\,''G_{<\lambda}
$$

by §4. They give a directed family in the tail preorder.

Below every direct limit $\chi>\mu$, bounds for all possible image supports are values of a ground function on a subset of $\omega\times V_\lambda$. As $\chi$ is strongly inaccessible these bounds have a common bound below $\chi$. In the $Q_\mu$ extension, this indexing set is already well-orderable of size below $\mu$. The witnessing enumeration remains available in later extensions, so the number of distinct values at coordinate $\nu\ge\mu$ is below $c_\nu$. The directed union lemma in §2 provides one $Q_\delta$ condition extending the given prefix and forcing

$$
           d_t\,''G_{<\lambda}\subseteq G_{<\sigma}
                     \quad(t<\omega).
$$

Here $G_{<\sigma}$ is the union of the bounded prefix filters. Membership follows from the quotient comparison in §2, then projection to a prefix containing the given image condition.

For each $d_t$ repeat the bounded-name lift of §4. The target ranks $W_{d_t(\kappa_i)}$ are an elementary chain exhausting $W_\sigma$ by cofinality. Thus $d_t^\uparrow\colon W_\lambda\prec W_\sigma$ and it fixes $W_{\rho_t}$ pointwise by the earlier names there. Composition and (2) give

$$
           d_t^\uparrow=d_{t+1}^\uparrow A_t(j^\uparrow).
$$

All graphs and their countable sequence have a common rank bound below $\delta$. The critical sequence of $j^\uparrow$ is unchanged and cofinal in $\lambda$. This proves the proposition.

## 6. What returns to the ground model

The [triangular array argument](triangle.md) now applies **inside** $W_\delta$. Hence the above condition forces that a transitive set with the original natural numbers satisfies $\mathsf{ZFC}+I1$. It follows that

$$
       T\vdash \operatorname{RFN}_{\Sigma^0_1}(\mathsf{ZFC}+I1).
$$

Indeed any given proof code from that theory is still a proof code in the forcing interpretation. Soundness for the set model, by induction on the proof and set satisfaction, produces a natural-number witness for its existential arithmetic conclusion. The forcing adds no natural numbers and does not change verification of finite certificates. A condition forcing that such a witness exists has an extension deciding a particular numeral. If the ground universe had no witness, even that extension would force rejection of its certificate. All this is expressed in $T$ using the ground set $U$, its set forcing, and satisfaction for set structures. The reasoning does not assert the existence in the ground universe of the lifted embeddings or of a set generic over that universe.
