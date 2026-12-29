# From a reverse trace chain to a cone of true ranks

[Overview](README.md) · [Source of the trace axiom](reflection.md) · [Lifting to choice](choice.md)

We now work entirely in

$$
             T=\mathsf{ZF}+\operatorname{Tr}(D,1).
$$

Here $D$ is the one specific primitive recursive sequence in [the synchronization argument](synchronization.md). Totality of a computer program is **not** an additional assumption of $T$. In particular we have to recover unbounded first-row periods from the trace itself.

Write $A_t$ in this chapter for the **modified** left action called $A'_t$ in §4 of that argument. Our goal is a cofinal elementary map $j\colon V_\lambda\to V_\lambda$ with critical sequence cofinal in $\lambda$ and a sequence of cofinal elementary maps

$$
 d_i\colon V_\lambda\longrightarrow V_\sigma,\qquad
 d_i=d_{i+1}A_i(j)
 \tag{1}
$$

eventually equal to inclusion on every bounded rank. The high cutoffs for forcing will be obtained from the same trace.

## 1. What a trace determines

Use $\zeta,\eta,\mathcal E(\zeta,\eta)$ as in [the trace axiom](reflection.md). For a trace $a$ put $c(a)=\min\{\xi<\zeta:(\xi,\xi)\in a\}$, with default $\zeta$. The section formula gives
$c(a\triangleright b)=\min(e(c(b)),\zeta)$ for a representative $e$ of $a$ and $c(b)<\zeta$. An inclusion on the right stays an inclusion. In fact below the image of the first diagonal point there is no diagonal point in any relevant section, and at that image itself there is one if it is below the cutoff.

We use the finite trace algebra of [Cao 09, §§2, 28 and 32](https://github.com/ZhiqiuCao/AI-for-googology/blob/main/googology-related-en/09_Yarn_Function_Totality_and_Uniform_Arithmetical_Reflection.pdf). Here are the facts and how the cutoffs enter them.

* For nontrivial $a$, the successive left-associated powers $a^{[1]}=a$, $a^{[r+1]}=a^{[r]}\triangleright a$ form a finite Laver table of order $N=N(a)$, with $a$ as row 1 and inclusion as row 0. Indeed the construction in [the trace axiom](reflection.md) gives a strictly smaller least target height at the next power as long as the left factor is nontrivial. It suffices to take a representative at that least height for a single step. The resulting finite cyclic algebra is the ordinary table by [Hu, Lemma 3.1](https://hexagonmath.org/pdf/2612.03816v1).
* Put $\gamma_k(a)=c(a^{[2^k]})$ for $k<N$ and $\gamma_k(a)=\zeta$ for $k\ge N$. A row $r$ has critical point $\gamma_{\nu(r)}(a)$. For a lower limit cutoff the restriction to that cutoff commutes with formation of the powers by the section formula. Exponents whose restrictions are inclusion repeat at multiples of the first such exponent, which divides $2^N$. Comparing at cutoffs thus orders the critical points by valuation. In fact for $p<q<N$ the row $r=2^q-2^p$ has first moved position $p$ and $r(p)=q$ by [the position formula](finite.md). Its representative moves $\gamma_p(a)$ to $\gamma_q(a)$, proving strictness.
* For the same $p<q$,

$$
                   V_{\gamma_p(a)}\prec V_{\gamma_q(a)}.
                   \tag{2}
$$

Indeed the representative just used is the identity on the smaller rank and sends it to the larger one. Each marked height $\gamma_p(a)<\zeta$ is uncountable and strongly inaccessible in the following choice-free sense. There is no cofinal map to it from any strictly lower $V_\xi$. Such a map would be in the domain of a representative whose critical point is that height. Its image would have exactly the same domain and pointwise values, but would have to be cofinal in a strictly larger ordinal. This argument only needs finite extra rank above the height, available since $\zeta$ is a limit.

For a word $W$, application to the critical point at position $k$ has endpoint $\gamma_{W(k)}(a)$, by the critical point formula and the table calculation. If that endpoint is strictly below $\zeta$, all intermediate endpoints are too. Every representative then gives the same map on the indicated rank, since for $x$ below the source endpoint every member of its image still has rank below $\zeta$. Denote the map by $W(a)^\sharp$ on this domain. It is elementary between the two ranks by relativization.

For later use one needs equality of whole graphs. Suppose $a,b$ have representatives $e,f$ and $\alpha$ is a marked point with $e(f(\alpha))<\zeta$. The graph $f\restriction V_\alpha$ is a set in $V_\zeta$. In a section of the trace of $f$ at a limit above $e(f(\alpha))$, its membership data on $V_\alpha\times V_{f(\alpha)}$ describe this graph completely. Applying $e$ gives the full data for $e(f\restriction V_\alpha)$ on $V_{e(\alpha)}\times V_{e(f(\alpha))}$. The truncation in trace application retains this entire rectangle. Thus

$$
 (a\triangleright b)^\sharp\restriction V_{e(\alpha)}
               = e(f\restriction V_\alpha).
$$

In particular $(X\triangleright Y)^\sharp X^\sharp=X^\sharp Y^\sharp$ on every marked segment with final endpoint below the cutoff, by commuting one letter at a time. This argument uses no choice of representatives along an infinite sequence.

## 2. The two outer heights

Let $(a^*_i)$ witness $\operatorname{Tr}(D,1)$. From the shift identities for $D$, for each $t$

$$
              a^*_0=(J^{g(t)}\triangleright J)(a^*_t)\ne I.
$$

In particular the position $c_{g(t)}=J^{g(t)}(0)$ is unsaturated in the finite table of $a^*_t$. Since $g(t)$ tends to infinity, the entire increasing orbit $c_k$ exists on stable positions. Monotonicity recovers all $J(p)$, then all finite terms by the inequality at the end of [§3](synchronization.md). This supplies unbounded first-row periods **inside** $T$.

Discard the first round $D_0=J^2$ and use the chain substitution in [§4](synchronization.md). We get a sequence $(a_t)$ with $a_0=a^*_1$ and

$$
 a_t=(Q_t\triangleright J)(a_{t+1}),\qquad
 Q_t=L_t A_t,\qquad L_t=C_{t+1}^A\triangleright B_t ,
 \tag{3}
$$

where $C_t^A=A_{t-1}\cdots A_0$, $B_t$ is the separate square scan, and $Q_t$ now denotes the modified combined action. As $c_2=2$, the added first round ensured that

$$
      \delta=\gamma_1(a_0)<\Theta=\gamma_2(a_0)<\zeta.
$$

Every $a_t$ is nontrivial since otherwise (3) propagates inclusion backwards. Write $N_t=N(a_t)$ and $C^Q_{i,t}=Q_{t-1}\cdots Q_i$, $C^Q_t=C^Q_{0,t}$, using analogous notation for $A$ and $B$. For $k<N_t$, substitution in (3) and left self-distributivity give

$$
  \gamma_k(a_t)=\gamma_{Q_t(k)}(a_{t+1}),\qquad Q_t(k)<N_{t+1}.
  \tag{4}
$$

Indeed the $2^k$th power of $a_t$ is obtained by applying $Q_t$ to that of $a_{t+1}$. It is nontrivial, so the latter power and the resulting position are both unsaturated. Hence $N_t\le N_{t+1}$. Also

$$
    C_t^Q=C_t^A C_t^B,\qquad
    \delta=\gamma_{C_t^Q(1)}(a_t),\qquad C_t^Q(1)<N_t.
    \tag{5}
$$

Both outer heights remain marked in every later row by (4).

## 3. Stabilization

All three streams $A,B,Q$ fix 0 and eventually fix each position. For $B$ this follows from the first cell's increasing exponent and the right-list calculation in [§2](synchronization.md). In fact $C_t^B(1)=L^{u_t}(1)=c_{u_t+1}\to\infty$. For $A$, the first cell reads $U$ without preliminary squares. Its first moved position $h_t$ grows strictly, and $h_0=1$. The actual read in any later cell has first moved position equal to the image of 1 under its read history. This holds for either the square or $U$ locally and is preserved by transport by $S$ in §4 of that argument. Every such history has the updated first cell's history as a right divisor. Thus $A_t$ fixes positions below $h_t$ and $A_t(h_t)\ge h_{t+1}$. This also gives the assertion for $Q$ by (3) and the assertion for $B$.

Put $p_{i,t}(k)=C^A_{i,t}(k)$ for $t\ge i$. For fixed $i,k$ and sufficiently large $t$,

$$
         p_{i,t}(k)\le C_t^A(k)<C_t^A(C_t^B(1))=C_t^Q(1).
$$

Moreover $B_t$ fixes all positions up to and including $k$ for large $t$, so $L_t$ fixes all positions up to and including $C_{t+1}^A(k)$. In particular $Q_t(p_{i,t}(k))=p_{i,t+1}(k)$. By (4) and (5) the following eventual values exist strictly below $\delta$.

$$
 \alpha_k=\lim_{t\to\infty}\gamma_k(a_t),\qquad
 \beta_i(k)=\lim_{t\to\infty}\gamma_{p_{i,t}(k)}(a_t).
 \tag{6}
$$

These limits denote eventual equality. Any finite selection of these heights and of the two outer heights can be compared in one sufficiently late row. Thus they are strongly inaccessible as above and every inclusion between their ranks is elementary by (2). Both $k\mapsto\alpha_k$ and $k\mapsto\beta_i(k)$ are strictly increasing. Put

$$
           \lambda=\sup_k\alpha_k,\qquad \sigma=\sup_k\beta_0(k).
$$

The common target height for all $i$ is $\sigma$, since
$\beta_0(k)=\beta_i(C_i^A(k))$ and $\beta_i(k)\le\beta_0(k)$. Both suprema are below $\delta$ by its uncountable cofinality. Elementary chains give
$V_\lambda\prec V_\sigma\prec V_\delta\prec V_\Theta$,
allowing equality for the moment between the first two. Indeed the marked points below a supremum are cofinal there and every pair of marked ranks is comparable by elementary inclusion.

## 4. Taking unions of actual maps

For any fixed $k$ and sufficiently large $t$, the restriction $a_t^\sharp$ sends $V_{\alpha_k}$ elementarily to $V_{\alpha_{J(k)}}$. Enlarge $t$ so that $Q_t$ fixes through $J(k)$. Every letter of $Q_t$ does so since none decreases a position. In the next trace table this means that $Q_t(a_{t+1})$ acts identically on the source and target of this restriction. Commuting (3) on the marked domain as in §1 gives equality of the restrictions of $a_t^\sharp,a_{t+1}^\sharp$. All endpoints used are below $\delta$. Taking the union of the eventual maps gives

$$
             j\colon V_\lambda\prec V_\lambda,\qquad
             j(\alpha_k)=\alpha_{J(k)}.
$$

The formula for an ordinal at the boundary follows by taking a larger marked domain. Its critical point is $\kappa=\alpha_0$ and $j^r(\kappa)=\alpha_{c_r}$ is cofinal in $\lambda$. Elementary chain unions on both sides give elementarity. Every fixed finite word $W$ has the same stabilization property, with limiting restriction $W(j)$. For an application, first stabilize the two children on sufficiently large fixed marked segments, including a segment containing the graph of the required restriction. Its image is the whole restriction by §1. All the finitely many positions have stable values, so this induction needs no uniform bound over all words.

For fixed $i,k$ the restrictions of $C_{i,t}^A(a_t)$ from $V_{\alpha_k}$ to $V_{\beta_i(k)}$ also stabilize. Rewrite the earlier map in the next row. With every word on the following line evaluated at $a_{t+1}$ we have

$$
 (Q_t\triangleright C_{i,t}^A)Q_t
      =Q_t C_{i,t}^A
      =L_t C_{i,t+1}^A .
$$

On the left the right factor fixes $V_{\alpha_k}$, and on the right the left factor fixes $V_{\beta_i(k)}$, by the position bounds of §3. The final endpoint is $\beta_i(k)<\delta$. The graph version of commutation from §1 now gives the required equality. Take the unions of these eventual maps. They are cofinal elementary

$$
        d_i\colon V_\lambda\to V_\sigma,
        \qquad d_i(\alpha_k)=\beta_i(k).
$$

Using $C_{i,t}^A=C_{i+1,t}^A A_i$ and stability for the fixed word $A_i$ proves (1). All objects were obtained from eventual restrictions uniquely specified by traces. Replacement in ZF collects them.

## 5. Room for the simultaneous lift

Set $\rho_i=\alpha_{h_i}$. Every action $A_t$ for $t\ge i$ fixes positions below $h_i$. Equivalently its first critical point is at least the marked height at $h_i$. The restrictions defining $d_i$ thus fix $V_{\rho_i}$ pointwise. We have

$$
       \mu_i=d_i(\rho_i)=\beta_i(h_i)
         =d_{i+1}(A_i(j)(\rho_i))
         \ge d_{i+1}(\rho_{i+1})=\mu_{i+1}.
$$

As $\rho_i$ increases to $\lambda$, every $\mu_i$ is at least $\lambda$. It cannot equal $\lambda$ since it is strongly inaccessible while $\lambda$ has cofinality $\omega$. In particular $\lambda<\sigma$. This proves all the hypotheses of [the simultaneous lift](choice.md), including $\lambda<\min_i\mu_i$. The modified left stream is exactly [the triangular array](triangle.md), since its birth times, initial histories and transported local reads are the ones specified in §4 of [the synchronization argument](synchronization.md).
