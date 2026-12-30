# An upper bound for Offset Laver Scan

[Definition and finite proof](ols.md) · [BLTY upper bound](upper.md) · [Overview](README.md)

**Theorem.** $\mathsf{ZFC}+I0$ proves totality of OLS. It also proves that there is a transitive set model of $\mathsf{ZFC}+I1$ in which OLS and BLTY at all finite marks are total.

We use [the truth structures and embedding conventions of the BLTY upper bound](upper.md#1-the-theory-s). Write $D=V_\lambda$, $X=V_{\lambda+1}$ and $\mathcal M_\xi=(X,\in,T_{<\xi})$. For an elementary self-map $f$ of $D$ write

$$
     E_\xi(f):\qquad f^+\colon\mathcal M_\xi\prec\mathcal M_{f(\xi)},
             \qquad E_*(f):\qquad \forall \xi<\lambda\ E_\xi(f).
$$

These indices are truth levels. The finite second-order levels of the lower-bound proof play no role here. By [§6 of the BLTY upper bound](upper.md#6-from-i0-to-elementary-maps-at-all-bounded-truth-levels), I0 gives a generator $j$ with $E_*(j)$, critical point $\kappa>\omega$ and critical sequence cofinal in $\lambda$. This is the only large-cardinal input to the totality argument. We use the identity as an empty product. Other self-maps in the product arguments have cofinal critical sequences.

The offset requires a new operation. In the table the second argument of the read is $K-1$ for the history $K$. When $K=NL$ the finite braid of [the comparison proof, §3](ols.md#3-moving-a-predecessor-across-a-product) expresses this as $F(N,L)J$. We prove that the corresponding limit on embedding graphs preserves the truth levels needed for the reverse construction.

## 1. A limit obtained by adding factors on the left

Composition is read right to left. Application $f\triangleright g=f^+(g)$ acts on a graph. The property $E_*$ is closed under composition and application. For application, to transport $E_\xi(g)$ use $f^+$ at a level strictly above $\xi,g(\xi)$. Both truth rows are available, so the assertion about $g$ is first-order there. This gives $E_{f(\xi)}(f\triangleright g)$. Restricting a truth predicate to a lower level using that level as a parameter gives $E_\xi(f\triangleright g)$. For composition use $(fg)^+=f^+g^+$. The critical sequence of an application is the image of the second map's critical sequence. A nonidentity composite dominates on ordinals the factor of least critical point and shares its first moved ordinal.

Let $A,B$ be nonidentity maps with $\operatorname{crit}A>\operatorname{crit}B=b$. Define

$$
 \begin{gathered}
 Z_0=A,\quad B_0=B,\quad D_0=\mathrm{id},\\
 B_{i+1}=Z_i\triangleright B_i,\qquad
 Z_{i+1}=B_{i+1}\triangleright Z_i,\qquad D_{i+1}=Z_i D_i .
 \end{gathered}
$$

Here $D_i$ is a product of maps. The identities for application give

$$
 Z_iB_i=B_{i+1}Z_i=AB,\qquad
 B_i=D_i\triangleright B,\qquad D_{i+1}B=AB D_i.                   \tag{1}
$$

All $B_i$ have critical point $b$. The critical points $\alpha_i$ of $Z_i$ increase strictly since $\alpha_{i+1}=B_{i+1}(\alpha_i)$. They are cofinal in $\lambda$. Otherwise their supremum $\theta<\lambda$ satisfies $AB(\theta)=\theta$ by continuity at countable suprema and $AB(\alpha_{i-1})=B_{i+1}(\alpha_{i-1})<\alpha_{i+1}$. This is impossible above $b$ because the critical sequence of $B$ is cofinal.

For $i\ge k$, equation (1) gives $D_i(B^k(b))=(AB)^k(b)$. Thus $D_i$ eventually agrees on every bounded input rank, since the next left factor eventually fixes the entire image of that rank. Let $F(A,B)$ be the union of these stable restrictions. It is elementary, has the critical point of $A$ and dominates $A$ on ordinals. In particular it has cofinal critical sequence. The same argument works for every tail of the left product, starting from $(Z_i,B_i)$. For $A=\mathrm{id}$ define $F(A,B)=\mathrm{id}$.

In addition $F(A,B)\triangleright B=AB$ as graphs. On the ranks below $\alpha_i$ the map $B_{i+1}$ agrees with $AB$ by (1). On bounded ranks the images of bounded restrictions of $B$ under $D_i$ stabilize to their images under $F(A,B)$. The resulting domains exhaust $D$. This proves the graph equality directly.

## 2. A product obtained by adding factors on the right

Fix $\eta<\lambda$ and an ordinal $b_*>\eta+1$ below $\lambda$. Let $R_0(p)$ require that $p$ be an elementary self-embedding of $D$ with a cofinal critical sequence, $\operatorname{crit}p>b_*$ and $E_\eta(p)$. Define $R_{m+1}(p)$ to require $R_0(p)$ and the following condition. For any $\zeta<\operatorname{crit}p$, $A\in X$ and finite tuple $x$ in $X$, there are $v,A'$ with

$$
 \begin{aligned}
 R_m(v),\qquad \zeta<\operatorname{crit}v<\operatorname{crit}p,\qquad
              v(\operatorname{crit}v)&=\operatorname{crit}p,\\
               v^+(A')=A,\qquad v^+(x)&=p^+(x).
 \end{aligned}                                                     \tag{2}
$$

The conditions decrease with $m$. Each $R_m$ is definable in $\mathcal M_{\eta+1}$, since truth row $\eta$ suffices to test $E_\eta$ at a map fixing $\eta$. If $p$ has $E_{\eta+1}$ and critical point above $b_*$, then all $R_m(p)$ hold. Induct on $m$ and reflect the existence in (2) along $p^+$ with parameters $\operatorname{crit}p,\zeta,A,x,p^+(x),\eta,b_*$. In the image $v=p,A'=A$ work. This is the fixed-level version of [the small-source construction](upper.md#7-a-product-with-a-smaller-source).

Suppose $p_i$ satisfy $R_0$, their critical points $\tau_i$ increase strictly to $\lambda$, and for each $m$ all sufficiently late $p_i$ satisfy $R_m$. Then the eventual product $P=p_0p_1\cdots$ has $E_\eta$. Here are details for the common height $\lambda$. Let $P_i$ be the tail starting with $p_i$. Bounded inputs are eventually fixed by all further right factors, so each tail is elementary on $D$, cofinal on ordinals and $P_i^+=p_i^+P_{i+1}^+$. The cut identity

$$
      P_i^+(A)\cap V_{P_i(\xi)}=P_i(A\cap V_\xi)
$$

gives preservation and reflection of equality and membership in $X$.

Induct on truth levels $\xi\le\eta$ and then on formulas for all such sequences simultaneously. Earlier levels handle atomic truth queries, since labels below $\eta$ are fixed. For existential reflection at parameters $P_0^+x$, discard a finite prefix through which truth transfers by $E_\xi$, leaving a witness $A_N$ at $P_N^+x$. Take $N$ large enough that $R_1(p_i)$ holds for $i\ge N$. For each such $i$ let $m_i$ be the largest $m\le i$ with $R_{m+1}(p_i)$, so $m_i$ tends to infinity. Apply (2) to obtain $v_i$ with $R_{m_i}$, critical point $\sigma_i$ strictly between $\tau_{i-1}$ and $\tau_i$ (use $b_*$ at the first step), and

$$
       v_i^+(A_{i+1})=A_i,\qquad
       v_i^+P_{i+1}^+x=P_i^+x .
$$

The new right product $Q=v_Nv_{N+1}\cdots$ has the same hypotheses. The compatible cuts give

$$
 Q^+x=P_N^+x,\qquad Q^+\left(\bigcup_{i\ge N}(A_{i+1}\cap V_{\sigma_i})\right)=A_N.
$$

Indeed all later factors fix the indicated cuts, and $P_{i+1}$ fixes ranks below $\sigma_i$. The induction hypothesis for the shorter formula on $Q$ produces the source witness. The other direction sends a witness forward. This proves the assertion.

## 3. The left product preserves the truth hierarchy

Suppose $E_*(A)$ and $E_*(B)$ in §1. We show $E_*(F(A,B))$. The identity case is immediate. Fix $\xi<\lambda$. Choose an infinite cardinal $\delta<\lambda$ above $b$ and the eventual value of $D_i(\xi)$. Such cardinals are cofinal by the critical sequence of $j$. Set $\eta=\delta+1$, $b_*=\delta+\omega$. Take $n$ so large that $D_{n+1}(\xi)<\delta$ and $\operatorname{crit}Z_n>b_*$. Write $B'=B_{n+1}$, $U_0=Z_n$, and count the remaining factors by

$$
 S_0=\mathrm{id},\qquad U_{k+1}=(S_k\triangleright B')\triangleright U_k,
 \qquad S_{k+1}=U_{k+1} S_k .
$$

These are exactly $U_k=Z_{n+k}$ and $D_{n+k+1}=S_k D_{n+1}$. All finite products here have $E_*$ by §1. Also $B'(\delta)>b_*$ since $B'$ moves the cardinal $\delta$ to a larger cardinal.

Let $S$ be the stable limit of the $S_k$. To prove $E_\eta(S)$, fix any finite parameter tuple in $X$. Code it, $B'$ and a sequence cofinal in $\lambda$ into a single $w\in X$ by natural number tags. We construct a product $P_0=\mathrm{id}$, $P_{k+1}=P_k p_k$, maintaining

$$
 P_k^+w=S_k^+w,\qquad E_\eta(P_k),\qquad
        U_i\in\operatorname{ran}(P_k^+)\quad(i\ge0).
$$

The maps $P_k$ fix $b_*$ and every smaller ordinal. Write $P_k^+W=U_k$. Since $E_\delta(U_k)$ is expressible using truth row $\delta$ in $\mathcal M_\eta$ and $U_k$ fixes $\delta$, we get $E_\delta(W)$. The preimage $W$ has critical point above $b_*$ and cofinal critical sequence by the same elementarity. Now put

$$
             H=B'\triangleright W,\qquad P_k^+H=U_{k+1}.
$$

Here $P_k^+B'=S_k^+B'$ by the choice of $w$. Transporting $E_\delta(W)$ along $(B')^+$ gives $E_{B'(\delta)}(H)$, using a truth level above $\delta$ for the transport. Thus $H$ has $E_{\eta+1}$ and has critical point above $b_*$. This restores the stronger property at every step from the same $B'$.

Apply $R_{k+1}(H)$ to obtain $p_k$ with $R_k(p_k)$ matching $H^+$ on $w$. For the parameter $A$ in (2) use the tagged sequence of all preimages of the $U_i$ under $P_k^+$. Each preimage is then in the range of $p_k^+$, so all the range requirements persist. Furthermore

$$
 P_{k+1}^+w=P_k^+H^+w=U_{k+1}^+P_k^+w=S_{k+1}^+w .
$$

The middle equality follows from bounded graph restrictions. For $k>0$ take the preceding critical point as lower bound in (2), since

$$
 P_k(\operatorname{crit}p_{k-1})=\operatorname{crit}U_k
        <\operatorname{crit}U_{k+1}=P_k(\operatorname{crit}H).
$$

The first equality uses the endpoint clause of (2) at the preceding step.

The critical points of the $p_k$ increase to $\lambda$. For each entry $\chi$ of the cofinal sequence the value $P_k(\chi)=S_k(\chi)$ eventually stabilizes. As long as $\operatorname{crit}p_k\le\chi$, that value strictly increases at the next step. Apply §2 to the resulting right product $P$. By bounded restriction and the equalities on $w$, we have $P^+w=S^+w$. For example, at any fixed input cut the image ordinal and the images of the bounded parameter sections eventually stabilize for both products. Equality of the finite images of $w$ thus gives equality on the limiting sections. This matches every prescribed parameter tuple by a map having $E_\eta$. Hence $S$ has $E_\eta$. Composing with $D_{n+1}$, which sends $\xi$ below $\delta$, proves $E_\xi(F(A,B))$. The selected $\xi$ was arbitrary.

## 4. Realizing the offset on graphs

Use finite expressions in the identity and a generator, with composition, application and the operation $F$ of §1 when its critical-point inequalities hold. For the OLS schedule include one initial action $L=J\triangleright J$ on its own, with no decrement. All subsequent cells inherit it. If $N$ is the history through a cell excluding this seed, use

$$
              K=NL,\qquad a=K\triangleright J,\qquad
              r=a\triangleright(F(N,L)J).                          \tag{3}
$$

The rightmost $J$ in the parentheses is composed with $F(N,L)$. For any generator $e$ with critical point $\kappa$ and cofinal critical sequence, $L[e]$ has critical point $e(\kappa)$. Each $N[e]$ is the identity or has critical point at least $e^2(\kappa)$. Indeed, assuming this at a read, $F(N,L)[e]$ fixes $\kappa$, the second argument of (3) has critical point $\kappa$, and the read has critical point

$$
           a[e]\bigl(\kappa\bigr)=K[e]\bigl(e(\kappa)\bigr)\ge e^2(\kappa).
$$

This proves the induction and the legality of every occurrence of $F$.

Recall from [the position argument](upper.md#4-position-ranks-and-finite-tables) the cofinal sequence $\gamma_i(e)$ of critical points of pure terms and the finite quotients. For expressions in (3) the same position formula holds. Here is the extension to $F$. Approximate any fixed expression by finite words, requiring agreement on any prescribed bounded input rank and equality in any prescribed finite quotient. For composition enlarge the ranks for the left factor to contain the image of the required source segment. For application use the image of a bounded restriction of the second graph, taking the first map on a rank containing that restriction. For $F$ first go far enough in (1) to stabilize the desired rank and to reach the zero row for $Z_i$ in the prescribed table. Then use the finite approximation for that finite product. The finite braid always stabilizes under projection, since the smaller table simply sees extra identity factors. Induction from the pure quotient theorem therefore gives

$$
        W[e]\bigl(\gamma_i(e)\bigr)=\gamma_{W(i)}(e),\qquad
        \nu_s(W_s\star 2^i)=\min(s,W(i))\quad(i<s).
$$

Indeed a finite approximant agreeing at $\gamma_i(e)$ already identifies a unique output index, and the quotient can be prescribed independently. By the finite braid, $F(N,L)J$ in the table is $NL-1=K-1=a-2$. Thus (3) gives the actual OLS reads.

## 5. Reverse realization

The schedule, including all finite expressions used, has a fixed real code. Call a generator $e$ admissible if it has critical point $\kappa$, cofinal critical sequence, and every listed expression on $e$ is defined, fixes all ordinals below $\kappa$ and satisfies $E_\xi$ for every $\xi<\kappa$. Include the generator and every subexpression in the list. This is a uniform first-order test over $\mathcal M_\kappa$ with the code and $\kappa$ as parameters. Graphs, sequences of graphs and bounded stabilization are expressible by subsets of $D$, and truth row $\xi$ tests $E_\xi$ for maps fixing $\xi$. The original $j$ passes by §§1–4.

Write $D_t$ temporarily for the current round expressions including the seed as round zero. Build a sequence

$$
 e_0=j,\qquad e_t=D_t[e_{t+1}]\triangleright e_{t+1},
             \qquad e_t\text{ admissible}.                         \tag{4}
$$

Initially all rounds are empty and the sequence is constant. Insert the seed first. Then insert the reads in order of cell, and within each cell in order of time. At insertion in round $t$ the earlier rounds contain exactly the history received by this cell in those rounds. The current round contains its strict left prefix. Thus their combined expression is $K$ of (3). For the seed take $K$ to be the identity and the second argument of the read to be $J$.

By (4) and successive substitution, $K[e_{t+1}]\triangleright e_{t+1}=j$. Substitution holds also for $F$ because its graph is defined in $X$ by the finite recurrence and bounded stabilization, and the acting maps here have elementary natural extensions on $X$. Hence the new action at $e=e_{t+1}$ is $h=j\triangleright v[e]$, where $v$ is the second argument. By admissibility and $E_\kappa(j)$, $h$ fixes ordinals below $j(\kappa)$ and satisfies $E_\xi(h)$ for all $\xi<j(\kappa)$. In particular $h^+$ is elementary on $\mathcal M_\kappa$ and fixes the real code and $\kappa$.

With the old tail $(e_i)_{i\ge t+1}$ as a parameter, ask in $\mathcal M_\kappa$ for an admissible tail $(z_i)_{i\ge t+1}$ satisfying

$$
 z_i=D_i[z_{i+1}]\triangleright z_{i+1}\quad(i>t),\qquad
 e_i=r[z_{t+1}]\triangleright z_i\quad(i\ge t+1).
$$

After applying $h^+$ the old tail witnesses the assertion, since $r[e_{t+1}]=h$. Reflect back. At the junction, with $z=z_{t+1}$ and $R=r[z]$,

$$
 e_t=D_t[R\triangleright z]\triangleright(R\triangleright z)
                 =(R D_t[z])\triangleright z .
$$

Keep the old sequence through $t$ and the new tail thereafter. This inserts precisely the intended read. At limit stages take eventual values of each coordinate. A coordinate can change only at the finitely many reads in strictly earlier rounds. This completes (4) by set recursion in ZFC.

Finally (4) implies $\gamma_i(e_t)=\gamma_{D_t(i)}(e_{t+1})$. Dropping the seed transition, every decrement in the actual trajectory therefore strictly decreases an ordinal until position zero is reached. A sufficiently high finite table realizes all these finitely many unsaturated positions. [Every earlier trial terminates](ols.md#2-a-table-always-finishes), proving totality.

By [the transitive-model construction](upper.md#8-the-transitive-set-model), I0 also gives a transitive set model of $\mathsf{ZFC}+I1$ satisfying totality of all finite BLTY marks. The arithmetic sentence asserting totality of OLS is absolute to that same model, since its natural numbers and finite computations are the actual ones. This proves the joint upper bound.
