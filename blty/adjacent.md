# Gaining two levels at adjacent cuts

[One-row proof](one-row.md) · [Second-order and inverse-product lemmas](lifting.md) · [Overview](README.md)

Work in ZFC. For a cofinal elementary map $p$ between rank segments write $p\triangleright u=p^+(u)$ for its action on a graph. Let $E_m(p)$ be second-order $\Sigma^1_m$ elementarity for arbitrary predicate parameters, using $p^+$ for their images. We use [Lifting, §§1–3](lifting.md) for the graph identities, level zero, closure under finite words of self-maps and the inverse-product lemma.

The point of this argument is that the current generator may change with time. We factor through any sufficiently late generator, keeping the entire calculation between the same two adjacent ranks.

## 1. Local lemma

Let $D=V_\alpha$, $D'=V_\beta$ be true rank segments satisfying ZFC, both heights of cofinality $\omega$, with $\alpha<\beta$. Let $p_t\colon D\prec D'$ be cofinal, with $p_t=p_{t+1}R_t$. Suppose $j_t$ are elementary self-embeddings of $D$ with common critical point $\kappa$ and cofinal critical sequences. For each $t$ let $A_t$ be a finite application and composition word in $j_{t+1}$, allowing the identity, such that

$$
                         j_t=A_t\triangleright j_{t+1}.
$$

From some $b$ onward suppose

$$
 \begin{aligned}
    K_t&=B_t A_t,\quad B_t\text{ a finite word in }j_t,\qquad
                 K_t(\kappa)=\kappa,\\
    H_t&=K_t\triangleright j_{t+1},\qquad Y_t=K_t j_{t+1},\\
    R_t&=H_t\triangleright Y_t,\qquad K_{t+1}=R_t K_t A_{t+1}.
 \end{aligned}                                                      \tag{1}
$$

Finally let $p_t$ fix $V_{\rho_t}$ pointwise, where $\rho_t=H_t(\kappa)$ for $t\ge b$.

**Lemma.** If $E_m(p_t\triangleright j_t)$ holds for all sufficiently large $t$, then $E_{m+2}(j_s)$ holds for every $s$.

## 2. A single map at the higher rank

For $t\ge b$ one obtains

$$
 H_{t+1}=R_t\triangleright H_t,\qquad Y_t=H_tK_t,\qquad
 \operatorname{crit}(R_t)=\rho_t,\qquad
 \rho_{t+1}=R_t(\rho_t)>\rho_t .
$$

Indeed $H_t,Y_t$ both have critical point $\kappa$, and $A_{t+1}\triangleright j_{t+2}=j_{t+1}$. The critical sequence of $H_b$ is cofinal since its $n$th point is $K_b(j_{b+1}^n(\kappa))$. For $n\ge1$,

$$
 H_{t+1}^n(\kappa)=R_t H_t^n(\kappa)=H_t Y_t H_t^{n-1}(\kappa)
                      \ge H_t^{n+1}(\kappa).
$$

Here $Y_t=H_tK_t$ and $K_t$ never lowers ordinals. Thus the $\rho_t$ tend to $\alpha$, and $D\prec D'$ by eventual fixation of every bounded tuple.

The self-map $J=p_t\triangleright H_t$ of $D'$ is independent of $t\ge b$ by (1). Write $\tau=J(\alpha)$. A countable sequence cofinal in $\alpha$ belongs to $D'$, so $\tau=\sup J\,''\alpha$. Relativizing each formula to $V_\alpha$ and applying $J$ gives $V_\tau\prec D'$. The restriction $J\restriction D$ has every finite level of second-order elementarity into $V_\tau$. Indeed the two full power sets needed to evaluate predicates are available in $D'$, and cofinality identifies the predicate action of the restriction with that of $J$.

## 3. Factoring through a specified generator

Fix $s\ge b$. Define $G_{s+1}=H_s B_s(j_s\triangleright A_s)$. Then

$$
 G_{s+1}j_s=H_s B_s j_s A_s=H_s B_s A_s j_{s+1}
                       =H_sY_s=R_s H_s .
$$

For $t\ge s+1$ write

$$
 \begin{aligned}
   Y_t&=R_{t-1}Y_{t-1} A_t=Q_t R_{t-1},\qquad
     Q_t=R_{t-1}\triangleright(Y_{t-1}A_t),\\
   Z_t&=H_t\triangleright Q_t,\qquad
   W_t=(H_t Q_t)\triangleright R_{t-1},\qquad
   G_{t+1}=Z_t G_t .
 \end{aligned}
$$

The first identity follows from (1) and $A_t j_{t+1}=j_t A_t$. Thus

$$
  R_t=Z_t(H_t\triangleright R_{t-1})=W_t Z_t,\qquad
  G_t j_s=H_t R_{t-1}=R_{t-1} H_{t-1}.
$$

For the induction on the second identity use $Z_t H_t R_{t-1}=H_t Q_t R_{t-1}=H_t Y_t=R_t H_t$.

With $f_t=p_t G_t$ and $e_t=p_{t+1}\triangleright W_t$, this gives

$$
                 f_t j_s=J p_{t-1},\qquad f_t=e_t f_{t+1}.          \tag{2}
$$

In particular the second equality follows from $p_tG_t=p_{t+1}W_t Z_tG_t$. Neither equality uses right cancellation of embeddings. Successively expressing $j_u$ in terms of $j_{u+1}$ shows that $G_t,j_s$ are finite words in $j_t$ and $W_t$ is a finite word in $j_{t+1}$. Thus $f_t\triangleright j_s$ and $e_t$ are finite words in $p_t\triangleright j_t$ and $p_{t+1}\triangleright j_{t+1}$ respectively.

## 4. Passing to the limit

For all sufficiently large $t$,

$$
 Jp_t=p_{t+1}H_t Q_t R_{t-1},\qquad
 \operatorname{crit}(e_t)=p_{t+1}H_t Q_t(\rho_{t-1}).
$$

Both $p_t$ and $R_{t-1}$ fix $\rho_{t-2}$, while $p_t$ fixes $\rho_{t-1}$ and $R_{t-1}$ raises it. Hence

$$
          J(\rho_{t-2})<\operatorname{crit}(e_t)<J(\rho_{t-1}).
$$

The critical points increase strictly to $\tau$. For $\xi<\rho_{t-2}$ we have $f_t(\xi)\le f_t j_s(\xi)=J(\xi)$. By (2), $f_t$ and $f_{t+1}$ agree on $V_\xi$. Their eventual values define $F\colon D\prec V_\tau$, since $V_\tau\prec D'$. Also $F j_s=J\restriction D$ by eventual fixation under $p_{t-1}$. This proves cofinality of $F$.

For all sufficiently late $t$ take the eventual product $P_t=e_t e_{t+1}\cdots$ on $V_\tau$. Then $P_t\colon V_\tau\prec D'$ is eventually the identity on each bounded rank. Equation (2) gives $P_t F=f_t$ by telescoping on each input. Since $f_t$ is cofinal, so is $P_t$. The hypothesis and finite-word closure now give $E_m(e_t)$ and $E_m(f_t\triangleright j_s)$. Apply [the inverse-product lemma](lifting.md#3-inverse-products) to obtain $E_m(P_t)$.

Set $K=F\triangleright j_s$. The square

$$
                    P_t K=(f_t\triangleright j_s)P_t
$$

commutes on predicates as well, giving $E_m(K)$ by transferring along $P_t$ and reflecting back. Both composites

$$
                         KF=F j_s=J\restriction D
$$

have all levels. If $UV$ has all levels and $U,V$ have $E_i$, then $V$ has $E_{i+1}$. For downward reflection of an existential formula, transport the witness and its $\Pi^1_i$ matrix through $U$ and apply reflection for $UV$. Upward preservation uses $E_i(V)$ directly. Start at $E_0$ and apply this successively to $KF$ and $F j_s$ through level $m$. One more application to $F j_s$ gives $E_{m+2}(j_s)$. The finitely many earlier $j_s$ are finite words in later ones. This proves the lemma.

## 5. Substitution from the one-row schedule

Use the lifted maps of [the one-row construction, §§4–5](one-row.md), dropping lift superscripts. Fix adjacent cuts $i,i+1$, take $D=D_i$, $D'=D_{i+1}$, and use the $p_t$ there. In the following formulas $A_t^i,C_t^{i+1},T_{i,t},r_{i,t}$ are the original words, evaluated at $j$ before transport. Set

$$
 \begin{aligned}
   j_t&=d_t^i\triangleright j,\qquad
   A_t=d_{t+1}^i\triangleright A_t^i,\qquad
   B_t=d_t^i\triangleright C_t^{i+1},\\
   K_t&=d_{t+1}^i\triangleright T_{i,t},\qquad
   R_t=d_{t+1}^i\triangleright r_{i,t}.
 \end{aligned}
$$

Equation (6) there gives $j_t=A_t\triangleright j_{t+1}$ and $K_t=B_t A_t$, using $XY=(X\triangleright Y)X$. Explicitly, the transported history is $A_t(d_{t+1}^i\triangleright C_t^{i+1})$ and moving $A_t$ to the right gives the claimed expression. The histories fix $\kappa$, the $j_t$ have cofinal critical sequences, and $H_t(\kappa)=d_{t+1}^i(T_{i,t}(\kappa_1))=\rho_t$. Equation (8) there supplies the factorization of $p_t$ and the required fixation.

Transport $T_{i,t+1}=A_{t+1}^i r_{i,t} T_{i,t}$ by $d_{t+2}^i$ and move the first factor to the right in the same fashion. This gives $K_{t+1}=R_t K_t A_{t+1}$. After the two preliminary squares, $t\ge i+2$, the read is exactly $R_t=H_t\triangleright(K_t j_{t+1})$. All the hypotheses of (1) hold.

Finally $p_t\triangleright j_t=d_t^{i+1}\triangleright j$ is the stage-$t$ generator at the next cut. At level zero all these maps have $E_0$. If all generators at all cuts have $E_m$, the lemma gives $E_{m+2}$ simultaneously at every cut. Induction on natural numbers gives all finite levels for the **same** initial $j$ at cut zero. The induction is uniform inside the ZFC rank model, using set satisfaction for the finite levels. Translating first-order formulas over $V_{\lambda+1}$ into second-order formulas over $V_\lambda$ gives $j^+\colon V_{\lambda+1}\prec V_{\lambda+1}$. This is the required I1 witness.
