# The I1 lower bound at mark 1

[Overview](README.md) · [Finite rules](finite.md) · [OLS comparison](ols.md) · [Adjacent cuts](adjacent.md) · [Checks](check_ols.py)

**Theorem.** In PA,

$$
 \operatorname{Tot}(\mathrm{BLTY}_1)
   \quad\Longrightarrow\quad
 \operatorname{RFN}_{\Sigma^0_1}(\mathsf{ZFC}+I1).
$$

By [monotonicity](finite.md#6-marks-inputs-and-the-diagonal) the same holds for every fixed positive mark and the diagonal. By [pairing OLS scans](ols.md) it also holds for OLS. The subscript 1 here denotes a branching mark. The original Yarn function of order 1 has a different definition.

The [mark-3 proof](synchronization.md) uses a triangular array and a separate list of squares. Here a single increasing list suffices. Two preliminary squares in each new cell control the syntax of the stream. The remaining work is to lift directly from one cut of this list to the next. We retain the finite model argument in [Arithmetic reflection](reflection.md), including its stated inputs from Cao, and the forcing facts in [Recovering choice](choice.md).

## 1. One new cell per round

Number rounds and cells from zero. Round $t$ reads cells $0,\ldots,t$ in order. At birth a cell inherits the history at the right end of the preceding round. Histories are composition words, initially empty. A read prepends its word to the histories of the current cell and all later cells. As usual $J$ is the generator, $L=J\triangleright J$, and the rightmost letter acts first. On a read with current history $T$ use

$$
  r_{i,t}=
   \begin{cases}
       T\triangleright L, & t=i,\ i+1,\\
       (T\triangleright J)\triangleright(TJ), & t\ge i+2 .
   \end{cases}                                                    \tag{1}
$$

The first case is a single pure letter, the square of the current cell. In the second case apply $T\triangleright J$ to each letter of $TJ$. We use this spelling throughout. Write $r_{i,t}$ as the identity when $i>t$.

Let $A_t^i$ be the product of reads with index strictly less than $i$ in round $t$. A superscript $\omega$ includes the whole round. Put

$$
 C_{v,t}^i=A_{t-1}^i\cdots A_v^i,\qquad C_t^i=C_{0,t}^i,\qquad
 T_{i,t}=A_t^i C_t^{i+1}.
$$

In particular $C_{t+1}^{i+1}=r_{i,t}T_{i,t}$. Either active read first moves position $T_{i,t}(1)$. Both have $T_{i,t}\triangleright L$ as a right factor, since $TJ=(T\triangleright J)T$ and either factor right-divides a product.

Mark 1 reads $t+2$ cells in round $t$. Use only the first $t+1$ and replace the first two reads of each cell by squares. Each rightmost unused cell retains all the actions on its left. The [finite comparison lemma](finite.md#5-comparing-scans-without-multiplying-inequalities-for-rows) proves that success of mark 1 implies success of (1) at the same input and order.

## 2. Syntax and the reflection theorem

Take the depth of $J$ to be zero and a binary application to add one to the larger child depth. For a word $W$, write

$$
        d(W)=\operatorname{depth}(W\triangleright J),
        \qquad e(W)=d(W)-|W|.
$$

The length counts pure letters. For concatenation in execution order,

$$
                   e(RS)=\max(e(S),e(R)-|S|).
$$

The square in (1) has depth at most $\max(d(T),|T|+1)$. Every letter of the other read has depth at most $d(T)+1$.

**Depth bound.** At the read of cell $i$ in round $t$,

$$
 e(T_{i,t})\le 1+\max(0,t-i-2),\qquad e(C_t^\omega)\le1.            \tag{2}
$$

To check the induction, consider the effect of an earlier cell $j<i$ on the cut through $i$. For a square the induction bound at $j$ is 1, so its contribution to the new excess is at most 1. For the other read, $t\ge j+2$. Before this read the history at the later cut is longer by at least $t-j-1$ letters, just counting the previous reads at $j+1$. Hence the contribution is at most

$$
          1+\max(0,t-j-2)+1-(t-j-1)\le1.
$$

A newborn inherits excess at most 1 from the previous last cut. Its first two reads keep that bound, and each subsequent own read raises it by at most one. In particular the new last cut again has excess at most 1. This proves both claims by induction on rounds and on reads within a round.

Prepend a single extra round and set

$$
 D_0=J^2,\qquad D_{t+1}=A_t^\omega,\qquad
 g(0)=0,\qquad g(t+1)=2+|C_t^\omega|.
$$

The normalizations in [Synchronization, §2](synchronization.md#2-depth-and-normalization) give $C_t^\omega J^2=J^{g(t+1)}$. Therefore $D_t J^{g(t)}=J^{g(t+1)}$. The depth of $D_t\triangleright J$ is at most $g(t+1)$, since the corresponding full history contains the round word as a left prefix. Thus each specified subtree $R$ satisfies $RJ^{g(t+1)}=J^{g(t+1)+1}$. All words and $g$ are primitive recursive, and $g$ is strictly increasing.

The first working cell strictly raises its own first moved position at each round, until saturation in any finite table. Read histories farther to the right contain all earlier first-cell actions. Their first moved positions are at least as high, so every fixed position is eventually fixed by every round. Success of $D$ for all inputs implies unbounded row-1 periods already from $D_0$. In the other direction, totality at mark 1 supplies the stable positions of $J$ by [the first-read argument](finite.md#7-relation-to-finite-laver-table-yarn). For input $x>0$ first compute $J^2(x)$, then use totality of (1) on $J^2(x)-1$. Raise the order if needed to see the first computation as well.

This verifies all three hypotheses of [Arithmetic reflection, §1](reflection.md#1-input-and-theorem) for this literal stream. We obtain

$$
 \mathsf{PA}\vdash \operatorname{Tot}(\mathrm{BLTY}_1)
   \ \longrightarrow\operatorname{RFN}_{\Sigma^0_1}(T),
 \qquad T=\mathsf{ZF}+\operatorname{Tr}(D,1).                       \tag{3}
$$

Here and below $D$ is the stream of this chapter. There is no postprocessing of the reads after extracting a trace chain.

## 3. Elementary maps for all finite cuts

Work inside $T$. Use the trace algebra, marked ranks $\gamma_k(a)$, graph restrictions and strong inaccessibility from [Cones, §1](cones.md#1-what-a-trace-determines). Discard the first round $J^2$ of the trace chain, leaving

$$
   a_t=(A_t^\omega\triangleright J)(a_{t+1}),\qquad
   \delta=\gamma_1(a_0)<\Theta=\gamma_2(a_0)<\zeta .
$$

Here $\zeta$ is the common trace cutoff. The extra round ensures that position $J^2(0)=2$ in $a_0$ is unsaturated. Write $N_t$ for the table order of $a_t$. By [the substitution calculation](cones.md#2-the-two-outer-heights),

$$
 \gamma_k(a_t)=\gamma_{A_t^\omega(k)}(a_{t+1})\quad(k<N_t),
 \qquad
      \delta=\gamma_{C_t^\omega(1)}(a_t),\qquad C_t^\omega(1)<N_t .  \tag{4}
$$

The shift identity in §2 supplies non-saturation of $J^{g(t+1)}(0)$ in $a_t$ from the original nontrivial initial trace. Thus the orbit $c_n=J^n(0)$ and all fixed pure terms have stable actions inside $T$ itself.

Fix a cut $i$. At $t\ge i$ both reads in (1) give

$$
              C_{t+1}^{i+1}=F_{i,t}\, A_t^i C_t^{i+1} L
$$

for some word $F_{i,t}$, since $(T\triangleright L)T=TL$. Starting at $C_i^{i+1}=C_i^i$, delete the surplus factors and use $L^q(1)=c_{q+1}$ to obtain

$$
                    C_t^{i+1}(1)\ge C_t^i(c_{t-i+1}).
$$

Deleting factors can only decrease a position. For fixed $v,i,n$ and sufficiently large $t$ it follows that

$$
 \begin{aligned}
   C_{v,t}^i(c_n)&<C_t^{i+1}(1)\le C_t^\omega(1),\\
   C_{v,t+1}^i(c_n)&< T_{i,t}(1)
         < C_{t+1}^{i+1}(1)\le C_{t+1}^\omega(1).
 \end{aligned}                                                     \tag{5}
$$

The upper endpoints are unsaturated in their respective rows by (4). In the second line $A_t^i$ acts on the first inequality and the read at $i$ raises its own first moved position. Every read of the remaining suffix has first moved position at least $T_{i,t}(1)$.

Define $\beta_v^i(n)$ as the eventual value of $\gamma_{C_{v,t}^i(c_n)}(a_t)$. It exists below $\delta$ by (4)–(5), since the suffix fixes the endpoint after the prefix acts. For $i=0$ write $\kappa_n=\beta_v^0(n)$, independent of $v$, and put

$$
    \kappa=\kappa_0,\qquad \lambda=\sup_n\kappa_n,\qquad
    \sigma_i=\sup_n\beta_0^i(n),\qquad D_i=V_{\sigma_i}.
$$

Here $D_i$ denotes a rank segment from now on, as distinct from the arithmetic stream in §2. For any fixed $v$, the supremum of the $\beta_v^i(n)$ is also $\sigma_i$, by cofinality of the $c_n$ and the finite initial history. In detail, deleting the first $v$ rounds gives one inequality. For the other, take $m$ with $c_m\ge C_v^i(c_n)$ and compare in the same late trace. All these heights are below $\delta$, since it has uncountable cofinality. Their marked ranks compare by elementary inclusion in a common late trace. Taking unions gives $D_0=V_\lambda\prec D_i\prec V_\delta\prec V_\Theta$, allowing equality between cuts for now.

Here is the graph argument at this cut. The restriction of $a_t$ to $V_{\kappa_n}$ is eventually constant since the whole next round fixes both endpoints. Its eventual union is $j\colon V_\lambda\prec V_\lambda$ with critical sequence $(\kappa_n)$. Every fixed finite word stabilizes on bounded restrictions, using the whole-graph transport identity of [Cones, §§1 and 4](cones.md). Write $A_t^\omega=S_t A_t^i$. In a common later trace the identity

$$
     (A_t^\omega\triangleright C_{v,t}^i) A_t^\omega
          = A_t^\omega C_{v,t}^i
          = S_t C_{v,t+1}^i
$$

proves stabilization of the restriction of $C_{v,t}^i(a_t)$ on $V_{\kappa_n}$. The rightmost map on the left fixes the source for large $t$, and $S_t$ fixes the target by (5). Taking the unions of these restrictions yields cofinal elementary maps

$$
 d_v^i\colon V_\lambda\prec D_i,\qquad
 d_v^i(\kappa_n)=\beta_v^i(n),\qquad
 d_v^i=d_{v+1}^i A_v^i(j),\qquad d_v^0=\mathrm{id}.               \tag{6}
$$

Each $d_v^i$ fixes $\kappa$ because all reads fix position 0. All graphs form a set in $V_\delta$ by their common rank bound. The construction uses only the eventual restrictions specified by traces, so it needs no countable choice.

## 4. The maps between neighboring cuts

Fix $i$ again. Evaluate finite words at $j$ unless otherwise stated. For $t\ge i$ we have

$$
       d_t^i\restriction V_{C_t^{i+1}(\kappa_1)}
            =d_t^{i+1}\restriction V_{C_t^{i+1}(\kappa_1)}.        \tag{7}
$$

To see this, compare the two prefix products starting at $t$ in a common late trace. The action $A_t^i$ sends the indicated open rank segment below $T_{i,t}(\kappa_1)$, where the extra read $r_{i,t}$ fixes it pointwise. Its image stays strictly below $C_{t+1}^{i+1}(\kappa_1)$. Repeat up to the comparison row. The initial endpoint is computed by a fixed word and agrees with the one at $j$ for a sufficiently late row. Every intermediate upper endpoint is unsaturated there, since the prefix histories through the cell are nondecreasing on positions and even the last one is bounded by (4). This proves (7) on taking the eventual restrictions.

Set

$$
   \rho_t=d_{t+1}^i(T_{i,t}(\kappa_1)),\qquad
   \mu=d_0^{i+1}(\kappa_1).
$$

The $\rho_t$ are cofinal in $\sigma_i$ by (5)–(6). For each fixed $n$ the value $d_{t+1}^i(C_{t+1}^i(\kappa_n))=d_0^i(\kappa_n)$ eventually lies below $\rho_t$. They increase strictly because $\rho_{t+1}=d_{t+1}^i(C_{t+1}^{i+1}(\kappa_1))$ and $r_{i,t}$ moves its first point. By (7) at $t+1$,

$$
    \rho_t=d_{t+1}^{i+1}(T_{i,t}(\kappa_1))<\mu<\sigma_{i+1}.
$$

These ordinals are marked heights in sufficiently late traces, so they are strongly inaccessible with ranks elementary in $V_\Theta$. For $\rho_t$ this follows by taking the fixed finite word $T_{i,t}$ first and applying the stabilization argument to its marked endpoint. Thus $\sigma_i<\mu$ since $\sigma_i$ has cofinality $\omega$.

For a cofinal elementary map $f$ write $f\triangleright h=f^+(h)$ for application to a self-map of its source by the union of images of bounded graph restrictions. Let

$$
                     e_t=d_{t+1}^{i+1}\triangleright r_{i,t}.
$$

This is a self-map of $D_{i+1}$ with critical point $\rho_t$ for $t\ge i$. Before birth take $e_t$ to be the identity. On $D_i$ form the eventual product $p_t=e_t e_{t+1}\cdots$. Every bounded input eventually sees only a finite prefix because $\rho_t$ increases to $\sigma_i$. Since $D_i\prec D_{i+1}$, this makes $p_t$ elementary and it fixes $V_{\rho_t}$ pointwise for $t\ge i$. For $u>t$, (6) gives

$$
       d_t^{i+1}=e_t\cdots e_{u-1}\, d_u^{i+1} C_{t,u}^i .
$$

On $V_{\kappa_n}$ the last two factors can be replaced for large $u$ by $d_u^i C_{t,u}^i=d_t^i$ using (5) and (7). Thus $p_t d_t^i=d_t^{i+1}$ and $p_t$ is cofinal. Set $R_t=d_{t+1}^i\triangleright r_{i,t}$. The bounded graph identities give

$$
   e_t=p_{t+1}\triangleright R_t,\qquad
   p_t=e_t p_{t+1}=p_{t+1}R_t,\qquad
   p_t(\rho_t)=\mu\quad(t\ge i).                                  \tag{8}
$$

For the last equality use $\rho_t=d_t^i(C_t^{i+1}(\kappa_1))$. The construction required no identification of a direct limit of *all* cuts with a rank segment.

## 5. One forcing construction for all cuts

Use the forcing of [Recovering choice, §§1–3](choice.md) in $V_\Theta$, up to $\delta$. Begin with its master condition for $j$. Suppose the lifts through cut $i$ already respect the bounded prefix filters. Then $R_t$ respects the prefixes below $\sigma_i$, because it is obtained from $d_{t+1}^i$ and a finite word in $j$. The bounded-name proof in [§4](choice.md#4-lifts-on-bounded-ranks-and-preservation-of-application) applies also to a cofinal map between two different heights. At a source closure point $\xi$, use a longer closed prefix above the source names and bounded graphs, and its image on the target side. The image of the defining name set covers the entire target rank at the image of $\xi$. Thus the proof works for the transported self-map on the target, including elements outside the range of the transporting map.

Extend the existing condition by an empty tail to $\mu$. For $u\in G_{<\sigma_i}$ the restriction of $p_t(u)$ to $\mu$ is $u\restriction\rho_t$ with empty tail added, by (8) and bounded support at the closure point $\rho_t$. It belongs to $G_\mu$. The families $p_t\,''G_{<\sigma_i}$ for $t\ge i$ are increasing by (8) and respect for the prefixes by $R_t$. As in [§5 of the forcing argument](choice.md#5-a-single-tail-for-the-entire-cone), their union is directed. For any direct limit $\chi>\mu$ the image support bounds form a ground family indexed by a subset of $\omega\times V_{\sigma_i}$, hence are bounded below $\chi$. In the $Q_\mu$ extension that index set is well-orderable of size below $\mu$, giving the coordinate bound of the directed union lemma. Use its definable common tail, restricted to $\sigma_{i+1}$, retaining all earlier prefixes. Finitely many earlier maps respect the prefixes by (8). Hence $d_t^{i+1}=p_t d_t^i$ respects them too.

At $\sup_i\sigma_i<\delta$ take the union of these conditions. This is an inverse limit of countable cofinality and the support conditions at every lower direct limit were settled at an earlier cut. The definable choice of tails in the forcing construction makes the recursion available in ZF. The bounded-name lifts preserve (6)–(8), finite graph operations and the stated critical points. Indeed at each cut the marked closure ranks exhaust its height, and the lifted embeddings carry their elementary chains to elementary chains as in [§4](choice.md#4-lifts-on-bounded-ranks-and-preservation-of-application). The countable collection of graphs lies in the resulting ZFC rank model $W_\delta$.

## 6. The last two steps

Within $W_\delta$ the [adjacent-cut lemma](adjacent.md) now applies at every cut. Its simultaneous induction gives I1 there. By [the ground-model argument](choice.md#6-what-returns-to-the-ground-model),

$$
                 T\vdash\operatorname{RFN}_{\Sigma^0_1}(\mathsf{ZFC}+I1).
$$

Finally use the fixed verifier of [Arithmetic reflection, §1](reflection.md#the-reflection-predicate). Given a proof in $\mathsf{ZFC}+I1$ of an existential arithmetic instance, compile a $T$-proof of the fixed verifier assertion about that instance. Instantiate the displayed theorem with the proof and formula codes and supply the finite syntax and proof checks. PA verifies this primitive recursive compilation. Reflecting that verifier assertion by (3) supplies an actual witness. This proves the theorem.
