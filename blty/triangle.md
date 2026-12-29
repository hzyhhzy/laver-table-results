# The triangular array gives I1

Work in ZFC. Let $j\colon V_\lambda\to V_\lambda$ be a nontrivial elementary embedding. Write $\kappa=\operatorname{crit}(j)$ and $\kappa_n=j^n(\kappa)$, and assume $\lambda=\sup_{n<\omega}\kappa_n$.

**Theorem.** Let $A_s^\Omega$ be the round maps of the triangular array defined below, evaluated at $j$, where $\Omega=\omega^2$. Suppose that for some ordinal $\sigma$ there are cofinal elementary embeddings
$$
d_s^\Omega\colon V_\lambda\to V_\sigma,\qquad
d_s^\Omega=d_{s+1}^\Omega A_s^\Omega
\qquad(s<\omega).
$$
Assume that for each $\xi<\lambda$, all sufficiently late $d_s^\Omega$ fix $V_\xi$ pointwise. Then the **same** $j$ has
$$
j^+\colon V_{\lambda+1}\prec V_{\lambda+1}.
$$

All the rank segments in this hypothesis are the actual rank segments of the ambient ZFC universe. We call such a system a true rank cone. The hypothesis concerns just one cone for the entire array. We will construct the cones needed at its intermediate cuts.

The proof uses two features of the ordering. A cell that begins after a given time supplies extra elementarity at that time. Within each block we can keep choosing later cells as we pull back successive witnesses. The right endpoint of the block supplies a single rank segment in which all the resulting equations hold. Each such endpoint is itself the start of a block, so the induction also applies there.

## Notation

Maps in a product act from right to left. Cofinality means cofinality of the image of the ordinals. For a cofinal elementary embedding $p\colon M\to N$ of transitive models, define
$$
p^+X=\bigcup_{\xi\in\operatorname{Ord}\cap M}p(X\cap V_\xi^M)
$$
whenever the bounded pieces belong to $M$. We use the same notation for a map coded by its graph. For a cofinal self-embedding $q$ of $M$ whose bounded restrictions belong to $M$, the graph $p^+q$ is the union of the images of the restrictions $q\restriction V_\xi^M$. Indeed, on bounded domains the range has a rank bound. In particular
$$
(p^+q)p=pq,\qquad \operatorname{crit}(p^+q)=p(\operatorname{crit}(q))
$$
when $q$ is nontrivial. For self-embeddings write $p\triangleright q=p^+q$. Taking bounded pieces gives the identities
$$
\begin{aligned}
(pq)^+X&=p^+(q^+X),\\
p^+(uv)&=(p^+u)(p^+v),\\
p^+(u\triangleright v)&=(p^+u)\triangleright(p^+v).
\end{aligned}
$$
For example, for the last identity one first takes the image of $u(v\restriction V_\xi)$, using a bounded restriction of $u$ large enough to act on that graph, and then takes the union. For models with cofinal chains of elementary rank segments, $p^+q$ is again cofinal and elementary. Take the union along such a chain of the elementary restrictions $p(q\restriction V_\xi^M)$ between the corresponding rank segments of $N$. We check the bounded graph requirements for intermediate transitive models below.

A word in one generator is a finite product of pure application terms. The empty word is the identity $I$. We expand applications of products by the preceding identities, so $|W|$ denotes the number of outer factors of the indicated word. Write $E_m(p)$ for cofinal elementarity together with preservation and reflection of $\Sigma^1_m$ formulas, using $p^+$ on arbitrary predicate parameters. The quantifiers of the second sort range over all subsets of the relevant rank segment.

We use the following elementary rank facts. The critical point $\kappa$ is inaccessible. A cofinal map into $\kappa$ from a smaller ordinal, or a surjection onto $\kappa$ from a lower rank, would be taken by $j$ to a map with the same values and a larger required range. Also $V_\kappa\prec V_\lambda$. For parameters in $V_\kappa$, the least rank of a witness to a given existential assertion in $V_\lambda$ is fixed by $j$ and hence lies below $\kappa$, since the critical sequence is cofinal. By elementarity, $V_{\kappa_n}\prec V_\lambda$ for every $n$, and $V_\lambda$ satisfies ZFC. Here and below, assertions of elementarity of a rank segment can first be transferred formula by formula.

## Local histories and warm-up

Here $q$ denotes an arbitrary generator of the same kind as $j$, with critical point $\eta$ and critical sequence $\eta_n$. Put $L=q\triangleright q$. A cell begins with a finite history $T$ fixing $\eta$. Give $q$ depth zero and an application depth one plus the larger of the depths of its two arguments. A pure term $w$ of depth at most $r$ satisfies $wq^r=q^{r+1}$. Indeed, for $w=u\triangleright v$ and $r>0$ the induction gives
$$
(u\triangleright v)q^r=(u\triangleright v)u q^{r-1}
=uvq^{r-1}=u q^r=q^{r+1}.
$$
Consequently $Tq^r=q^{|T|+r}$ as soon as $r$ bounds the depths of all the factors of $T$.

Choose $r$ to be the maximum of those depths, with $r=0$ for the empty word. For each of the first $r$ local rounds, at current history $D$ use the action $D\triangleright L$. This is ordinary self-application of $D\triangleright q$. The new history is $(D\triangleright L)D=DL$. Since $Lq=q^2$, the history at the end of the warm-up satisfies
$$
C_0=TL^r,\qquad
C_0q=Tq^{r+1}=q^p,\qquad p=|C_0|+1=|T|+r+1.
\tag{1}
$$
All later local rounds use the rule
$$
H_t=C_t\triangleright q,\qquad R_t=H_t\triangleright(C_t q),\qquad
C_{t+1}=R_t C_t,\qquad \rho_t=C_t(\eta_1).
\tag{2}
$$
The time $t=0$ here is the first round **after** the warm-up.

Every history fixes $\eta$. At history $D$ the action has critical point $D(\eta_1)$, both during the warm-up and afterwards. For (2), this follows from $\operatorname{crit}(C_t q)=\eta$ and $H_t(\eta)=C_t(\eta_1)$. Thus each action strictly increases the current value of $\eta_1$ under the history. These values are cofinal in the height of the domain of $q$. To see this, use $C_t q=H_t C_t$ to obtain
$$
R_t C_t=(H_t\triangleright H_t)(H_t\triangleright C_t)C_t
=(C_t\triangleright L)(H_t\triangleright C_t)C_t .
$$
Move the first factor past the second by $XY=(X\triangleright Y)X$ and use $(C_t\triangleright L)C_t=C_t L$. Thus $C_{t+1}$ has $C_t L$ as a right factor. It follows that $C_t$ has $C_0L^t$ as a right factor and $\rho_t\ge C_0(\eta_{t+1})$.

## The seeded calculation

We record the finite identities and the limiting factor used by the [seeded lifting lemma](lifting.md). This calculation only requires $C_0(\eta)=\eta$ and $C_0q=q^p$ with $p=|C_0|+1$.

Set $n_t=|C_t|=p2^t-1$, using $|R_t|=n_t+1$. We have
$$
C_{t+1}q=C_t q^2 C_t,\qquad
C_t q^a=q^{a+n_t}\quad(a\ge t+1).
\tag{3}
$$
For the first equality use $R_tH_t=H_t C_t q$ and $H_t C_t=C_t q$. For the second start with (1). If $a\ge t+2$, apply the induction hypothesis twice to $C_t q^2 C_t q^{a-1}$.

Define integers $b_t$ and words $T_t$ for this calculation by
$$
\begin{aligned}
b_0&=p,\quad b_1=p+1,\quad b_{t+2}=b_t+n_t+2\quad(t\ge0),\\
T_0&=T_1=T_2=I,\qquad T_{t+2}=T_t C_{t-1}\quad(t\ge1).
\end{aligned}
$$
The $b_t$ increase strictly and $b_t\ge t+1$. Check the first two increments directly and then use $n_t>n_{t-1}$. For $t\ge1$,
$$
C_{t-1}q^2=q^{b_t}T_t,\qquad C_{t-1}q=q^{b_{t-1}}T_{t+1}.
\tag{4}
$$
For the first identity, $t=1,2$ follow from (1) and (3). The induction step uses
$$
\begin{aligned}
C_{t+1}q^2
 &= C_t q^2 C_{t-1}q^2 C_{t-1}\\
 &= C_t q^{b_t+2}T_t C_{t-1}
 =q^{b_{t+2}}T_{t+2}.
\end{aligned}
$$
The second identity starts with (1) and for $t\ge2$ follows by writing $C_{t-1}q=C_{t-2}q^2 C_{t-2}$. Also
$$
T_t q^{b_{t-1}}=q^{b_{t+1}-b_t}.
\tag{5}
$$
Indeed, each $C_i$ occurring in $T_t$ has $i\le t-3$, so (3) reduces the whole product to a power. Its exponent is $|T_t|+b_{t-1}=n_{t-1}+2-b_t+b_{t-1}$ by the length count in (4).

For $t\ge1$ define
$$
\begin{aligned}
M_t&=q^{b_t}\triangleright T_t,
& Z_t&=M_t q^{b_t}=C_{t-1}q^2=H_tR_{t-1},\\
B_t&=Z_t\triangleright q^{b_{t-1}},
& N_t&=H_t\triangleright R_{t-1},\\
S_t&=q^{b_t}\triangleright q^{b_{t+1}-b_t}.
\end{aligned}
$$
For the last equality defining $Z_t$, use $H_t=R_{t-1}\triangleright H_{t-1}$ and $R_{t-1}H_{t-1}=C_{t-1}q^2$. Then
$$
B_t M_t=S_t,\qquad B_t Z_t=q^{b_{t+1}},\qquad
R_t=M_{t+1}B_t N_t .
\tag{6}
$$
Indeed $Z_t=q^{b_t}T_t$, so the first identity follows from
$$
B_t M_t=q^{b_t}\triangleright\big((T_t\triangleright q^{b_{t-1}})T_t\big)
=q^{b_t}\triangleright(T_t q^{b_{t-1}})
$$
and (5). The second now follows by right multiplication by $q^{b_t}$. To see the third, move $N_t$ to the right and apply (4) to get
$$
\begin{aligned}
R_t
 &=N_t(H_t\triangleright(C_{t-1}q))
 =(Z_t\triangleright(C_{t-1}q))N_t\\
 &=B_t(Z_t\triangleright T_{t+1})N_t
 =((B_t Z_t)\triangleright T_{t+1})B_t N_t .
\end{aligned}
$$
If $K_n=q^n\triangleright q$, then $S_t=K_{b_{t+1}-1}\cdots K_{b_t}$. Indeed $q^a=K_{a-1}\cdots K_0$ by induction, and $q^{b_t}\triangleright K_i=K_{b_t+i}$. For $n\ge1$, $K_n=L^{n-1}\triangleright L$ since $L^{n-1}q=q^n$. Hence $K_n L^{n-1}=L^n$, which gives
$$
B_t M_t L^{b_t-1}=L^{b_{t+1}-1}.
\tag{7}
$$

Suppose now that $q$ acts on $V_\alpha$ and that we have cofinal elementary maps
$$
d_t\colon V_\alpha\to V_\nu,\qquad
d_t=d_{t+1}R_t,\qquad d_t\restriction V_{\rho_t}=\mathrm{id}.
$$
Write $J=d_0^+(H_0)=d_t^+(H_t)$, using $H_{t+1}=R_t\triangleright H_t$. We show that
$$
F_t=d_t M_t L^{b_t-1}\quad(t\ge1)
$$
stabilize on each bounded rank segment and their limit satisfies
$$
F\colon V_\alpha\prec V_{J(\alpha)},\qquad
Fq=J\restriction V_\alpha,\qquad F\text{ is cofinal}.
\tag{8}
$$
For $\xi<\rho_{t-1}$,
$$
M_t L^{b_t-1}(\xi)\le M_t q^{b_t}(\xi)
=H_t R_{t-1}(\xi)=H_t(\xi)
<H_t(\rho_{t-1})=\operatorname{crit}(N_t).
$$
Thus for every $x$ of rank $\xi$, equations (6) and (7) give
$$
F_t(x)=d_{t+1}M_{t+1}B_t M_t L^{b_t-1}(x)=F_{t+1}(x).
$$
The limit $F$ is elementary into $V_\nu$ by taking a common late stage for each finite tuple. For all sufficiently large $t$,
$$
F(qx)=d_t M_t q^{b_t}(x)=d_t H_t R_{t-1}(x)=Jd_t(x)=Jx .
$$
Since $d_t(\rho_t)$ is constant and at least $\alpha$, we have $\alpha<\nu$. Eventual fixation gives $V_\alpha\prec V_\nu$, so $V_{J(\alpha)}\prec V_\nu$ by elementarity of $J$. The sequence $(\eta_n)_{n<\omega}$ belongs to $V_\nu$, which satisfies ZFC by elementarity of the $d_t$. Therefore $J(\alpha)=\sup J\,''\alpha$. Cofinality of $q$ and $Fq=J\restriction V_\alpha$ show that the ordinal images under $F$ have supremum exactly $J(\alpha)$. This proves (8).

## The triangular array

The single-cell notation $M_t,B_t,N_t,S_t,T_t$ was local to the seeded calculation. We now index the cells by $i<\Omega=\omega^2$, with block $a$ consisting of $\omega a+n$ for $n<\omega$. Round numbers start at zero. A cell $i$ begins at the start of round $s_i$ and is read once in each round thereafter. We take
$$
r(a,n)=\frac{(a+n)(a+n+1)}2+a,\qquad
s_{\omega a+n}=
\begin{cases}
0 &\text{if }(a,n)=(0,0),\\
1+r(a,n)&\text{otherwise}.
\end{cases}
$$
The proof works for any injection $i\mapsto s_i$ into $\omega$ with $s_0=0$ and strictly increasing times within each block. At every finite time only finitely many cells have begun. Read them in increasing order of $i$.

For a cut $i\le\Omega$ let $A_s^i$ be the product of the actual actions in round $s$ of the cells with indices $<i$. Earlier actions are on the right. Set
$$
C_{v,s}^i=A_{s-1}^i\cdots A_v^i\quad(v\le s),\qquad
C_s^i=C_{0,s}^i,\qquad C_{s,s}^i=I.
$$
The initial history of cell $i$ is $T_{i,0}=C_{s_i}^i$. Apply the local rule above with this seed. Write $W_{i,u}$ for its local action at age $u$, including the warm-up, and $T_{i,u+1}=W_{i,u}T_{i,u}$. Each is a word in the generator, so we can evaluate the same local calculation on different rank segments. The first cell has empty initial history and no warm-up.

In round $s=s_i+u$, put $S=C_{s_i,s+1}^i$. The actual action of cell $i$ is
$$
S\triangleright W_{i,u},\qquad
\text{and its history immediately before the action is } S T_{i,u}.
\tag{9}
$$
Indeed $C_s^{i+1}=C_{s_i,s}^i T_{i,u}$ by induction, starting from $C_{s_i}^{i+1}=C_{s_i}^i$. The current left prefix acts first, then $(S\triangleright W_{i,u})S=SW_{i,u}$ gives the next equality. This computation includes cells inserted later on the left, since $S$ uses the actual left prefix in each intervening round. The recursion defining the array is finite at each round.

For the connection with synchronization, write $D=T_{i,u}$ and $q$ for the formal generator. Both local actions have the form $(D\triangleright q)\triangleright V$ where $V$ is a right factor of $Dq$. In a warm-up round $V=D\triangleright q$, which is a right factor of $(D\triangleright q)D=Dq$ by $XY=(X\triangleright Y)X$. Subsequently $V=Dq$. The actual action has this same form with history $SD$ and right factor $S\triangleright V$, since $S(Dq)=(S\triangleright(Dq))S$. Thus this is an allowed choice at every cell.

Evaluate the array at $j$ from now on. The prefix values $C_s^i(\kappa_1)$ are nondecreasing in $i$. Indeed this holds initially, and in each round the common actions on the left preserve inequalities. An active cell's own action has critical point equal to the value of $\kappa_1$ under its history immediately before it acts, by (9) and the local calculation. Thus it makes the inequality between its two adjacent prefix values strict, and it stays strict in later rounds. An unstarted cell has equal adjacent histories. These assertions follow by induction through the finitely many actions of each round. In particular every history fixes $\kappa$, as used in the local calculation.

For $s\ge s_i$ define
$$
a_s^i=T_{i,s-s_i}(\kappa_1).
$$
This sequence increases strictly to $\lambda$. The first action in the interval of cells $[i,k)$, for any $k>i$, has critical point
$$
C_{s_i,s+1}^i(a_s^i)
\tag{10}
$$
and carries it to $C_{s_i,s+1}^i(a_{s+1}^i)$. All later actions in that interval have critical point at least this new value. Once cell $i+1$ has been read in a previous round, their critical points are strictly larger, by the strict prefix inequality just proved. The estimate is uniform in $k$.

## The direct limits of all prefixes

Write $N_i$ for the direct limit of the maps $A_s^i$ on $D=V_\lambda$, and $\ell_s^i$ for its stage maps. At the empty cut $N_0=D$ and $\ell_s^0=I$. At the full cut the given cone induces an elementary map from the limit to $V_\sigma$, so $N_\Omega$ is well-founded.

Every $N_i$ is well-founded. To see this for $i<\Omega$, take a representative $[v,x]_i$. For all sufficiently large $s\ge v,s_i$ we have
$$
C_{v,s+1}^i(\operatorname{rank}x)< C_{s_i,s+1}^i(a_s^i).
$$
If $v\le s_i$, take $a_s^i>C_{v,s_i}^i(\operatorname{rank}x)$. If $v>s_i$, take $a_s^i>\operatorname{rank}x$ and use $C_{v,s+1}^i(\xi)\le C_{s_i,s+1}^i(\xi)$. By (10) all remaining actions of this round fix $C_{v,s+1}^i(x)$. Hence the assignment
$$
[v,x]_i\longmapsto [s,C_{v,s}^i(x)]_\Omega
$$
is independent of all sufficiently late choices of $s$. Passing to a common late stage for finitely many representatives proves that it is well-defined and elementary. This proves well-foundedness without taking any graph images in a possibly ill-founded model.

Use the transitive collapses henceforth, and put $\chi_i=\operatorname{Ord}\cap N_i$. The maps $\ell_s^i\colon D\to N_i$ are cofinal elementary embeddings. Cofinality follows because every finite transition map is cofinal, so a representative at a later stage is bounded in rank by an image from stage $s$. In particular
$$
V_{\ell_0^i(\kappa_n)}^{N_i}\prec N_i
$$
is an elementary chain cofinal in height. We use this chain when transporting maps by bounded restrictions.

For $i<k\le\Omega$ let $B_s^{i,k}$ be the actual interval product, so $A_s^k=B_s^{i,k} A_s^i$. On $N_i$ define
$$
U_s^{i,k}=(\ell_{s+1}^i)^+(B_s^{i,k}).
\tag{11}
$$
These are cofinal elementary self-embeddings with all their bounded restrictions in $N_i$. For clarity, if $p$ is one of our cofinal elementary maps and $q$ is a cofinal elementary self-map of its domain with bounded restrictions there, the maps
$$
p(q\restriction V_\xi)\colon V_{p(\xi)}\longrightarrow V_{p(q(\xi))}
$$
are elementary between the indicated internal segments. This is a first-order assertion about set structures in the relevant models. Take $\xi$ along a cofinal chain of elementary rank segments. Its images under $q$, and both chains after applying $p$, are again elementary rank segments by elementarity for each formula. Their unions give the claimed cofinal elementary map with bounded restrictions in the target. Here we apply this argument with $p=\ell_{s+1}^i$ and $q=B_s^{i,k}$.

The direct limit of (11) is $N_k$. Indeed the comparison maps $\ell_s^i$ satisfy
$$
U_s^{i,k}\ell_s^i=\ell_{s+1}^i A_s^k ,
$$
so they embed $N_k$ into that limit. To prove surjectivity and keep track of the interval maps, define $B_{v,v}^{i,k}=I$ and, for $s<v$,
$$
B_{s,v}^{i,k}=B_{s+1,v}^{i,k}
\big(C_{s+1,v}^i\triangleright B_s^{i,k}\big).
\tag{12}
$$
Since $\ell_{a+1}^i=\ell_v^i C_{a+1,v}^i$ for $a<v$, the product of (11) from $s$ through $v-1$ equals $(\ell_v^i)^+(B_{s,v}^{i,k})$. Given $x\in N_i$ at stage $s$, choose $v\ge s$ with $x=\ell_v^i(y)$. Such representations exist at all sufficiently late stages. The transition to $v$ then gives $\ell_v^i(B_{s,v}^{i,k}(y))$, proving surjectivity. Denote the stage maps into the identified limit by $u_s^{i,k}\colon N_i\to N_k$. They are cofinal and elementary, and we have
$$
u_s^{i,k}\ell_s^i=\ell_s^k,\qquad
u_s^{i,k}=u_{s+1}^{i,k}U_s^{i,k},\qquad
u_s^{i,k}(\ell_v^i y)=\ell_v^k(B_{s,v}^{i,k}y)\quad(v\ge s).
\tag{13}
$$

In particular, for $i<k<h\le\Omega$,
$$
u_s^{i,h}=u_s^{k,h}u_s^{i,k}.
\tag{14}
$$
This requires equality on all of $N_i$. For that purpose the finite words satisfy
$$
B_{s,v}^{i,k} C_{s,v}^i=C_{s,v}^k,\qquad
B_{s,v}^{k,h} B_{s,v}^{i,k}=B_{s,v}^{i,h}.
$$
The first follows immediately by induction in (12). For the second, expand both left factors using (12). In the middle of the product, put $X=B_{s+1,v}^{i,k}$ and use
$$
(C_{s+1,v}^k\triangleright B_s^{k,h})X
=\big(X\triangleright(C_{s+1,v}^i\triangleright B_s^{k,h})\big)X
=X(C_{s+1,v}^i\triangleright B_s^{k,h}).
$$
The two interval products starting at $s+1$ now combine by induction, while $B_s^{k,h}B_s^{i,k}=B_s^{i,h}$. This proves the second identity. Apply the last part of (13) to any sufficiently late representation of $x\in N_i$ to get (14).

## Rank bounds at a cut

For $s\ge s_i$ the action of cell $i$ in (11) is exactly
$$
W_{i,s-s_i}\big((\ell_{s_i}^i)^+j\big),
$$
by (9) and $\ell_{s+1}^i C_{s_i,s+1}^i=\ell_{s_i}^i$. Define
$$
\delta_s^i=\ell_{s_i}^i(a_s^i)\qquad(s\ge s_i).
$$
By (10), for every $k>i$,
$$
\operatorname{crit}(U_s^{i,k})=\delta_s^i,\qquad
U_s^{i,k}(\delta_s^i)\ge\delta_{s+1}^i,\qquad
\sup_{s\ge s_i}\delta_s^i=\chi_i .
\tag{15}
$$
The inequality is an equality for all sufficiently large $s$. The $\delta_s^i$ increase strictly and are inaccessible in $N_i$, as images of $\kappa_1$ under the history and the stage map.

The tail of (11) starting at $s\ge s_i$ fixes every element of $V_{\delta_s^i}^{N_i}$. For each $\xi<\delta_s^i$, it also fixes that entire internal $V_\xi$ as a set. Thus in the transitive collapse $u_s^{i,k}$ fixes $V_{\delta_s^i}^{N_i}$ pointwise and $V_\xi^{N_i}=V_\xi^{N_k}$ for $\xi<\delta_s^i$. Indeed every member below that rank in the limit has a representative there at a sufficiently late stage, and the system on this segment is constant. Taking the union, and using eventual fixation on finite parameter tuples, gives
$$
N_i=V_{\chi_i}^{N_k}\prec N_k.
\tag{16}
$$
For $s$ late enough that equality in (15) persists, $u_s^{i,k}(\delta_s^i)=\chi_i$. Every ordinal below the image has a representative below some $\delta_v^i$ at a later stage $v$, and conversely all such ordinals are below the image. It follows that $\chi_i$ is an ordinal inaccessible in $N_k$.

Each $u_s^{i,k}\restriction V_\xi^{N_i}$ belongs to $N_k$. Choose $v\ge s$ so late that $\delta_v^i>\xi$ and $u_v^{i,k}$ fixes the domain segment both as a set and pointwise. The product $U_{v-1}^{i,k}\cdots U_s^{i,k}$ restricted to that segment belongs to $N_i$, and its image under $u_v^{i,k}$ is the desired graph. These arguments apply at every cut $i<\Omega$, including $i=\omega a$. The model at such a cut is formed directly from its entire prefix. No continuity of the cut models at limit indices is assumed.

## Passing to true rank segments

Write $\sigma_\Omega=\sigma$ and let $\pi\colon N_\Omega\to V_\sigma$ be the cofinal elementary map determined by $\pi\ell_s^\Omega=d_s^\Omega$. It fixes $D$ pointwise by the hypothesis and the eventual fixation of $\ell_s^\Omega$ on bounded rank segments, the latter following from (10) at $i=0$. For $i\le\Omega$ set
$$
\sigma_i=\sup \pi\,''\chi_i,\qquad D_i=V_{\sigma_i},\qquad
\pi_i=\pi\restriction N_i,\qquad
d_s^i=\pi_i\ell_s^i,\qquad z_{i,s}=(d_s^i)^+j .
$$
These agree with the given data at the full cut. In particular $D_0=D$, $d_s^0=I$ and $z_{0,s}=j$.

Every $\pi_i\colon N_i\to D_i$ is cofinal and elementary, and $D_i\prec V_\sigma$. Indeed the elementary chain at heights $\ell_0^i(\kappa_n)$ is also elementary in $N_\Omega$ by (16), and the corresponding segments at their $\pi$-images are elementary in $V_\sigma$. Take unions along these chains. Each $\sigma_i$ has cofinality $\omega$ and is the supremum of inaccessible cardinals. For $i<k$ we have
$$
\sigma_i<\pi(\chi_i)<\sigma_k.
$$
The first inequality uses $\sigma_i\le\pi(\chi_i)$ and the inaccessibility of $\pi(\chi_i)$ in the true rank segment $V_\sigma$. The second follows from $\chi_i<\chi_k$. In particular all the $D_i$ satisfy ZFC.

For $i<k\le\Omega$ set
$$
P_s^{i,k}=\bigcup_{\xi<\chi_i}\pi\big(u_s^{i,k}\restriction V_\xi^{N_i}\big)
  \colon D_i\to D_k,\qquad
V_s^{i,k}=\pi_i^+(U_s^{i,k})\colon D_i\to D_i.
$$
Both are cofinal elementary embeddings. For the first map the graphs belong to $N_k$ as proved above. The image of the graph on $V_\xi^{N_i}$ maps $V_{\pi(\xi)}$ elementarily into $V_{\pi(u_s^{i,k}(\xi))}$. Using $\xi=\ell_0^i(\kappa_n)$ gives cofinal elementary chains on both sides. For the second map use the same bounded restriction argument as for (11).

Equations (11), (13) and (14) now give
$$
\begin{aligned}
P_s^{i,k}d_s^i&=d_s^k,&
(P_s^{i,k})^+z_{i,s}&=z_{k,s},\\
P_s^{i,h}&=P_s^{k,h}P_s^{i,k},&
P_s^{i,k}&=P_{s+1}^{i,k}V_s^{i,k},\\
V_s^{i,k}&=(d_{s+1}^i)^+(B_s^{i,k}),&
e_s^{i,k}&=(P_{s+1}^{i,k})^+(V_s^{i,k})=(d_{s+1}^k)^+(B_s^{i,k}).
\end{aligned}
\tag{17}
$$
For the identities between maps on whole segments, restrict to a bounded domain, choose a rank bound for the intermediate image, and apply $\pi$ to that equality of graphs. These restrictions belong to the respective later cut models by (16). The first identity also follows immediately by evaluating $P_s^{i,k}$ on the range of $\pi_i$. In particular
$$
P_s^{i,k}=e_s^{i,k}P_{s+1}^{i,k},\qquad
e_s^{i,k}\text{ is a finite word in }z_{k,s+1}.
\tag{18}
$$

Write $\gamma_s^i=\pi_i(\delta_s^i)=d_{s_i}^i(a_s^i)$ for $s\ge s_i$. For **every** $k>i$, the estimates in (15) yield
$$
\begin{aligned}
\operatorname{crit}(V_s^{i,k})&=\gamma_s^i,&
V_s^{i,k}(\gamma_s^i)&\ge\gamma_{s+1}^i,\\
P_s^{i,k}\restriction V_{\gamma_s^i}&=\mathrm{id},&
\operatorname{crit}(e_s^{i,k})&=\gamma_s^i .
\end{aligned}
\tag{19}
$$
For fixation, use the image of the identity graph on the whole segment $V_{\delta_s^i}^{N_i}$, which is available since $\delta_s^i<\chi_i$. For the last equality, $P_{s+1}^{i,k}$ fixes $\gamma_s^i$ since $\gamma_s^i<\gamma_{s+1}^i$. The sequence $\gamma_s^i$ increases strictly to $\sigma_i$.

We also need a bound across cuts in the same block. Write $\beta=\omega(a+1)$ for its right endpoint. If $\omega a\le i<k\le\beta$, no cell of $[i,k)$ has begun before $s_i$. Therefore $P_t^{i,k}=P_{s_i}^{i,k}$ for $t\le s_i$, by (17). In particular, for $\omega a\le i<h<\beta$,
$$
P_t^{h,\beta}=P_0^{h,\beta}\quad(t\le s_h),\qquad
P_0^{h,\beta}\restriction D_i=\mathrm{id}.
\tag{20}
$$
For the second assertion use
$$
\gamma_{s_h}^h=d_0^h(\kappa_1)=P_{s_i}^{i,h}(\gamma_{s_i}^i).
$$
Here $\gamma_{s_i}^i=d_0^i(\kappa_1)$ by the choice of seed. Repeatedly using (17) and (19), we see that the last value is at least $P_t^{i,h}(\gamma_t^i)\ge\gamma_t^i$ for every $t\ge s_i$. Thus $\gamma_{s_h}^h\ge\sigma_i$, and (19) at cut $h$ proves (20).

## Inputs from lifting

We use the following results from [lifting](lifting.md) on true rank segments of countable cofinality satisfying ZFC.

* A cofinal elementary embedding has $E_0$. For a self-embedding, $E_r$ implies $E_{r+1}$ when $r$ is odd. For $r\ge1$ the predicate $E_r$ on self-embeddings can be written as a $\Pi^1_{r+1}$ formula. Finite application and composition words in an $E_r$ self-embedding have $E_r$.
* Suppose $P_t\colon V_\alpha\to V_\nu$ are cofinal elementary, eventually fix each bounded rank segment and satisfy $P_t=e_tP_{t+1}$, where the $e_t$ are $E_m$ self-embeddings of $V_\nu$. If their critical points increase strictly to $\alpha$, the inverse product lemma gives $E_m(P_t)$.
* Given an $E_{m+2}$ self-embedding $e$ of $V_\nu$, predicates $A,X\subseteq V_\nu$ and $\xi<\operatorname{crit}(e)$, the root lemma supplies an $E_m$ self-embedding $g$ and a predicate $X'$ with
$$
\xi<\operatorname{crit}(g)<\operatorname{crit}(e),\qquad
g^+A=e^+A,\qquad g^+X'=X.
$$
* For the seeded rule (1)–(2), suppose $d_t\colon V_\alpha\to V_\nu$ are cofinal elementary with $d_t=d_{t+1}R_t$ and $d_t\restriction V_{\rho_t}=\mathrm{id}$. If $E_m(d_t^+q)$ holds for cofinally many $t$, then $E_{m+2}(q)$ holds. The finite identities and the limiting factor for this input are (6)–(8).

## Simultaneous induction on the even levels

We prove, for every even $m$,
$$
(\mathcal H_m)\qquad
\forall i<\Omega\ \forall s<\omega\quad E_m(z_{i,s}).
$$
This includes all cuts $\omega a$ but makes no demand on $z_{\Omega,s}$. The case $m=0$ follows from cofinal elementarity. Fix an even $m$ and assume $(\mathcal H_m)$.

First, for $i<k<\Omega$ and every $s$,
$$
E_m(P_s^{i,k}).
\tag{21}
$$
Indeed (18) gives $E_m(e_s^{i,k})$ by finite word closure. Apply the inverse product lemma starting at $s_i$ using (19), and use finite composition for the earlier stages. In particular (21) holds when $k$ is the right endpoint of any block, since $\omega(a+1)<\Omega$.

Second, for $i<\Omega$ we have
$$
E_{m+2}(z_{i,v})\qquad(v\le s_i).
\tag{22}
$$
To verify this, take the adjacent cuts $i,i+1$. For $s\ge s_i$, substituting (9) into (17) gives
$$
V_s^{i,i+1}=W_{i,s-s_i}(z_{i,s_i}).
$$
Thus $P_s^{i,i+1}$ is a true rank cone for the local rule on $q=z_{i,s_i}$, with initial history $T_{i,0}$ evaluated at $q$. The critical sequence of $q$ is $(d_{s_i}^i(\kappa_n))_{n<\omega}$, cofinal in $\sigma_i$, and $T_{i,0}(q)$ fixes its critical point. This follows by transporting the finite computation by $d_{s_i}^i$. In the same way, at age $s-s_i$ the local critical point is exactly $\gamma_s^i$. Hence (19) gives the required fixation after dropping the finitely many warm-up rounds. By (17),
$$
(P_s^{i,i+1})^+q
=(d_s^{i+1}C_{s_i,s}^i)^+j .
$$
This is a finite word in $z_{i+1,s}$, so has $E_m$ by $(\mathcal H_m)$. Apply the seeded lifting lemma to get $E_{m+2}(q)$. For $v\le s_i$, use $d_v^i=d_{s_i}^i C_{v,s_i}^i$ to express $z_{i,v}$ as a finite word in $q$. This proves (22).

## Pulling witnesses through a block

Fix $\omega a\le i<k<\beta=\omega(a+1)$. We claim that
$$
E_{m+1}(P_s^{i,k})\qquad(s<\omega).
\tag{23}
$$
It suffices to consider $s\ge s_i$ since the maps are constant up to $s_i$. By (21) the forward direction for $\Sigma^1_{m+1}$ follows by sending a witness up. For reflection suppose $B\subseteq D_i$, $X_s\subseteq D_k$ and
$$
D_k\models\varphi\big(X_s,(P_s^{i,k})^+ B\big),
$$
where $\varphi$ is $\Pi^1_m$. Include a fixed increasing cofinal sequence $c\colon\omega\to\sigma_i$ with the parameter $B$, coding the pair as $B^*$. We use tagged predicates to package finite tuples, and the graph of $c$ as a predicate. Under a cofinal map $P$ the graph goes to the graph of $n\mapsto P(c(n))$, since the domain $\omega$ is fixed.

Start with $k_s=k$. Recursively choose strictly increasing $k_t<\beta$ and witnesses $X_t\subseteq D_{k_t}$ for $t\ge s$. At step $t$ choose
$$
h=k_{t+1}>k_t,\qquad h<\beta,\qquad s_h\ge t+1 .
$$
Such indices exist by the unbounded start times in the block. Put $\widehat X_t=(P_t^{k_t,h})^+X_t$. By (18) and (22), $e_t^{i,h}$ has $E_{m+2}$, since $t+1\le s_h$. Its critical point is $\gamma_t^i$ by (19). Apply the root lemma to this embedding with predicates $(P_{t+1}^{i,h})^+B^*$ and $\widehat X_t$. We obtain a self-embedding $g_t$ of $D_h$ and a predicate $X_{t+1}\subseteq D_h$ satisfying
$$
\begin{aligned}
E_m(g_t),\qquad &\xi_t<\operatorname{crit}(g_t)<\gamma_t^i,\\
g_t^+\big((P_{t+1}^{i,h})^+ B^*\big)&=(P_t^{i,h})^+ B^*,\\
g_t^+X_{t+1}&=\widehat X_t ,
\end{aligned}
\tag{24}
$$
where $\xi_s=0$ and $\xi_t=\gamma_{t-1}^i$ for $t>s$. The middle identity uses (18). The choices can be made recursively in ZFC, as all candidate graphs and predicates lie in a fixed set.

Now put all these equations on the single true rank segment $D_\beta$. Set
$$
Y_t=(P_t^{k_t,\beta})^+ X_t,\qquad
f_t=(P_0^{k_{t+1},\beta})^+g_t.
$$
For $h=k_{t+1}$ we have $P_0^{h,\beta}=P_t^{h,\beta}=P_{t+1}^{h,\beta}$, and this map fixes $D_i$ pointwise by (20). It therefore fixes $\operatorname{crit}(g_t)$. Applying it to (24), and using $P_t^{h,\beta}P_t^{k_t,h}=P_t^{k_t,\beta}$ and the corresponding identities for $i$, yields
$$
\begin{aligned}
\xi_t<\operatorname{crit}(f_t)&<\gamma_t^i,\\
f_t^+Y_{t+1}&=Y_t,\\
f_t^+\big((P_{t+1}^{i,\beta})^+B^*\big)&=(P_t^{i,\beta})^+B^* .
\end{aligned}
\tag{25}
$$
Every $f_t$ has $E_m$. This is automatic for $m=0$. For positive even $m$, the assertion $E_{m-1}(g_t)$ is $\Pi^1_m$, so (21) transfers it to $E_{m-1}(f_t)$. The odd-to-even implication for self-embeddings gives $E_m(f_t)$. Thus the transfer used only the level already available at the block endpoint.

For $u\ge s$ let
$$
H_u(x)=\lim_{v\to\infty}(f_u f_{u+1}\cdots f_{v-1})(x)\qquad(x\in D_i)
$$
where the limit is the eventual value. The critical points in (25) increase strictly to $\sigma_i$, so the products stabilize on each bounded rank segment. Since $D_i\prec D_\beta$, taking a common late stage for each tuple gives $H_u\colon D_i\prec D_\beta$. For each $n$, the last equation in (25) implies
$$
H_u(c(n))=P_u^{i,\beta}(c(n)).
$$
Indeed choose $v$ so large that $P_v^{i,\beta}$ and every $f_t$ with $t\ge v$ fix $c(n)$, and apply the finite product back to $u$. This proves cofinality. The $H_u$ eventually fix every bounded rank segment and $H_u=f_uH_{u+1}$, so the inverse product lemma gives $E_m(H_u)$.

For each $\xi<\sigma_i$, the predicates $Y_t$ have a constant restriction to $V_\xi$ for all sufficiently large $t$ by (25). Let $X\subseteq D_i$ be the union of these stable restrictions. We claim
$$
H_s^+X=Y_s,\qquad H_s^+B=(P_s^{i,\beta})^+B .
\tag{26}
$$
For a given $\xi<\sigma_i$ choose $v$ so late that $P_v^{i,\beta}$ and all $f_t$ for $t\ge v$ fix $V_{\xi+1}$. Then $Y_v\cap V_\xi=X\cap V_\xi$ and $(P_v^{i,\beta})^+B\cap V_\xi=B\cap V_\xi$. Apply $f_s\cdots f_{v-1}$ to these restrictions. By (25) this gives both equations in (26) restricted to $V_{H_s(\xi)}$. Now use cofinality of $H_s$.

Finally (21) applied to $P_s^{k,\beta}$ gives
$$
D_\beta\models\varphi\big(Y_s,(P_s^{i,\beta})^+B\big).
$$
By (26) and $E_m(H_s)$ we get $D_i\models\varphi(X,B)$. This proves (23).

## Closing the induction

For any $i<\Omega$ and any $s$, choose $k>i$ in the same block with $s_k\ge s$. By (17),
$$
P_s^{i,k}z_{i,s}=z_{k,s}P_s^{i,k}.
$$
Equations (22) and (23) give $E_{m+2}(z_{k,s})$ and $E_{m+1}(P_s^{i,k})$. Transfer a formula and its parameters by $P_s^{i,k}$, use the equivalence for $z_{k,s}$, and transfer back by $P_s^{i,k}$. This proves $E_{m+1}(z_{i,s})$. Since $m+1$ is odd, we obtain $E_{m+2}(z_{i,s})$. This is $(\mathcal H_{m+2})$, including the first cut of every block.

All these assertions about finite levels can be expressed uniformly in ZFC using satisfaction for set structures with their full predicate sorts. The construction and the complexity bounds in the lifting lemmas are uniform in the natural number coding the level. Thus a single induction on natural numbers gives $(\mathcal H_{2n})$ for all $n$. At cut zero this says $E_{2n}(j)$ for every $n$, with one fixed $j$. Every first-order formula about $V_{\lambda+1}$ translates into a finite second-order formula over $V_\lambda$, since its objects are subsets of $V_\lambda$ and membership can be tested using the first sort. The action on those subsets is exactly $j^+$. Hence $j^+\colon V_{\lambda+1}\prec V_{\lambda+1}$, as claimed.
