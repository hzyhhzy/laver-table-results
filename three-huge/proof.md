# From a 3-huge measure to first-row period 32 · [中文](proof.zh-CN.md)

[Statement and build instructions](README.md) · [Lean theorem](lean/ThreeHuge.lean)

Let $p_m$ be the least positive period of row 1 in the binary Laver table $A_m$ of size $2^m$. We use residues from $0$ through $2^m-1$. The operation obeys $a\ast 1=a+1\bmod 2^m$ and left distributivity. The argument constructs a finite table for which the right-nested word

$$
u_0=1,\qquad u_{i+1}=1\ast u_i
$$

satisfies $u_4\ne 0$. This will imply that some $p_n$ equals 32. The two parts of the argument meet at a simple algebraic condition.

## 1. A finite criterion

Suppose an algebra has a left identity $E$, a right zero equal to $E$, and left distributivity. Suppose also that the relation $b\prec a$ defined by $a\ne E$ and $b=a\ast x$ for some $x$ is well founded. A generator $g$ gives two different sequences,

$$
a_0=E,\quad a_{i+1}=a_i\ast g,\qquad
w_0=g,\quad w_{i+1}=g\ast w_i.
$$

**Claim.** If $w_4\ne E$, some binary Laver table satisfies $u_4\ne 0$.

Since $g\ne E$, the left powers $a_i$ return to $E$ at a least positive index $L>1$. We prove $L$ is a power of two. Suppose $H=2^m$ divides $L$ and $H<L$. Write $N=2H$ and $R=L-N$, so $R$ is nonnegative and divisible by $H$. Let $s(0)=E$ and $s(i)=a_{R+i}$ for $0<i<N$.

Every nonzero row of $A_{m+1}$ has period dividing $H$. Indeed the period is a power of two, and it is smaller than $N$ because the row increases strictly above its index until its first zero. The last $N$ positions therefore satisfy

$$
a_{R+i}\ast a_b=s(A_{m+1}(i,b))\qquad(0<i<N,\ b\ge 0).
$$

For the proof use descending induction on $i$ and then induction on $b$. The step multiplies the previous value on the right by $a_{R+i+1}$ by left distributivity. If the previous value comes from table residue zero, use $E\ast x=x$ and wrap the last position using $a_L=E$. Otherwise the residue $j$ is larger than $i$. Its induction hypothesis applies and the period of row $j$ removes $R$ from the column $R+i+1$.

The same recurrence at position $R$ now gives $a_R\ast a_b=s(b\bmod N)$ by induction on $b$. Put $b=L$. A nonzero remainder would give a positive return before $L$. Thus $2H$ divides $L$. Starting at $H=1$ proves $L=2^n$ for some $n$. Taking the entire block, with $R=0$, gives $g\ast a_b=a_{A_n(1,b)}$, hence $w_i=a_{u_i}$ when $u_i$ is evaluated in $A_n$. This proves the claim.

In $A_4$, the successive residues are $1,2,12,0$. Projection between binary tables gives $16\mid u_3$ in every table, including smaller ones by projecting down from $A_4$. If $A_n(1,16)=0$, shifting the first row by 16 preserves it, so $u_4=A_n(1,u_3)=0$. Our table therefore has $A_n(1,16)\ne0$. The periods are powers of two, start at 1 and only stay constant or double. At the first such nonzero entry the period is exactly 32.

The [canonical tables](lean/ThreeHuge/Canonical.lean) are constructed by recursion, adapting the repository's [finite construction](../exact-values/j11-gamma3/lean/CanonicalTables.lean). For background see [Dougherty and Jech, §3](https://arxiv.org/abs/math/9209202). [Finite.lean](lean/ThreeHuge/Finite.lean) proves the return argument and checks the small word by individual row equations. It does not enumerate a large table.

## 2. Getting four moves from the measure

Use the [3-huge hypothesis](lean/ThreeHuge/Standard.lean) in [the measure convention of Definition 14.1](https://hexagonmath.org/pdf/2612.03816v1#page=39). There are uncountable cardinals $\kappa<\mu<\nu<\tau$ and a proper normal fine $\kappa$-complete ultrafilter $U$ on $\mathcal P(\tau)$. On a measure-one set the three order types of $x\cap\mu$, $x\cap\nu$ and $x$ are $\kappa,\mu,\nu$, respectively. All cardinals stand for their initial ordinals.

By fineness, $\kappa,\mu,\nu\in x$ almost everywhere. By completeness, for fixed $i<\kappa$ almost every $x$ contains all ordinals below $i$. Diagonal intersection gives this simultaneously for $i\in x\cap\kappa$. Thus $x\cap\kappa$ is an initial segment $r$. It is proper, since otherwise $x\cap\mu$ would contain $\kappa+1$ in order type. Put $h=\nu+1$ and use the line $O$ of positions up to $\tau$ followed by a saturation value $\top=\tau+1$. Extend the increasing enumeration of $x$ by $J(\nu)=\tau$ and $J(i)=\top$ for $i\ge h$. The ranks of $\kappa,\mu,\nu$ in $x$ give

$$
r \longmapsto \kappa \longmapsto \mu \longmapsto \nu \longmapsto \tau < \top.
$$

The first move comes from $x\cap\kappa=r$. Keeping $\tau$ as a genuine position makes the fourth move visible.

We also need that $\tau$ is regular and strong limit. The function $x\mapsto r$ exceeds every fixed ordinal below $\kappa$ almost everywhere. Completeness then bounds any shorter sequence in $\kappa$. For $\delta<\kappa$, an injection $f:\kappa\to\mathcal P(\delta)$ would have $f(r)$ constant almost everywhere, by deciding each membership bit and intersecting the fewer than $\kappa$ decisions. This is impossible. These two properties transfer successively to $\mu,\nu,\tau$. For each pair of adjacent cardinals $\alpha<\beta$, restrict a putative short cofinal map into $\beta$ to selected arguments and values in $x\cap\beta$. Normality retains a cofinal witness for every selected target. The restricted domain has order type below $\alpha$ because its endpoint is selected. Similarly an injection $\beta\to\mathcal P(\delta)$ with $\delta<\beta$ would remain injective after restriction to selected coordinates, by selecting a distinguishing bit for every pair. Collapse the selected order to $\alpha$ to get the respective contradictions.

See [Huge](lean/ThreeHuge/Huge.lean), [Order](lean/ThreeHuge/Order.lean) and [Stretch](lean/ThreeHuge/Stretch.lean).

## 3. An algebra small enough to select

We now need a generator whose critical point follows $J$. The difficulty is that an arbitrary function acting on a set of size $\tau$ need not have a code below $\tau$.

Use well-founded trees. $E$ has critical point $\top$ and identity action. A nonunit at level $t$ has a domain cut $d<t$, a critical point $c\le d$, and an ordinal action $f$. Below $d$ the map is strictly increasing into $t$ and fixes all $i<c$. At and above $d$ it is $\top$. For $c<z\le d$ some $i<z$ satisfies $f(i)\ge z$. Write $X_t$ for valid trees of level at most $t$, and $\pi_z$ for restriction to cut $z$. A nonunit $a$ stores a row $\Phi_a$ on $X_d$, with the values as children. Put

$$
a\ast b=\Phi_a(\pi_d b),\qquad E\ast b=b.
$$

The local tests require $\Phi_a$ to preserve $E$ and products, and to be the identity when $c=d$. For $b\in X_d$ and $i<d$ require

$$
c(\Phi_a b)=f(c(b)),\qquad F_{\Phi_a b}(f(i))=f(F_b(i)),
$$

where $F_b$ denotes the ordinal action of $b$. The cuts are coherent. At $z\le c$ the cut is $E$. Above $c$ the cut keeps $c$ and the part of $f$ whose values are below $z$. The projection test is $\pi_z(\Phi_a b)=(\pi_z a)\ast(\pi_z b)$ for $z<t$.

There are two well-founded recursions here. To check an entire row, its input set is determined at the smaller level $d$. Its values may still have level $t$, but are structural children of the tree. The tests use the lexicographic combination of these descents. A canonical enumeration of the keys and the requirement to use the first available level rule out duplicate presentations. In particular, the same $d,c,f$ and row give the same tree. To see this, the projection test determines the smaller cuts by induction, and then the data of the node agree. Conversely any data passing these local tests with $\lvert X_d\rvert\le\lvert O\rvert$ are realized. Reuse a lower tree with the same row and ordinal data if one exists, or pack a new node.

The tests imply that cuts preserve products, and consequently $\ast$ is left distributive. They give $a\ast E=E$ and $c(a\ast b)=F_a(c(b))$, also when the critical point is clipped. Every product with a nonunit on the left is a child. This is the well-founded relation needed in §1.

**Size bound.** For $t<\tau$ use induction on $t$. The set $D=\bigcup_{d<t}X_d$ has size below $\tau$ by regularity. A tree in $X_t$ is determined by the data at finite paths of keys in $D$. Record the pair $(c,d)$ of every nonunit and the graph of the ordinal action below the cut. Membership in these two relations on $D^{<\omega}\times t\times t$ determines the tree by induction on children. The strong limit property gives $\lvert X_t\rvert<\tau$.

At the top, a node with $d=\tau$ must have $c=d$. Otherwise the crossing test at $\tau$ would require $f(i)=\tau$ for some $i<\tau$, leaving no room for the next image. Such a rigid node needs no branch data. For each other node there are fewer than $\tau$ input keys. By induction over children and regularity, each tree has a bound $b<\tau$ such that its relevant coordinates are in $b\cup\{\tau\}$ and its nonrigid keys are in $\bigcup_{d<b}X_d$. For each fixed bound the same finite-path count gives fewer than $\tau$ trees. The union over bounds gives $\lvert X_\top\rvert\le\tau$.

See [Tree](lean/ThreeHuge/Tree.lean), [Good](lean/ThreeHuge/Good.lean), [Action](lean/ThreeHuge/Action.lean), [Ext](lean/ThreeHuge/Ext.lean), [Cover](lean/ThreeHuge/Cover.lean) and [Size](lean/ThreeHuge/Size.lean).

## 4. Why the selected algebra contains every required row

Fix an injection of $X_\top$ into $\tau$. Select coordinates $I_x=x\cup\{\tau,\top\}$ and trees $P_x$ whose codes belong to $x$. Every fixed object is selected almost everywhere. Normality gives a second, stronger fact. If $b_x$ is selected almost everywhere, it is constant almost everywhere. Otherwise take the diagonal intersection of the measure-one sets on which $b_x$ differs from each given object.

Now let $g_x$ vary with the selection and send selected inputs to selected outputs. For each fixed input $a$, the preceding observation supplies an almost sure value $g(a)$ for $g_x(a)$. A diagonal intersection then gives

$$
\text{for almost all } x,\qquad
\forall a\text{ selected at }x,\quad g_x(a)=g(a).
$$

The same argument applies to restrictions of the selected domains to fixed cuts. Normality also gives closure under the finitely many operations, witnesses for the crossing tests and witnesses distinguishing different trees.

Suppose a local row passing all the tests had no representative on a measure-one set of selections. Choose one such row at each failure. First make its $t,d,c$ constant almost everywhere. Next apply the preceding function argument to its ordinal action, row and cuts. The resulting fixed data pass the global tests, since any fixed arguments are selected together almost everywhere and local witnesses suffice for the existential clauses. The global realization from §3 is selected almost everywhere. It realizes the supposedly missing row, a contradiction.

Choose one $x$ having this property as well as the four moves from §2. Reindex the selected objects by $J$, using $P_x\cap X_{J(z)}$ at cut $z\le h$. For ordinal values invert $J$ below $\top$ and keep the saturation value $\top$ unchanged. This distinction matters since $J(h)=\top$ as a cut. The reindexed system satisfies the same tests and realizes all its local rows.

See [Measure](lean/ThreeHuge/Measure.lean), [Hull](lean/ThreeHuge/Hull.lean), [Fill](lean/ThreeHuge/Fill.lean), [Index](lean/ThreeHuge/Index.lean), [Read](lean/ThreeHuge/Read.lean) and [Write](lean/ThreeHuge/Write.lean).

## 5. Lifting the enumeration to a generator

Compare the reindexed system with the ordinary system through cut $h$. Match units, ordinal data, cuts, input keys in both directions and their corresponding row values. The match is unique by induction on trees and row extensionality. It is total in both directions by induction on the cut and then on the tree. The input keys already correspond at a lower cut. Transport their row values by the child induction, and the smaller cuts by the outer induction. Realization gives a matching tree. This yields a product-preserving map $G:X_h\to P_x$ satisfying

$$
\begin{aligned}
c(Gb)&=J(c(b)),\\
F_{Gb}(J(i))&=J(F_b(i)) &&(i<h),\\
\pi_{J(i)}(Gb)&=G(\pi_i b) &&(i\le h).
\end{aligned}
$$

It fixes $X_r$ pointwise by induction, since $J$ fixes every coordinate below $r$.

Finally construct $a_t$ by induction on $t$ so that $a_t\ast\pi_t b=\pi_t(Gb)$ for every $b\in X_h$. Use $E$ for $t\le r$. For $t>r$ take $d_t=\min\{i:J(i)\ge t\}$. We have $d_t\le h$ and $d_t<t$ by the four moves and saturation. Take the part of $J$ below $t$ with critical point $r$, use $b\mapsto\pi_t(Gb)$ on $X_{d_t}$, and use the earlier $a_z$ for the cuts. The identities above give the local tests. The equation on the whole of $X_h$ follows from $\pi_t G\pi_{d_t}=\pi_t G$, since $J(d_t)\ge t$.

At $t=\top$ this gives a nonunit $g$ with $c(g)=r$ and $F_g=J$. Thus $c(w_4)=J^4(r)=\tau<\top=c(E)$. Section 1 gives the first occurrence of period 32. The [final equivalence](lean/ThreeHuge.lean) proves that the same least index works for every presentation of the binary tables.

See [System](lean/ThreeHuge/System.lean), [Match](lean/ThreeHuge/Match.lean), [Total](lean/ThreeHuge/Total.lean), [Root](lean/ThreeHuge/Root.lean), [Jump](lean/ThreeHuge/Jump.lean) and [Conclusion](lean/ThreeHuge/Conclusion.lean).
