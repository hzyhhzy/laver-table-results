# Classical Laver tables and arithmetic of all finite orders

[Overview](README.md) · [中文证明](proof.zh-CN.md) · [Lean](lean/Main.lean)

Let $A_m$ be the Laver table of size $2^m$ and let $p_m$ be the least positive period of its first row. Write

$$
 U\equiv\forall x\,\exists m\;(p_m>x).
$$

**Theorem.** Let $Z_\omega$ be the union of the finite orders of classical arithmetic. Let $\operatorname{Th}_{\Pi^0_1}(\mathbb N)$ contain all true universal closures of bounded arithmetic formulas, allowing exponentiation. Then

$$
 \boxed{\displaystyle Z_\omega+\operatorname{Th}_{\Pi^0_1}(\mathbb N)\nvdash U.}
$$

In particular, $Z_\omega\nvdash U$. There is a Henkin model of the stronger theory in which all tables exist, their entries are uniquely determined and a single positive shift is a period of every first row. If $U$ is true in the standard naturals, such a shift cannot be a standard numeral.

**Scope.** Sort 0 consists of numbers. Sort $i+1$ consists of sets of objects of sort $i$. Membership connects adjacent sorts. Comprehension and numerical induction allow every formula and arbitrary finite tuples of parameters. The theory includes extensionality at each positive sort. It has classical finitary proofs, with no additional choice scheme and no $\omega$ rule. For the underlying hierarchy see [Friedman's presentation of RTT and its fragments, p. 152](https://bpb-us-w2.wpmucdn.com/u.osu.edu/dist/1/1952/files/2014/01/0EntireBook061311-wh0yjy.pdf#page=152). [Model](lean/Model.lean) states the axioms independently of the particular tableau rules. The metamathematical argument below can be carried out in ZFC. The accompanying formalization uses Lean's usual metatheory.

We use a hypothetical proof twice. Its ordinary soundness gives maps on the natural numbers extracted from finite tables. Its behavior on finite paths built from the same maps then gives an impossible growth bound. The main step beyond the [third-order argument](../third-order/README.md) is the pair of alignments in Section 4. All levels use one construction.

## 1. Maps and paths

### 1.1 Finite tables and the generating map

Write $d=2^m$ and use residues modulo $d$ for inputs, with 0 representing the last position. The defining equations are

$$
 a*1=(a+1)\bmod d,\qquad a*(b*c)=(a*b)*(a*c).
$$

They imply $a*(b+1)=(a*b)*(a+1)$ and $0*b=b\bmod d$. The latter follows first at positive $b$ by induction, then at zero by periodicity modulo $d$. Descending in the row index and then ascending in the positive column index shows that a value in row $a<d$ is either zero or strictly above $a$. If $a*0$ were positive, the next step would either give zero or increase it strictly. This is incompatible with $a*1=(a+1)\bmod d$, including the last positive row where no larger value is possible. This proves $a*0=0$. Thus the operation is unique. A zero restarts the recurrence, and the first positive zero is the least positive period. It divides $d$.

For existence, start at size one. Given size $d$, set row zero at size $2d$ to the identity. For the remaining rows in descending order start with zero and run the recurrence. Simultaneously maintain the growth property and agreement modulo $d$ with the smaller table. If the old period is $p$, the new entry at $p$ is either zero or $d$. In the latter case there is no zero strictly between $p$ and $2p$, by projection. At $2p$ the value is zero modulo $d$ and cannot be a further positive increase from $d$. Hence the row returns to zero at $2p$ and wraps modulo $2d$. Left distributivity follows by descending induction first in $a$, then in $b$, with ascending induction in $c$. The zero cases follow from the identities above. In the step compute

$$
\begin{aligned}
 a*(b*(c+1))&=a*((b*c)*(b+1))\\
 &=(a*(b*c))*(a*(b+1))\\
 &=((a*b)*(a*c))*((a*b)*(a+1))\\
 &=(a*b)*((a*c)*(a+1))=(a*b)*(a*(c+1)).
\end{aligned}
$$

The second line uses the induction hypothesis at middle argument $b*c$, the fourth at first argument $a*b$. Each is either zero or larger. This proves existence and projection, and explains why passing to double size preserves or doubles a period. See [Existence](lean/Existence.lean), [FiniteTable](../laver_table_lower_bounds/lean/LaverLowerBounds/FiniteTable.lean) and [FinitePeriods](../laver_table_lower_bounds/lean/LaverLowerBounds/FinitePeriods.lean).

Assume for now that $U$ holds. With $v_m$ the 2-adic valuation cut off at $m$, put

$$
 w(x)=\min\{m:1*_m 2^x\ne0\},\qquad j(x)=w(x)-1.
$$

The minimum exists since all periods are powers of two. A sequence of row indices $a_m$ compatible under projection represents a total map $J$ if

$$
 v_m(a_m*_m 2^x)=\min(Jx,m)
$$

for every $m,x$. For any fixed $x$, a value strictly below the cutoff fixes the value at every higher order. This follows by projection. The constant row 1 represents $j$, with $j(0)>0$. Every represented map is inflationary and strictly increasing. Indeed the value is at least $\min(x,m)$, and if it is $r<m$, the projected row at order $r$ has period dividing $2^x$. At order $r+1$ the period divides $2^{x+1}$. Thus the next value is at least $r+1$. For a general right input $b$, the valuation of the product depends only on $v_m(b)$, since a zero in each projection tests divisibility by a power of two.

Let $E$ be the collection of these total maps. Write $JK$ for composition, acting by $K$ first. Write $\operatorname{Fix}(K,c)$ for pointwise fixation below $c$. The collection contains the identity and is closed under composition. It admits an operation satisfying

$$
 (J*K)J=JK,\qquad
 \operatorname{Fix}(K,c)\Longrightarrow\operatorname{Fix}(J*K,Jc).
 \tag{1}
$$

For compatible representatives $a,b$, composition is represented by the residue of $a*(b+1)-1$, whose left translation is the composite of the two translations by the recurrence. Application is represented by $a*b$. Left distributivity on the tables and the valuation rule give the first identity in (1). Totality follows since the product row at $x$ has value at most its value at $Jx$, eventually $JKx$. For fixation, the first point moved by a nonzero row is the valuation of that row index. At a lower point the relevant projection has row zero. At the valuation itself the projection has row index half the table size, whose period divides that half by the growth property and the power-of-two rule. Thus fixation below $c$ implies divisibility of the index by $2^c$ in each sufficiently large table. The valuation rule transports this to fixation below $Jc$ for the product. Choose one witness to (1) per pair of maps. No further identity for this operation on maps is needed. See [Rows](lean/Rows.lean), [FiniteSystem](lean/FiniteSystem.lean), and the finite algebra methods in [Dougherty and Jech](https://arxiv.org/abs/math/9209202).

### 1.2 A stronger condition on an edge

A column is $S_0<\cdots<S_H$. Write $S\to T$ if $S_H<T_0$ and for every $1\le r\le H$ some $P\in E$ satisfies

$$
 \operatorname{Fix}(P,S_0),\qquad PS_i=T_i\ (i<r),\qquad PT_{r-1}\le T_r .
 \tag{2}
$$

The last inequality pays for the whole matched prefix. An edge restricts to shorter columns. It is preserved by every $J$ using $J*P$. Edges compose. For witnesses $P,Q$ to consecutive edges $S\to T\to V$ at the same rank, take $Q*P$. The map $Q$ fixes all of $S$ and

$$
 (Q*P)V_{r-1}=QPT_{r-1}\le QT_r<QV_{r-1}\le V_r.
$$

To construct paths of low cost put $a_i=j^{\circ i}(0)$, $B_i=a_i$, $R_i=j^{\circ i}*j$. The map $R_i$ fixes all numbers below $a_i$ and sends $a_k$ to $a_{k+1}$ when $k\ge i$. Define

$$
 u_0=H+1,\qquad u_r=\sum_{i<r}u_i-1\quad(1\le r\le H),\qquad
 P_r=R_0^{u_0}\cdots R_{r-1}^{u_{r-1}},\qquad L=P_{H+1}.
$$

Powers here denote iteration. Put $T=LB$. Then $T_0=a_{H+1}>B_H$ and $P_r$ agrees with $L$ on $B_i$ for $i<r$. Moreover

$$
 T_{r-1}=a_{r-1+\sum_{i<r}u_i}=a_{r+u_r}=R_r^{u_r}a_r,
 \qquad P_rT_{r-1}=T_r .
$$

This proves $B\to LB\to L^2B\to\cdots$, with

$$
 (L^tB)_H=j^{\circ(H+t\delta)}(0),\qquad
 \delta=\sum_{i=0}^H u_i=1+H2^H.
 \tag{3}
$$

The cost is linear in the path length at each fixed height. See [Hops](lean/Hops.lean) and [Columns](lean/Columns.lean).

### 1.3 Local room for numerical induction

Restrict the acting monoid to maps fixing $B_H$ and everything below it. Write $M$ for this monoid. It is closed under application by (1). A main column $T$ is usable when $B\to T$. Edges between usable columns have witnesses in $M$. Witnesses for an edge out of $B$ may come from the larger collection $E$.

Let $h=H-1\ge1$. Let $e(n)$ be the least final coordinate of a path of $n$ edges of height $h$ from $B$ truncated through $h$. It exists by (3). Truncating a minimizing path gives $e(n)<e(n+1)$, so $n\le e(n)$. Say $n$ is available at $T$ if $e(n)<T_0$. Apply the witness of rank $H$ for $B\to T$ to a minimizing path for $e(n)$. This gives

$$
 T|_h=Y^0\to\cdots\to Y^n,\qquad Y^n_h<T_H .
 \tag{4}
$$

Indeed the last coordinate before transport is below $T_0$ and the witness sends $T_0$ at most to $T_H$. Prepending the truncated edge from $B$ yields $e(n+1)\le T_H$. All edges of this short path have witnesses in $M$ because their starting columns are above $B_H$. See [Budget](lean/Budget.lean).

## 2. Finite sorts, names, and signs

Fix an upward closed answer predicate $C$ on the naturals. An object $x$ is available at $T$ when its support $s_x$ is less than $T_0$. An action sends available inputs at $T$ to available inputs at the image column. For each sort $i$ there will be a legality condition $G_i$ of rank $g_i$. A membership literal with input of sort $i$ has rank $b_i$. Set

$$
 g_0=0,\qquad b_i=g_i+1,\qquad g_{i+1}=b_i+4.
 \tag{5}
$$

In particular $g_i=5i$. The prefix through $g_i$ will transport the input's legality. The next coordinate will bound a finite comparison.

### 2.1 Raw objects

At sort zero take numbers, with support $e(n)$, unchanged by actions and ordered by equality. A name of sort $i+1$ has a natural number support and readings

$$
 X^\pm(J,x;t_0,\ldots,t_{b_i})\qquad (J\in M)
$$

for objects $x$ of sort $i$. An omitted $J$ is the identity. Set $s_{hX}=h s_X$ and $(hX)^\pm(J,x;t)=X^\pm(Jh,x;t)$. The preorder $X\preceq Y$ means that each reading of $X$, for each sign, implies the corresponding reading of $Y$ at the same arguments. It ignores supports.

Retain names satisfying the following conditions for each image $F=JX$ and each $h\in M$.

* Fixing every point up to and including $s_F$ implies $hF=F$, including all future readings.
* Both readings are upward closed in their last coordinate and monotone in the input preorder.
* $F^\pm(x;t)$ implies $(hF)^\pm(hx;ht)$.
* $(hF)^\pm(x;t)$ implies $F^\pm(x;t)$.

They form a hierarchy by recursion on the input sort. Common transport preserves the preorder. Since $Jh=(J*h)J$, the last condition gives

$$
 hX\preceq X .
 \tag{6}
$$

These conditions apply to all raw objects. The legality conditions are introduced separately.

### 2.2 Commands

A type $A(p;t)$ of rank $r$ reads only coordinates through $r$, is upward closed in the last coordinate, and satisfies covariance under simultaneous transport of $p,t$. A numerical atom is read by its standard value, at rank zero. A membership literal uses the specified reading of its name.

Use commands $[A_1,\ldots,A_l]$ and $[x;A_1,\ldots,A_l]$. A command with a bound variable of sort $i$ includes the extra premise $G_i(x)$. Its rank $r$ is two more than the maximum rank of all premises. It holds if, for every $J\in M$ and every $x$ with $s_x<Jt_0$, truth of all premises at $(Jp,x;Jt)$ implies $C(Jt_r)$. For the unbound version omit $x$ and its guard. Write $KA=[A]$. Commands are covariant by composition, and upward closed at their last coordinate by monotonicity of $C$.

Take $G_0$ to be vacuous. If $P^\pm(x)$ are the membership readings of $X$ at sort $i+1$, let its legality require both

$$
 [x;P^+(x),P^-(x)],\qquad [x;KP^+(x),KP^-(x)] .
 \tag{7}
$$

This gives exactly the ranks in (5). In negation normal form, use the following evidence types, with the opposite sign given by the dual formula.

$$
\begin{aligned}
 V(A\land B)&=K[V(A),V(B)], & V(A\lor B)&=[KV(A),KV(B)],\\
 V(\forall x\,A)&=[x;KV(A)], & V(\exists x\,A)&=K[x;V(A)] .
\end{aligned}
\tag{8}
$$

Both signs of every formula are monotone in each raw free input.

$$
 x\preceq y\quad\Longrightarrow\quad
 V(A)(p,x;t)\Longrightarrow V(A)(p,y;t).
 \tag{9}
$$

For membership, the input and the name are each monotone, for either sign. Each subformula in (8) passes through two reversals. The range of a newly bound variable and its legality test do not depend on the free input being enlarged. This argument does not assume monotonicity of the legality predicate in its own argument. See [Hierarchy](lean/Hierarchy.lean), [Signed](lean/Signed.lean), and [Evaluation](lean/Evaluation.lean).

## 3. Uniform finite reasoning

Say a context closes in $N$ edges if on every usable path $T^0\to\cdots\to T^N$, availability of its parameters and truth of its types at $T^0$ imply $C(T^N_H)$. A conclusion type may similarly be required at the terminal column. Height must be sufficiently large to cover all ranks in the inference. The edge count and minimum height are uniform in the parameters, path and answer predicate.

**Passage.** If $S\to T$, the witness for rank $r>0$ fixes parameters available at $S$, matches the first $r$ coordinates, and satisfies $PS_r<PT_0\le T_r$. Covariance and last-coordinate monotonicity transfer the type. Even a temporary increase of the last coordinate to any value below $T_0$ is allowed. At rank zero use monotonicity directly.

**Call and abstraction.** A command may be called with its premises by using the identity map. Conversely, if the context $\Gamma,G_i(x),\Delta(x)$ closes in $m$ edges with $x$ fresh for $\Gamma$, one can obtain $[x;\Delta(x)]$ from $\Gamma$ in $m+1$ edges. To test this command at $T^{m+1}$ use the rank $r$ witness $P$ of the edge from $T^0$ to $T^{m+1}$. For any $J$ test the original inference on the path

$$
 JPT^0\to\cdots\to JPT^m .
$$

The original parameters are fixed by $P$. The first $r$ coordinates of $JPT^0$ and $JT^{m+1}$ coincide, so the new variable is available and the new premises hold. The old premises transfer by covariance. The resulting answer suffices since $JP T^m_H<JP T^{m+1}_0\le JT^{m+1}_r$. The argument without a binder is identical.

Write $\operatorname{Sat}(\Gamma)$ if for every $n$ there is a frame of height at least $n$, with a path of $n$ edges and available parameters satisfying $\Gamma$ at the initial column, but no answer at the final top. Thus failure of $\operatorname{Sat}$ supplies a uniform finite closure bound. Additional fixed lengths and height constraints are absorbed by starting with a larger $n$ and taking a subpath. Abstraction proves the branching rules

$$
\begin{aligned}
 \operatorname{Sat}(\Gamma)&\Longrightarrow
 \operatorname{Sat}(\Gamma,A)\lor\operatorname{Sat}(\Gamma,KA),\\
 \operatorname{Sat}(\Gamma)&\Longrightarrow
 \operatorname{Sat}(\Gamma,x\text{ available},B(x))\lor
 \operatorname{Sat}(\Gamma,[x;B(x)]) .
\end{aligned}
$$

In the second line $B$ includes the legality test. If the first branch fails, abstract using its finite closure bound. In particular one can replace $KKA$ by $A$ among the hypotheses of $\operatorname{Sat}$, since the other branch $KA$ collides with $KKA$. Similarly $K[x;B(x)]$ allows introduction of an available witness.

For a formula with evidence $D^+,D^-$ for its two signs and legal free parameters, each of the following pairs closes uniformly.

$$
 (D^+,D^-),\qquad (KD^+,KD^-).
 \tag{10}
$$

The atomic cases follow from numerical truth or (7). For a conjunction, take both conjuncts from the positive reading. The negative reading permits a branch with a negative conjunct, giving the first collision. For the second, classify the signs of each conjunct using the induction hypothesis. Two positive conjuncts contradict rejection of the conjunction. Either negative conjunct contradicts rejection of the dual disjunction. For an existential, take an available witness from the positive sign. Apply the negative command to this witness, classifying the opposite sign of the body. For simultaneous rejection of the two signs, rejection of the universal command supplies an available input rejecting the negative body, and rejection of the existential supplies a command blocking the positive one. Apply the second induction hypothesis to the body. Interchanging signs gives the dual cases.

The key consequence, established **before** using any comprehension instance, is a uniform finite bound $N$ for closing

$$
 G(p),G_i(x),G_i(y),\quad D^\sigma(p,x),\quad KD^\sigma(p,y),
 \qquad y\preceq x.
 \tag{11}
$$

Branch on $D^{-\sigma}(p,y)$. If it holds, enlarge $y$ to $x$ by (9) and use the first collision of (10). Otherwise the rejection branch closes by the second collision at $y$. The preorder is preserved by common transport. Take the larger bound for the two signs. See [Coherence](lean/Coherence.lean).

To interpret a tableau branch, take the positive reading of each assertion together with legality of its free variables. A clash is impossible by (10), and cuts preserve at least one branch by classification. Double negation flips signs twice. Conjunction and existential rules follow from the preceding eliminations. Negative conjunction permits a negative conjunct, and negative existential gives a negative instance at any existing legal variable. We can forget parameters, and every sort is inhabited by zero or a name of support zero with constantly false positive readings and constantly true negative readings. The remaining rules are treated below. The formal statements are in [Forcing](lean/Forcing.lean) and [Refutation](lean/Refutation.lean).

## 4. Comprehension at any finite level

Fix a defining formula $A(p,x)$, with input $x$ of sort $i$, and write $k=g_i$. Let $N$ be the comparison bound from (11). Choose $d\ge k+1$ covering the ranks of $G(p),D^\pm,KD^\pm$. Take $H>d$ sufficiently large for (11) and for the auxiliary commands.

### 4.1 Storing evidence

At a usable column $O$ with available parameters $p$, form a name $Z(O,p)$ of support $O_d$. Its sign $\sigma$ membership reading $P^\sigma(x;t)$ holds if some $W\in M$ and some usable path $S^0\to\cdots\to S^N$ satisfy

$$
\begin{aligned}
 S^0_j&=WO_j &&(j\le d),\\
 S^0_j&=t_j &&(j\le k),\\
 S^N_H&<t_{k+1},\\
 &D^\sigma(Wp,x;S^0).
\end{aligned}
\tag{12}
$$

The future reading at $J$ uses $JO,Jp$ in this definition. The map $W$ can move all old parameters. The input $x$ itself is supplied directly.

Check the raw name conditions. A map fixing all points through $O_d$ fixes the relevant prefix and $p$, hence also all future readings. The last coordinate is monotone by (12), and monotonicity in $x$ follows from (9). Transport by $h$ uses $h*W$ and the image of the witness path under $h$. Equation (1) supplies exactly the required identities. Conversely, a witness for $Z(hO,hp)$ works for $Z(O,p)$ with $Wh$ and the unchanged path. These arguments hold at every image. In particular (6) holds at the new level without presupposing legality of the input. See [BuildNames](lean/BuildNames.lean).

### 4.2 The two alignments

Use a path

$$
 O\to T=T^0\to T^1\to\cdots\to T^N\to V\to F.
$$

We establish the two commands

$$
 [x;D^\sigma(p,x),KP^\sigma(x)],\qquad
 [x;P^\sigma(x),KD^\sigma(p,x)].
 \tag{13}
$$

Test at $T$ with the answer coordinate temporarily increased to $V_H$. Passage then gives the ordinary commands at $F$. For the arbitrary common action $J$ in a command, first transport the whole path and the old parameters by $J$ and reuse their names. Let $x$ be available and legal at $T$. The witness $Q$ of rank $d+1$ for $O\to T$ gives

$$
 QO_j=T_j\ (j\le d),\qquad QT_{k+1}\le QT_d\le T_{d+1},\qquad Qp=p.
 \tag{14}
$$

**Writing.** Assume $D^\sigma(p,x;T)$. Take the rank $k+1$ witness $h$ for $T\to V$. Then $h$ fixes $p,x$, matches $hT_j=V_j$ through $k$, and $hT^N_H<hV_0\le V_{k+1}$. In (12) use $W=hQ$ and the path $hT^0\to\cdots\to hT^N$. This gives $P^\sigma(x;V)$, which closes with $KP^\sigma(x)$ passed from $T$ to $V$.

**Reading.** Assume $P^\sigma(x;T)$ and $KD^\sigma(p,x;T)$. Given (12), put

$$
 I=Q*W,\qquad R=Q*Q,\qquad Y^a=QS^a\quad(0\le a\le N).
$$

Two alignments hold at once.

$$
\begin{aligned}
 Y^0_j&=QWO_j=I QO_j=IT_j &&(j\le d),\\
 Y^0_j&=QT_j=R QO_j=RT_j &&(j\le k).
\end{aligned}
\tag{15}
$$

The first line transports $G(p),G_i(x),KD^\sigma(p,x)$ by $I$, yielding $G(Ip),G_i(Ix),KD^\sigma(Ip,Ix)$. The second line transports $G_i(x)$ by $R$. Since $Q$ fixes everything below $O_0$, equation (1) says $R$ fixes everything below $QO_0=T_0$. Thus $Rx=x$. The input guard only reads through coordinate $k$, so $G_i(x)$ holds at $Y^0$ as well. The parameters $Ip,Ix,x$ are all available there.

Transporting the stored formula reading by $Q$ gives $D^\sigma(QWp,Qx;Y^0)$. Now $QWp=IQp=Ip$. Since $Qx\preceq x$, (9) gives $D^\sigma(Ip,x;Y^0)$. Also $Ix\preceq x$. All premises of (11) hold. The path $Y^0\to\cdots\to Y^N$ therefore supplies the answer, with

$$
 Y^N_H=QS^N_H<QT_{k+1}\le T_{d+1}<V_H .
 \tag{16}
$$

The proof needs no comparability of $Ix$ and $Qx$. They are both below $x$, and the second alignment supplies legality of this common upper input. This is the step that survives iteration through every finite sort. See [Aligned](lean/Aligned.lean) and [Transport](lean/Transport.lean).

### 4.3 Verifying the new set

From the reading commands, a simultaneous positive and negative membership reading gives the two formula signs as branch hypotheses, hence a collision. Simultaneous rejection of both membership readings is blocked by classifying the formula and using the appropriate writing command. Abstracting on $x$ gives legality of the new set. This argument uses no classification of its readings before legality has been established.

The two implications between membership and the formula now follow by classifying the signs and using (13). Together they give the required universal equivalence for comprehension. The comparison cost $N$ was obtained solely from the formula, its monotonicity and the logical rules. No use of the new instance of comprehension was needed to define it. In particular the defining formula may quantify over sorts arbitrarily far above the resulting set. See [Comprehension](lean/Comprehension.lean).

## 5. Induction, extensionality and growth

### 5.1 Numerical induction

Fix any type $A_i$ with number argument $i$. Put $l=\operatorname{rank}(A)+2$ and let $D=[i;A_i,KA_{i+1}]$, of rank $l+2$. Suppose $A_0,D,KA_n$ hold at a main column $T$ with $n$ available. Use (4), choosing $h\ge l+2$. At $Y^a$ let $i=n-a-1$. From $D$ and $KA_{i+1}$ one gets $KA_i$ with the answer coordinate temporarily increased from coordinate $l$ to $l+2$. Indeed under any common action, $i$ stays available, and the supplied $A_i$ together with the transported $KA_{i+1}$ invokes $D$. Thus $KA_i$ holds at the next short column. Pass $D,A_0$ along as well. At the end, $KA_0,A_0$ give an answer by $T_H$.

Consequently a context with $KA_n$ satisfying $\operatorname{Sat}$ has a branch still satisfying $\operatorname{Sat}$ with $KA_0$, or an available $i$ with $A_i,KA_{i+1}$. Otherwise abstraction and classification yield exactly the impossible combination just considered. For a formula use (10) and its two signs to turn these into counterexamples to the base or to the step of induction. In the step we can name $i+1$ after passing one main edge. The cost in main edges is independent of $n$. See [CoreNames](lean/CoreNames.lean) and [Induct](lean/Induct.lean).

### 5.2 Extensionality

Remove extensionality before applying the reading interpretation. With raw membership denoted by $\in$, define $E_0(x,X)$ to mean $x\in X$, and then set

$$
\begin{aligned}
 X\sim_{i+1}Y&\iff\forall x\,(E_i(x,X)\leftrightarrow E_i(x,Y)),\\
 E_{i+1}(X,U)&\iff\exists Y\,(X\sim_{i+1}Y\land Y\in U).
\end{aligned}
$$

The final membership in the second line is raw. Translate equality at positive sorts to $\sim$, translate membership to $E$, and commute with connectives and quantifiers. Each equivalence relation allows substitution in the set argument by definition. In the element argument, transitivity allows using the same representative. It follows by induction that all translated formulas allow substitution. Raw comprehension for a translated predicate $A$ suffices, since $\exists y\,(x\sim y\land A(y))$ is equivalent to $A(x)$ by substitution and reflexivity. Numerical induction on the translated formula supplies its own translation. Pure number sentences are unchanged. See [Quotient](lean/Quotient.lean), [Swap](lean/Swap.lean), [ExtCollection](lean/ExtCollection.lean) and [Extensional](lean/Extensional.lean).

### 5.3 Available witness bounds

An auxiliary calculus admits arbitrary numerical predicates as atoms. A finite list of positive and negative atoms with no simultaneous standard solution closes, since the numbers on every path are standard. One may also introduce a fresh witness to a numerical predicate when, for every assignment, some witness is bounded by a fixed term built from zero, variables, successor, maximum and $x\mapsto 2^x$. We justify this last rule next.

Write $\operatorname{Grow}(f)$ if for every context satisfying $\operatorname{Sat}$ and every available numerical input $x$ in it, adding an available $y$ with $f(x)\le y$ preserves $\operatorname{Sat}$. The input may be read from parameters by an equivariant map that does not increase support. All previous hypotheses are retained, though the witnessing paths may change. Successor has this property by (4) and one more edge.

For a monotone $f$ we have

$$
 \operatorname{Grow}(f)\Longrightarrow\operatorname{Grow}(D(f)),
 \qquad D(f)(x)=f^{\circ x}(x).
 \tag{17}
$$

Fix an input $x$ and let $B(i,y)$ be the numerical atom $f^{\circ i}(x)\le y$. Set $A_i=K[y;B(i,y)]$. Branch on $A_x$. If it holds, extract the witness by existential elimination. In the rejection branch, short induction yields $KA_0$ or $A_i,KA_{i+1}$ in a context satisfying $\operatorname{Sat}$. The first case conflicts with the available witness $x$. In the second, extract $y\ge f^{\circ i}(x)$ and use $\operatorname{Grow}(f)$ to get $z\ge f(y)$. Monotonicity gives $z\ge f^{\circ(i+1)}(x)$, contradicting $KA_{i+1}$.

Applying (17) to successor gives doubling, then $x2^x$. Starting with the successor covers $2^x$ even at zero. Maximum is handled by selecting the larger of two available numbers. By recursion on a bound term we can therefore obtain an available majorant. Choose a witness no larger than that majorant, using monotonicity of $e$ to preserve availability. This justifies the auxiliary witness rule. See [Elementary](lean/Elementary.lean) and [CappedWitness](lean/CappedWitness.lean).

### 5.4 The arithmetic formula

In the ordinary language use zero, successor, addition, multiplication, truncated subtraction, power, quotient and remainder. Each term has a bound of the preceding kind. For instance, if both arguments are at most $z$, every one of these binary operations gives a result at most $2^{2^{2^{z+2}}}$. This allows fresh names for term values. Arithmetic equations, substitution and numerical conflicts are respected by the auxiliary calculus.

If a bounded formula or its negation occurs on an open branch, its corresponding standard numerical truth test can be added while keeping the branch open. Induct on the formula. Atoms and connectives use cuts and numerical conflicts. For $\exists i<d\,A(i)$ the positive direction uses a witness. In the negative direction use the bounded witness rule with bound $d$ to name a number that is a witnessing index whenever such an index exists numerically, using zero otherwise. Instantiate the negative existential with this name and use the induction hypothesis. This proves the reduction **on finite derivations**, and also admits each true universal closure of a bounded numerical formula.

The table at order $m$ uses $d=2^m$. A code $t<d^{d^2}$ stores $d^2$ digits with entries

$$
 F_{m,t}(a,b)=
 \left\lfloor t/d^{(a\bmod d)d+(b\bmod d)}\right\rfloor\bmod d.
$$

Let $R(x,m)$ assert that there is such a code satisfying the two defining equations on all residues and $F_{m,t}(1,i+1)\ne0$ for all $i<x$. This matrix is bounded. By Section 1 it holds exactly when $x<p_m$. The one-element table at $m=0$ is included, with code zero. See [Certificate](lean/Certificate.lean), [Bounded](lean/Bounded.lean), [Unprovable](lean/Unprovable.lean), and [LeastPeriod](lean/LeastPeriod.lean).

### 5.5 The contradiction

Suppose a finite proof of $U$ exists. Its ordinary soundness on the standard finite sorts, with the full power set at each step, gives actual unboundedness and hence the maps from Section 1. Translate the proof to the auxiliary calculus with target $\forall x\exists m\,R(x,m)$, using a single numerical atom for $R$. Indeed, on an open branch denying the single-atom version, name a counterexample $x$, use the original proved formula to obtain $m$, and reduce its bounded matrix to the conflicting atom.

Given any context satisfying $\operatorname{Sat}$ and available $x$, the translated proof allows an available witness $m$ with $R(x,m)$. Classification eliminates the negative sign of a proved sentence. Instantiate the positive universal sign at $x$ and eliminate the existential sign. First obtain $y\ge2^x$ by Section 5.3 and apply this procedure to $y$. Then $p_m>y$ implies $1*_m2^x\ne0$, hence $j(x)<m$. Forgetting $y$ gives $\operatorname{Grow}(j)$. Twice applying (17) gives $\operatorname{Grow}(f)$ for $f=D(D(j))$, since $j$ is increasing and inflationary.

For any $n$ take $H=n+2$ and $\delta=1+H2^H$. With these fixed choose $x$ so large that $H+(x+1+n)\delta\le x^2$. Put $C(z)\iff f(x)<z$ and take the path from $L^{x+1}B$ to $L^{x+1+n}B$. The input $x$ is available by $e(x)\le(L^xB)_h<(L^{x+1}B)_0$. Each of the $x$ applications of $D(j)$ starting at $x$ runs $j$ at least $x$ times. Thus

$$
 (L^{x+1+n}B)_H=j^{\circ(H+(x+1+n)\delta)}(0)
 \le j^{\circ x^2}(x)\le f(x).
 \tag{18}
$$

There is no answer at the end. Varying $n$ therefore establishes $\operatorname{Sat}$ for the single rank-zero type

$$
 \Delta_f(x)\equiv\forall z\,(f(x)<z\to C(z)).
$$

This predicate ignores the column and is invariant under transport. Retain it while applying $\operatorname{Grow}(f)$ to $x$. An available $y\ge f(x)$ at the initial column $T$ gives $f(x)\le y\le e(y)<T_0$. The retained type immediately supplies $C(T_0)$, contradicting absence of a final answer. It is essential that the type is fixed even though the choice of $x$ may depend on the path length. See [Diagonal](lean/Diagonal.lean), [Obstruction](lean/Obstruction.lean) and [FiniteSystem](lean/FiniteSystem.lean).

## 6. A model with a common positive period

Start with the branch asserting $\neg U$, open in the auxiliary extensional calculus by Section 5. Complete the ordinary language in stages. Cut on a formula and choose a side preserving openness. When a positive existential is chosen, add a fresh variable witnessing it. Enumerating with increasing finite bounds on syntax and sort indices ensures that each formula with finitely many named parameters is eventually handled. Renaming preserves refutations. Consequently every finite collection of eventually accepted assertions is open at a common stage.

Take equivalence classes of named variables under eventual numerical or extensional equality. Interpret arithmetic by names for term values, and membership by eventual acceptance of the membership formula. Extensionality and substitution make these definitions independent of representatives. Any finite assignment can be named at a common stage. Induction on formulas proves that truth under that assignment is eventual acceptance, using the witnesses for the existential step. The comprehension rule gives all required sets. The induction rule rules out a set of numbers containing zero and closed under successor but missing some number. Comprehension then gives induction for all formulas. Arithmetic and extensionality hold by construction.

Suppose a universally true bounded matrix failed at an assignment in this model. Name the assignment at a common stage. By the truth lemma the negative instance is on an open branch. The reduction in Section 5.4 adds an atom false at every standard assignment, a contradiction. Hence the same model satisfies all the true $\Pi^0_1$ sentences. This transfer applies to the indicated universal closures, with no transfer principle for unbounded numerical existential quantifiers.

Existence of a table code at every order is such a sentence, since the existential quantifier is bounded by $d^{d^2}$. The range of entries and uniqueness of the operation are also universally true bounded statements. Now let $x$ witness failure of $U$ in the model. Every table has a first-row zero in the first $x$ positive positions. In the standard tables this condition forces the least period $2^k$ to be at most $x$, hence to divide $2^x$. Express the consequence as the universal closure, over $m,t,x,b$, of the implication from the table tests and the bounded zero test to

$$
 F_{m,t}(1,2^x+b)=F_{m,t}(1,b).
$$

This statement transfers, so $P=2^x$ is a common positive period in the model. Conversely a positive common period precludes $U$ by taking $b=0$. If standard unboundedness holds, for each fixed standard numeral $r$ a fixed standard order passes $R(r,m)$. Each such bounded fact transfers, excluding $r$ as a common period.

The formal construction runs through [stages](lean/Stages.lean), [the complete diagram](lean/Diagram.lean), [the quotient](lean/Limit.lean), [the truth lemma](lean/Truth.lean) and [the model axioms](lean/Countermodel.lean). The stronger claims are in [PiOne](lean/PiOne.lean), [CommonShift](lean/CommonShift.lean) and [StandardCuts](lean/StandardCuts.lean). [Soundness](lean/Soundness.lean) and [Main](lean/Main.lean) finish the syntactic theorem with all true $\Pi^0_1$ axioms available. No proof-theoretic ordinal comparison or elementary embedding hypothesis is used.
