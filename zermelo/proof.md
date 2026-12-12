# Zermelo set theory cannot prove unboundedness of first-row periods · [中文](proof.zh-CN.md)

[Guide and verification](README.md) · [Lean theorems](lean/ZConclusion.lean) · [Implementation notes](#10-the-lean-version)

Let $A_m$ be the ordinary binary Laver table of size $2^m$, with zero denoting the final element. Write $p_m$ for the least positive period of row 1. The arithmetic sentence in question is

$$
 U\equiv\forall x\,\exists m\;(p_m>x).
$$

Take $Z$ to consist of Extensionality, Empty Set, Pairing, Union, Infinity, Power Set, Foundation, and Separation for arbitrary formulas with parameters. No Choice or Replacement is required. Write $\mathrm{Th}_{\Pi^0_1}(\mathbb N)$ for the true universal closures of bounded arithmetic formulas, allowing exponentiation.

**Theorem.** In the metatheory ZFC,

$$
 \boxed{Z+\mathrm{Th}_{\Pi^0_1}(\mathbb N)\nvdash U.}
$$

In fact there is a model of the indicated theory in which a single $P>0$ satisfies $1*_m(P+b)=1*_m b$ at all orders $m$ and arguments $b$. The natural numbers of this model need not be standard.

We use the column lemmas of [the finite-order proof, §1](../finite-order/proof.md). There each input level cost five additional prefix positions. Two tests on a marked prefix now let us certify lower-level inputs by reading just three positions. A separate condition at rank 10 is carried by the common upper level. Quantifiers can therefore range over all levels at once. Internally well-founded graphs then supply the sets.

## 1. Tables and columns

If $U$ fails in the standard natural numbers, take $V_{\omega+\omega}$. This satisfies $Z$ with standard arithmetic. The factorial of a bound on the periods is a common positive period. In the remainder assume standard unboundedness.

### 1.1 Algebraic input

The successor rule $a*_m1=a+1\bmod 2^m$ and left self-distributivity determine the operation uniquely. Row periods are powers of two, the first positive zero in row 1 is its least positive period, and projection to a lower order preserves the operation. Define

$$
 j(x)=\min\{m:1*_m2^x\ne0\}-1.
$$

There is a monoid $E$ of strictly increasing maps on $\mathbb N$ containing $j$, with $j(0)>0$. Composition $JK$ applies $K$ first. Write $\mathrm{Fix}(J,c)$ when $J$ fixes every point below $c$. For $J,K\in E$ there is $J*K\in E$ with

$$
 (J*K)J=JK,\qquad
 \mathrm{Fix}(K,c)\Longrightarrow \mathrm{Fix}(J*K,Jc).
 \tag{1}
$$

These are the results of [§1.1 of the finite-order proof](../finite-order/proof.md). In brief, the compatible rows $a$ used here act at $x$ by the eventual 2-adic valuation of $a_m*_m2^x$. Periods stay unchanged or double at each step. Identity, the generator, composition and application are obtained from the rows $0,1,a*(b+1)-1,a*b$. The valuation of a row index describes a fixed initial segment. See [Dougherty and Jech](https://arxiv.org/abs/math/9209202), [Rows](../finite-order/lean/Rows.lean) and [FiniteSystem](../finite-order/lean/FiniteSystem.lean). No large-cardinal hypothesis is used.

### 1.2 Edges and numerical support

A column of height $H$ is $T_0<\cdots<T_H$. Write $S\to T$ if $S_H<T_0$ and for each $1\le r\le H$ there is $P\in E$ with

$$
 \mathrm{Fix}(P,S_0),\qquad PS_i=T_i\quad(i<r),\qquad PT_{r-1}\le T_r.
 \tag{2}
$$

One can truncate both columns. Applying $J$ to both preserves the edge by $J*P$. If $S\to T\to V$, take witnesses $P,Q$ for the same $r$. Then $Q*P$ gives the composite edge, since $Q$ fixes $S$ and

$$
 (Q*P)V_{r-1}=QPT_{r-1}\le QT_r<QV_{r-1}\le V_r.
$$

Set $a_i=j^{\circ i}(0)$, $B_i=a_i$ for $i\le H$. We use the chain

$$
 B\to LB\to L^2B\to\cdots,\qquad
 (L^tB)_H=j^{\circ(H+t\delta)}(0),\qquad
 \delta=1+H2^H.
 \tag{3}
$$

Indeed $R_i=(j^{\circ i})*j$ fixes points below $a_i$ and takes $a_k$ to $a_{k+1}$ for $k\ge i$. Put $u_0=H+1$, $u_r=\sum_{i<r}u_i-1$ for $1\le r\le H$, $P_r=R_0^{u_0}\cdots R_{r-1}^{u_{r-1}}$ and $L=P_{H+1}$. The maps $P_r$ agree with $L$ on the first $r$ entries of $B$ and $P_r(LB)_{r-1}=(LB)_r$. Also $(LB)_0=a_{H+1}$ and the sum of the exponents is $\delta$.

Fix $H\ge11$. From now on the actions are in the submonoid $M$ fixing $[0,B_H]$ pointwise. This is closed under (1). A column $T$ is **usable** if $B\to T$. Actions in $M$ preserve usability. Witnesses in (2) between usable columns belong to $M$.

Let $h=H-1$. Define $e(n)$ to be the smallest possible last coordinate after $n$ edges of height $h$ from $B|_h$, the truncation ending at $B_h$. This is strictly increasing, and $n\le e(n)\le(L^nB)_h$. The support of the number $n$ is $e(n)$. When $e(n)<T_0$, apply the witness for $r=H$ on $B\to T$ to a minimizing chain. This gives

$$
 T|_h=Y^0\to\cdots\to Y^n,\qquad Y^n_h<T_H,\qquad e(n+1)<T_H.
 \tag{4}
$$

For the last inequality prepend $B|_h\to T|_h$. Only induction on numbers will require these shorter columns.

## 2. The auxiliary language and finite deductions

Use a countable first-order language with three sorts.

* Numbers have zero, successor, addition, multiplication, exponentiation, quotient, remainder, truncated subtraction and order. Represent operations by their graphs. We may also designate countably many standard numerical predicates.
* Cells form a strict partial order with a bottom cell $0_I$ and common strict upper bounds.
* A label $x$ belongs to a cell $c(x)$. Bottom labels copy the numbers via $\mathrm{Num}(x,n)$. The primitive relation $P(X,x)$ means that $x$ belongs to $X$. It can hold only if $c(x)<c(X)$.

Initially only numbers and cells have equality. Occurrences of $c(x)$ are confined to cell atoms. We seek induction on numbers for the entire language, and for every formula $\varphi$ the following comprehension axiom, with arbitrary quantifiers and parameters.

$$
 \forall p\,\forall c\ne0_I\ \exists X\
 [c(X)=c\land
 \forall x\,(c(x)<c\to(P(X,x)\leftrightarrow\varphi(p,x)))].
 \tag{5}
$$

### 2.1 Types and commands

Fix an upward closed answer predicate $C(z)$. Each raw parameter $p$ has a support $s_p$ with $s_{Jp}\le Js_p$. An action fixing $[0,s_p]$ fixes $p$. The parameter is available at $T$ if $s_p<T_0$. Its **qualification** consists of further conditions specified below.

A type $A(p;t)$ of rank $r$ reads an increasing tuple $t_0,\ldots,t_r$. It is upward closed in its last coordinate and covariant, meaning $A(p;t)\Rightarrow A(Jp;Jt)$. Types are defined even on unqualified parameters.

A **command** is written $[A_1,\ldots,A_l]$ or $[x;A_1,\ldots,A_l]$. In the second case include qualification, or the specified input conditions, among the premises. Its rank $r$ is two more than the largest premise rank, taking the maximum of an empty list to be zero. For every $J\in M$ and, in the binding case, every $x$ with $s_x<Jt_0$, the command requires

$$
 \bigwedge_i A_i(Jp,x;Jt)\ \Longrightarrow\ C(Jt_r).
$$

Omit $x$ in the unbound case. Composition gives covariance, and $C$ gives upward closure. Write $KA=[A]$.

### 2.2 Uniform cost

Write $\Gamma\vdash_C\bullet$ when there are fixed $m,H_0$ such that for every $H\ge H_0$, every $C$ and every usable chain of $m$ edges, availability of the parameters and truth of $\Gamma$ at the first column imply an answer at the highest coordinate of the last. Write $\Gamma\vdash_C A$ for the same assertion with $A$ at the last column. Include any needed qualifications explicitly. The bounds may depend on the fixed deduction and ranks.

**Transfer.** All types with available parameters pass from $S$ to $T$ along $S\to T$, even if the last coordinate at the source has first been enlarged to $z<T_0$. At rank zero use upward closure. At rank $r>0$ use the witness in (2). It fixes the parameters, matches the first $r$ positions, and $Pz<PT_0\le T_r$. Thus deductions can be combined or extended.

**Application.** A command and its premises at the same column give an answer by taking the identity, with any required available input.

**Abstraction.** If $\Gamma,\Delta(x)\vdash_C\bullet$ in $m$ edges and $x$ does not occur freely in $\Gamma$, then $\Gamma\vdash_C[x;\Delta(x)]$ in $m+1$ edges. Include the input conditions in $\Delta$. The unbound case is identical. To test the command of rank $r$ at $T^{m+1}$, take $P$ from (2) for $T^0\to T^{m+1}$. For an arbitrary $J$ and new input use

$$
 JPT^0\to\cdots\to JPT^m.
$$

The old parameters were fixed by $P$, and the first column agrees with $JT^{m+1}$ below position $r$. Hence the new input is available and all new premises agree. The old ones hold by covariance. The original deduction yields $C(JPT^m_H)$ with $JPT^m_H<JPT^{m+1}_0\le JT^{m+1}_r$. There is no restriction on the ranks of the old premises relative to the command.

## 3. Cells and raw labels

### 3.1 Finite predecessor sets

The bottom cell is fixed and has support zero. A positive cell $c$ consists of a finite predecessor set $\mathcal D_c$ and a marker $A^c=(a_c=A^c_0<\cdots<A^c_9)$. The predecessor set contains the bottom cell and is closed under predecessors. Require $a_c>B_H$ and $A^b_9<a_c$ for every positive predecessor $b$. Construct all these objects by recursion on depth. Set $b<c$ iff $b\in\mathcal D_c$.

Act on the entire structure componentwise. This preserves and reflects equality and strict order. A positive cell has support $A^c_9$. An action fixing all points below $a_c$ fixes the predecessor set pointwise, though it may move $c$.

The bottom cell is always qualified. The qualification $E_c(t)$ of a positive cell requires, for its own marker $A$ and all positive predecessor markers, that $A_9<t_0$ and that there be some $Q\in M$ with

$$
 \mathrm{Fix}(Q,A_0),\qquad QA_i=t_i\quad(0\le i\le9),\qquad Qt_9\le t_{10}.
 \tag{6}
$$

This has rank 10 and is covariant by (1). Every predecessor is then qualified. Given finitely many available qualified cells at $T$, take all of them and their predecessors together with the bottom as the new predecessor set, and mark the new cell by $T_0,\ldots,T_9$. One edge later it qualifies by transfer and (2) at $r=10$.

### 3.2 Readings and the preorder

Numbers and bottom labels for $n$ have support $e(n)$, trivial action, and equality as their preorder $\preceq$. As containers, bottom labels read false positively and true negatively.

At a positive cell $c$, a raw label $X$ has support $s_X\ge A^c_9$ and two Boolean readings

$$
 X^\pm(J,y;t_0,t_1,t_2,t_3),\qquad J\in M,\qquad c(y)<Jc.
$$

We suppress the identity action. Outside the indicated domain take the constant false and true readings. The label $hX$ has cell $hc$, support $hs_X$ and at $J$ uses the old readings at $Jh$. At a fixed cell write $X\preceq X'$ when at every future action, input and tuple each reading of $X$ implies the corresponding reading of $X'$. Supports are not compared. Joint action preserves this preorder.

Require the following for each image $F=JX$, with $b=c(F)$.

* An action fixing $[0,s_F]$ fixes the entire label including future readings.
* Both readings are upward closed in the last coordinate and monotone in the input preorder.
* $F^\pm(y;t)$ implies $(hF)^\pm(hy;ht)$.
* If $\mathrm{Fix}(h,a_b)$, then $(hF)^\pm(y;t)$ implies $F^\pm(y;t)$.

Call the last rule **rollback**. The two containers have the same predecessor set even when their cells differ. The definitions are by depth since all inputs have smaller depth and action preserves depth. They are closed under shifting. The raw domains are sets in the metatheory.

In particular if $h$ fixes points below $a_c$, then the readings of $JhX$ imply those of $JX$ by applying rollback to $J*h$. If $h$ also fixes $c$, this gives

$$
                         hX\preceq X.
 \tag{7}
$$

This holds for bottom labels as well. We use (7) for formulas only when the whole input cell is fixed.

## 4. Qualification at three positions

Write $P^\pm(X,y)$ for the rank-3 readings. Define a low-rank qualification $H_c(X)$ recursively, starting with no conditions at the bottom. Write $[y<c;\ldots]$ for a command binding a label with $c(y)<c$ and $H_{c(y)}(y)$. Crucially, this command does not add $E_{c(y)}$.

Define

$$
 \begin{aligned}
 L_c(X)&=[y<c;P^+(X,y),P^-(X,y)],\\
 R_c(X)&=[y<c;KP^+(X,y),KP^-(X,y)].
 \end{aligned}
 \tag{8}
$$

With the low qualification of rank at most 2, these have ranks 5 and 7. Take $D_1(X)=K L_c(X)$ and $D_2(X)=R_c(X)$. Both have rank 7 and their refusals have rank 9. The two tests have the **same variance** in the following sense.

$$
 \mathrm{Fix}(h,a_c)\quad\Longrightarrow\quad D_i(hX;t)\Rightarrow D_i(X;t).
 \tag{9}
$$

Indeed $Jhc$ and $Jc$ have exactly the same predecessors. Thus the range, support test and low qualification of the input are identical in both commands. The readings pass from $JhX$ to $JX$. In $D_1$ the direction reverses in $L$ and again in $K$. In $D_2$ it reverses in each $K$ and again in $R$. This works even when $hc\ne c$ because the commands do not query the container's own marker.

For $i=1,2$ define rank-zero types

$$
 S_i(X;z)\quad\Longleftrightarrow\quad
 \exists W\in M\,[\mathrm{Fix}(W,a_c)\land WA^c_9<z\land D_i(X;WA^c)].
 \tag{10}
$$

Only the marker moves in the last test. Under a joint action $J$, use $J*W$ as the new witness. Now set

$$
 H_c(X)=\{KS_1(X),S_2(X)\}.
 \tag{11}
$$

The ranks stay at 2 and 0. Each step uses only lower-depth qualifications. For ordinary quantifiers the full qualification is $G(X)=\{E_{c(X)},H_{c(X)}(X)\}$. Numbers need no further qualification.

### 4.1 Storing and retrieving the tests

Suppose $X$ is available at $T$, $c=c(X)>0_I$ and $E_c(T)$ holds. Let $A=A^c$ and take $Q$ from (6). We do not yet require $H_c(X)$.

**Storage.** If $D_i(X;T)$, then $S_i(X;V_0)$ at every $T\to V$, using $W=Q$.

**Retrieval.** Suppose $S_i(X;T_0)$ and $KD_i(X;T)$. Take $W$ in (10). Covariance followed by (9) gives

$$
 D_i(QX;QWA)\Longrightarrow D_i(X;QWA).
$$

Set $I=Q*W$. It fixes all points below $Qa_c=T_0$, hence $IX=X$. Also $IT_j=QWA_j$ through position 9. Test $KD_i$ at $I$ to get $C(IT_9)$ with

$$
 IT_9=QWA_9<QT_0\le QT_9\le T_{10}.
$$

We needed no cell qualification or usable full column at the intermediate tuple $QWA$.

### 4.2 What qualification gives

With $G(X)$ and a qualified available $y$, the following pairs close in a uniformly bounded number of edges.

$$
 P^+(X,y),P^-(X,y)\qquad\text{and}\qquad KP^+(X,y),KP^-(X,y).
 \tag{12}
$$

Outside the domain this follows from the constant readings. Inside it, if both readings hold at $T$, we have $K L_c(X;T)$. In fact at any $J$ we can apply $L$ to $Jy$ and the transported readings, paying at most $JT_5$. Store this first test and apply the transferred $KS_1$. If both refusals hold, apply $R$ in the same way to obtain $KD_2$ and use retrieval with $S_2$.

Conversely $E_c,L_c(X),R_c(X)$ give $H_c(X)$ in uniformly many edges. Store $R$ to get $S_2$. The command $L$ implies $K(KL)$ by application. Retrieval now closes an additional $S_1$, so abstraction gives $KS_1$. The higher-rank $E_c$ is an old premise in that abstraction.

### 4.3 Formulas of either sign

All other atoms use ordinary truth and falsity at rank zero, preserved by joint action. Use negation normal form with dual $\bar A$. Set

$$
 \begin{aligned}
 V(A\land B)&=K[V(A),V(B)],& V(A\lor B)&=[KV(A),KV(B)],\\
 V(\forall x A)&=[x;K V(A)],& V(\exists x A)&=K[x;V(A)].
 \end{aligned}
 \tag{13}
$$

Write $V^+(A)=V(A)$ and $V^-(A)=V(\bar A)$. Both are monotone in the preorder on free labels, with their cells fixed. This uses monotonicity of the two readings in both inputs, two reversals at each connective, and independence of new variables' qualifications from the label being compared.

For available qualified free parameters, put $D^\pm=V^\pm(A)$. We have

$$
 D^+,D^-\vdash_C\bullet,\qquad KD^+,KD^-\vdash_C\bullet.
 \tag{14}
$$

For atoms use (12) or ordinary truth. If both branches of a split on a subformula close, abstraction gives the two refusals, which close by induction. This justifies case distinctions on subformulas.

* For $K[a,b]$ and $[Ka',Kb']$, where primes denote the opposite signs, accept $a,b$. By induction and abstraction get $Ka',Kb'$ and apply the second command. Abstract over $a,b$ to contradict the first. If both compound types are refused, split on the subformulas. Having $a,b$ yields $K[a,b]$, and having $a'$ or $b'$ yields $[Ka',Kb']$.
* For $[x;Ka(x)]$ and $K[x;a'(x)]$, accept a qualified $x,a'(x)$. Induction gives $Ka(x)$ by abstraction, so the first command applies. Abstract to contradict the second. If both are refused, to establish $[x;Ka(x)]$ accept a qualified $x,Ka(x)$. The option $a'(x)$ would give $K[x;a'(x)]$. Abstract this to obtain $Ka'(x)$ and use induction.

Interchange signs for the other cases. In particular, for any fixed formula and sign, qualified available $p,x,y$ satisfy

$$
 y\preceq x,\qquad D^\sigma(p,x),\qquad KD^\sigma(p,y)
             \ \vdash_C\ \bullet.
 \tag{15}
$$

By the first part of (14) abstract to obtain $KD^{-\sigma}(p,x)$. Monotonicity gives $KD^{-\sigma}(p,y)$, and the second part of (14) finishes. The preorder is a side condition on this deduction. Take one bound $N$ for both signs.

## 5. Comprehension at a specified cell

Fix $c>0_I$ and $A(p,x)$, including $c$ among the parameters. Let $D^\sigma=V^\sigma(A)$ and take $N$ as in (15). Choose $d\ge10$ large enough for all qualifications, the two signs and their refusals and the fixed types in that argument. Use a sufficiently large height $H>d$. The constants depend only on the formula.

### 5.1 The new label

At a usable $O$ with available qualified parameters, form $Z=Z(O,p)$ at $c$ with support $O_d$. For $c(x)<c$ the reading $P^\sigma(Z,x;t)$ requires a $W\in M$ and a usable chain $S^0\to\cdots\to S^N$ satisfying

$$
 \begin{gathered}
 \mathrm{Fix}(W,a_c),\\
 S^0_j=WO_j\quad(j\le d),\qquad S^0_j=t_j\quad(j\le2),\\
 S^N_H<t_3,\qquad D^\sigma(Wp,x;S^0).
 \end{gathered}
 \tag{16}
$$

Use the usual constants outside the domain and the same definition at $JO,Jp$ for future readings. The witness may move the old parameters but leaves the input unchanged in the formula. There is no qualification test on $x$ in (16).

Actions fixing the support fix the required prefix and parameters. Input monotonicity follows from (13), and upward closure is immediate. Under $h$ transport the chain and take $h*W$. For rollback under $\mathrm{Fix}(h,a_c)$, a witness $W$ for $Z(hO,hp)$ fixes all points below $ha_c$. Then $Wh$ is allowed for $Z(O,p)$, with the same chain. These checks apply at every image.

### 5.2 Comparison commands

Take a chain

$$
 O\to T=T^0\to\cdots\to T^N\to V\to F.
$$

Prove the following commands at $T$ with answer coordinate relaxed to $V_H$, then transfer to $F$ for the ordinary commands.

$$
 \begin{aligned}
 &[x<c;D^\sigma(p,x),KP^\sigma(Z,x)],\\
 &[x<c;P^\sigma(Z,x),KD^\sigma(p,x)].
 \end{aligned}
 \tag{17}
$$

Increase the minimum $H$ to cover these ranks. To test any joint action, first apply it to the whole chain and old parameters and keep the notation. The new input satisfies $s_x<T_0$, $c(x)<c$ and $H_{c(x)}(x)$. Transfer of $E_c$ supplies its remaining qualification. Take $Q$ for $O\to T$ at $r=d+1$. Thus

$$
 QO_j=T_j\ (j\le d),\qquad QT_3\le QT_d\le T_{d+1},\qquad Qp=p.
 \tag{18}
$$

**Writing.** Given $D^\sigma(p,x;T)$, take $h$ for $T\to V$ at $r=3$. It fixes $p,x$, matches the first three coordinates, and $hT^N_H<hV_0\le V_3$. In (16) use $W=hQ$ and the chain $hT^0\to\cdots\to hT^N$. Since $a_c<O_0$, the fixed segment is sufficient. Apply the transferred refusal to the reading at $V$.

**Reading.** Given $P^\sigma(Z,x;T)$ and $KD^\sigma(p,x;T)$, take a witness in (16). Put $I=Q*W$, $R=Q*Q$ and $Y^i=QS^i$. Then

$$
 \begin{aligned}
 Y^0_j&=QWO_j=I QO_j=IT_j &&(j\le d),\\
 Y^0_j&=QT_j=R QO_j=RT_j &&(j\le2).
 \end{aligned}
 \tag{19}
$$

The two equalities serve different purposes.

1. The first transfers the qualifications of $p,x$ and the refusal to $Ip,Ix$ at $Y^0$. Their supports fit.
2. Since $I$ fixes everything below $Qa_c=a_c$, the whole predecessor cell $c(x)$ stays fixed. Thus the rank-10 condition for $Ix$ also gives that of $x$.
3. The second equality transfers the low qualification of $x$ itself, since $R$ fixes everything below $QO_0=T_0$. The support $s_x<T_0\le Y^0_0$ fits as well.

Transport the formula in (16) by $Q$ to get $D^\sigma(QWp,Qx;Y^0)$. Here $QWp=IQp=Ip$. Both $Q$ and $I$ fix the whole input cell, so $Qx\preceq x$ and $Ix\preceq x$. Monotonicity gives $D^\sigma(Ip,x;Y^0)$. Apply (15) with $y=Ix$ on the chain of $Y^i$. The cost is bounded by

$$
 Y^N_H=QS^N_H<QT_3\le T_{d+1}<V_H.
 \tag{20}
$$

Without the fixed segment in (16), the second item in this argument would fail.

### 5.3 Qualification and exactness

Use (17) before requiring the new label to qualify. Keep $E_c$, the old qualifications and the cell of $Z$. An input $x<c$ with its low qualification now has $G(x)$.

* Given both readings, adding $D^+$ yields $KD^-$ by (14) and abstraction. Close with the second command for the minus sign. Abstract to get $KD^+$ and close with the second command for the plus sign. Abstract over the input to get $L_c(Z)$.
* Given both refusals of readings, the first commands and abstraction give both refusals of the formula. Use (14) and abstract over the input to get $R_c(Z)$.

Section 4.2 now supplies $H_c(Z)$. We can add $Z$ and (17) in uniformly many edges while retaining all old premises. For every qualified input, $P^\sigma(Z,x)$ conflicts with the opposite sign of the formula, by (14) and (17). This suffices for (5). In particular (15) was proved before using comprehension. The formula may quantify over all labels, including those at and above the new cell.

## 6. Open conditions and the model

### 6.1 Choices and names

A finite collection of names and types $\Gamma$, including the full qualifications of the names, is **open** if for every $n$ there exist a height $H\ge\max(n,11)$, a predicate $C$, a usable chain of $n$ edges and an available assignment satisfying $\Gamma$ at its first column, with no answer by the top of its last column. Include the highest type rank in the height requirement. The data may vary with $n$.

Failure of openness gives a uniform finite bound for closure. Conversely, any such bound precludes openness. Any fixed number of initial edges can be spent on deductions by starting with a longer chain.

1. One can add at least one of $A,KA$ preserving openness. If $A$ closes uniformly, abstract to obtain $KA$.
2. Given $K[x;A(x)]$, introduce an available qualified input and $A(x)$. Otherwise abstraction would give a contradiction. Likewise $K[A,B]$ allows adding both $A,B$.
3. For a formula exactly one sign can be retained at a time. If neither can be added, abstraction yields the two refusals, contradicting (14).
4. Given $[x;KA(x)]$, add $A(y)$ for any qualified named input, since $KA(y)$ would close immediately.

Zero, the bottom cell, copies of numbers in that cell, their inverse images, and cells of labels can be named directly. The successor of a named number is available after one edge by (4). Section 3.1 supplies a common strict upper cell and §5 supplies comprehension at a named positive cell. The bottom case can be decided first. Finally, for a standard relation $B(\vec x,z,y)$ with some $y\le z$ for each $\vec x,z$, add a name for such a witness and the true numerical condition by choosing separately on each chain. Its support is bounded by $e(z)$. We use only countably many such requirements.

### 6.2 Induction

For a fixed formula $\varphi(p,i)$ put $A_i=V^+(\varphi(p,i))$. Evaluate $A_{i+1}$ by changing the assigned number to $i+1$. This type need not carry an extra support requirement. Let

$$
 \ell=\operatorname{rk}(A_i)+2,\qquad D=[i;A_i,KA_{i+1}].
$$

If $A_0,D,KA_n$ hold at $T$ with $n$ available, then $C(T_H)$. Take $h\ge\ell+2$ and use (4). At $Y^a$, let $i=n-a-1$. From $D,KA_{i+1}$ obtain $KA_i$ with coordinate $\ell$ enlarged to $\ell+2$. Indeed at any joint action $J$ the input $i$ remains available. Given $A_i$, use the transported $KA_{i+1}$ to apply $D$, with answer at $JY^a_{\ell+2}$. Transfer gives ordinary $KA_i$ at $Y^{a+1}$. Carry $A_0,D$ throughout. End with $KA_0,A_0$, answering before $T_H$. At $n=0$ apply immediately.

### 6.3 Initial condition

Write $\mathcal D(g)(x)=g^{\circ x}(x)$, $g_1=\mathcal D(j)$ and $f=\mathcal D(g_1)$. Begin with a number name $b$ and a rank-zero condition independent of column coordinates,

$$
 \Delta_f(b)\quad\Longleftrightarrow\quad \forall z\,(f(b)<z\to C(z)).
 \tag{21}
$$

For any required length $n$, fix $H$ first, then take $b$ large enough that $H+(b+1+n)\delta\le b^2$. Set $C(z)$ to $f(b)<z$ and take the chain $L^{b+1}B,\ldots,L^{b+1+n}B$. The support of $b$ fits, and

$$
 (L^{b+1+n}B)_H=j^{\circ(H+(b+1+n)\delta)}(0)
     \le j^{\circ b^2}(b)\le f(b).
$$

Each of the $b$ iterations of $g_1$ uses at least $b$ iterations of $j$. This proves openness. No open extension can have a named $y$ satisfying the numerical predicate $f(b)\le y$, since $y\le e(y)<T_0$ would already give an answer.

### 6.4 The limit

Extend (21) by a countable sequence of open conditions, retaining all names and premises. Schedule every requirement on every finite tuple of names fairly. Decide the sign of each formula instance, supply existential witnesses, and impose all naming requirements including comprehension and bounded numerical choices. For each induction instance decide to include $D$ from §6.2 if possible. Otherwise add a qualified $i,A_i,KA_{i+1}$ and name $i+1$. Abstraction ensures one alternative is possible.

Take numbers and cells modulo decided equality, initially retaining all label names. Every finite diagram of selected numerical and cell atoms must have a standard raw assignment. This yields equality and substitution for these sorts, well-defined cells and bottom copies, and substitution of corresponding bottom labels. Give $P$ the truth value of its chosen sign, using (12).

**Truth lemma.** A formula is true in the resulting structure iff its positive sign is chosen. The atomic step is by construction. Positive conjunction allows both premises, and a negative conjunction clashes with both positives by their refusals of the opposite signs. Positive existence gives a name, and negative existence excludes every named instance. Duality covers the remaining connectives. Every contradiction uses finitely many premises present at one open stage.

A later input and the earlier commands (17) eventually occur together. Thus comprehension holds for all inputs. Section 3.1 gives common strict upper bounds. For induction, a true base and all true steps rule out the second option in the requirement for $D$. A counterexample at a named $n$ would then supply $KA_n$ by (14), contradicting §6.2.

Finally identify labels by

$$
 x\simeq y\iff c(x)=c(y)\land
 \forall n\,(\mathrm{Num}(x,n)\leftrightarrow\mathrm{Num}(y,n))
 \land\forall a\,(P(a,x)\leftrightarrow P(a,y)).
 \tag{22}
$$

This permits substitution as containers too. Given $t$, choose $d>c(x)=c(y)$ and use comprehension at $d$ to name $a$ for the predicate $P(z,t)$. Then $P(x,t)\leftrightarrow P(a,x)\leftrightarrow P(a,y)\leftrightarrow P(y,t)$. Every formula with label equality translates back using (22), preserving comprehension and induction. Bottom labels and numbers now correspond bijectively.

## 7. Arithmetic and periods

### 7.1 Bounded truth

Every finite collection of selected numerical literals has a standard solution. Therefore true universal quantifier-free properties hold and numerical graphs are single-valued. Zero, successor and order obey their elementary laws. Bounded choice gives each nonzero number a predecessor.

Prove totality of addition, multiplication and exponentiation by induction in that order. For example, $\exists u\,(x\cdot i=u)$ holds at zero. Given $x\cdot i=u$, take $v=u+x$. A true universal condition gives $x\cdot(i+1)=v$. Addition uses successor and exponentiation uses multiplication. Quotient, remainder and truncated subtraction have witnesses bounded by the dividend or minuend, with quotient zero and remainder the dividend at divisor zero.

For each bounded arithmetic formula $\theta(\vec x)$ take its standard truth predicate $B_\theta$ as an additional numerical atom. Prove agreement with $\theta$ in the model by induction on the formula. Atoms and connectives use totality and true universal properties. For $\theta=\exists i<t\,\psi$, an instance implies $B_\theta$ by a universal property. Conversely, name $z=t$ and use bounded choice to add $i\le z$ with

$$
 (z=t\land B_\theta(\vec x))\Longrightarrow(i<z\land B_\psi(i,\vec x)).
$$

This choice always exists in standard arithmetic, using zero when no witness is required. Include the condition as a numerical atom with its true universal implications. This proves $\mathrm{Th}_{\Pi^0_1}(\mathbb N)$.

For $d=2^m$, use $d^2$ base-$d$ digits of $t<d^{d^2}$ to code the operation

$$
 F_{m,t}(a,b)=
 \left\lfloor t/d^{(a\bmod d)d+(b\bmod d)}\right\rfloor\bmod d.
$$

Let $B(x,m)$ mean that such a code passes the successor and left-distributivity tests everywhere and $F_{m,t}(1,i+1)\ne0$ for all $i<x$. Use $t=0$ at $d=1$. This bounded formula expresses $p_m>x$ in the standard model. Our sentence is $\forall x\exists m\,B(x,m)$. Existence of the codes and agreement of all valid codes on the operation are true universal bounded statements.

### 7.2 The diagonal in the model

For $g=j,g_1,f$ take numerical atoms $V_g(x,y)$ for $g(x)\le y$, and for $g=j,g_1$ take $W_g(i,x,y)$ for $g^{\circ i}(x)\le y$. We do not assume that the indicated bounds always exist in the new model. The following standard universal implications hold there by the finite atomic diagrams.

$$
 \begin{aligned}
 &B(2^x,m)\Longrightarrow V_j(x,m),\\
 &W_g(0,x,x),\\
 &W_g(i,x,y)\land V_g(y,z)\Longrightarrow W_g(i+1,x,z),\\
 &W_g(x,x,z)\Longrightarrow V_{\mathcal D(g)}(x,z).
 \end{aligned}
 \tag{23}
$$

The first line uses §1.1 and the third uses monotonicity. Name ordinary arithmetic terms first and use the atom for $B$ from §7.1.

If $U$ held, the first line would give $\forall x\exists y\,V_j(x,y)$. From $\forall y\exists z\,V_g(y,z)$, induction on $i$ gives $\exists y\,W_g(i,x,y)$. Put $i=x$ to obtain total bounds for $\mathcal D(g)$. Two applications give $\exists y\,V_f(b,y)$, contradicting §6.3.

Choose $x$ such that every order has a zero among the first $x$ positive entries in row 1. In standard tables this implies that the least period is a power of two at most $x$ and hence divides $2^x$. Thus validity of the code and that zero test imply

$$
 F_{m,t}(1,b+2^x)=F_{m,t}(1,b)
$$

by a true universal bounded sentence. Hence $2^x$ is a common positive period in the model. Under standard unboundedness this period exceeds every standard numeral, since each standard bound is excluded at a standard order by bounded truth.

## 8. From labels to sets

Work inside the first-order structure of §6. A domain is **small** if it lies inside some $B_c=\{x:c(x)<c\}$. Finitely many small domains fit inside one. Allow parameters in all definitions.

### 8.1 Relations and tuples

By (5) every definable subset of a small domain is represented exactly by the row of a label. In particular, for any fixed $c>0_I$, the labels at cell $c$ together supply rows for all definable subsets of $B_c$. Those labels themselves lie in a common small domain. A row can have multiple representatives.

Define $\mathrm{Pair}(x,y,p)$ by requiring a cell $d<c(p)$ with $x,y\in B_d$ such that the members of $p$ are exactly the labels $u$ at $d$ whose members form $\{x\}$ or $\{x,y\}$. For inputs from one small domain fix $d$ and $e>d$, taking $c(p)=e$. Comprehension supplies the inner rows and then $p$. Each code decodes uniquely since the intersection of the member sets of its members gives $\{x\}$ and the union gives $\{x,y\}$. If they agree then $x=y$. Neither unique codes nor least upper cells are needed.

Read a binary relation from $r$ by

$$
 E_r(x,y)\iff\exists p\,(\mathrm{Pair}(x,y,p)\land P(r,p)).
$$

For a definable relation on small domains, collect all codes at the fixed cell $e$ of pairs in the relation, using (5) at a higher cell. Uniqueness of decoding gives exactly the required relation. Iteration handles any fixed arity.

### 8.2 Internally well-founded graphs

Represent a rooted graph by $(A,r,a)$. Vertices are members of $A$, with root $a$ among them. Edges $uEv$ are read from $E_r$ on the vertex domain and run from child to parent. Require every nonempty row-coded subset of vertices to have an $E$-minimal vertex. This first-order condition is internal well-foundedness. By (5) every definable subset of vertices is eligible. One can reroot a graph at any vertex.

Two vertices are equivalent when some coded bisimulation contains the pair. A bisimulation matches each child of either vertex to a paired child of the other at every pair in the relation. Diagonals, inverses and relational compositions can all be coded, giving equivalence. Between two graphs the relation of all equivalent pairs is itself codable and a bisimulation. Hence equivalence of roots is equivalent to matching their children both ways up to equivalence. In the reverse direction add the root pair to this largest bisimulation.

Define $X\in^*Y$ when the root of $X$ is equivalent to a child of the root of $Y$. Passing to the quotient by root equivalence gives an extensional membership relation. Every fixed formula of set theory translates into a first-order formula on labels with quantifiers ranging over internally well-founded graphs. Thus (5) handles conditions with arbitrary set quantifiers.

### 8.3 Constructing sets

**Adding a layer.** Attach a small domain of fresh vertices with only old children by any definable rule, using higher cells to ensure disjointness. A nonempty subset meeting the old part has a minimal vertex there. Otherwise every vertex of the subset is minimal. Old vertices are equivalent to their originals. One may now add another root.

**Putting graphs side by side.** For $i=0,1$ attach the tag $\nu(i)$, the bottom copy of $i$, to each original vertex $u$ by taking all codes $\mathrm{Pair}(\nu(i),u,p)$ at a fixed common cell. In each component link all copies according to the original edges. Unique decoding separates the components and each copy is bisimilar to its original. Project a nonempty subset in a component it meets, take a minimal vertex in the projection, and take any of its copies in the subset. This requires just one witness.

An isolated root gives the empty set. For Pairing put two graphs side by side and attach a root collecting all copies of their roots. Union collects all grandchildren of a root. Separation collects the children satisfying the translated formula. These constructions use only small domains. For Foundation, when a root has children, take the vertices equivalent to some child of that root and choose a minimal one $v$. Its represented set belongs to the original set. A common element would give a child of $v$ in the chosen domain, a contradiction.

**Power Set.** Put the original vertices inside $B_c$ for some $c>0_I$. Add every label $u$ at cell $c$ as a fresh vertex, with children those original root children $x$ satisfying $P(u,x)$. These labels have a common upper cell. Add a root collecting all new vertices. Each new vertex represents a subset. Conversely, for any graph $Y$ representing a subset, apply (5) on $B_c$ to the property of being an original root child whose rerooted graph belongs to $Y$. The resulting $u$ at cell $c$ matches the children of $Y$ in both directions up to equivalence. This constructs the power set without choosing a graph for each subset.

### 8.4 Infinity and preservation of arithmetic

Link bottom number labels by the ordinary strict order and add a root collecting all of them. Induction with row parameters gives a least member of every nonempty coded subset of numbers, so the graph is internally well-founded. The graph $\widehat n$ rerooted at $n$ has exactly the children $\widehat k$ for $k<n$. Thus zero is empty and successor is von Neumann successor. If $\widehat i$ were equivalent to $\widehat j$ for $i<j$, take the least such $i$ by induction. The child $i$ of $j$ must be equivalent to some smaller child of $i$, a contradiction.

The top root represents an inductive set. Any inductive set represented by a graph contains every $\widehat n$ by induction with the graph as parameter. Thus the top root is exactly the interpreted $\omega$. Zero, order and successor agree. The usual arithmetic operations are definable by finite sequences or relations on $\omega$ using Pairing, Union, Power Set and Separation. Induction on their recursion equations gives agreement with the original arithmetic. Therefore §7 transfers.

The resulting structure satisfies $Z+\mathrm{Th}_{\Pi^0_1}(\mathbb N)+\neg U$ and has a common positive period. First-order soundness proves the theorem.

## 9. Scope

The cell in (5) is an internal variable and the quantifiers range over all cells and labels. The whole layer used in the power-set construction has a common small domain. To get Replacement, a separate argument would have to bound witnesses for all points of a small domain at once. Upper bounds for finitely many cells do not establish this. The theorem here concerns $Z$.

## 10. The Lean version

[Module guide](README.md) · [Final theorems](lean/ZConclusion.lean)

The formalization makes the following changes to the presentation.

**Cells.** Use finite lists of markers. A list $c$ is below $d$ when it is shorter, all its markers occur in $d$, and their last coordinates are below the start of the leading marker of $d$. The empty list is bottom. Joint action preserves and reflects the order. Concatenate two lists and prepend a new high marker for a strict upper bound. Recurse on length. The two tests in §4 use the leading marker. The others need the same availability condition. In (22) the code includes substitution in the other argument explicitly.

**Initial condition.** [ZSeed](lean/ZSeed.lean) uses the existing diagonal obstruction. Write $\mathrm{Grow}(g)$ if from every open condition with a number name $x$ we can name $z$ with $g(x)\le z$ in an open extension. The shared modules give $\neg\mathrm{Grow}(j)$ and $\mathrm{Grow}(x\mapsto2^x)$. If we could always extend from a name $b$ to an $m$ with $B(b,m)$, take $b\ge2^x$ and then $m$. This would give $j(x)\le m$, a contradiction. Hence some open condition with a name $b$ allows the command refusing all such $m$ by §6.1. Keep that command at every later stage. This moves the diagonal of §§6.3 and 7.2 ahead of the limit construction.

**Bounded arithmetic.** Choose a standard unanswered assignment satisfying each stage. Identify two number names if they agree at all sufficiently late stages. Comparisons stabilize because they are decided. Elementary bounds yield names for the operations. Induction on bounded $\theta$ identifies its truth in the model with eventual truth in the assignments. For a positive existential use its named witness. If there is no witness in the model, a scheduled bounded choice returns a standard witness whenever one exists and zero otherwise. Apply the induction hypothesis to this name to exclude late standard witnesses. This transfer and the initial refusal imply $\neg U$.

**Graphs.** A pair is coded by a label $p$ with children $x,q$, where $q$ is above $x$ and has only $y$ as child. The levels distinguish the two positions. A relation label $r$ specifies the whole graph. All labels may be vertices since both endpoints of every edge lie below $r$, leaving the others isolated. Bisimulations can be restricted to the edge supports together with the chosen roots. When combining two graphs, only the second is copied to a higher level, by singleton rows. All copies are linked as prescribed.

**Internal operations.** Numerical pairs are first coded by $p=(i+j)^2+i$. Predicates on numerical labels can test the two components and any given operation. [ZRelations](lean/ZRelations.lean) represents each definable numerical relation by an internal set of Kuratowski pairs in $\mathcal P(\mathcal P(\omega))$. To iterate a step $S$ from $b$ for $n$ steps with result $z$, use the pure formula

$$
 \forall R\;\Big[
 \langle0,b\rangle\in R\ \land\
 \forall i,u,v\in\omega\;
 ((\langle i,u\rangle\in R\land S(u,v))\Rightarrow
 \langle i+1,v\rangle\in R)
 \ \Rightarrow\ \langle n,z\rangle\in R
 \Big].
$$

Use the represented graph of the actual operation for $R$ to force the unique value. Conversely, induction in the label language shows that any such $R$ includes the graph. Check addition, multiplication and exponentiation successively, then truncated subtraction, quotient and remainder by arithmetic identities. Numerical coding and internal ordered pairs have distinct roles here.

[ZArithmeticSentence](lean/ZArithmeticSentence.lean) verifies the translation of terms, comparisons, connectives and numerical quantifiers. [ZAxioms](lean/ZAxioms.lean) relates the syntax of $Z$ to its structural axioms, and [ZDeduction](lean/ZDeduction.lean) proves soundness of classical natural deduction. The final nonprovability statements refer to closed formulas in the pure language of sets.
