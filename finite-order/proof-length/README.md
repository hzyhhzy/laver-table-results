# Proof lengths for fixed Laver table thresholds · [中文](README.zh-CN.md)

[Finite-order arithmetic](../README.md) · [Repository overview](../../README.md) · 12 December 2026 · Metatheory ZFC

Set $t_0=1$ and $t_{i+1}=2^{t_i}$, so $t_i=2\uparrow\uparrow i$. Let

$$
\mathcal T=Z_\omega+\operatorname{Th}_{\Pi^0_1}(\mathbb N).
$$

Here $Z_\omega=\bigcup_{n\ge1}Z_n$. Extensionality holds at each positive level. Induction and comprehension allow arbitrary formulas and parameters of any finite orders. The extra axioms are all true universal closures of bounded arithmetic formulas, allowing exponentiation. There is no choice scheme, infinitary inference, or additional sort ranging over all finite sorts.

**Theorem.** In the calculus of §1.2, every $\mathcal T$-proof of the existence of any of the following endpoints has **more than $2\uparrow\uparrow250$ symbols**. This exceeds $10^{10^{100}}$.

* $\xi=((J_{11}\ast J_3)\ast J_7)(\gamma_2)$, the [endpoint carrying the 25-row Basic Laver Pattern](../../laver_table_lower_bounds/lower_endpoints/blp.md).
* $J_{13}(\gamma_{16})$ and $J_{11}(\kappa_3)$.
* $q(5)$, the first order at which the first row of a classical binary Laver table has period 32.

The conclusion also holds for a smaller endpoint $\rho$ defined in §2.3. Existence always means the arithmetic sentence about finite tables specified below. If an endpoint exists, its existence can be proved by a sufficiently long finite calculation.

**Uniform witness bound.** Suppose $\rho$ has finite index $r$. Every sentence $\exists n\,R(n)$ with $R$ bounded that has a proof of at most this length has a standard witness $n<r$. The proof may draw on any finite levels of the type hierarchy. This is a bound on witnesses. It makes no comparison between IBLP and the proof-theoretic ordinal of $Z_\omega$.

**Verification.** This is a paper proof. Lean checks the low point calculations for the smaller endpoint, the construction of the long line, and the extra strict inequality needed for insertion. The proof of the length bound in §§4.2–9 remains on paper. See §10 for replay instructions.

## 1. Statements and proof size

### 1.1 What it means for an endpoint to exist

Write $A_m$ for the Laver table of size $2^m$, with residues $0,\ldots,2^m-1$ and 0 representing the last element. Its defining equations are $a\ast1=a+1\bmod 2^m$ and left self-distributivity. Let $v_m$ be the 2-adic valuation capped at $m$, with $v_m(0)=m$. For a row $P$ and a point $x\in[0,m]$, set

$$
P(x)=v_m(P\ast2^x),\qquad \operatorname{cr}P=v_m(P).
$$

$J_i$ denotes row $i\bmod 2^m$, and $j=J_1$. Use $\ast$ for application between rows. Nested parentheses $P(Q(x))$ denote successive actions on a point. The finite-table expression for the index of $J_{13}(\gamma_{16})$ is $J_{13}(16)$. The indices for $\kappa_2,\kappa_3$ are 2 and 4.

For a fixed point expression $E$, write $E_m$ for its capped value in $A_m$. Constant points are also capped. Define

$$
\mathsf{Ex}(E)\quad\equiv\quad \exists m\;(E_m<m).
$$

For example, $\mathsf{Ex}(\xi)$ is exactly the assertion

$$
\exists m\quad ((11\ast_m3)\ast_m7)\ast_m4\ne0.
$$

For $J_{13}(16)$ use $\exists m\ (13\ast_m65536\ne0)$. For $q(5)$ use $\exists m\ (1\ast_m16\ne0)$. Periods are powers of two and stay the same or double at each stage. The bounded test that the least positive period is exactly 32 also works for the latter target.

For clarity, take $d=2^m$ and encode the table by $w<d^{d^2}$, with one base-$d$ digit per entry in row-major order. Read entries using exponentiation, division and remainder. Check the first column, left self-distributivity with three bounded variables and the required entries. The valuation uses only divisibility tests with exponents at most $m$. The table exists and is unique. Each target thus has the advertised form $\exists m\,R(m)$. Compare the [arithmetic encoding used for unboundedness](../lean/Unprovable.lean).

Projection reduces row terms modulo the smaller size. For point expressions it takes the minimum with the smaller cap, by induction including the case of a nested point argument. Consequently a value below the cap is stable, and a stable index $r$ first appears below the cap at order $r+1$.

### 1.2 Proof convention

Use the repository's [language](../lean/Language.lean) and [classical tableau](../lean/Calculus.lean). A proof of $A$ closes the branch with $\neg A$. One may add any true $\Pi^0_1$ sentence on a branch or list the finitely many used as initial hypotheses. Its statement counts, with no charge for proving its truth. Numerical terms allow zero, successor, addition, multiplication, truncated subtraction, exponentiation, division and remainder. Logical syntax uses $\neg,\wedge,\exists$ with the usual expansions of other connectives. Higher equality is pointwise equivalence.

Charge at least one symbol per inference and per explicit syntax node, including cuts, induction and comprehension matrices, terms and cited true sentences. Identical subderivations may be shared in a directed acyclic graph. The proof needs only the following consequences of a bound $L$ on the length.

1. A branch has at most $L$ inferences.
2. Every formula and term has depth at most $L$, and each extra axiom has at most $L$ leading universal quantifiers.
3. At most $L$ distinct sort labels are written, with the numerical sort also available.

To handle even very large binary sort labels, include sort 0 and every sort implicit in an extensionality, comprehension or membership instance. Renumber the resulting sorted list consecutively. Adjacent sorts that actually occurred remain adjacent, and each rule is preserved. Allowing three extra labels per node suffices, so the largest necessary level $I$ is at most $4(L+1)$. The arithmetic target is unchanged.

This convention measures a formal derivation. A short program may of course print a very long derivation. One cannot charge a single symbol for an arbitrary previously proved lemma with no proof or for an unnamed existential axiom.

### 1.3 Strategy

First interpret a hypothetical proof in the standard hierarchy of iterated power sets to obtain an actual witnessing table. Sections 2–4 construct sufficiently high and long chains of columns in that table. Sections 5–9 give an explicit cost to interpreting the same proof on those chains. This forces a witness earlier than the first possible one.

The two signs for each formula come from the [proof for all finite orders](../proof.md). Here the action can saturate in a single finite table, and all uses of arbitrarily long counterexamples must be replaced by explicit finite budgets. The final diagonalization for the uniform unboundedness sentence is unnecessary.

## 2. A point strictly below ξ in finite tables

### 2.1 Algebra and cutoffs

We use the [finite-table laws](../../laver_table_lower_bounds/lean/LaverLowerBounds/FiniteTable.lean), [valuation action](../../laver_table_lower_bounds/lean/LaverLowerBounds/Signature.lean), and [congruences](../../laver_table_lower_bounds/lean/LaverLowerBounds/FiniteCongruence.lean).

* $P(m)=m$ and $P(x)\ge x$. If $x<y$ and $P(x)<m$, then $P(x)<P(y)$. Every point below $\operatorname{cr}P$ is fixed.
* Composition $P\circ Q=P\ast(Q+1)-1$ modulo the table size satisfies $(P\circ Q)\ast R=P\ast(Q\ast R)$ and $(P\circ Q)(x)=P(Q(x))$. The rows under composition form a monoid with identity 0. Also

$$
\begin{aligned}
\operatorname{cr}(P\ast Q)&=P(\operatorname{cr}Q),\\
(P\ast Q)\circ P&=P\circ Q,\\
P\ast(Q\circ R)&=(P\ast Q)\circ(P\ast R).
\end{aligned}
$$

* $P\equiv_s Q$ means congruence of rows modulo $2^s$, where $0\le s\le m$. Both row operations respect it. Transport along $A$ gives $A\ast P\equiv_{A(s)}A\ast Q$. Read a point equality only when one of the two outputs is strictly below the cutoff.
* $P\ast Q\equiv_{\operatorname{cr}P}Q$. Also $P\ast Q\equiv_{(P\ast Q)(\operatorname{cr}P)}P\circ Q$, since $P\circ Q=((P\ast Q)\ast P)\circ(P\ast Q)$ and the first factor has precisely that critical point.

The point rules follow from the period facts and $v_m(P\ast y)=P(v_m(y))$. To see transport, in the projection to order $A(s)$ the period of $A$ divides $2^s$. For existence, uniqueness and projection of the tables see also [§1.1 of the finite-order proof](../proof.md).

Take $m\ge17$ initially. Any witness can be lifted to such an order. Once the index is shown to exceed 17 we can return to the first witnessing order.

### 2.2 Low values and the larger targets

Let $a=J_7(2)$, $\Theta=J_{11}(4)$ and $\Sigma=J_{13}(16)$. The [small calculation](small_tables.py) checks the needed constants at orders 9 and 17. In particular $J_3(3)=5,\ j(3)=8,\ J_{13}(2)=16$. The script computes in descending row order using $P\ast(b+1)=(P\ast b)\ast(P+1)$ and stores just one period of each row. At order 17 it uses $3\,627\,928$ positive entries.

Applying $J_{i+1}(J_i(x))=J_i(j(x))$ to the low constants gives

$$
\begin{gathered}
j:0\mapsto1\mapsto2\mapsto4,\qquad
J_3(0)=2,\quad J_3(1)=3,\quad J_3(2)=4,\\
a\ge9,\qquad J_8(4)=J_9(2)=J_{10}(2)=J_{11}(2)=a,\\
J_{11}(0)=2,\quad J_{11}(1)=4,\quad
J_{12}(2)=4,\quad J_{12}(4)=a,\quad J_{12}(a)=\Theta,\\
J_{13}(0)=1,\quad J_{13}(1)=4,\quad J_{13}(4)=a,\qquad
J_{14}(1)=4,\quad J_{14}(4)=16 .
\end{gathered}
$$

The following congruences hold even when higher points saturate.

$$
\begin{aligned}
J_8&\equiv_a J_3\ast J_2, &
J_{10}&\equiv_a J_8\ast J_2,\\
J_{11}&\equiv_a j\circ j, &
J_{12}&\equiv_a j\ast J_2 .
\end{aligned}\tag{1}
$$

Here are the cutoff checks without assuming that $q(5)$ exists. If $W\equiv_a P\ast R$ and $W(\operatorname{cr}P)\ge a$, then $W\ast j\equiv_a P\ast(R\ast j)$ by the last rule in §2.1. With $P=J_4$ use $W=J_5,J_6,J_7$ in turn. We need $W(2)\ge a$. For the last two use $J_6(2)=J_7(3)$ and the definition of $a$. For the first, $J_6(3)=J_5(2)$. If $J_6(3)=m$ this suffices. Otherwise transport $J_3\equiv_3 j\circ j$ along $J_6$ and read at $2<J_6(1)=3$ to get

$$
a\le J_7(a)=(J_6\ast J_3)(2)<(J_6\ast J_3)(3)=J_6(3).
$$

This gives $J_8\equiv_a J_4\ast J_4=J_3\ast J_2$. Next take $P=J_8$ and $W=J_9,J_{10}$. We have $W(3)\ge W(2)=a$, giving $J_{10}\equiv_a J_8\ast J_2$ and $J_{11}\equiv_a J_8\ast J_3$. Put $U=J_3\ast J_2$. Then $J_{11}\equiv_a U\ast J_3$. Since $J_{11}(2)=a$, we have $(U\ast J_3)(\operatorname{cr}U)=(U\ast J_3)(3)\ge a$. Hence

$$
J_{11}\equiv_a U\circ J_3=J_3\circ J_2=J_2\circ j=j\circ j.
$$

Apply both sides to $j$ to obtain the last congruence in (1).

**From $q(5)$ to $\Theta$.** If $j(4)<m$, then $J_5(3)=j(4)$, so $J_5(2)<j(4)$. The strict check above gives $J_7(a)<J_5(2)$. Therefore

$$
J_9(4)=J_8(8)<J_8(a)=J_7(4)<J_7(a)<j(4).
$$

Since $J_{10}(a)=J_9(4)$, $J_{11}(a)=J_{10}(4)$ and $8<a$, we get $\Theta<J_{10}(4)<J_9(4)<j(4)$.

**From either $\Theta$ or $\Sigma$ to $\xi$.** Set

$$
Q=J_{11}\ast J_3,\qquad B=Q\ast J_7,\qquad \xi=B(2).
$$

The critical point of $Q$ is 2. We have $Q(2)=a$, $Q(a)=\Theta$ and $B(a)=\Theta$. Thus if $\Theta<m$, then $\xi<\Theta$.

Suppose $\Sigma<m$. The case $\Theta<\Sigma$ is covered, so assume $\Sigma\le\Theta$. Write $A=J_{12}$, $D=J_{13}$, $P=D\ast D$ and $X=D\ast J_{14}$. Transport the last part of (1) along $A$ and $D\equiv_2 j$ along $D$ to obtain

$$
 A\ast A\equiv_\Theta D\ast P=P\ast P,\qquad P\equiv_{16}J_{14}.
$$

Since $P(16)=D(16)=\Sigma$, transport the second relation along $P$ to obtain $P\ast P\equiv_\Sigma P\ast J_{14}=X$. Hence

$$
 Q=(A\ast A)\ast A\equiv_\Sigma X\ast A=:Q'.
$$

$X$ has critical point 4 and $X(4)=a,\ X(a)=\Sigma$. It follows that $Q'(2)=a,\ Q'(a)=\Sigma$ and $(Q'\ast J_7)(a)=\Sigma$. First get $(Q'\ast J_7)(2)<\Sigma$ by strict increase, then read $\xi=(Q'\ast J_7)(2)<\Sigma$. This does not presuppose an ordering of two saturated values.

### 2.3 A lower point ρ

Define

$$
\begin{gathered}
g=Q\ast j,\quad h=g\ast g=Q\ast J_2,\quad z=h\ast g=Q\ast J_3,\quad e=B\ast j,\\
L_0=g\ast j,\quad S=e\ast L_0,\quad K=S\ast g,\quad H=S\ast j,\\
\delta=Q(3),\quad b=Q(4),\quad \varphi=g(2),\quad \psi=h(2),\\
u=e(\varphi),\quad c=e(\psi),\qquad
\boxed{\rho=S(\varphi)} .
\end{gathered}\tag{2}
$$

The step that gives an extra controlled image is to use $e\ast(g\ast j)$ in place of $e\ast h$. First suppose $\varphi<m$. Direct application gives

$$
\begin{gathered}
g:0\mapsto1\mapsto a\mapsto b,\quad
h(1)=a,\quad h(a)=b,\quad
z(0)=a,\quad z(1)=\delta,\quad z(a)=b,\\
B(0)=\delta,\quad B(1)=b,\quad
\operatorname{cr}e=\delta,\quad e(\delta)=b,\quad e(b)=\xi,\\
L_0(1)=a,\qquad L_0(a)=\varphi,\qquad L_0(\varphi)=g(4).
\end{gathered}
$$

Since $g\equiv_2 j$, we have $h\equiv_\varphi L_0$. Since $2<a$, we get $\psi=L_0(2)<\varphi$. Further,

$$
 z\equiv_\varphi L_0\ast g\equiv_\psi L_0\ast j,\qquad
 (L_0\ast j)(a)=L_0(2)=\psi .
$$

Thus $a<\delta<z(2)<\psi<\varphi$, using strict increase of $Q$ at 2 for the first inequality. The row $e$ fixes $a$, whence

$$
 S(1)=a,\qquad S(a)=u,\qquad S(2)=c,\qquad S(u)=e(g(4)).
 \tag{3}
$$

If $\xi<m$, then $b<\xi$ and hence $\varphi<g(4)<b$. The preceding calculation applies. By (3) and $e(\varphi)>\varphi$ we have

$$
 \rho=S(\varphi)<S(u)=e(g(4))<e(b)=\xi.
 \tag{4}
$$

The strict movement at $\varphi$ follows from movement at $\delta$ and an increase of at least one per step before saturation.

**From now on assume only $\rho<m$.** Inflationarity gives $\varphi<m$. By $S(a)=u$ and $a<\varphi$, we get $u<\rho$. Consequently

$$
 1<a<\delta<b<c<u<\rho<m.
 \tag{5}
$$

Even if $\xi$ saturates, we have $u<\xi\le\Theta$ since $\varphi<b$ and $B(a)=\Theta$. Transport $g\equiv_2 j$ along $B$ to see $e\equiv_\xi Q\ast J_8$. Using $h\equiv_\varphi L_0$ and (1) yields

$$
\begin{aligned}
e&\equiv_\xi z\ast h,\\
S&\equiv_u e\ast h\equiv_\xi Q\ast J_{10},\\
K&\equiv_u Q\ast J_{11}\equiv_\Theta g\circ g .
\end{aligned}\tag{6}
$$

Take the smaller cutoff when composing congruences at different cutoffs. Transport $J_{11}\equiv_3 J_3$ along $Q$ to obtain $K\equiv_\delta z$. Therefore

$$
 K(0)=a,\quad K(1)=b,\quad K(a)=u,\quad K(c)=S(\varphi)=\rho .
 \tag{7}
$$

Here $K(a)=S(g(1))$ and $K(c)=S(g(2))$ follow by application. Since $K\equiv_{S(2)}H$ and $b<c$, we also have

$$
 H(0)=a,\quad H(1)=b,\quad H(a)=c .
 \tag{8}
$$

Finally $e(z(2))<u$ permits a strict read from (6),

$$
 z(\delta)<z(\psi)=(z\ast h)(z(2))=e(z(2))<u .
$$

As $z(\delta)=Q(5)$ and $g(\delta)=Q(8)$, we obtain

$$
 \boxed{z(\delta)<u,\qquad z(\delta)<g(\delta).}
 \tag{9}
$$

The last right-hand side may saturate. These two extra inequalities are needed for the stronger edges in §4.


## 3. A long line with its starting point intact

Write $\mathcal L(p;x,y;n)$ if $x=x_0<\cdots<x_n=y<m$ and there are rows $P_i$ of critical point $p$ with $P_i(p)=x_i$ and $P_i(x_i)=x_{i+1}$. This is the finite-table version of [Qi's linedness for Basic Laver Patterns](https://arxiv.org/html/2501.06733v5#S2). We need two operations.

1. If $A(y)<m$, apply $A$ to the points and replace each row by $A\ast P_i$. The result is a line of the same length rooted at $A(p)$.
2. Given $\mathcal L(p;x,y;n)$ and $\mathcal L(x;y,z;k)$ with $p<x$, obtain $\mathcal L(p;x,z;n2^k)$ with the first line as a prefix. For one step $P:x\mapsto y\mapsto y'$ of the second line, $P$ fixes $p$. It maps the first line into $[y,y']$. Appending the image doubles the length. Repeat along the second line.

The corresponding Lean lemmas are [Lined.map, double and multiply](../../laver_table_lower_bounds/lean/LaverLowerBounds/FiniteLines.lean).

Use $j,J_3$ for $\mathcal L(0;1,4;2)$. Its $J_{13}$-image gives $\mathcal L(1;4,a;2)$. Multiplication yields $\mathcal L(0;1,a;8)$, and mapping along $H$ in (8) yields $\mathcal L(a;b,c;8)$.

Call a row taking $0\mapsto1\mapsto x\mapsto y$ a three-step action on $[x,y]$. Initially $g$ gives one on $[a,b]$. Suppose we have $l$ successive three-step actions on $[a,x]$. The next row $P:a\mapsto x\mapsto x'$ of the eight-step line fixes 0 and 1. It maps these actions to $l$ successive actions on $[x,x']$. Append them. This gives 256 successive three-step actions on $[a,c]$.

For each $0\mapsto1\mapsto x\mapsto y$, map the current line $\mathcal L(0;1,x;n)$ to $\mathcal L(1;x,y;n)$ and multiply. This yields $\mathcal L(0;1,y;f(n))$ for $f(n)=n2^n$, preserving the old line as a prefix. Discard the first eight steps ending at $a$ to obtain

$$
 \mathcal L(0;a,c;N),\qquad
 N=f^{\circ256}(8)-8.
$$

Mapping along $K$ using (7) gives

$$
 \boxed{\mathcal L(a;u,\rho;N).}
 \tag{10}
$$

We need the starting point and the individual rows of the line. A numerical lower bound on $\rho$ alone would not give (10).

## 4. From (10) to tall columns with strong edges

A column of height $H_0$ is $X_0<\cdots<X_{H_0}<m$. Write $X\to Y$ when $X_{H_0}<Y_0$ and for each $1\le r\le H_0$ there is a row $P_r$ such that

$$
 \operatorname{cr}P_r\ge X_0,\qquad
 P_r(X_i)=Y_i\ (i<r),\qquad
 P_r(Y_{r-1})\le Y_r .
 \tag{11}
$$

The last inequality must control $Y_{r-1}$. Control of $Y_0$ alone would be insufficient. We strengthen the [earlier front insertion argument](../../iblp/proofs/output/iblp-laver-bms-20261013/lined-front-insertion.md) by an extra inequality.

### 4.1 An extra inequality at each step

Take a step of (10) witnessed by a row $R$ of critical point $a$, with $a\mapsto x\mapsto y$ and $u\le x<y\le\rho$. Put

$$
 T=R\ast S,\qquad G=R\ast g,\qquad A=G\ast g .
$$

The critical point of $T$ is 1. We have $T(1)=G(1)=x$, $T(x)=R(u)\le y$, and $G(x)=R(b)<y$. Since $G\equiv_a g$,

$$
 G\ast G\equiv_{G(a)} A,\qquad A\ast G\equiv_{A(a)} A\ast g.
$$

Also $A(1)=x$, $A(x)=G(a)$ and $(A\ast g)(x)=A(a)$. Since $1<a<x$,

$$
 (A\ast g)(1)<A(a)<G(a)<m .
$$

Thus two strict reads give $R(\delta)=((G\ast G)\ast G)(1)=(A\ast g)(1)<G(a)$. By (9),

$$
 R(z(\delta))<G(R(\delta))\le G(G(a)).
$$

For strictness in the first inequality we only need $R(z(\delta))<R(u)\le y<m$. On the other hand,

$$
 R\ast K\equiv_{R(u)}G\circ G,\qquad
 R\ast K=T\ast G\equiv_{T(a)}T\ast g .
$$

Use $(T\ast g)(x)=T(a)$ and $T(a)<T(x)=R(u)$ to read $G(G(a))=(T\ast g)(a)<T(a)$ at $a$. Similarly at 1, $(T\ast g)(1)=R(b)$. Transporting $K\equiv_\delta z$ now gives

$$
 \boxed{\begin{aligned}
 R(z(\delta))&<T(a),\\
 (T\ast g)(1)&=R(b),\qquad T\ast g\equiv_{R(\delta)}R\ast z .
 \end{aligned}}
 \tag{12}
$$

### 4.2 One insertion

At level $l$ keep

$$
 U_0=0<U_1=1<\cdots<U_l<V_0<\cdots<V_{l+1}\le x
$$

and rows $K_i$, $1\le i\le l$, satisfying

$$
\begin{aligned}
 K_i(U_j)&=V_j\quad(0\le j\le i),\\
 K_i(V_0)&=V_{i+1},\\
 K_i(V_i)&<V_{i+2}\quad(1\le i<l).
\end{aligned}\tag{13}
$$

The $K_i$ are congruent at a common cutoff $\varepsilon>V_1$. Keep a low row $D$ and a cutoff $\omega$ such that

$$
\begin{gathered}
 D(0)=V_0,\quad D(1)=\omega,\quad D(V_0)=V_1,\\
 V_0<\omega<V_1,\qquad K_i\equiv_\omega D,\qquad
 \boxed{D(\omega)<V_2}.
\end{gathered}\tag{14}
$$

Start with $l=1$, $U=(0,1)$, $V=(a,b,u)$, $K_1=K$, $D=z$, $\omega=\delta$. The strict bound in (14) is exactly the first part of (9).

With $T$ from §4.1, let $v=(T\ast D)(1)$. Use the new lists

$$
\begin{aligned}
 U'&=(0,1,T(U_1),\ldots,T(U_l)),\\
 V'&=(T(V_0),v,T(V_1),\ldots,T(V_{l+1})),\\
 K'_1&=T\ast D,\qquad K'_{i+1}=T\ast K_i.
\end{aligned}
$$

Since $T(1)>1$, we have $T(V_0)<v<T(\omega)<T(V_1)$. The new rows agree modulo the cutoff $T(\omega)$, so they all send 1 to $v$. The remaining alignments and the images of $V'_0$ follow by application. The new strong inequality follows from

$$
 (T\ast D)(v)<(T\ast D)(T(\omega))=T(D(\omega))<T(V_2)=V'_3
$$

and all other strong inequalities are transported from the old ones. The last point is at most $T(x)\le y$. All these upper bounds are unsaturated.

### 4.3 Reconstructing the low row

After each insertion the first row has the form $K_1=A_0\ast z$ with

$$
 A_0=P\circ T\circ R_{\ast},\qquad P(0)=0,\quad P(1)=1 .
$$

Here $T=R\ast S$ is the row just used, and $R_{\ast}$ is the preceding line row or the identity. Immediately after the first insertion both $P,R_{\ast}$ may be identities. In this subsection $U,V$ denote the lists after insertion.

Put

$$
\begin{gathered}
 Y=A_0\ast g,\quad Z=P\ast(R\ast z),\quad W=A_0\ast h,\\
 t=P(R(a))=A_0(1),\quad \zeta=P(R(\delta)).
\end{gathered}
$$

As $R_{\ast} \ast g\equiv_a g$, (12) gives $Y\equiv_\zeta Z$ and $Y(1)=P(R(b))$. Moreover

$$
\begin{gathered}
 Y(0)=Z(0)=t,\quad Z(1)=\zeta,\quad Z(t)=Y(1),\quad
 t<\zeta<Y(1),\\
 Y(t)=A_0(a)=V_0,\qquad
 Z(\zeta)=P(R(z(\delta)))<P(T(a))\le A_0(a)=V_0 .
\end{gathered}
$$

The upper bound for strictness is $A_0(a)=K_1(0)=V_0<m$. The row $W$ has critical point $t$ and $W(t)=V_0$. Also $K_1=W\ast Y$, so $W(Y(1))=V_1$ and $W(V_0)=K_1(V_0)=V_2$. Choose

$$
 D=W\ast Z,\qquad \omega=W(\zeta).
$$

This gives the low point images and congruences of (14), using the common cutoff above $V_1$ for the new $K_i$. In particular,

$$
 D(\omega)=W(Z(\zeta))<W(V_0)=V_2 .
$$

For the next insertion with $T'$ the first row becomes

$$
 T'\ast D=\big((T'\ast W)\circ(T'\ast P)\circ T'\circ R\big)\ast z .
$$

Both $T'\ast W$ and $T'\ast P$ fix 0 and 1. Indeed $P$ can always be taken to be a composition of rows with critical point greater than 1, starting with the empty composition. This closes the induction.

### 4.4 Trading height for length

After the $N$ insertions of (10), $l=N+1$. Select indices $0,2,4,\ldots,2\lfloor l/2\rfloor$ in both lists $U,V$ to obtain an edge of height

$$
 D_{\ast}=\left\lfloor\frac{N+1}{2}\right\rfloor
$$

satisfying (11). Use $K_1(V_0)=V_2$ for $r=1$ and $K_{2r-2}(V_{2r-2})<V_{2r}$ for $r\ge2$. These rows move 0 and have critical point 0. The final point is at most $\rho$.

Edges can be truncated. A row $J$ that takes the last point below $m$ transports an edge using $J\ast P_r$. Edges are also transitive. For $X\to Y\to Z$ take $R\ast P$ from the two rows $P,R$ with the same index $r$. The row $R$ fixes $X$, and

$$
 (R\ast P)(Z_{r-1})=R(P(Y_{r-1}))\le R(Y_r)
 <R(Z_{r-1})\le Z_r .
$$

Finally, given an edge $X\to Y$ of height $d$, truncate it to height $d-1$ and transport the truncation by $P_d$. The resulting edge starts at $Y|_{d-1}$ and ends at $P_d(Y_{d-1})\le Y_d$. Each unit of height thus buys one more edge without increasing the upper bound. Repeat on the last edge, truncating earlier columns to match. This yields

$$
\boxed{\text{For }H_0\ge1,\ n\ge0,\ H_0+n\le D_{\ast},
\quad B\to T^0\to\cdots\to T^n,\quad T^n_{H_0}\le\rho .}
\tag{15}
$$

Here $B$ denotes the first column, distinct from the row $B$ of §2. Already (15) implies $\rho>17$. Whenever $\rho$ exists, we can therefore repeat the construction at $m=\rho+1$. We work in this table from now on.


## 5. Interpreting inferences in a single finite table

### 5.1 Available numbers and shorter columns

Fix a height $H_0$, now abbreviated $H$, and put $h=H-1$. Let $M$ consist of all rows with critical point above $B_H$. It contains the identity and is closed under composition and $\ast$. A main column $T$ is usable if $B\to T$. The rows of an edge between usable columns belong to $M$. Acting by $J\in M$ preserves usability and edges whenever the last image is below $m$.

Let $s(n)$ be the smallest final coordinate reachable from $B|_h$ by $n$ edges of height $h$, or $m$ if there is no such chain. This is nondecreasing and at least $\min(n,m)$. A number $n$ is available at $T$ if $s(n)<T_0$. Zero is always available. Every available number satisfies

$$
 n\le s(n)<T_0\le \rho .
 \tag{16}
$$

If $n$ is available at $T$, apply the row $P_H$ of $B\to T$ to an optimal chain for $s(n)$. As $s(n)<T_0$ and $P_H(T_0)\le T_H$, we have

$$
 T|_h=Y^0\to\cdots\to Y^n,\qquad Y^n_h<T_H .
 \tag{17}
$$

Prepend $B|_h\to T|_h$ to get $s(n+1)<T_H$. Thus the next main column makes $n+1$ available. The shorter chain (17) will only be used for induction and does not count against the main chain length.

### 5.2 Raw objects and commands

We give the interpretation explicitly to specify all changes needed for a finite cap. Point prefixes are strictly increasing and below $m$. A type $A(p;t)$ of rank $r$ is a predicate of parameters $p$ and coordinates $t_0,\ldots,t_r$. It is upward closed in its last coordinate. It is also covariant, meaning that if $A(p;t)$ holds, $J\in M$ and $J(t_r)<m$, then $A(Jp;Jt)$ holds. No test on the image is required when $J(t_r)=m$.

Objects of sort 0 are standard natural numbers with support $s(n)$. Rows act trivially on numbers, and the preorder on numbers is equality. Rank bounds for the validity conditions $G_i$ and the readings below are

$$
 g_0=0,\qquad b_i=g_i+1,\qquad g_{i+1}=b_i+4=5(i+1).
$$

A raw object $X$ of sort $i+1$ has a support $s_X\in[0,m]$ and two readings at future actions,

$$
 X^\pm(J,x;t_0,\ldots,t_{b_i}),\qquad J\in M,\quad x\text{ of sort }i.
$$

Write $X^\pm(x;t)$ for the readings at the identity. Put $s_{AX}=A(s_X)$ and $(AX)^\pm(J,x;t)=X^\pm(J\circ A,x;t)$. Write $X\preceq Y$ when both readings of $X$ imply the corresponding readings of $Y$ at identical arguments. Supports are ignored by this preorder. Require the following conditions for every $F=JX$ and $A\in M$.

1. If $A$ fixes all points through $s_F$, then $AF=F$, including all future readings.
2. Readings are upward closed in the last coordinate and monotone in the input with respect to $\preceq$.
3. If $F^\pm(x;t)$ and $A(t_{b_i})<m$, then $(AF)^\pm(Ax;At)$.
4. $(AF)^\pm(x;t)$ implies $F^\pm(x;t)$.

Condition 4 and $J\circ A=(J\ast A)\circ J$ imply $AX\preceq X$. Acting on both sides preserves the preorder. We have $s_{Ax}\le A(s_x)$ in all sorts, including numbers. A higher object whose support reaches $m$ can exist but cannot serve as an available parameter. The raw domains are sets defined successively by sort. The definition does not quantify over a domain of valid objects yet to be constructed.

Parameters are available if their supports are below $t_0$. A command $[A_1,\ldots,A_l]$ has rank $r$ equal to two plus the maximum premise rank, taking the empty maximum to be zero. Its meaning is as follows.

> For every $J\in M$ with $J(t_r)<m$, the predicates $A_i(Jp;Jt)$ do not all hold.

A command $[x;A_1,\ldots,A_l]$ also tests each fresh object $x$ of the specified sort $i$ with $s_x<J(t_0)$ and includes $G_i(x)$ in both the premises and the rank calculation. Write $\mathsf K A=[A]$. Covariance follows by composition. Increasing the last coordinate can only reduce the set of rows to check. Let $G_0$ be empty. For $X$ of sort $i+1$ write $P^\pm(x)=X^\pm(x;t)$ and set

$$
 G_{i+1}(X)=
 \{[x;P^+,P^-],\ [x;\mathsf K P^+,\mathsf K P^-]\}.
 \tag{18}
$$

Numerical literals have rank 0 and their standard truth values. Arbitrary standard numerical predicates may be used as auxiliary literals for analysing a proof. Raw membership and its negation use $P^+,P^-$. Write $\bar A$ for the dual in negation normal form and put

$$
\begin{aligned}
 V(A\wedge B)&=\mathsf K[V(A),V(B)],&
 V(A\vee B)&=[\mathsf K V(A),\mathsf K V(B)],\\
 V(\exists x A)&=\mathsf K[x;V(A)],&
 V(\forall x A)&=[x;\mathsf K V(A)] .
\end{aligned}\tag{19}
$$

These types are covariant. Both $V(A)$ and $V(\bar A)$ are monotone in every free parameter under $\preceq$. The two membership readings are monotone in both arguments. Each subformula inside the commands passes through two reversals of variance, while the domain and validity tests on new variables do not depend on the old parameters. By (18) and (19), both ranks for a formula of maximum sort $I$ and logical depth $d$ are at most $5I+4d+2$.

### 5.3 Charging for each inference

Fix the table and $B$. Write $\Gamma\Downarrow_n$ if **there is no** main chain $T^0\to\cdots\to T^n$ of usable columns with the parameters available and all of $\Gamma$ true at the start. Write $\Gamma\Rightarrow_n A$ if every such chain has $A$ true at the end. The list $\Gamma$ may contain arbitrary types. Parameters of source formulas carry their validity conditions. We do not assume validity of a newly constructed object until it is proved. All ranks used must fit within the column height, which we check at the end.

**Persistence.** Across $X\to Y$, available parameters stay available. Rank 0 types persist by monotonicity in the final coordinate. For rank $r>0$, take $P_r$ from (11). It fixes the old parameters and $P_r(X_r)<P_r(Y_0)\le Y_r$. Use covariance and then increase the last coordinate. The same proof works if the type only holds after increasing coordinate $r$ of $X$ to any $v<Y_0$. Consequently costs can be enlarged, parallel arguments take their maximum cost, and sequential costs add. A command and all its premises at the same column give a contradiction at cost zero by the identity action.

**Abstraction.** If $\Gamma,G_i(x),\Delta(x)\Downarrow_n$ and $x$ is not free in $\Gamma$, then

$$
 \Gamma\Rightarrow_{n+1}[x;\Delta(x)] .
 \tag{20}
$$

Let $r$ be the command rank. Test any $J$ such that $J(T^{n+1}_r)<m$ at the final column. Take row $P$ of index $r$ for $T^0\to T^{n+1}$. It fixes old parameters, and $JPT^0$ agrees with $JT^{n+1}$ before index $r$. Thus failure of the command supplies the same $x$ and all premises at $JPT^0$. The chain $JPT^0\to\cdots\to JPT^n$ is defined since

$$
 JP(T^n_H)<JP(T^{n+1}_0)\le J(T^{n+1}_r)<m .
$$

This contradicts the assumed closure. The argument without a bound variable is identical. In particular, $\Gamma,A\Downarrow_n$ gives $\Gamma\Rightarrow_{n+1}\mathsf K A$. An additional $\mathsf K\mathsf K A$ at the start now gives closure at cost $n+1$. The same elimination of a witness works for $\mathsf K[x;\Delta(x)]$.

**Positive and negative evidence.** Put $D^+=V(A),D^-=V(\bar A)$ and $C_d=4^{d+1}$. With valid parameters, at logical depth at most $d$ we have

$$
 D^+,D^-\Downarrow_{C_d},\qquad
 \mathsf K D^+,\mathsf K D^-\Downarrow_{C_d}.
 \tag{21}
$$

One consequence is cut. If the two branches adjoining opposite signs each close within $n$ steps, the original premises close in $n+1+C_d$ steps. Use (20) in parallel to get both rejections and apply the second part of (21).

Prove both bounds in (21) together. For numerical literals exactly one sign is true, and for membership use (18). Both collisions cost zero. Suppose $C$ bounds both costs for the immediate subformulas.

* Given a conjunction and its dual, temporarily add both positive subformulas. By the first collision and (20) reject both negative ones within $C+1$ steps and use the dual disjunction. Abstract once more to close against the conjunction, costing $C+2$. If both the conjunction and its dual are rejected, cut on each subformula. Two positives introduce the conjunction in one step, and either negative introduces the dual disjunction in one step. The cost is at most $1+2(C+1)$.
* Given an existential and its dual universal, temporarily add a valid witness and the positive subformula. After $C+1$ steps reject the negative subformula and use the universal. Abstract once more to close. If both the existential and the dual universal are rejected, introduce the dual universal. Temporarily add a valid $x$ and a rejection of the negative subformula. Cut on the subformula. The negative case closes immediately, and the positive case introduces the existential in one step. Abstraction gives the universal at cost at most $C+3$.

Exchanging signs covers the remaining cases. All costs fit in $C_{d+1}$. One-step introduction, for instance obtaining $\mathsf K[V(A),V(B)]$ from $V(A),V(B)$, abstracts an immediate contradiction.

A further consequence for comprehension is the following. If $x,y$ are valid and $y\preceq x$, then

$$
 D^\sigma(p,x),\quad \mathsf K D^\sigma(p,y)
 \quad\Longrightarrow\quad\Downarrow_{2C_d+1}.
 \tag{22}
$$

In $C_d+1$ steps obtain $\mathsf K D^{-\sigma}(p,x)$. Transfer this rejection to $y$ by monotonicity of the inner predicate and apply the second half of (21). Here $y\preceq x$ is an external condition. The first rejection may be derived with $x,p$ alone before using $y$ at the same final column.

## 6. Quantitative comprehension at every finite order

Consider comprehension for $A(p,x)$ with $x$ of sort $i$. Write $k=5i$, $D^\pm=V(A),V(\bar A)$, $C=C_d$ and $n=2C+1$. Choose $D_0$ at least $k+1$ and at least the maximum rank of $G(p),D^\pm,\mathsf K D^\pm$, with $D_0+1\le H$. We adapt the [two alignments in the unbounded argument](../lean/Aligned.lean) to the finite table.

### 6.1 A name for the set

Let $p$ be available and valid at the initial column $O$. Construct a raw object $Z=Z(O,p)$ of sort $i+1$, with support $O_{D_0}$. It remembers only the first $D_0+1$ coordinates of $O$. Its reading $P^\sigma(x;t)$ holds if there are a row $W\in M$ and a usable main chain $S^0\to\cdots\to S^n$ with

$$
\begin{aligned}
 S^0_j&=W(O_j) &&(0\le j\le D_0),\\
 S^0_j&=t_j &&(0\le j\le k),\\
 S^n_H&<t_{k+1},\\
 D^\sigma(Wp,x;S^0)&\text{ holds}.
\end{aligned}\tag{23}
$$

At a future $J$ replace $O,p$ by $JO,Jp$. A saturated remembered prefix makes witnesses impossible. Saturation at higher unused coordinates leaves the tests in (23) unchanged.

To check the raw conditions, observe that fixing all points through the support fixes the remembered prefix and the parameters, hence all future readings. Monotonicity in $t_{k+1}$ is immediate, and in $x$ it follows from $D^\sigma$. When transporting along $A$ with $A(t_{k+1})<m$, use the image chain and $A\ast W$. The chain is unsaturated and $(A\ast W)\circ A=A\circ W$ gives the first and last lines of (23). Conversely a witness for a reading of $Z(AO,Ap)$ gives one for $Z(O,p)$ using the same chain and $W\circ A$. This works at every future image.

### 6.2 Writing and reading

Take a main chain

$$
 O\to T=T^0\to T^1\to\cdots\to T^n\to V\to F .
$$

At $F$ we want both commands

$$
 [x;D^\sigma(p,x),\mathsf K P^\sigma(x)],
 \qquad
 [x;P^\sigma(x),\mathsf K D^\sigma(p,x)] .
 \tag{24}
$$

It suffices to test the commands at $T$ with the final coordinate of each enlarged to $V_H$. Since $V_H<F_0$, persistence in §5.3 transfers them to $F$. For each $J$ with $J(V_H)<m$, act on the segment from $O$ to $V$ and on its parameters. Use the same letters for the images. The fresh input $x$ is valid and $s_x<T_0$. Take the row $Q$ of index $D_0+1$ for $O\to T$. Then

$$
 Q(O_j)=T_j\ (j\le D_0),\qquad
 Q(T_{k+1})\le Q(T_{D_0})\le T_{D_0+1},\qquad Qp=p .
 \tag{25}
$$

**Writing.** Given $D^\sigma(p,x;T)$, use row $A$ of index $k+1$ for $T\to V$. It fixes $p,x$, sends $T_j$ to $V_j$ for $j\le k$, and satisfies

$$
 A(T^n_H)<A(V_0)\le V_{k+1}.
$$

In (23) take $W=A\circ Q$ and $AT^0\to\cdots\to AT^n$. This gives $P^\sigma(x;V)$, contradicting the rejection carried from $T$.

**Reading.** Given a witness for $P^\sigma(x;T)$ and $\mathsf K D^\sigma(p,x;T)$, put $I=Q\ast W$, $R=Q\ast Q$ and $Y^j=QS^j$. The image chain ends with

$$
 Y^n_H<Q(T_{k+1})\le T_{D_0+1}<m .
$$

There are two alignments,

$$
\begin{aligned}
 Y^0_j&=Q(W(O_j))=I(T_j) &&(j\le D_0),\\
 Y^0_j&=Q(T_j)=R(T_j) &&(j\le k).
\end{aligned}\tag{26}
$$

The first gives $G(Ip),G(Ix),\mathsf K D^\sigma(Ip,Ix)$. The second gives $G(x)$ because $R$ fixes points below $Q(O_0)=T_0$, so $Rx=x$, and $G(x)$ looks only through coordinate $k$. All parameters are available at $Y^0$.

Transport the last line of (23) along $Q$. Since $QWp=IQp=Ip$ and $Qx\preceq x$, we get $D^\sigma(Ip,x;Y^0)$. Now $Ix\preceq x$, so (22) rules out this chain of length $n$. The argument avoids any direct comparison of $Ix$ with $Qx$. Obtaining (24) has cost $n+3$.

### 6.3 The set and its defining formula

Use (24) to establish $G(Z)$ before assuming that condition.

* Given $P^+,P^-$, temporarily add $D^+$. In $C+1$ steps obtain $\mathsf K D^-$, contradicting $P^-$ and the reading command. Abstract $D^+$ to get $\mathsf K D^+$ and close with $P^+$. Abstract over $x$ for a total of $C+3$.
* Given both $\mathsf K P^\pm$, use the writing commands to get both $\mathsf K D^\pm$ in one step. Apply (21) and abstract over $x$ for a total of $C+2$.

The object $Z$ is now valid. For $P\to A$, assume $\mathsf K P^-,\mathsf K D^+$. Reading gives $\mathsf K P^+$, contradicting (18). For $A\to P$, assume $\mathsf K D^-,\mathsf K P^+$. Writing gives $\mathsf K D^+$, contradicting (21). Abstract each direction, then introduce the conjunction and universal, costing at most $C+4$. Keeping the old premises, we have an available valid witness and

$$
 \forall x\;(x\in Z\leftrightarrow A(p,x))
$$

at cost at most $(2C+1)+3+(C+3)+(C+4)\le 10(C+2)$. Here $x\in Z$ denotes raw membership. Section 8 handles higher extensional membership.


## 7. Induction and bounded numerical witnesses

### 7.1 Induction costs independent of the number of iterations

For a family of types $A_i$ of common rank let $l=\operatorname{rk}A_i+2$ and $D=[i;A_i,\mathsf K A_{i+1}]$. It is impossible to have

$$
 A_0,\quad D,\quad \mathsf K A_n,\qquad s(n)<T_0 ,
 \tag{27}
$$

at a usable main column $T$ if $l+2\le h$. Take the short chain (17). Keep $D,A_0$ along it from $Y^0$ to $Y^n$. At $Y^j$ suppose we have $\mathsf K A_{i+1}$, where $i=n-j-1$. Test $\mathsf K A_i$ with its final coordinate $l$ enlarged to coordinate $l+2$. For every row keeping this latter coordinate unsaturated, $i$ is still available and $A_i$ would contradict $D,\mathsf K A_{i+1}$. Thus $\mathsf K A_i$ holds at the next short column. Finally $\mathsf K A_0$ contradicts $A_0$. The short edges all start at or above $T_0>B_H$, so their rows fix all points through $B_H$ and persistence in §5.3 applies. For $n=0$ the contradiction is immediate.

In the source induction rule we have $\bar A(n)$. The base branch adds $\bar A(0)$ and the step branch adds $A(i),\bar A(i+1)$ with a successor relation. Suppose both branches close within $p$ steps. Temporarily add $A_0$. From (21) get $\mathsf K A_n$ within $C+1$ steps. For $D$ temporarily add $i,A_i,\mathsf K A_{i+1}$. One further step makes $i+1$ available. Cut on $A(i+1)$. The positive case closes immediately, and the negative case uses the step branch. After abstraction the cost is at most $p+C+3$. Apply (27). Lastly cut on $A(0)$ using the base branch. The entire rule costs at most $p+2C+4$, where $C$ uniformly bounds (21) for the formulas used. Inside the command $A_{i+1}$ denotes the type evaluated at the numerical argument $i+1$. Numbers are fixed under the action, so this is covariant without requiring an available variable for $i+1$ at the start.

### 7.2 Naming powers at fixed cost

Let $\operatorname{Grow}_c(f)$ mean the following. For any premises $\Gamma$ with an available number $x$, if adjoining a fresh available $y$ with $f(x)\le y$ gives closure within $p$ steps, then $\Gamma$ closes within $p+c$ steps. Other variables and types may occur. Once we can adjoin an upper bound, a smaller standard number may be chosen pointwise because its support is no larger. All numerical relations in the premises are invariant under simultaneous action.

Successor costs 1. For a nondecreasing $f$ with cost $c$, set $D_f(x)=f^{\circ x}(x)$. Then

$$
 \operatorname{Grow}_{c+4}(D_f).
 \tag{28}
$$

Indeed, take the numerical literal $B(i,y)$ to mean $f^{\circ i}(x)\le y$ and set $A_i=\mathsf K[y;B(i,y)]$. If adjoining $y,B(x,y)$ closes within $p$ steps, two abstractions yield $\mathsf K A_x$ at cost $p+2$. The witness $x$ gives $A_0$ in one step.

For the $D$ of (27) temporarily add $i,A_i,\mathsf K A_{i+1}$. If we also have $y,B(i,y)$, use the growth assumption to adjoin $z\ge f(y)$. Monotonicity gives $B(i+1,z)$. Introducing $A_{i+1}$ in one step contradicts its rejection. Thus the cost after adjoining $y$ is at most $c+1$. Abstract over $y$ to contradict $A_i$, then abstract over $i$ to get $D$ at cost $c+3$. Apply (27) to finish within $p+c+4$. Ranks in this argument are at most 12, so main height 16 suffices.

Applying (28) twice starting with successor gives $2x$ and $x2^x$. Preceding the latter operation with one successor gives cost at most 10 for $2^x$, including $x=0$. Taking the maximum of two available numbers costs nothing. For $v,w\le z$ every binary operation of the language is bounded by

$$
 2^{2^{2^{z+2}}} .
$$

Start at the maximum of the inputs and zero and iterate this monotone bound $l$ times for a numerical term of depth $l$. At cost at most $32(l+1)$ we may name its value or choose any standard witness bounded by that value, independently of its magnitude.

## 8. The source calculus, extensionality and true universal sentences

### 8.1 Rules of the raw calculus

Let $D$ bound the depth of all auxiliary formulas used, and put $C=4^{D+1}$. Read a tableau from leaves to root. The table bounds the extra cost over the maximum cost $p$ of the subtrees. Numerical terms have depth at most $L$.

| Rule | Extra cost at most |
| --- | ---: |
| Collision of a formula and its negation | $C$ |
| Incompatible numerical conditions | 0 |
| Cut | $C+1$ |
| Weakening, double negation, substitution of numerical equals | 0 |
| Splitting a conjunction, branching on its negation, taking an existential witness, instantiating a negated existential | 1 |
| Nonempty sorts, introducing zero | 0 |
| Naming a successor or numerical term | $32(L+1)$ |
| Numerical induction | $2C+4$ |
| Raw comprehension | $10(C+2)$ |

Cut follows from (21). For conjunction and the existential witness rule use (20) to abstract the entire subbranch once, contradicting the evidence at the parent. For a negated conjunction abstract the two branches in parallel and apply the disjunction to the two rejections. For a negated existential abstract the instance into its rejection and use the universal. Substitution for numerical equals preserves both signs by formula induction since they denote the same standard number. Standard numerical truth handles all numerical incompatibilities, including arithmetic equations. For an empty parameter slot of positive sort take an object with support zero, constantly false positive reading and constantly true negative reading. This satisfies (18). The last three costs were proved above.

The same costs apply with temporary auxiliary literals in the tableau. A standard numerical condition on the current numerical parameters can be split by its actual truth value without a logical cut. That value persists throughout the chain, so take the larger cost.

### 8.2 Controlling the cost of extensionality

Use the [extensional translation](../lean/Quotient.lean), writing $E_i(x,X)$ for translated membership when $x$ has sort $i$. Put

$$
\begin{aligned}
 E_0(x,X)&\equiv x\in X,\\
 X\sim_{i+1}Y&\equiv\forall x\,(E_i(x,X)\leftrightarrow E_i(x,Y)),\\
 E_{i+1}(X,U)&\equiv\exists Y\,(X\sim_{i+1}Y\wedge Y\in U).
\end{aligned}\tag{29}
$$

Membership in the last line is raw. Translate a formula by replacing membership atoms with the appropriate $E_i$, keeping all other logical structure. Expansion duplicates subformulas, but each descent by one sort adds only a fixed number of nodes along an individual syntax path. Pointwise equality translates exactly into $\sim$.

Here are explicit depth bounds for eliminating extensionality and translating comprehension. One level means a rule of §8.1, uniformly charged at $50(L+1)(C+2)$ steps. Only the longest branch matters.

* Reflexivity, symmetry and transitivity of $\sim$ at a fixed sort do not require recursive proofs of the same laws at lower sorts. Open the outer universal at an arbitrary counterexample and instantiate at most two given universals. The remaining propositional laws involve at most three $E$ formulas. Cut on their signs, decompose the outer conjunctions and implications and close by collisions. Each branch uses fewer than 100 levels.
* Replacement in the set position directly instantiates pointwise equivalence. In the element position, given $X\sim X'$ and $E_{i+1}(X,U)$, take a witness $Y$ with $X\sim Y$ and $Y\in U$. By the previous item $X'\sim Y$, contradicting the instance of $\neg E_{i+1}(X',U)$ at $Y$. Interchange $X,X'$ for the reverse direction. Each branch uses fewer than 500 levels. This also handles the source extensionality leaves.
* For any source formula $A$, its translation $A^{\ast}$ respects replacement by equivalent parameters of the same sort. Induct on the source logical depth, using the previous item for atoms. Negation switches directions. For conjunction decompose the two positive premises and branch on the other negated conjunction, using the corresponding subformula. For an existential take the witness on one side and instantiate on the other with that variable. Each step adds at most 20 levels. Atomic occurrences involve only numbers or two adjacent sorts, and numerical equality has its original substitution rule. Both directions fit in $1000(L+1)$ levels.
* Raw comprehension for $A^{\ast}(p,x)$ gives $X$ with $\forall x\,(x\in X\leftrightarrow A^{\ast}(p,x))$. For numerical inputs this suffices. Otherwise we need $\forall x\,(E_i(x,X)\leftrightarrow A^{\ast}(p,x))$. Cut on this defining formula. The negative branch supplies a counterexample $x$. Given $E_i(x,X)$ take a witness $y$, instantiate the raw definition at $y$, and use replacement to get $A^{\ast}(p,x)$. Given $A^{\ast}(p,x)$, instantiate the raw definition at $x$ and use $x\sim x$ to take $x$ itself as witness. Each direction adds a fixed number of instantiations, cuts and propositional decompositions, at most $3000(L+1)$ levels including replacement. Resume the translated source subtree on the positive branch, ignoring the extra raw definition.

For these generous bounds each equivalence expands into a conjunction of two implications, with at most 10 levels to decompose one equivalence. Taking an existential witness and instantiating a universal each take at most three levels. To use a derived intermediate result, cut once, attach its refutation to the negative branch, and continue with the conclusion on the positive branch. This does not enumerate the internal atoms of an expanded $E_i$. Thus a fragment of height $10^4(L+1)$ suffices per source inference. Translation commutes with substitution, so induction applies directly to the translated matrix.

### 8.3 Why every true arithmetic $\Pi^0_1$ axiom is allowed

For a bounded numerical formula $B(\vec x)$ write $b(\vec x)$ for its standard truth value as an auxiliary numerical atom. Either sign of evidence for $B$, together with the **opposite standard truth value**, closes within

$$
 P_L=1000(L+1)^2(C+2)
 \tag{30}
$$

steps. Induct on the formula.

* Numerical atoms close immediately. Negation exchanges signs. For a conjunction false in the standard sense choose a false conjunct. If true, both conjuncts are true. Apply the conjunction rules above, taking only the longest branch.
* For positive evidence for $\exists i<t\,A(i)$ when this is false in the standard sense, take a witness and split the bound condition. Use the induction hypothesis for the subformula when needed.
* For negative evidence when the existential is true, choose the least standard witness $i<t$. Section 7.2 names it within $32(L+1)$ steps. Instantiate the negated existential. The negation of the bound is impossible, and the other branch uses the induction hypothesis.

These choices depend only on numerical parameters. Standard truth is invariant under simultaneous action. If a total choice function is needed, set it to zero on inputs with no witness. Each level costs at most $32(L+1)+10(C+2)$ and logical depth is at most $L$, so (30) suffices.

Given a true $\forall x_1\cdots\forall x_k B$, negative evidence supplies $k$ successive witnesses. All are standard numbers, so (30) closes the branch. Adjoining the true sentence thus adds at most $P_L+L+C+1$ steps including the cut on the sentence. No external formal proof of that sentence is needed.

## 9. Totals and contradiction

For $L\ge1$ take

$$
 D=1000(L+1),\quad C=4^{D+1},\quad
 H=10^6(L+1),\quad
 W=10^{10}(L+1)^5(C+2) .
 \tag{31}
$$

After renumbering, $I\le4(L+1)$. In (29) each sort contributes at most 12 to logical depth along a path. Original formulas and induction matrices have depth at most $L$. Section 8.2 adds only an outer equivalence, a definition or a few negations and quantifiers. The resulting depth is below $D$. By (18) and (19) formula ranks are at most $5I+4D+2$. Abstraction, the writing and reading commands and (27) add only a constant. In §6 take $D_0=5I+4D+10$. Twenty further coordinates suffice for the other commands and the short columns, well within $H$.

For a source proof of branch depth at most $L$, §§8.1 and 8.2 charge at most

$$
 L\cdot10^4(L+1)\cdot50(L+1)(C+2)
$$

plus $P_L+L+C+1$ for each of at most $L$ true sentences. Even adding $P_L+C+10$ leaves the total below $W$. For shared derivations take the longest path to each node, since branch costs combine by maximum. Thus a proof of $F=\exists n\,R(n)$ of length at most $L$ gives closure from evidence for $\neg F$ within $W-P_L-C-10$ steps.

Suppose $R(n)$ is false for all $n<\rho$. Cut once on $F$. The negative case was just handled. For the positive case take an available witness $n$ by the existential rule. By (16) we have $n<\rho$. The standard value of $R(n)$ is false, so apply (30). The bound (16) holds at every usable column because the table has order $m=\rho+1$. Thus the empty premises close within $W$ steps.

Set $L=t_{250}$. Since $8>t_2$ and $f(n)\ge2^n$, we have $f^{\circ256}(8)>t_{258}$. From (31),

$$
 H+W<2^{10^5(L+1)}<2^{2^L}=t_{252}
 <\left\lfloor\frac{f^{\circ256}(8)-7}{2}\right\rfloor=D_{\ast} .
$$

For the first inequality take binary logarithms and use $\log_2(L+1)\le L$. Equation (15) now supplies a usable main chain of length $W$, a contradiction. This proves the uniform witness bound.

Suppose one of the listed existence statements has such a short proof. The standard full finite-type hierarchy satisfies $\mathcal T$, so the target has a witnessing finite table. Section 2 ensures that $\rho$ exists and its stable index is at most the target index. The uniform bound then gives a witnessing order $n<\rho$ for that target. This contradicts projection and the first unsaturated order. In particular the first witnessing order for $q(5)$ is $j(4)+1$, accounting for the offset of one.

Finally $t_5=65536$ and $t_6>10^{101}$, so $t_7>10^{10^{100}}$.

---

**Assumptions.** The argument uses neither I3 nor unbounded first-row periods. It requires no assertion about the proof-theoretic ordinal of BMS or the well-ordering of IBLP. The connection to BLP is the construction of actual rows with a preserved prefix in §3. A fixed finite endpoint can bound witnesses only for proofs with a size restriction. Numerals alone already rule out a common finite bound over proofs of unrestricted length.

## 10. Verification

| File | What is checked |
| --- | --- |
| [Base.lean](../lean/ProofLength/Base.lean) | Low points and congruences without assuming that high endpoints are unsaturated |
| [ShortAction.lean](../lean/ProofLength/ShortAction.lean) | From $\rho<m$ or $\xi<m$, the comparison $\rho<\xi$ and the point images and strict inequalities of §2.3 |
| [LongLine.lean](../lean/ProofLength/LongLine.lean) | The full long line of §3, preserving the initial eight steps and keeping the length as an iterate |
| [Headroom.lean](../lean/ProofLength/Headroom.lean) | Equation (12) of §4.1 and the combined theorem from $\xi<m$ to (10) |
| [small_tables.py](small_tables.py) | Independent recalculation of low constants including the extra $J_{13}(2)=16$ used for $\Sigma$ |

From the repository root, with Python 3.9 or later and Lean 4.33.1, run

~~~sh
python finite-order/proof-length/small_tables.py
cd finite-order/lean
python -X utf8 check.py --replay ProofLength.Headroom
~~~

The [verification log](verification.txt) ends with the module for §4.1. The [full Lean proof about unbounded first-row periods](../lean/Main.lean) concerns a separate statement.
