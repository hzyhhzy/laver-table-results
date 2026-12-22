# The 3-huge proof-length bound at period 512 · [中文版](NINE.zh-CN.md)

Write $q(k)$ for the first order of a classical binary Laver table whose first row has period $2^k$. The argument has three parts.

1. **Finite tables.** Any first-row period of at least 512 gives the entire finite diagram used by the interpretation in an order $d$ strictly below $q(9)$. This calculation needs no large-cardinal hypothesis.
2. **Small witnesses.** Let $T_3$ be ZFC plus the existence of a 3-huge cardinal. For the pure membership Hilbert calculus take $L_t=f_{\varepsilon_0}(120)$ for trees and $L_l=f_{\varepsilon_0}(119)>2\uparrow\uparrow10$ for proofs with reusable lines. In each case maximize the least natural-number witness of an allowed bounded-matrix existential statement provable within budget, adjoining zero. The resulting maxima satisfy

   $$
   \max(W_t,W_l)<d<q(9).
   $$

3. **Proof length.** Suppose either that the finite event in part 1 occurs or that a 3-huge cardinal exists in the background universe. For every $k\ge9$, a $T_3$ proof of the specified sentence asserting that some first-row period is at least $2^k$ exceeds the corresponding budget. Under the second hypothesis, soundness applied to a putative proof supplies the required finite event.

Longer proofs remain possible. The result leaves $q(6),q(7),q(8)$ open.

## 1. Actions on indices

Use residues starting at 0 in $A_m$, the table on $2^m$ elements. Write $*$ for application and $a\circ b=a*(b+1)-1$ with addition and subtraction modulo $2^m$. Let $v_m$ be the 2-adic valuation, assigning $m$ to zero. A row name also denotes an action on indices

$$
 a(x)=v_m(a*2^x),\qquad \sigma a=v_m(a).
$$

The action is monotone, strictly increasing until saturation and fixes all indices below $\sigma a$. We use

$$
 (a*b)(a(x))=a(b(x)),\quad \sigma(a*b)=a(\sigma b),\quad
 (a\circ b)(x)=a(b(x)).
$$

Write $a\equiv_t b$ for congruence modulo $2^{\min(t,m)}$. It respects multiplication. Moreover

$$
 a*b\equiv_{\sigma a} b,\qquad b\equiv_t c\ \Longrightarrow\
 a*b\equiv_{a(t)}a*c .
$$

We transfer an action value across a congruence only when a known value is **strictly below** its height. See [Actions](lean/Q5Bounds/Tables/Actions.lean) and [AtlasBase](lean/Q5Bounds/Q5/Lower/AtlasBase.lean).

Take $A_m$ with first-row period at least 512 and set

$$
 j=1,\quad K=j(4),\quad Y=7,\quad \mu=Y(2).
$$

Then $j(8)<m$ and $q(9)=j(8)+1$. In $A_{17}$ the first-row period divides 16, so $m>17$. We need only $\mu\ge17$. The [low action calculation](lean/PurePivot.lean) and the application identity give

$$
 6(4)<K,\qquad Y(3)=6(2),\qquad Y(6(2))=6(4).
$$

Hence $\mu<6(2)$ and $Y(\mu+1)\le6(4)<K$.

## 2. Moving the first image past j(5)

Set

$$
 S=3*2,\quad P=S*3,\quad C=P*1,\quad Q=P*3,\quad h=P(3).
$$

[Hinge](lean/Hinge.lean), [HingeRows](lean/HingeRows.lean) and [FiveMoves](lean/FiveMoves.lean) compute

$$
\begin{aligned}
 (S(3),S(4),S(5))&=(4,K,j(8)),\\
 (P(0),P(1),P(2),P(4))&=(2,4,K,j(8)),\\
 (C(3),C(4),C(K))&=(5,K,j(8)),\\
 (Q(2),Q(4))&=(K,h).
\end{aligned}
$$

In particular $h<j(8)$. Since $\sigma S=3$, we have $S*b\equiv_3 b$. Apply $P$ on the left and use left distributivity to obtain

$$
 P*b\equiv_h S*(3*b)=3*(2*b)=2*(1*b)=1*(1*b).
$$

Now $2(2)=4$ gives $(Q*2)(K)=h$. Since $8<K$, we have $(Q*2)(8)<h$. The small-table congruence $1*3\equiv_{16}14$ lifts along $j$ to height at least $h$. Thus

$$
 Q*2\equiv_h(1*14)*2=1*15.
$$

As $j(3)=8$ and $15(3)=7$, the value strictly below $h$ is $j(7)$. This proves

$$
 j(7)<P(3)<j(8).
$$

Taking $b=1$ gives $C\equiv_h 1*2$. Since $(1*2)(8)=j(2(3))=j(6)<h$,

$$
 j(5)<j(6)=C(8)\le C(\mu)=:D .
$$

The construction in [PureFive](lean/PureFive.lean) needs only $j(5)\le D$.

## 3. Two successive moves and the cut

Put

$$
 X=8*8,\qquad G=(C\circ X)*8,\qquad M=C\circ Y\circ11 .
$$

Row 8 sends $3,4,\mu$ to $4,\mu,Y(4)$. The row $X$ fixes 3 and sends $4,\mu$ to $\mu,Y(4)$. With the shorthand $11(0,1,2)=(2,4,\mu)$ this gives

$$
\begin{aligned}
 \sigma G&=5,\qquad G(5)=M(0)=D,\\
 G(D)&=M(1)=C(Y(4)),\qquad M(2)=C(Y(\mu))=:\nu .
\end{aligned}
$$

Define

$$
 B=(C\circ Y)*(2^\mu-1),\qquad d=B(K)+1.
$$

The row $2^\mu-1$ sends $0,1$ to $\mu,\mu+1$, and $C\circ Y$ sends $0,1$ to $5,K$. Hence

$$
 \sigma B=5,\quad B(5)=\nu\ge K,\quad
 B(K)=C(Y(\mu+1))<C(K)=j(8).
$$

The strict inequality uses §1 and implies $d<q(9)$.

## 4. Avoiding the unknown value of row 9 at 5

We need a row $R$ such that

$$
 R(0)=1,\quad R(1)=2,\quad \nu<R(2),\quad R(9(3))<d.
$$

Using $B*9$ directly would require control of $9(5)$. [NineTilt](lean/NineTilt.lean) first acts on row 9 from the left.

First show $8(5)<Y(3)$. Put $L=Y*3$, so $L(3)=\mu$ and $L(4)=Y(3)$. Since $4(3)=4$,

$$
 (L*4)(4)<(L*4)(\mu)=Y(3).
$$

Lifting $3\equiv_3 j\circ j$ along $Y$ gives $L\equiv_{Y(3)}8\circ8$. Hence the left side equals $((8\circ8)*4)(4)$. Write the row as $8*(8*4)$ and use $8*4\equiv_{17}12$, $12(3)=5$ and $8(3)=4$ to obtain $8(5)$.

Now set

$$
 H=Y*(8*3),\qquad Z=H*9,\qquad R=B*Z.
$$

We have $\sigma H=3$, $H(3)=\mu$ and $H(Y(4))=Y(8(5))\le Y(Y(3))=6(4)<K$. Also

$$
 9(0,1,2)=(1,2,\mu),\qquad 9(3)\le9(4)=8(8)\le8(\mu)=Y(4)<K .
$$

It follows that $Z(0,1)=(1,2)$, $Z(2)=H(\mu)>5$ and

$$
 Z(5)\le Z(\mu)=H(9(3))\le H(Y(4))<K .
$$

Since $B$ fixes 0 through 4, $R(0,1)=(1,2)$ and

$$
 \nu=B(5)<B(Z(2))=R(2),\qquad
 R(9(3))\le R(B(5))=B(Z(5))\le B(K)<d .
$$

The strict comparison is valid because $B(Z(2))\le B(K)<m$. See [pureBudget](lean/PureNine.lean).

## 5. Projection and the domain bound

Project these values into $A_d$. Given $j(5)\le D$, set $a=2^D-2^{j(5)}$ and $J=a*j$, taking $J=j$ if equality holds. This supplies

$$
 \sigma J=0,\quad J(0,1,2,3)=(1,2,4,8),\qquad J(5)=G(5)=D.
$$

Apply [gridFlexible](lean/Flexible.lean) with

$$
 (p,b,q,w,v,r)=(0,1,2,3,4,5).
$$

Use the $k=1$ instance of [NinePay](lean/NinePay.lean). The last point of the seed is at most $9(3)$, so the row $R$ from §4 keeps the grid below $d$. The conclusion of [pureNine](lean/PureNine.lean) quantifies over all required widths, lengths and subdivisions.

Here the former constraint $r=J(w)$ is relaxed to $r\le J(w)$, which allows $5<8$. In [GraphBundle](lean/Q5Bounds/Q5/Lower/GraphBundle.lean), when the graph takes $w$ to $y$, everything below the domain bound lies below $y$. After interpretation the image covers the domain bound. Here is the interleaving step from [ForcingGraphGapChain](lean/Q5Bounds/Q5/Lower/Frontend/ForcingGraphGapChain.lean).

Choose a suitable reflected height $z>v$ in the domain. As $Jq=v<z<Jv$, pullback gives a suitable height $q<x<v$ in the domain. Put $y=Jx$.

- If $z<y$, take $u=x$ and $a=z$.
- Otherwise comparability and downward closure place $y$ in the domain. From $y<Jv$ reflect to a suitable height $y<c<Jv$ in the domain, and pull back to get $x<u<v$. Take $a=y$.

Both cases give $q<u<v<a<Ju<Ja$, the interleaving required in the measure construction. Heights here are stages of the interpreted set theory. The integer indices themselves belong to finite tables.

## 6. From a diagram to the cost of a proof

The [extraction theorem](lean/Q5Bounds/Q5/Lower.lean) starts at any order carrying this diagram. Its fixed reflection derivation interprets the proof and yields a witness below that order for every allowed bounded matrix with a proof within the tree budget. For proofs reusing earlier lines, [covers](lean/CertMembershipResult.lean) pays for conversion to a tree. Since $d>0$, the sets of least witnesses with 0 adjoined have maxima below $d$.

[The membership encoding](lean/NineCert.lean) provides a sentence and truth equivalence for every $k>0$. Any coded witness $n$ includes some $i\le n$ with $2^k\le\pi_i(1)$. For $k\ge9$ that forces $q(9)\le i$. A proof within budget would give

$$
 q(9)\le i\le n<d<q(9).
$$

This argument allows the code to be larger than the index. Under the background 3-huge hypothesis, first apply soundness to the putative proof. The same finite argument then applies.

[FinalNine](lean/FinalNine.lean) gives both hypotheses, all $k\ge9$ and the bound on the two maxima. [Boundary](lean/Boundary.lean) identifies the crossing sentence with existence of the least order attaining the exact period.

## Sources

This project builds on the [2-huge lower bound](https://github.com/hzyhhzy/laver-table-results/tree/2c2f42a441600f5ccd8becdb496a7688525d76c9/two-huge) and the [3-huge upper bound](https://github.com/hzyhhzy/laver-table-results/tree/87ce95c095c13f36979001b8568db7c0a72a6381/three-huge). The Hilbert encoding, reflection, forcing and finite-table methods draw on [Adam P. Goucher's q5_bounds](https://github.com/apgoucher/q5_bounds/tree/4997b0cf25f2ae8cf2633c07cab80b379aacd09c). The first-order foundations use part of YesMetaZFC distributed with [BMS-Well-Ordering-Lean](https://github.com/EgoFakeFantasy/BMS-Well-Ordering-Lean). See the [notice](lean/Q5Bounds/Foundation/NOTICE) and [license](lean/Q5Bounds/Foundation/LICENSE).

[Overview](README.md) · [Verification](VERIFICATION.md)
