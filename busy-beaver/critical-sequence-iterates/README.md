# Iterating $q$ along the critical sequence · [中文版](README.zh-CN.md)

Let $q(a)$ be the first order at which row 1 of an ordinary Laver table has period $2^a$. The following binary blank-tape bounds hold under I3. For each fixed iteration count the arithmetic argument only requires the indicated finite chain of thresholds to exist.

| States | Step bound | Proof and table |
|---:|---|---|
| 27 | $BB(27)>q^{\circ5}(5)$ | [Right powers](markerless/README.md) · [Table](markerless/R9-27.txt) |
| 29 | $BB(29)>q^{\circ13}(5)$ | [Right powers](markerless/README.md) · [Table](markerless/R17-29.txt) |
| 30 | $BB(30)>q^{\circ29}(5)$ | [Right powers](markerless/README.md) · [Table](markerless/R33-30.txt) |
| 34 | $BB(34)>q^{\circ125}(5)$ | [Seven squarings](bb34/README.md) · [Table](bb34/transitions.txt) |
| $34+n$ | $BB(34+n)>q^{\circ(2^{7+n}-3)}(5)$ | [Family](family/README.md) · [Generator](family/generate.py) |
| 37 | $BB(37)>q^{\circ q(5)}(5)$ | [Counter and stronger bound](bb37/README.md) · [Table](bb37/transitions.txt) |

The family takes every integer $n\ge0$. The separate 37-state counter machine uses the first-success formula twice, once to determine the required counter length and once to find the first input that produces it.

## Why the critical-point count ends in minus one

Fix an I3 embedding $j$, let $\kappa_0=\operatorname{crit}(j)$ and $\kappa_{s+1}=j(\kappa_s)$, and enumerate the generated critical points in increasing order from $\gamma_0=\kappa_0$. The first-row threshold formula is $j(\gamma_{a-1})=\gamma_{q(a)-1}$. Put $E_0=1$ and $E_{s+1}=q(E_s)$. The first three thresholds give $E_1=2$, $E_2=3$, $E_3=5$. Induction now gives $\kappa_s=\gamma_{E_s-1}$ and, for $s\ge3$, $E_s=q^{\circ(s-3)}(5)$. Exactly $E_s-1$ points precede $\gamma_{E_s-1}$. [Threshold formula and indexing](../../period-thresholds/row-17/proof.md#reading-a-threshold-from-a-critical-point)

## Doubling the critical-sequence index in a finite table

At order $n$, the table has width $W=2^n$. Use positive representatives $1,\ldots,W$, with $W$ representing zero. Write $L_a(y)=a\star y$ and $z_s=L_1^{\circ s}(1)$, so $z_0=1$. Left self-distributivity makes each $L_a$ an endomorphism. Since $a\star1$ is the successor of $a$ modulo $W$, the element 1 generates the table. An endomorphism $H$ is therefore $L_{H(1)-1}$, with row index 0 read as $W$. Apply this to $H=L_1^{\circ s}$ to get

$$
z_{2s}=(z_s-1)\star z_s .
$$

The first order at which $z_s$ is nonzero is $E_s$. For $s=0$ this order is 1. If the first nonzero is at order $e$, its projection to order $e-1$ is zero, so its representative at order $e$ is $2^{e-1}$. At every later order its 2-adic valuation is still $e-1$. In each row the zero columns are the multiples of the period, and the period is a power of two. Thus $z_{s+1}=1\star z_s$ first becomes nonzero when the period of row 1 exceeds $2^{e-1}$. The period at most doubles from one order to the next, so that order is $q(e)$. This proves the induction. [Finite-table periods and projections](https://arxiv.org/abs/math/9209202)

## What the machine tests

The stack computes $Z(0,v)=v-1$. For $u>0$, $v\ge2$, it returns zero if $v-1$ is a power of two and otherwise computes $Z(Z(u,v+1),u)$. If $0<u<W$ and $2\le v\le W+1$, and $C$ is the least power of two at least $v-1$, then

$$
Z(u,v)=W-\bigl((W-u)\star(C+1-v)\bigr),\qquad 0\le Z(u,v)<u .
$$

Lexicographic induction on $(u,C+1-v)$ proves the formula and termination. The inner call decreases the second coordinate. Its result is strictly less than $u$, so the outer call uses a smaller first coordinate. [Proof of the unary arithmetic lemma, §2](../q5-27/proof.md)

For positive even $p$ put $T(p)=Z(p+1,p+1)$ and put $T(0)=0$. In any width $W\ge p+2$, take $r=W-p-1$ and $F=L_r$. Row $r$ has period a power of two at most $p+1$. Since $p+1>1$ is odd, this period divides the least power of two at least $p$. In the formula for $Z$, we may therefore replace column $C-p$ by $W-p=F(1)$. Hence $T(p)=W-F^{\circ2}(1)$, an even number by projection to width 2. Applying the same identity to $F^{\circ2},F^{\circ4},\ldots$ gives

$$
T^{\circ d}(p)=W-F^{\circ 2^d}(1).
$$

If an iterate sends 1 to $W$, it is the constant-zero endomorphism $L_{W-1}$, and the identity continues to hold with $T(0)=0$.

Fix any integer $d\ge1$ and put $m=2^d$. If $E_m$ exists, then $z_m=W/2$ at width $W=2^{E_m}$. We can decide **all** even trials $2\le p\le W-2$ in this one table. The corresponding $r=W-p-1$ is odd. For any endomorphism $H$, we have $H(r)=W$ exactly when $H(1)=W$, since an odd column can be a multiple of the row period only if that period is 1. Let $G=L_{r-1}$ (the identity for $r=1$). Since $G(1)=r$ and $G$ preserves the product,

$$
F^{\circ m}(r)=G(L_1^{\circ m}(1))=G(W/2).
$$

For $r>1$, row $r-1$ has period strictly smaller than $W$, hence dividing $W/2$. Thus $F^{\circ m}(r)=W$. Applying the odd-column test to $H=F^{\circ m}$ gives $T^{\circ d}(p)=0$. For $r=1$ we have $F=L_1$ and $T^{\circ d}(p)=W-z_m=W/2$. Consequently the **first successful even input** is $p=W-2$, and its return value is $W/2$.

## Stack and copier invariants

Here $K_i$ denotes state $i$ of the [shared arithmetic routine](verify.py). See the [34-state map](bb34/roles.json) for the physical numbers. The [right-power machines](markerless/README.md) exchange the labels 1 and 8 and use literal state numbers in their proof.

1. **Arithmetic stack.** A positive active value $u$ occupies $u$ ones. A pending argument $v$ occupies $v-1$ ones, with a zero between fields. On a zero return, $K_1,K_{12}$ scan to the next nonempty field and use its length as the new active value. For a nonempty pending field, $K_{19},K_{13},K_{16},K_5,K_{10}$ count its bits. After reading $t\ge1$ bits their word is $0^{h-1}1^{t-h+1}$ with $h=2^{1+\lfloor\log_2t\rfloor}-t$. On the next bit the zero prefix shrinks by one if present. When it is empty, the counter keeps only the new trailing 1. Thus $K_8,K_6$ see a single trailing 1 precisely at a power of two. In that case $K_{17},K_{11}$ erase the operands and return zero. Otherwise $K_4,K_9$ restore the field and enter the copier.
2. **Copy and square.** For a source of length $s$, a middle block of length $L$ and a right block of length $v$, the copier yields block lengths $(s+e,L+1,s+v)$, with $e=1$ on entry at $K_{14}$ and $e=0$ at $K_3$. Each pass of $K_3,K_2,K_7,K_{15},K_9,K_{14},K_{20},K_{18}$ consumes one source bit and extends both copies. The last pass extends the middle block once. An ordinary push uses $(s,L,v)=(u-1,v_{\rm arg}-1,0)$ with $e=1$, implementing the call stack $(u,v_{\rm arg}+1,u)$. Its middle length before copying is at least 3. At a positive result $x$ followed by an artificial empty argument, the controller instead uses $(x-1,0,0)$ with $e=1$. This gives $(x,1,x-1)$. Changing the central three bits from 010 to 101 yields blocks of lengths $x+1,x$, the operands for $Z(x+1,x+1)$. The copier preserves the right edge of the pending stack, and a positive return occupies the position of the last popped argument. Each square thus moves the right edge of the active result one cell to the right.

Only a push with $u=1$ can produce a genuine empty argument. Its inner result is strictly less than 1, so the empty argument is always consumed on a zero return. A positive result followed by a deliberately inserted empty argument can therefore trigger the controller safely.

## Reproduce the checks

Run the following from the repository root to verify the machines in sequence. Each proof above gives the controller windows, state numbering and output count for its machines.

~~~console
python -B busy-beaver/verify_all.py
~~~

[All Busy Beaver machines](../README.md)
