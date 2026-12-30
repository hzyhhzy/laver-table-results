# Offset Laver Scan on finite tables

[Overview](README.md) · [Python definition](ols.py) · [Finite checks](check_ols.py) · [From mark 1 to I1](one-row.md) · [Upper bound](ols-upper.md)

## 1. The rule

For input $n\ge0$, try the ordinary Laver tables $A_s$ in order, starting at $s=n+1$. Use residues modulo $2^s$ and write $\star$ for the operation in [the finite rules, §§1–3](finite.md). Each new table starts with two working cells $3,3$ and a main value $y=2^n$.

While $y$ is positive and even, scan the working cells once from left to right. At the current value $a$ put

$$
                         r=a\star(a-2).
$$

Replace each working value $u$ from this cell onward by $r\star u$, and replace $y$ by $r\star y$. Read each next cell at its new value. After the scan, append one copy of the updated last working cell and halve $y$ once. An odd $y$ returns $s$. A zero starts over in $A_{s+1}$.

The offset in the name is the two-column gap in the lookup. At mark 1, BLTY reads exactly the same number of cells per round. Its first two cells are $1,1$ and its lookup is $a\star((a\star a)-1)$.

**Comparison theorem.** Write $J=1$, $L=J\star J=2$ and use juxtaposition for composition of rows. For a position $i$, write $L(i)=\nu(L\star 2^i)$, where $\nu$ counts trailing zero bits with $\nu(0)=s$. In a given table, if $L(n)+1<s$ and OLS succeeds there on $L(n)+1$, then $\mathrm{BLTY}_1$ succeeds there on $n$. In particular, using the stable value of the position $L(n)$ when it exists,

$$
                 \mathrm{BLTY}_1(n)\le \mathrm{OLS}(L(n)+1)
$$

whenever the right side is defined. We will also show that PA proves

$$
 \operatorname{Tot}(\mathrm{OLS})
       \ \Longrightarrow\ \operatorname{Tot}(\mathrm{BLTY}_1).
$$

The [one-row proof](one-row.md) gives the ensuing reflection lower bound. The change of input matters. The first values of OLS are $1,2,5$ on $0,1,2$. For mark 1, input 1 fails at every order through 16.

## 2. A table always finishes

For $n=0$ the initial odd value returns 1 immediately. Otherwise $s\ge2$. At a cut let $N$ be the composite of the reads already received by the cell there, starting at the identity $0$. Set $K=NL$. The entry and the read are

$$
                 a=K\star J=K+1,\qquad d=K-1,\qquad e=a\star d .
$$

Indeed $L\star J=3$ and acting on the entry left-composes its history. Projection to order 2 gives $N\equiv0$, $K\equiv2$ and $a\equiv3\bmod4$ throughout. To see the induction, $d$ is odd and the first position moved by $e$ is

$$
                  \nu(e)=a(0)=K(1)\ge2 .
$$

Thus every action is divisible by 4. In particular $a-2$ needs no special convention in the program.

An even action $R$ changes the height $a(0)$ to $R(a(0))$, by $(R\star a)R=Ra$ and $R(0)=0$. The cell's own read strictly raises this height until saturation at $s$. The other reads never lower it. A copy inherits the new height, so the minimum reaches $s$ within $s$ rounds if the trial continues that long. All later reads are the identity. At most $s$ further divisions are possible. Thus a trial ends within $2s$ rounds.

For example, at input 2 the first scan reaches position 4 before the division, truncated at the order. Orders 3 and 4 therefore fail. In order 5 the positions at successive round boundaries are $2,3,3,2,1,0$. Here the last zero is the position of an odd main value, so the trial succeeds.

## 3. Moving a predecessor across a product

Use $X\mid Y$ for the existence of a row $F$ with $Y=FX$. Both factors divide a product on the right because $XY=(X\star Y)X$. Applying a fixed row on the left preserves this divisibility. Division here concerns the composition monoid.

Suppose $\nu U>\nu K$. Then

$$
                         U(K-1)\mid (UK)-1 .                       \tag{1}
$$

Start with $Z_0=U,B_0=K,D_0=0$ and take

$$
 B_{i+1}=Z_i\star B_i,\qquad Z_{i+1}=B_{i+1}\star Z_i,\qquad
 D_{i+1}=Z_i D_i .
$$

We have $Z_i B_i=B_{i+1}Z_i=UK$, $B_i=D_i\star K$ and $\nu B_i=\nu K$. The first moved position of $Z_i$ strictly increases until $Z_i=0$. At that stage $UK=D_i\star K$ and $D_i=HU$ for some $H$. If $U=0$, take $H=0$ directly. By the definition of composition,

$$
                 (UK)-1=D_i(K-1)=H U(K-1).
$$

This proves (1) with a finite recipe for a witness.

In §2 take $U=N$ and apply (1) to $NL$. Since $L-1=J$, we get $d=hJ$ for some row $h$. Also $dJ=Kd$ since $d\star J=K$. In particular

$$
          d^2=(d\star h)dJ=(d\star h)(K\star h)KJ,\qquad
                          KJ\mid d^2.                              \tag{2}
$$

## 4. Pairing two complete scans

Take two consecutive OLS rounds and fix a cell present in the first. Write $P,Q$ for the actions of the cells strictly to its left in the first and second round respectively. Let $B$ be its history including the seed $L$ before these rounds. The first read has $K=PB$, $a=K\star J$, $d=K-1$ and $e=a\star d$. Put

$$
             E=Q\star e,\qquad A=Q\star a,\qquad D=Q\star d .
$$

Then $E=A\star D$. If the second read is $e'$, the composite through this cell over the two rounds is

$$
                         e'QeP=e'E\,QP.
$$

Consequently the pair can be treated as one left-to-right scan with local action $e'E$. The history just before the second read is $z=EQK$ and $z\star J=E\star A$. The first moved position of $EQ$ is at least 2, while $\nu K=1$. Hence

$$
                 E\star(Qd)\mid EQd\mid z-1
$$

by (1). Apply $E\star A$ to this divisibility and use left distributivity. This gives $E\star(A\star(Qd))\mid e'$. Appending $E$ on the right shows that $e'E$ has right factor

$$
 \begin{aligned}
    E(A\star(Qd))&=(A\star D)(A\star(Qd))\\
                 &=A\star(DQd)=A\star(Qd^2).
 \end{aligned}
$$

By (2) it therefore has the further right factor

$$
             \boxed{((QK)\star J)\star((QK)J)} .                    \tag{3}
$$

This is exactly the BLTY read at the grouped history $QK=QPB$. A cell born only for the second round contributes one extra action at the right. The last cut, after all cells, receives the entire two-round product.

## 5. Matching histories and decrements

Index rounds from 0. Compare round $t$ of mark 1, which reads $t+2$ cells, with rounds $2t,2t+1$ of OLS. In the grouped scan, match the first $t+2$ cells and let BLTY skip all extra cells. Unused cells on the right receive every read to their left. Their first activation therefore gives exactly the required copy.

At corresponding cuts the OLS histories include the seed $L$. Write them as $\widehat K_i=M_i K_i$, where $K_i$ are the BLTY histories. Initially all $M_i=L$. As in [the comparison lemma](finite.md#5-comparing-scans-without-multiplying-inequalities-for-rows), keep consecutive corrections related by left factors. This applies also at an extra terminal cut. At a simultaneous read with $\widehat K=MK$, the grouped action $\widehat r$ has right factor $M\star r$ for the BLTY action $r$, since

$$
 M\star(KJ)\mid MKJ,\qquad M\star(K\star J)=(MK)\star J
$$

and (3) applies. This works on a skip with $r=0$ as well.

For detail, write $\widehat r=F(M\star r)$ and $M_j=D_j M$ at the current and later cuts, with $D_i=0$ at the current cut. Set $M'_j=(\widehat r\star D_j)F M$ there. Then $\widehat r M_j=M'_j r$. The left factors between successive later cuts are simply acted on by $\widehat r$. Earlier cuts are unchanged. This proves the comparison by induction, including $L\mid M_j$. At the terminal cut, if $P_*,Q_*$ are the full OLS scans, $S$ is the BLTY scan and $M,M'$ are the old and new terminal corrections, we have

$$
                      Q_*P_*M=M'S,\qquad L\mid M'.                 \tag{4}
$$

**Spacing.** Unsaturated consecutive values of $L$ differ by at least two. Put $E_k=2^k-1$. Then $E_k(0)=k$ and $E_k(1)=k+1$ for $k+1<s$, since $E_k\star2=2^k\star2^k$ and [the first-move formula](finite.md#2-from-columns-to-positions) applies. The row $L\star E_k$ sends $L(0)=0$ and $L(1)=2$ to $L(k)$ and $L(k+1)$ respectively. Strict increase before saturation proves the claim when $L(k+1)<s$. The same spacing holds for any row with right factor $L$.

Let $x>0$ be the current BLTY position and $z$ the OLS position, with $z\ge M(x)+1$. Suppose the OLS trial succeeds. Its first scan has no saturation, so

$$
                         P_*(z)-1\ge P_*(M(x))>0.
$$

The trial must therefore perform the second scan. Using (4) and spacing gives

$$
 \begin{aligned}
 z'&=Q_*(P_*(z)-1)-1\\
   &\ge M'(S(x))-1\ge M'(S(x)-1)+1 .
 \end{aligned}
$$

All values on the right before decrement are unsaturated because the actual second scan is. This also precludes saturation on the BLTY side. Thus each positive BLTY position can be continued, and OLS cannot finish first. The case of BLTY input zero is immediate. This proves the fixed-table result.

## 6. Removing the hypothesis about the input shift

If OLS is total, the first read $3\star1=4$ gives an unsaturated action of row 4 on every positive position in a sufficiently high table. Position zero is immediate. Write $c_i=J^i(0)$, using composition powers. Here and in §7 a numeral used as a row acts on positions, and powers of rows are composition powers. Since $3J=4\cdot3$ with the dot denoting composition,

$$
                       c_i\le 3(c_i)=4^i(2).
$$

For each $i$ the right side exists by finitely many applications of row 4, increasing the order whenever necessary. Thus arbitrarily long initial segments of the strictly increasing critical orbit exist. From $LJ=J^2$ it follows that $L(c_i)=c_{i+1}$ for $i\ge1$. Monotonicity gives the stable value of $L(n)$ for every $n$. Any successful order for input $L(n)+1$ already sees this stable value. All these arguments use finite computation witnesses and induction available in PA. This proves the totality implication.

**Position orders.** Where the position actions are everywhere defined, take the direct limits of the chains of positions under the successive complete scans, before the decrements. Equation (4) gives the order embedding

$$
                        [t,x]\longmapsto [2t,M_t(x)]
$$

from mark 1 into OLS. For example, under [the upper bound](ols-upper.md) all OLS actions exist on all positions. The corrections can be obtained from the displayed recipes in increasing table orders. Each braid projects to the smaller braid, possibly with extra identity factors. Thus the corrections are compatible. At each finite stage their actions are finite, since $M_t$ is a right divisor of the full OLS history including the initial $L$. Equation (4) gives well-definedness and strict increase. The comparison leaves equality of the two order types open.

## 7. Why input 3 already reaches a large threshold

Let $q(k)$ be the least order at which row 1 has period $2^k$. In any successful trial of $\mathrm{OLS}(3)$ we have

$$
                            q(q(5))<s .
$$

Here is a finite-table derivation. With $s=4$ the first action already saturates position 3. For $s\ge5$ the first action 4 sends position 3 to 4. Write $K=4L$, $a=K\star J=4\star3$, $d=K-1$ and $r=a\star d$. The second read of the first scan and the first read of the next scan both use $r$. The identities

$$
             a(0)=K(1)=3,\quad a(1)=4,\quad d(0)=1
$$

follow from projection through order 5 and $K(0)=0$. From $ra=ad$, $dJ=Kd$, $aK=KJ$ one obtains

$$
     r(4)=a(d(1))=a(3)=K(2)=4(4)=J(4).
$$

For the last step, $LJ=J^2$ gives $L(c_i)=c_{i+1}$ for $i\ge1$. Then $3L=LJ$ gives $3(c_i)=c_{i+1}$ for $i\ge2$, and $4\cdot3=3J$ gives $4(c_i)=c_{i+1}$ for $i\ge3$. Here $c_1=1$, $c_2=2$, $c_3=4$.

The output before the first division is at position $a(3)=J(4)<s$. Strict increase before saturation gives $a(2)\le a(3)-1$. The next scan therefore starts at position at least $a(2)$, without needing to compute that position. Its first read already yields at least

$$
 \begin{aligned}
         r(a(2))&=a(d(2))=a(K(3))=K(J(3))\\
                 &>K(4)=4(L(4))=J(J(4)).
 \end{aligned}
$$

The strict comparison uses $J(3)>4$ and non-saturation in a successful trial. Whenever $J(i)<s$, the period criterion gives $J(i)+1=q(i+1)$. Thus $J(J(4))+1=q(q(5))$, proving the bound.
