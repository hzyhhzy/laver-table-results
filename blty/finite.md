# Branching Laver Table Yarn on finite tables

[Overview](README.md) · [Definition in Python](blty.py) · [Bounded checks](check.py) · [Next part](synchronization.md)

## 1. The numerical problem

Use the ordinary binary Laver table of order $s\ge1$. Take representatives $0,\ldots,m-1$ for $m=2^s$, with 0 standing for the last row or column. Its operation satisfies

$$
  0\star b=b,\qquad a\star 0=0,\qquad
  a\star(b+1)=(a\star b)\star(a+1)
  \quad (a\ne0).
$$

Table arguments use residues. In particular $a\star1=a+1$. The code can recurse on these equations. For a positive row the entries up to the first zero strictly increase above the row index. In computing the next entry one therefore calls either row 0 or a strictly larger row, after computing a smaller column in the original row.

Given natural numbers $n,x$, try orders $s=x+1,x+2,\ldots$ in turn. At each new order start with a list containing just $(1,n)$ and with $y=2^x$. While $y$ is positive and even, do the following.

1. Simultaneously replace each $(a,d)$ with $d>0$ by $(a,d-1),(a,d)$. Keep $(a,0)$ as it is.
2. Scan the new list from left to right. Upon reading $(a,d)$, take $r=a\star((a\star a)-1)$. Replace every $(u,k)$ from this cell onward by $(r\star u,k)$, and replace $y$ by $r\star y$. The next cell is read **after** these changes.
3. Divide $y$ by two once, after the entire scan.

If $y=0$, try the next table. If $y$ is odd, return $s$. Write this partial function as $\mathrm{BLTY}_n(x)$ and its diagonal as $B(x)=\mathrm{BLTY}_x(x)$. In particular $\mathrm{BLTY}_n(0)=1$. A success certifies a table order. It need not give the number of scans.

## 2. From columns to positions

Let $\nu(z)$ be the exponent of 2 dividing a nonzero residue and put $\nu(0)=s$. The action of row $a$ on positions is $a(p)=\nu(a\star 2^p)$ for $0\le p\le s$. The following facts are about ordinary finite tables. See [Dougherty and Jech, *Finite left-distributive algebras and embedding algebras*](https://arxiv.org/abs/math/9209202) for their finite algebra background.

* Projection modulo $2^v$ preserves the table operation. The length of a row period is a power of two. When the order grows by one the period stays the same or doubles.
* $\nu(a\star z)=a(\nu(z))$. Indeed, in order $v$ the value is zero exactly when its period divides $z$.
* The map on positions is nondecreasing and strictly increasing up to saturation at $s$. Its first moved position is $\nu(a)$, with the convention that $s$ is the identity case.

For the last assertion, the exponent of the row period starts at 0 and increases by at most one at a time. The value $a(p)$ is the last order at which that exponent is at most $p$, so distinct unsaturated values are strictly ordered. In the projection to order $p+1$ the row is the identity if $p<\nu(a)$. If $p=\nu(a)<s$, the row is $2^p$, whose period is at most $2^p$. This proves the assertion, including $a(p)\ge p$. We also use

$$
       a(\nu(a))=\nu(a+2^{\nu(a)})\qquad (a\ne0).
       \tag{1}
$$

To see (1), put $u=2^{\nu(a)}$ and $d=\nu(a+u)$. In orders $d$ and, if available, $d+1$, the projected row is $b=2^d-u$. Its first $u$ entries are $b+i$ reduced in the table. Indeed at $0<i<u$ the row $b+i$ has period at most $u-i$ in order $d$. Its period in either table therefore divides $u$. Since $u\mid b$, the recursion gives the next entry $b+i+1$. This computes the valuation at column $u$.

Consequently the position $p=\nu(y)$ of the main number changes under a successful scan of composite action $Q$ by $p\mapsto Q(p)-1$. One must check for saturation **before** subtracting. An application cannot undo saturation. For fixed scans a smaller initial position succeeds whenever a larger one does. A successful computation persists in all larger tables by projection.

## 3. Two products

Write $J=1$, $a\triangleright b=a\star b$ and $ab=a\star(b+1)-1$. Juxtaposition composes left translations, with the right-hand factor acting first. In particular $J^k$ denotes $k$ compositions. The empty word $I$ acts as row 0. The identities we use are

$$
\begin{aligned}
   (X\triangleright Y)X&=XY,\\
   (XY)\triangleright Z&=X\triangleright(Y\triangleright Z),\\
   X\triangleright(YZ)&=(X\triangleright Y)(X\triangleright Z).
\end{aligned}
\tag{2}
$$

Here is a verification of the word convention. Left self-distributivity allows the adjacent replacement $ab\leadsto(a\star b)a$ without changing the composite left translation. If neither row is 0 the first entry strictly increases or becomes 0. Repetition and deletion of identity rows reduce two rows to one. Its index must be $a\star(b+1)-1$ by evaluation on 1. Applying a row $c$ to both entries respects each replacement by left self-distributivity, and respects deletion since $c\star0=0$. This gives the last identity, and the first two follow from left self-distributivity and composition. In a word calculation $X\triangleright Y$ acts letter by letter on the word $Y$. No inverse to a row is needed.

The same equations hold for words of elementary embeddings when application acts on graphs. For membership traces we use them as equations of **left translations**, including translations of a variable, without claiming that composition is an operation on traces.

## 4. Histories and a bound for a single table

Give each cell a permanent identity. The left copy continues the old cell, the right copy is new. The history at a cut is the composite of all earlier reads at or to the left of that cut, in time order. Just before a read include the current round's already scanned cells. New cells copy the old left neighbor's history. Thus by induction the current row entry is $a=T\triangleright J$ where $T$ is its history. From (2),

$$
       TJ=aT,\qquad \overline{TJ}=a\star a-1,\qquad
       U(T)=(T\triangleright J)\triangleright(TJ).
       \tag{3}
$$

Here a bar takes the row representing a composite word. Indeed $\overline T=a-1$, so $\overline{aT}=a\star a-1$. The row used by the program is exactly $U(T)$.

The first moved position of $X\triangleright Y$ is $X(\nu(Y))$ by definition of the position action. Inductively every history fixes position 0, so $a$ is odd and $TJ$ first moves position 0. Hence $r=U(T)$ first moves

$$
                  h=a(0)=\nu(a+1)=T(1)\ge1 .
$$

In particular $r$ is even. If an even row $R$ acts on a cell, the new value of $h$ is $R(h)$, by $(R\triangleright a)R=Ra$ at position 0. Each cell strictly increases its own $h$ unless $h=s$. No other read decreases it. After at most $s$ scans every cell has $h=s$ and all reads act as the identity. At most $s$ more divisions are possible. Thus a table is decided within $2s$ rounds. Each split at most doubles the list length. This gives a primitive recursive single-table test, even for variable initial mark. It gives no bound on the search through orders.

When all rounds are generated independently of a main input, the descendants of a cell of mark $d+1$ consist of a succession of blocks of mark $d$. Each block starts with the old left copy at the next split of the continuing right end. Order here means the permanent left-to-right order in the union of the finite lists. The mark-0 case gives one cell. The order type at mark $n$ is therefore $\omega^n$. At round count $t$ the number of cells of mark $n-i$ is $\binom ti$ for $0\le i\le n$, by Pascal's identity. The order of the cells is separate from any ordinal assigned to the main computation.

## 5. Comparing scans without multiplying inequalities for rows

For formal words write $V\mid W$ if $W=FV$ for a word $F$, proved by (2) and the monoid laws. Both factors right-divide a product since $XY=(X\triangleright Y)X$. The comparison below works before evaluating the words in a particular table.

**Comparison lemma.** On the list generated by BLTY, a smaller computation may skip any cell, or at its own history $T$ read

$$
                (T\triangleright J)\triangleright V,\qquad V\mid TJ.
                \tag{4}
$$

In particular it may use $U$, or read the square of the entry $a\triangleright a$, as $a\mid TJ$ follows from $TJ=aT$. Here the second argument in (4) for the square is the one-letter word $a$. This square is also $T\triangleright L$ for $L=J\triangleright J$.

For any fixed choices the actions $\widehat Q_t,Q_t$ of the original and smaller computation obey

$$
   \widehat Q_t M_t=M_{t+1}Q_t,\qquad M_0=I,
   \tag{5}
$$

with explicitly constructed correction words. This remains true for arbitrarily many insertions and delayed activations.

**Proof.** Start one round with histories $\widehat C_i=M_i C_i$ at successive cells, where $M_i=N_iM_{i-1}$. In this proof the subscript indexes cuts in a single round, with $M_0=I$ at the empty cut. The end correction is the correction indexed by time in (5). At birth both histories copy the left cut. Copy its correction as well, taking the new $N_i=I$. The next old $N$ remains valid. A cell always skipped has the history of the preceding active cut and can be used for the first time in any later round.

Let $\widehat P,P$ be the actions already made in this round, with $\widehat P M_{i-1}=M'_{i-1}P$. Put $Z=\widehat P\triangleright N_i$, $X=ZM'_{i-1}$. Then $\widehat P M_i=XP$ and the read histories satisfy $\widehat T=XT$. If $r$ is (4), then

$$
 X\triangleright V\mid X\triangleright(TJ)\mid XTJ
$$

and $X\triangleright(T\triangleright J)=\widehat T\triangleright J$. Hence $\widehat r=G(X\triangleright r)$ for an explicit word $G$. On a skip take $G=\widehat r$, $r=I$. Now

$$
      \widehat r\widehat P M_i=G(X\triangleright r)XP
          =GZ M'_{i-1} rP .
$$

Set $N'_i=GZ$, $M'_i=N'_i M'_{i-1}$. This propagates both the prefix equation and the corrected histories. The final cut proves (5).

**Numerical consequence.** If the larger position is at least $M_t(p)$ at the start of a round, its success keeps $M_{t+1}(Q_t(p))$ unsaturated. Strict increase up to saturation gives

$$
          M_{t+1}(Q_t(p))-1\ge M_{t+1}(Q_t(p)-1)
$$

for $p>0$. When the larger computation stops successfully the smaller has already succeeded or succeeds at that step. For $k$ initial skipped rounds, use $x+k$ on the larger side and start the smaller side formally at $x+k$ with identity scans. The smaller position is then $x$ at the first active round. Its work may start in any cells unused so far.

**Substitution into chains.** The equality (5) also holds as a left action on any algebra with (2). For a chain of generators $e_t$ satisfying $e_t=(\widehat Q_t\triangleright J)(e_{t+1})$ set $e'_t=(M_t\triangleright J)(e_t)$. Here parentheses at a generator mean substitution. Since $\widehat Q_t M_t=M_{t+1}Q_t$ and substitution distributes over terms, we have $e'_t=(Q_t\triangleright J)(e'_{t+1})$ and $e'_0=e_0$.

## 6. Marks, inputs and the diagonal

Couple a smaller mark $k$ to a larger one $n\ge k$. Maintain ordered matched cells with the larger mark at least the smaller. If both split, match both children in order. If only the larger splits, match the left child to the old mark-0 cell. Ignore all remaining large cells on the small side. At a simultaneous insertion both sides copy the left cut, so §5 applies. Consequently

$$
 s\text{ succeeds for }(n,x)
 \quad\Longrightarrow\quad
 s\text{ succeeds for }(k,z)
 \qquad (k\le n,\ z\le x).
 \tag{6}
$$

The inequality concerns the least successful **order**. It need not be strict. This proof and the single-table bound are formalizable in PA. In particular

$$
 \operatorname{Tot}(B)\quad\longleftrightarrow\quad
       \forall n\,\forall x\,\exists s\ \mathrm{Success}(n,x,s).
$$

For the forward direction use the diagonal at $\max(n,x)$. For each $n\ge1$, totality at that mark and also totality of the diagonal imply totality at mark 1. The same monotonicity gives the older reduction from marks $n\ge3$ to mark 3.

## 7. Relation to finite Laver Table Yarn

Here is a separate comparison that explains the name. Use the triangular convention of [*Notes on Laver Tables*, Definitions 4.13–4.14](https://arxiv.org/pdf/2501.06733#page=39) with the stage words of [Cao, §4](https://github.com/ZhiqiuCao/AI-for-googology/blob/main/googology-related-en/09_Yarn_Function_Totality_and_Uniform_Arithmetical_Reflection.pdf). In its finite-register form, the order-$d$ algorithm begins with $d$ entries equal to 1. Reading the current $b$ applies it to the main column, sets itself to $b\star b$, and replaces a later entry $c$ by $1+b\star(c-1)$. Divide the main column once per scan. To see the triangular recurrence, append a final cell to a prefix with actions $P_t$. The final cell $b_t$ before the prefix starts satisfies

$$
 b_0=J,\quad z_t=(P_t\triangleright(b_t-1))+1,\quad
 b_{t+1}=z_t\star z_t .
$$

The last cell contributes $z_t$ after $P_t$. If $z_t=W_t\triangleright J$, then $b_{t+1}-1$ is the row of $W_t J$ by (3). Thus $W_0=I$ and $W_{t+1}=P_{t+1}\triangleright(W_t J)$. Unrolling gives the ordered factors $(P_t\cdots P_r)\triangleright J$, $r=1,\ldots,t$, of $W_t$. The first full scan is $J^d$.

After this first scan store $u=b-1$ at each cell. The initial values are $J$. If the current value is $v$, read $r=v\triangleright J$, update the stored value to the composition $rv$, and apply $r$ to all later stored values. Indeed $r=v+1$ and the updated value is $r\star r-1$.

This process satisfies (4), although its stored values have changed. At the start of a scan let the prefix histories be $C_i=L_i C_{i-1}$, with $C_0=I$. The invariant is $u_i=(C_i\triangleright J)L_i$. Initially $L_i=I$. At the $i$th read let $P$ be the current left action, $T=PC_i$, $H=T\triangleright J$, $W=P\triangleright L_i$. Thus $v=HW$ and

$$
      r=H\triangleright(W\triangleright J),\qquad
      W\triangleright J\mid WJ\mid TJ .
$$

Here $T=WPC_{i-1}$, so $W\mid T$. The update has $C'_i=rT$, $L'_i=rW$, since $C'_{i-1}=PC_{i-1}$. The invariant follows from $(r\triangleright H)rW=rHW=rv$.

Thus mark 1 already accommodates any fixed finite number $d$ of these registers. Skip $d$ rounds and then use $d$ cells permanently, skipping extra births. To restore the initial scan we need the finite stable value of $J^d(x)$ at each $x>0$. Totality for any BLTY mark supplies stable values of $L$ on all positive positions, since $L$ is the first read. As $LJ=J^2$ and $J(0)=1$, this supplies arbitrarily long initial segments of the strictly increasing orbit $c_i=J^i(0)$. Monotonicity gives all $J(p)$, hence $J^d(x)$. Start the comparison with BLTY input $d+J^d(x)-1$, increasing the table order if necessary.

This proves the implication of numerical totality, uniformly in $d$. It does not identify the BLTY cell order with the Yarn direct limit, or compare functions with different output conventions pointwise. For the reflection lower bound see [the one-row proof at mark 1](one-row.md) or the older [synchronized schedule at mark 3](synchronization.md).
