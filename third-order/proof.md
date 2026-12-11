# First-row unboundedness has no proof in third-order arithmetic

[Overview](README.md) · [中文导读](README.zh-CN.md) · [Main Lean theorem](lean/Unprovable.lean)

Let $A_m$ have carrier $\{0,\ldots,2^m-1\}$, with multiplication satisfying

$$
a*(b*c)=(a*b)*(a*c),\qquad a*1=a+1\bmod 2^m .
$$

Arguments outside the carrier are reduced modulo its size. Write $p_m$ for the least positive period of the row $b\mapsto 1*b$. We prove

$$
Z_3\nvdash U,\qquad U\equiv\forall x\,\exists m\;(p_m>x).
$$

The proof is by contradiction in the metatheory. A hypothetical finite derivation has two uses. Its ordinary soundness gives a family of finite tables with unbounded first-row periods. Its interpretation along finite chains gives a closure property for numerical witnesses. We construct chains from those very tables on which this closure property is impossible.

The operation that drives the argument is

$$
D(f)(x)=f^{\circ x}(x).
$$

We will obtain a strictly increasing $j$ with $j(0)>0$. The proof interpretation would make $j$, then $D(j)$, then $D(D(j))$ available as witness lower bounds. The last function dominates $j^{\circ x^2}(x)$. Measuring costs in **iterates of this same $j$** makes the final comparison elementary.

## 1. The object theory and the arithmetic sentence

[Language](lean/Language.lean) · [Arithmetic](lean/Arithmetic.lean) · [Calculus](lean/Calculus.lean) · [Target](lean/Unprovable.lean)

The object theory is classical third-order arithmetic with numbers, sets of numbers and families of sets of numbers. Its proofs are finite tableaux. A branch $\Gamma$ lists formulas asserted together. A proof of $A$ closes the singleton branch $\{\neg A\}$. The logical rules include cut, propositional decomposition, fresh witnesses and instantiation. Terms can be named by fresh number variables. The arithmetic rules give equality, the Peano equations and their usual elementary extensions for truncated subtraction, powers and division. A positive divisor has a remainder strictly below it. Division by zero and remainder modulo zero use the natural-number conventions of Lean.

To use induction against a counterexample $\neg A(x)$, close the two branches asserting a failure at zero or a step $A(i),\neg A(i+1)$. Comprehension introduces a fresh $X$ satisfying $\forall i\,(i\in X\leftrightarrow A(i))$, or a fresh $Y$ satisfying $\forall X\,(X\in Y\leftrightarrow B(X))$. These rules permit arbitrary formulas with parameters of all three sorts. A formula can quantify over families while defining a number set. There is no restriction by quantifier complexity.

Equality of sets is pointwise equivalence, and the family membership rule respects this equality. Equality of families is pointwise equivalence on sets. The latter suffices for substitution because a family can occur atomically only in the family position of membership. No choice schema is included.

### Coding the table

For $d=2^m$, a number $t<d^{d^2}$ stores all $d^2$ entries as base-$d$ digits. Define

$$
c_t(a,b)=\left\lfloor\frac{t}{d^{(a\bmod d)d+(b\bmod d)}}\right\rfloor\bmod d.
$$

The formula `Z3.LT.test` existentially bounds $t$, checks both table equations on the carrier and checks $c_t(1,b+1)\ne0$ for $b<x$. The singleton table causes no exception. Its code is zero. The first positive zero of a row is exactly its least positive period by [`firstZero_is_period`](../laver_table_lower_bounds/lean/LaverLowerBounds/FiniteTable.lean). [`PeriodTest.correct`](lean/Certificate.lean) packs and unpacks the table. [`Z3.LT.standard_meaning`](lean/Unprovable.lean) gives the literal statement about periods, including both outer quantifiers.

We also need this identification **inside a reduction of finite proofs**. Standard equivalence alone would not suffice. [`includeProof`](lean/Calculus.lean) compiles the finite syntax into a more generous intermediate tableau. Its numerical leaves may be any predicates of the number variables. It permits true universal numerical clauses and introduction of a numerical witness bounded by an expression built from variables, zero, successor, maximum and powers of two. [`lim_val`](lean/Arithmetic.lean) supplies such a bound for every term. We verify these stronger rules below.

[`Reduces`](lean/Bounded.lean) expresses that on an open branch either sign of a bounded formula can be supplemented with the corresponding numerical test. Here open means that no finite closure exists. For a positive bounded existential, take its fresh witness. For a negative one, introduce a bounded numerical witness to its body if one exists, choosing zero otherwise, and instantiate the negated existential. The two possible discrepancies close by the numerical diagram. This argument iterates through the bounded tests in [`FirstRow.certified`](lean/FirstRow.lean). The table-code bound is covered by a fixed tower of powers of two. [`reduceBound`](lean/Bounded.lean) handles the two outer quantifiers. Consequently a proof of our sentence yields a proof of $\forall x\,\exists m\,R(x,m)$ in the raw calculus, where $R$ is [`Above`](lean/FiniteSystem.lean), the literal finite-table condition.

### Removing extensionality from the intermediate calculus

[Quotient translation](lean/Quotient.lean) · [Exchange](lean/Exchange.lean) · [Substitution](lean/Swap.lean) · [Family comprehension](lean/ExtCollection.lean) · [Elimination](lean/Extensional.lean)

The raw calculus will use names with extra information. We account for extensionality before constructing these names. Replace $X\in Y$ by

$$
\exists Z\; (X\equiv Z\ \land\ Z\in Y),\qquad
X\equiv Z\ \equiv\ \forall i\,(i\in X\leftrightarrow i\in Z).
$$

The replacement commutes with renaming and leaves the arithmetic sentence unchanged. In an open branch take the equivalence relation generated by the asserted set equalities. Related sets cannot differ on a number, by instantiation and cut along the equality chain. They cannot differ on translated family membership either, since the same representative works. Induction on formulas now permits exchange of related set variables throughout any translated formula.

For family comprehension first form a raw family for the translated predicate. If translated membership holds, take its representative and use exchange to infer the predicate of the original set. Conversely, a set satisfying the predicate is its own representative. This proves the translated comprehension instance and discharges the extensionality rule. The other rules commute with translation. This is a transformation of derivations in Lean.

[Ordinary soundness](lean/Standard.lean) for the raw calculus uses the full structure of natural numbers, their subsets and families of subsets. In particular a putative proof of $U$ supplies the actual unboundedness needed in the next section.

## 2. From finite tables to a system of actions

[Finite-table lemmas](../laver_table_lower_bounds/lean/LaverLowerBounds) · [Smaller tables](lean/Subtable.lean) · [Compatible rows](lean/Rows.lean) · [System and seed](lean/FiniteSystem.lean)

Unboundedness supplies tables of arbitrarily large orders. From any such table one can obtain a table of every smaller order by using the top block together with zero. For the restriction from size $N$ to $K$ the injection sends zero to zero and $a>0$ to $N-K+a$. Row growth gives closure. The row period divides $N$ and fits in the remaining room, so for a nonzero row in this block it divides $K$ and $N-K$. This verifies the successor equation. Choose one table at each order. The projection theorem applies to any two choices, and at equal orders gives uniqueness of the operation.

Let $v_m$ denote the 2-adic valuation capped at $m$, with $v_m(0)=m$. At order $m$ a row $a$ acts on $x$ as

$$
a_m[x]=v_m(a*2^x).
$$

For a compatible sequence of rows $a=(a_m)$, reduction from $m$ to $r\le m$ preserves the test $r\le a_m[x]$. Hence a value strictly below its cap stabilizes. A total action $J$ is represented by such a sequence with $a_m[x]=\min(J(x),m)$ for all $m,x$. We use functions as the elements of the action system. Finite strictness below the cap implies strict increase of each such function. In particular all are inflationary.

Zero rows give the identity. Composition is represented by $a*(b+1)-1$ modulo the size. For application use the row product. The finite identities are

$$
(a*b)_m[a_m[x]]=a_m[b_m[x]],\qquad
v_m(a*b)=a_m[v_m(b)].
$$

If $a,b$ represent $J,K$, the product at $x$ is at most its value at $a_m[x]$ once $m>x$. Taking $m>J(K(x))$ makes that value strictly below $m$. Thus the product defines a total action. Choose one such action for each pair, written $J*K$. The two laws used later are

$$
(J*K)J=JK,\qquad
\operatorname{Fix}(K,c)\ \Longrightarrow\ \operatorname{Fix}(J*K,J(c)),
$$

where juxtaposition is composition and $\operatorname{Fix}(K,c)$ means that $K$ fixes all numbers below $c$. For the second law, at a sufficiently high cap the signature of the representative of $K$ is at least $c$, since a row moves its own uncapped signature. The product has signature at least $J(c)$ and fixes everything below its signature. The argument does not require uniqueness of application on functions.

Finally, constant row 1 gives the generator $j$. For each $x$, some first-row period exceeds $2^x$, so the entry at $2^x$ is nonzero and stabilizes the action. Order 1 gives $j(0)>0$. We have proved the useful implication

$$
2^x\le y\ \land\ R(y,m)\quad\Longrightarrow\quad j(x)<m.
$$

## 3. Columns and numerical costs

[Actions and hops](lean/Hops.lean) · [Long paths](lean/Columns.lean) · [Compressed paths](lean/Budget.lean)

A column of height $H$ is an increasing tuple $T_0<\cdots<T_H$. A hop $T\to V$ requires $T_H<V_0$ and, for each $2\le r\le H$, an action $Q$ such that

$$
\operatorname{Fix}(Q,T_0),\qquad
Q(T_i)=V_i\quad(i<r),\qquad Q(V_0)\le V_r .
$$

A common action $J$ preserves a hop, using $J*Q$. Hops compose. Given witnesses $P,Q$ for $S\to T\to V$, take $Q*P$. The action $Q$ fixes $S$, and

$$
(Q*P)(V_0)=Q(P(T_0))\le Q(T_r)<Q(V_0)\le V_r .
$$

Write $a_i=j^{\circ i}(0)$, $B_i=a_i$, $u=H+1$. Define

$$
R_i=j^{\circ i}*j,\quad Q_i=R_i^{\circ(u-i)},\quad
P_i=Q_0\cdots Q_{i-1},\quad L=P_{H+1}.
$$

Each $R_i$ fixes earlier $a_k$ and sends $a_k$ to $a_{k+1}$ for $k\ge i$. Consequently $(LB)_0=a_u$, and $P_r$ agrees with $L$ on the first $r$ entries of $B$ with $P_r(a_u)=(LB)_r$. This proves $B\to LB$. Common transport and composition give a path of arbitrary length. With $\delta=\sum_{i=0}^H(u-i)$ we have

$$
(L^tB)_H=a_{H+t\delta}.
$$

For the interpretation take $H=d+1$, $d\ge1$. A usable column has a hop from $B$. Use the submonoid fixing all numbers through $B_H$ for semantic actions. The witnesses between usable columns lie in this submonoid. A witness for the initial hop from $B$ can still be chosen in the full system.

Define $e(n)$ as the minimum final coordinate at height $d$ of any $n$-hop path starting at $B$ truncated to height $d$. Such paths exist by the preceding construction. Truncating an optimal path by one step shows that $e$ is strictly increasing, so $e(n)\ge n$.

A number $n$ is available at $T$ when $e(n)<T_0$. For a usable $T$, take the witness $P$ for $B\to T$ at $r=d+1$ and transport an optimal path for $n$ by $P$. Its first column agrees with $T$ through coordinate $d$, and its endpoint at height $d$ is at most $T_H$ since $P(e(n))<P(T_0)\le T_H$. Prepending the hop from $B$ gives $e(n+1)\le T_H$. More importantly, for any $r+4\le d$ there is an **inner path of $n$ hops** starting at $T$ whose final coordinate at $r+2$ is at most $T_H$. This pays for a variable number of induction steps inside a single outer column.

## 4. Interpreting a proof on finite paths

[Frames and paths](lean/Forcing.lean) · [Signed connectives](lean/Signed.lean) · [Formula interpretation](lean/Evaluation.lean)

A frame packages the actions, a height, a cost function, usable columns, hops and an arbitrary upward closed answer predicate $C$ on numbers. Parameters have supports. A parameter $p$ may be used at $T$ when its support is below $T_0$. An action $J$ sends it to $Jp$ with support at most $J(\operatorname{supp}p)$. An action fixing the numbers through its support fixes the parameter. Number parameters have support $e(n)$ and the actions leave their values unchanged. A pair has the maximum of the two supports.

A type $A(p,T)$ has a finite rank $r$, either zero or at least two. It depends only on the coordinates through $r$, is monotone in the last coordinate and is preserved by simultaneous transport of parameter and column. If $p$ is available at $T$ then $A(p,T)$ persists along a hop to $V$. For $r>0$ use the hop witness at $r$. It fixes $p$, identifies all earlier coordinates and sends $T_r$ below $Q(V_0)\le V_r$.

Products of types mean conjunction, with ranks combined by maximum. Write $K A$ for the rejection of a type of rank $r$ and $B_x E$ for rejection with a fresh argument of a type $E$ of rank $s$.

$$
\begin{aligned}
K A(p,T)&\equiv\forall J\;[ A(Jp,JT)\to C(J(T_{r+2})) ],\\
B_x E(p,T)&\equiv\forall J,x\;[
\operatorname{supp}x<J(T_0)\ \land\ E(Jp,x,JT)
\to C(J(T_{s+2})) ].
\end{aligned}
$$

The ranks increase by two. A formula has two types $A^+,A^-$ for its positive and negative evidence. Negation exchanges them. The positive type for conjunction is $KK(A^+\land B^+)$ and the negative one is $K(KA^-\land KB^-)$. For an existential with argument guard $g$, the two types are $K B_x(g(x)\land A^+)$ and $B_x(g(x)\land K A^-)$. Numerical atoms have their actual positive and negative truth values.

### Uniform finite resource bounds

Write $\operatorname{Sat}(G)$ if for every $n$ there are a frame with $H\ge n$, a path $T^0,\ldots,T^n$ of usable columns with a hop between every earlier and later column, and parameters available at $T^0$ satisfying $G$, with $\neg C(T^n_H)$. This definition is a way to argue by contraposition about uniform finite bounds. No infinite path in a single frame is required.

There are three useful rules.

1. One may spend a fixed number of hops and require a fixed minimum height, since the definition quantifies over all $n$.
2. Positive evidence and its rejection cannot both hold in such a context. Use the identity action and upward closure of $C$.
3. From $\operatorname{Sat}(G)$ one gets either $\operatorname{Sat}(G\land A)$ or $\operatorname{Sat}(G\land KA)$. The corresponding rule for a fresh argument produces either a new available $x$ with $G,E(x)$ or $G,B_x E$.

For the last rule, failure of the first alternative supplies a fixed path length $n$ where every attempted counterexample fails. Spend $n+1$ hops. To answer a challenge at the later column acted on by $J$, take the hop witness $Q$ at the challenge rank plus two and act by $JQ$ on the first $n$ hops. The two starting tuples agree on every coordinate read by the challenge. The original parameters are fixed by $Q$. The failed alternative forces $C$ at the transported endpoint. The hop inequality bounds that endpoint by the allowed output coordinate at the challenge. The fresh-argument version uses the same construction, with the challenged argument available because the bottom coordinates agree.

A guard on a name rejects both simultaneous signs and simultaneous rejections on every guarded input. In the sense of $\operatorname{Sat}$ this makes the signs exclusive and exhaustive. [`read_good`](lean/Evaluation.lean) propagates this through formulas. These facts implement classical branching, instantiation and cut.

## 5. Both comprehension rules

[Names](lean/CoreNames.lean) · [Construction](lean/BuildNames.lean) · [Transport](lean/Transport.lean) · [Legality and equivalence](lean/Comprehension.lean)

A name has a support and readings $X(J,b,x,z)$, with future action $J$, sign $b$, input $x$ and budget $z$. Moving a name by $Q$ replaces its reading at $J$ with its old reading at $JQ$. Readings increase with the budget. For a number set they transport forwards and satisfy the backward implication

$$
X(WJ,b,n,z)\ \Longrightarrow\ X(J,b,n,z).
$$

Order set names by inclusion of all readings, for **both** signs and all actions, arguments and budgets. Then $QX\preceq X$, since $JQ=(J*Q)J$. A family name transports its set input along with its other data, and its readings are monotone in this order. By induction on formulas both signs of any reading are monotone in set parameters. The reversal in the argument of a rejection is compensated by the two reversals in the definitions of the connectives. The precise induction is [`read_pos`](lean/Evaluation.lean).

Let $D_b(p,x,O)$ be the appropriate sign of the defining formula on a finite slice $O$ long enough for both signs and their rejections. Write $l,h$ for the bottom and top of $O$. Assume the parameters have support below $l$. A new name has support $h$. For a number set put

$$
X(J,b,n,z)\equiv
\exists W\;[WJ(h)<z\ \land\ D_b(WJp,n,WJO)].
$$

For a family put

$$
Y(J,b,X,z)\equiv
\exists W\;[\operatorname{Fix}(W,J(l))\ \land\
 WJ(h)<z\ \land\ D_b(Jp,X,WJO)].
$$

The fixed initial segment in the second definition matters because the input set may have been created after the defining slice. The support and transport laws follow from the action square and the formula transport laws. These are checked independently of the eventual legality guards.

To see the difficult direction of the family equivalence, absorb the common future action into $p,O$ and suppose a hop witness $Q$ fixes below $l$ and realizes the target slice $QO$. Take a family reading at budget $Q(l)$ with witness $W$. We have $W(h)<Q(l)$. Transport the formula evidence by $Q$ to obtain evidence at $QWO$ on input $QX$. Since $QX\preceq X$, monotonicity gives the same sign on input $X$. The action $Q*W$ sends $QO$ to $QWO$ and fixes everything below $Q(l)$, including the available input $X$. It therefore challenges a rejection of that sign at $QO$. The answer is bounded by $Q(Q(l))$. Assuming that $Q$ itself fixes $X$ at this step would leave a gap.

The reverse direction inserts the hop witness into the defining existential and uses the next column for the budget. For number sets the input is fixed under all actions. [`realise`](lean/Transport.lean) obtains both directions simultaneously for the two signs. [`converted`](lean/Comprehension.lean) then rules out incompatible readings and missing readings using the defining formula's guards, and verifies the quantified biconditional. This proves the guard on the new object and the two comprehension rules.

## 6. Full induction and the diagonal

[Inner induction](lean/CoreNames.lean) · [Induction rule](lean/Induct.lean) · [All rules](lean/Refutation.lean) · [Witness closure](lean/Elementary.lean) · [Numerical bounds](lean/CappedWitness.lean)

For a type $A_i$ of rank $r$, consider $A_0$, a rejection of $A_n$, and the assertion that no available step failure $A_i\land KA_{i+1}$ is possible. The last type has rank $r+4$. Availability of $n$ gives the short path of Section 3. Work backwards from the attempted failure at $n$. The step type converts a rejection at $i+1$ to a rejection at $i$ charged at $r+4$. One hop shortens this charge to $r+2$, carrying the base and step types along. After $n$ steps use $A_0$. The final answer is within the original column. This is [`inner_chain`](lean/CoreNames.lean).

Consequently a counterexample to induction in a satisfiable context produces either a failure at zero or a local step failure. A successor becomes available after one more outer hop. This proves the tableau induction rule for formulas with parameters of every sort. The proof also applies to auxiliary types with no syntactic formula.

Write $\operatorname{Grow}(f)$ when every satisfiable context with an available number $x$ extends to a satisfiable context with an available $y\ge f(x)$, retaining the original data. For monotone $f$, this implies $\operatorname{Grow}(D(f))$. Apply the preceding induction argument to the type asserting, in the double-rejection interpretation, an available witness $y\ge f^{\circ i}(x)$. The base uses $x$. A step failure yields a witness at $i$ and a rejection of every witness at $i+1$. Extend by $\operatorname{Grow}(f)$ on the old witness and apply monotonicity. This contradicts the rejection, hence we get the witness at $i=x$.

In particular successor gives doubling, and iterating doubling starting one successor higher gives the lower bound $2^x$. This validates the elementary witness rule of Section 1. The induction over all raw closure rules now gives [`avoids`](lean/Refutation.lean). A provable sentence can be forced in any satisfiable context because the opposite sign would give a counterexample to the closure of its negation.

Apply this to $\forall y\,\exists m\,R(y,m)$. At any available $x$, first obtain $y\ge2^x$. Instantiation and extraction yield $m$ with $R(y,m)$, hence $m>j(x)$. Thus $\operatorname{Grow}(j)$, and by two applications of the iteration rule we have $\operatorname{Grow}(D(D(j)))$. The generator is increasing and inflationary. After $i$ applications of $D(j)$ starting at $x$, at least $ix$ iterates of $j$ have been performed. In particular

$$
f(x)=D(D(j))(x)\ \ge\ j^{\circ x^2}(x).
$$

### The contradictory path

[Extraction](lean/Diagonal.lean) · [Obstruction](lean/Obstruction.lean) · [Final assembly](lean/FiniteSystem.lean)

Consider the context on input $x$ asserting $\forall z>f(x)\,C(z)$. If this context is satisfiable, $\operatorname{Grow}(f)$ would make $y\ge f(x)$ available. But $f(x)\le y\le e(y)<T_0$ implies $C(T_0)$, impossible along a counterexample path.

For each requested length $n$, take $H=n+2$ and use the construction of Section 3. After fixing $n,H,\delta$, choose $x$ large enough that

$$
H+(x+1+n)\delta\le x^2.
$$

Let $C(z)$ mean $f(x)<z$. Take the path $T^i=L^{x+1+i}B$ for $0\le i\le n$. Its start admits $x$ because $e(x)\le(L^xB)_{H-1}<T^0_0$. Its endpoint satisfies

$$
T^n_H=j^{\circ(H+(x+1+n)\delta)}(0)
\le j^{\circ x^2}(x)\le f(x).
$$

Thus $C$ fails at the endpoint. This proves satisfiability of the very context that $\operatorname{Grow}(f)$ forbids. The contradiction eliminates the proposed finite proof of $U$.

The final check is [`Z3.firstRow_unprovable`](lean/Unprovable.lean). It has no hypothesis of unboundedness, consistency, an embedding, a large cardinal, or an external ordinal analysis.
