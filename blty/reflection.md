# From a synchronized stream to arithmetical reflection

This chapter proves the implication needed from the finite model construction for BLTY. The input is a fixed stream $D$ meeting the conditions in §1. The [mark-1 proof](one-row.md) and [mark-3 proof](synchronization.md) supply separate instances. The output is uniform arithmetical reflection for set theory with one trace chain axiom. The index of the marked orbit at time $t$ can grow much faster than $t$. The size of the finite domain of numbers will still grow by one at fixed intervals of actual time.

The source for the construction is Zhiqiu Cao, [*A Proof of the Equivalence Between Totality of Higher-Order Laver Table Yarn Functions and Uniform Arithmetical Reflection*](https://github.com/ZhiqiuCao/AI-for-googology/blob/main/googology-related-en/09_Yarn_Function_Totality_and_Uniform_Arithmetical_Reflection.pdf), English manuscript dated 27 December 2026, cited below as **Cao 09**. Section numbers prefixed by “Cao” refer to that version. We use the finite table and trace facts in Cao §§2, 4–5, the label and model arguments in Cao §§10–22 and the proof recovery argument in Cao §§25–27. We specify their hypotheses and conclusions below, and supply the changes for this stream. This is a paper proof relying on those arguments in a research manuscript. It has not been formally verified.

## 1. Input and theorem

Use classical Laver tables of size $2^r$, with the final row and column written as zero. Their operation satisfies $a\star 1=a+1$ and $a\star(b+1)=(a\star b)\star(a+1)$ modulo $2^r$. Write $J=1$, $I=0$, and use
$$
 A\triangleright B=A\star B,\qquad AB=A\star(B+1)-1
$$
for application and composition of row numbers, with arithmetic modulo $2^r$. The rightmost factor acts first. A pure term is a binary tree with leaves $J$ and operation $\triangleright$. A word is a finite composition of pure terms. The empty word is $I$. Applying a word to a term means applying its letters successively, beginning on the right. Applying a word to another word acts separately on the letters of the latter.

The action of row $A$ on a position $i\le r$ is $A(i)=\nu_r(A\star 2^i)$, where $\nu_r$ counts trailing zeroes and $\nu_r(0)=r$. The value $r$ is saturated. Projection to a smaller table truncates a position at the smaller height. Once an action has an unsaturated value, that value persists in every larger table.

Fix a primitive recursive procedure producing words $D_t$, starting at $t=0$. It specifies the actual syntax of the pure tree $\tau_t=D_t\triangleright J$. At a positive position $x$ in round $t$, search for a table in which $D_t(x)$ is unsaturated and continue at $D_t(x)-1$. At zero stop. Write $\operatorname{Tot}(D)$ for the assertion that every input has a finite successful computation. A finite computation using individual searches can be run in one common table by projection.

Assume the following facts can be proved in PA, with $\operatorname{Tot}(D)$ available for the assertions about stable values.

1. Totality implies that first-row periods are unbounded.
2. There is a fixed primitive recursive strictly increasing $g$ with $g(0)=0$. In every finite table the following are equalities of row numbers, the second for **every** pure subtree $R$ of the specified $\tau_t$.
$$
 D_tJ^{g(t)}=J^{g(t+1)},\qquad RJ^{g(t+1)}=J^{g(t+1)+1}.
 \tag{1}
$$
3. For each $a$ there is a stage after which every $D_t$ fixes every position at most $a$. The bound may use previously computed stable first-row values.

**Theorem.** Under these hypotheses we have
$$
 \mathsf{PA}\ \vdash\ \operatorname{Tot}(D)\ \longrightarrow
 \operatorname{RFN}_{\Sigma^0_1}\bigl(\mathsf{ZF}+\operatorname{Tr}(D,1)\bigr).
 \tag{2}
$$

The stream is fixed throughout this assertion. Each of [the one-row argument](one-row.md#2-syntax-and-the-reflection-theorem) and [Synchronization](synchronization.md) gives the words, the height function, (1), eventual fixation and the reduction from the corresponding mark to $\operatorname{Tot}(D)$. In both cases the first word is $J^2$, so success of the first step on all positive inputs already gives unbounded first-row periods.

### The trace axiom

We use the definition of Cao §2 with the tree generator just fixed. Choose limit ordinals $\omega<\zeta<\eta$ such that $V_\zeta\prec V_\eta$ and limit ordinals below $\zeta$ are unbounded in $\zeta$. For an elementary map $e\colon V_\zeta\to V_\theta$, with $\theta$ a limit and $\zeta\le\theta\le\eta$, put
$$
 T_e=\{(x,y)\in V_\zeta^2\mid y\in e(x)\}.
$$
Here $V_\zeta^2$ denotes the Cartesian square. We allow elementary inclusions. For any other map we require that the orbit beginning at its least moved ordinal reach or pass $\zeta$ in finitely many steps. Such an orbit is followed only while its current argument is in the domain. Let $\mathcal E(\zeta,\eta)$ be the set of the resulting traces and $I$ the trace of inclusion. For a relation $B$ write $B_\alpha=B\cap V_\alpha^2$. Trace application is given by the sections
$$
 (T_e\triangleright B)_\alpha=e(B_\alpha)\cap V_\alpha^2
 \qquad(\alpha<\zeta).
 \tag{3}
$$
A section uses only membership in $e(B_\alpha)$ below $\zeta$, hence only $T_e$. The sections agree on overlaps by elementarity and $e(\alpha)\ge\alpha$.

For clarity, the closure argument from Cao §2 works at these exact ranks. For a nontrivial left factor choose a limit $\alpha<\zeta$ with $e(\alpha)>\zeta$, using finite crossing and the available larger limits below $\zeta$. If $B=T_f$, then $f$ restricted to $V_\alpha$ witnesses in $V_\eta$ the existence of an allowed map with source $V_\alpha$ and trace $B_\alpha$. Its target has height $f(\alpha)<\eta$. Restricting a crossing orbit either preserves crossing of the smaller boundary or leaves an inclusion. By $V_\zeta\prec V_\eta$ there is such a map $u$ with target height $\epsilon<\zeta$. The restriction of $e(u)$ to $V_\zeta$ has target height $e(u)(\zeta)<e(\epsilon)\le\eta$. Its trace is $e(B_\alpha)\cap V_\zeta^2$, which agrees with (3) on every section since $e(\alpha)>\zeta$. It again has the required crossing property or is an inclusion. An inclusion on the left acts as the identity. This gives closure for evaluating the pure trees.

The sentence $\operatorname{Tr}(D,1)$ asserts that there are such $\zeta,\eta$ and a **single sequence** $(a_k)_{k\in\omega}$ in $\mathcal E(\zeta,\eta)$ with
$$
 a_0\ne I,\qquad a_k=\tau_k(a_{k+1})\quad(k\in\omega).
 \tag{4}
$$
Evaluation replaces each leaf of $\tau_k$ by $a_{k+1}$. The formula requires no sequence of chosen representatives. The number 1 is the initial width in Cao's convention. The quantifier on $k$ ranges over the entire natural number domain of the model interpreting (4).

### The reflection predicate

Use the proof coding of Cao §3. For $T=\mathsf{ZF}+\operatorname{Tr}(D,1)$, the extra axiom has one fixed formula code. ZF schemes are checked syntactically. For an arithmetical code $b$ of a formula $\exists\vec y\,\theta(\vec x,\vec y)$ with bounded matrix and a code $a$ for an input tuple, write $q(b,a)$ for the set-theoretic translation over $\omega$ after inserting the input numerals. Fix a bounded verifier $V(b,a,w,c)$ for a witness tuple $w$ and an accepting computation $c$ checking the syntax, lengths and bounded matrix. Bounded notation may include exponentiation and sequence projections. Then the reflection assertion in (2) is
$$
 \forall b,a,p\ \bigl(\operatorname{Valid}(b,a)\land
 \operatorname{Prf}_T(p,q(b,a))\ \longrightarrow\ \exists w,c\,V(b,a,w,c)\bigr).
 \tag{5}
$$
The equivalence to the usual uniform $\Sigma^0_1$ reflection predicate follows in PA by induction on bounded formulas, assembling the checks for a bounded quantifier over its finite range. We will use one fixed verifier even for conclusions with variable formula codes.

## 2. Transport through the stages

Work in $\mathsf{PA}+\operatorname{Tot}(D)$. We use the finite table laws of Cao §§4–5. Rows never lower positions and are strictly increasing while unsaturated. The least moved position of a row is the valuation of its row number, with the identity assigned the table height. Denote this position by $\operatorname{cp}(A)$. Composition of row numbers acts by composition on positions. The identities used below include
$$
 \begin{aligned}
 (A\triangleright B)A&=AB,&
 \operatorname{cp}(A\triangleright B)&=A(\operatorname{cp}(B)),\\
 (AB)\triangleright X&=A\triangleright(B\triangleright X),&
 A\triangleright(BC)&=(A\triangleright B)(A\triangleright C).
 \end{aligned}
 \tag{6}
$$
Application is left self-distributive. The first-row period assumption gives unsaturated first-row values at any finite list of positions. Since $(A\triangleright B)(x)\le A(B(x))$ by (6) and monotonicity, induction on terms and composition gives stable values for every finite calculation used below. We may first compute on natural numbers and then truncate.

Put
$$
 C_{t,v}=D_{v-1}\cdots D_t,\quad C_{t,t}=I,\qquad
 c_i=J^i(0),\quad K_i=J^i\triangleright J .
$$
Here $C_{t,v}$ always denotes a transition of the auxiliary stream. In particular $C_{0,t}=J^{g(t)}$ as a row by induction starting with $g(0)=0$. For $t\le v$ and $a\ge0$, (1) and associativity give
$$
 \begin{aligned}
 C_{t,v}J^{g(t)+a}&=J^{g(v)+a},\\
 C_{t,v}(c_{g(t)+a})&=c_{g(v)+a},\\
 C_{t,v}\triangleright K_{g(t)+a}&=K_{g(v)+a}.
 \end{aligned}
 \tag{7}
$$
We will also use a transport rule for unit shifts. If $RJ^p=J^{p+1}$ and $FJ^p=J^q$, then
$$
 (F\triangleright R)J^q=(F\triangleright R)FJ^p=FRJ^p=J^{q+1}.
 \tag{8}
$$
All of (7)–(8) hold before taking position values wherever they assert row equalities. This distinction will be needed to compare maps on labels.

## 3. Finite realizations and the number domain

Fix a column height $H\ge6$. It may be increased to cover the ranks of all tests in a given realization. Let
$$
 h=H+1,\quad \Delta=1+H2^H,\qquad
 d_t=\left\lfloor\frac{t-h}{\Delta}\right\rfloor.
$$
Choose $N\ge12$ large enough for the chosen finite list of initial numerals, including any fixed constants of the coding procedure. Take $s>H+(N+30)\Delta$ so late that $D_t$ fixes all positions through $c_H$ for $t\ge s$. This is possible by hypothesis 3. In particular $d_s\ge N$ and $d_t<t$ for every subsequent stage. The value $d_t$ is computed from **time** $t$, independently of $g(t)$.

Choose an arbitrarily large initial table height $b_s$. Keep just the consecutive stages for which $b_t>c_{g(t)}$, ending before the first failure of this inequality. Use the table of height $b_t$, the number domain $\{0,\ldots,d_t\}$ and the actual successor rule
$$
 b_{t+1}=D_t(b_t)-1.
 \tag{9}
$$
Each such system is finite. Indeed the original computation from input $s+b_s$ has position at least $b_s$ at stage $s$ because a round decreases the position by at most one. Its remaining computation dominates (9) by monotonicity. This argument applies separately to every choice of $H,s,b_s$. It permits later choices of a larger initial table to realize longer chains.

### Arrows and local factors

An arrow from $t$ to $v$ is a formal pair $P=(L,C_{t,v})$ with $L$ any row in the target table. Write $P$ also for its total action $LC_{t,v}$ where that meaning is unambiguous. For a local source row $A$ put
$$
 \alpha_P(A)=L(C_{t,v}\triangleright A).
$$
Cross-stage application to source rows and composition on their left are well defined. Indeed $C_{t,v}(b_t)\ge b_v$ by (9). If $b_t<b_v$, the target row has zero in column $2^{b_t}$, so its period divides $2^{b_t}$. Lifts of the source row number therefore give the same answer, including when the column used is $A+1$ for composition. If $b_t\ge b_v$ use projection. Adding a target factor preserves the saturation bound. Intermediate truncations also agree with truncation at the end since any saturated position stays saturated under subsequent transitions.

Composition is $(L,C)(L',C')=(L(C\triangleright L'),CC')$ for matching stages. Equality of arrows requires equality of their local factors and endpoints. Expanding by (6) gives associativity and
$$
 \alpha_{EP}(A)=\alpha_E(\alpha_P(A)),\qquad
 \alpha_P(WA)=(P\triangleright W)\alpha_P(A),\qquad
 PW=(P\triangleright W)P.
 \tag{10}
$$
The last equality holds for formal arrows when $W$ is local. We retain the local factor because a row first named in the target stage will have to be calculated there from scratch.

## 4. Columns, cells and the two bounds

We recall the geometry of Cao §§7–8 to specify exactly which parts change. A column $U$ is a strictly increasing list $U_0,\ldots,U_H$ of positions. Write $\operatorname{Fix}(Q,u)$ if $Q$ fixes every position below $u$. An edge $U\to V$ requires $U_H<V_0$ and for each $1\le a\le H$ a local witness $Q$ satisfying
$$
 \operatorname{Fix}(Q,U_0),\qquad
 Q(U_i)=V_i\ (i<a),\qquad Q(V_{a-1})\le V_a .
 \tag{11}
$$
Different positions may use different witnesses. Edges are transported by an arrow $P$ wherever the image of the last coordinate remains unsaturated, using $P\triangleright Q$. They concatenate. For a witness $W$ at the same position on $V\to V'$, the row $W\triangleright Q$ fixes everything below $U_0$, takes the required coordinates of $U$ to those of $V'$ and satisfies the last inequality by
$$
 WQ(V_{a-1})\le W(V_a)<W(V'_{a-1})\le V'_a.
$$

At time $u>c_H$ a positive cell $x$ consists of seven positions
$$
 c_H<p_x<A^x_0<\cdots<A^x_5<u .
$$
Set $x<y$ when $A^x_5<p_y$ and add a bottom cell below all positive cells. At a column take $u=U_0$. A positive cell is admissible there if a local row $Q$ satisfies
$$
 \operatorname{Fix}(Q,A^x_0),\qquad Q(A^x_i)=U_i\ (0\le i\le5),
 \qquad Q(U_5)\le U_6 .
$$
The bottom cell is always admissible. The same transport and concatenation proofs apply to admissibility. The cutoff $p_x$ will be used for fixing lower cells, while the cutoff $A^x_0$ allows a witness to move the first coordinate it must map.

### Power columns

Let $B=(c_0,\ldots,c_H)$, $u_0=H+1$ and $u_i=\sum_{p<i}u_p-1$ for $1\le i\le H$. Then $\sum_{p\le H}u_p=\Delta$. Put
$$
 L=K_0^{u_0}\cdots K_H^{u_H},\qquad B_j=L^jB .
$$
Each $K_i$ fixes positions below $c_i$ and adds one to orbit indices at least $i$. Thus $(LB)_i$ has index $i+\sum_{p\le i}u_p$. The first $a$ factors of $L$ give the witness at $a$ for $B\to LB$. Indeed they already give the specified first $a$ coordinates, and $(LB)_{a-1}=K_a^{u_a}B_a$. Transport gives all consecutive edges. For $j\ge1$ the first and last coordinates of $B_j$ are
$$
 c_{h+(j-1)\Delta},\qquad c_{H+j\Delta}.
$$
From $B_1$ onward every coordinate advances by exactly $\Delta$ orbit indices. This is the synchronized product of Cao Lemma 7.1.

### Usability and time

An original usable column at stage $t$ satisfies $B\to U$, $U_0\ge c_{g(t)}$ and $U_H<b_t$. Also admit all its unsaturated local row images. Pure transition preserves the original class whenever the top survives, by fixation of $B$ and (7). Formula (10) gives preservation for the enlarged class. This proves the required covariance even for local rows moving the base column.

We need both conclusions of Cao Lemma 8.1 for the new cutoff.

**Short chains.** For $j\le d_t$, starting with $U$ minus its last coordinate there are $j$ edges of height $H-1$ whose final top is below $U_H$. For original $U$ take the witness $Q$ at $H$ for $B\to U$. Transport the truncated $B_0,\ldots,B_j$ by $Q$. Their original tops are at most $c_{H+j\Delta}<c_{g(t)}$ because
$$
 H+j\Delta\le t-1<g(t).
$$
The final transported top is less than $Q(U_0)\le Q(U_{H-1})\le U_H$. A further local action gives the assertion for image columns. These chains are used for induction over bottom numbers.

**One new number.** There is a retained $v$ with $t<v\le t+\Delta$, $d_v>d_t$ and $C_{t,v}(U_1)<b_v$. For original $U$, the same $Q$ has $Q(0)=U_0$. Hence
$$
 U_H-U_1\ge Q(U_{H-1})-U_1
 \ge U_0+U_{H-1}-U_1\ge c_{g(t)}>\Delta.
$$
The gap cannot decrease in an unsaturated local image. For $0\le i\le\Delta$, strict monotonicity and (9) give, as long as the stages have been formed,
$$
 b_{t+i}-C_{t,t+i}(U_1)\ge b_t-U_1-i>0.
$$
By (7) the transported second coordinate is at least $c_{g(t+i)}$. Thus each required stage is indeed retained, by induction. Take the first stage where the number domain grows. This establishes survival of the first two coordinates, exactly what the rank-one successor test of Cao §17.2 uses. It does not assert survival of a full column.

No bound on the increments of $g$ has entered either argument.

## 5. Marked cells and synchronizing rows

For width one we need four low cells $z_0,\ldots,z_3$ and thirteen high cells $y_0,\ldots,y_{12}$. A row synchronizes a consecutive chain if it maps each column in that chain to the next. We shall require synchronization separately on an early chain and on a later tail. Deleting initial columns from the tail leaves a composite edge from the last early column to the new tail head. The row need not map that last early column directly to the new head.

### Low and high cells

Let $T_0=g(s)$ and take the first seven coordinates of $B_1$ as the cell $x$. Its first coordinate is $c_h$ and its last is below $c_{T_0}$ by the choice of $s$. The row
$$
 Q^\ast=K_1^{u_0-1}K_2^{u_1}\cdots K_6^{u_5}
$$
takes $c_1,\ldots,c_6$ to the first six coordinates of $LB$. Applying it to $(LB)_5$ gives orbit index $4+2\sum_{p\le5}u_p$, one below the index of $(LB)_6$. Its critical point is $c_1$, so $L\triangleright Q^\ast$ witnesses admissibility of $x$ at $B_2$. Admissibility then passes along the later edges.

Set
$$
 F=K_{h+1}^{T_0-h-1},\qquad W=F\triangleright K_h,\qquad
 z_\ell=K_{T_0}^{\ell} W x\quad(0\le\ell\le3).
$$
Since $F$ fixes $c_h$ and shifts orbit indices from $h+1$ onward by $T_0-h-1$, the identity $WF=FK_h$ gives $W(c_h)=c_{T_0}$ and $W(c_i)=c_{i+1}$ for $i\ge T_0$. Consequently
$$
 p_{z_\ell}=c_{T_0+\ell},\qquad A^{z_\ell}_5<c_{T_0+\ell+1}.
 \tag{12}
$$
The cells are separated. On a power column whose first index is at least $T_0$, the action $K_{T_0}^{\ell}W$ shifts all indices by $\ell+1$. Further powers of $K_{T_0+\ell+1}$ advance this column while fixing the cell. This puts each $z_\ell$ at every sufficiently late common power column as an admissible cell.

Write $\lambda_t=g(t)+6$ for an **orbit index** in this finite construction. Choose $y_0$ from the first seven entries of a power column with first index at least $\lambda_s+2\Delta$. Take the following twelve power columns for the other high cells. Each is admissible at later power columns by transport of the construction of $x$. Farther along take an early chain and a consecutive tail of any prescribed finite length. All these columns are original usable columns when $b_s$ is taken above their top. This order of choices is possible because all the required orbit values are finite.

Under $C_{s,t}$ the high indices advance by $g(t)-g(s)$ by (7). The endpoints in (12) advance by the same amount. The intermediate coordinates of a low cell need not be orbit points. The identity sending $z_\ell$ to $z_{\ell+1}$ is transported using (6)–(7), so the row doing so at stage $t$ is $K_{g(t)}$. Before the extra local factor acts, let $p_t^\ast$ be the orbit index of the first coordinate of $y_0$ and put $P_t^\ast=K_{p_t^\ast}^{\Delta}$. This row fixes everything below $p_{y_0}$ and synchronizes the high cells and both chains of columns.

### Rows for the trees

Before a local factor acts, use the rows
$$
 E_{k,t}=C_{k,t}\triangleright J\quad(k\le t),\qquad
 X_{k,\sigma,t}=C_{k+1,t}\triangleright R_{k,\sigma}
 \qquad(k+1\le t),
$$
where $R_{k,\sigma}$ is the subtree at address $\sigma$ of $\tau_k$. The root row is $E_{k,t}$ and every leaf row is $E_{k+1,t}$. At a binary node the row $Z$ and the two child rows $X,Y$ satisfy $Z=X\triangleright Y$. These equalities follow from the syntax and left self-distributivity. In particular the root identification uses $C_{k+1,t}D_k=C_{k,t}$.

By (1), (7) and (8), each of these rows $X$, including the $E$ rows, has
$$
 XJ^u=J^{u+1},\qquad X(c_u)=c_{u+1},\qquad
 X\triangleright K_u=K_{u+1}\quad(u\ge g(t)).
 \tag{13}
$$
This is where the bound for all subtrees in (1) is needed.

For the rest of this section write $\lambda=\lambda_t$ and $D^\ast=K_\lambda^{\Delta-1}$. Complete $X$ to $\widetilde X=D^\ast X$. This gives a shift of $\Delta$ on high indices. For each binary node introduce three more rows
$$
 L'=\widetilde X\triangleright\widetilde Y,\qquad
 U^-=D^\ast K_{\lambda-1},\qquad U^+=D^\ast K_\lambda .
$$
The two auxiliary rows synchronize the high columns and fix all positions below $c_{\lambda-1}$. The equation $L'\widetilde X=\widetilde X\widetilde Y$ shows that $L'$ shifts indices at least $\lambda+\Delta$ by $\Delta$, which suffices for every designated high coordinate. The indispensable equality of row numbers is
$$
 \boxed{L' U^-=U^+\widetilde Z.}
 \tag{14}
$$
Indeed (13) gives $L'=D^\ast\triangleright(K_{\lambda+1}^{\Delta-1}Z)$ and $ZK_{\lambda-1}=K_\lambda Z$. Hence
$$
 L'D^\ast K_{\lambda-1}
 =D^\ast K_{\lambda+1}^{\Delta-1}K_\lambda Z
 =D^\ast K_\lambda^\Delta Z
 =(D^\ast K_\lambda)\widetilde Z .
$$
Here $K_{\lambda+1}K_\lambda=K_\lambda^2$. In particular the application of the completed children has its own row $L'$. Equality with the completed parent will only be needed on a low rank segment.

The marked row $E_{0,t}=K_{g(t)}$ still fixes positions below $p_{z_0}$ and takes $z_\ell$ to $z_{\ell+1}$ for $\ell<3$ after completion. For every completed row, (12)–(13) put the image of the last coordinate of $z_1$ strictly below $c_{g(t)+3}=p_{z_3}$. Completion fixes all the values used in these low calculations.

Every named row transports to the corresponding later row by $C_{t,v}\triangleright(\cdot)$, using (7), (10) and left self-distributivity. For an accumulated local factor $A$, act on cells and columns by $A$ and on the raw, completed and auxiliary rows by $A\triangleright(\cdot)$. All row equations, including (14), and the stated bounds on images and fixation then transport together. Interpret position equations only when the relevant images remain unsaturated. Survival of the early columns ensures survival of all designated cells below them.

## 6. How the finite label construction is used

This section describes the part of Cao §§10–16 we invoke. The data passed to that argument are the finite systems, the class of usable columns, the local and cross-stage actions, the two bounds of Section 4, the early and tail chains, the marked cells and the family of synchronizing rows with (14). We describe the coding and the behavior at newly available indices explicitly.

### Parameters and tests

At a time $u$ in stage $t$ a future slot consists of an arrow $P$ to $v$ and a time $w$ with $P(u)\le w<b_v$. A parameter has a value there. Values must agree under slot composition, and a local row fixing everything below the current time must act as extension to its new time. These laws apply at every intermediate slot. Numbers already present keep their values, cells move coordinatewise, and a finite increasing sequence of positive cells with last index at most $d_t$ moves entry by entry. Cell and number comparisons, sequence evaluation and the final index relation use actual values.

A rank $r$ test uses a prefix $U_0,\ldots,U_r$ and parameters at $U_0$. It persists under arrows for which the last coordinate survives and under raising that coordinate. A command forbids a tuple of witnesses satisfying a specified list of tests after any such arrow. Its rank is one above their maximum rank. The compression argument of Cao Lemma 10.1 transfers tests along (11) and replaces a contradiction on a sufficiently long usable chain by the corresponding command farther along the chain. It uses the witness for the relevant prefix position to preserve the required earlier edges. The proof needs the arrow laws (10) and admissibility under transport, with no lower bound on the number of full columns surviving the next stage.

We invoke the ordinary label construction and the comparison of records in Cao §§11–15.1, in particular Lemmas 12.1 and 14.1. For a fixed cell the construction enumerates finite candidates with two storage bits, two readings $R^\pm(X,x,y)$ and all future slot values. The bottom labels are numbers $\beta(i)$. The admissibility tests use the two bits and cell admissibility. A label, a cell sequence or a table of labels can be checked for full admissibility on a prefix of rank at most six. Formula signs are complementary on sufficiently long usable chains with admissible parameters. Ordinary equivalence $\operatorname{Eq}$ requires the same cell, the same value at the bottom and interchangeability in all three arguments of the eventual relation $R$.

The record comparison used here is the following consequence of Cao Lemma 14.1. For a fixed formula $\varphi(\vec p,x,y)$ with admissible parameters at its source, a synchronized source edge $O\to QO$ and cutoffs $d,Qd<c$, a record in cell $c$ becomes fully admissible after a finite number of synchronized edges depending on the formula. On a later synchronized tail, for admissible inputs with $\operatorname{cell}(x)\le d$ and $y<c$, the sign of its reading at the current column conflicts with the opposite sign of $\varphi(\vec p,Qx,y)$ at the next column, given enough remaining edges. Outside the specified range the positive reading is false and the negative reading is true. Extension of parameters to the common time is understood. The early source edge and its edge to the tail are retained. The cost for $\operatorname{Eq}$ is fixed independently of any row code.

### A fixed coding of rows

Give distinct types to the following codes, encoding tuples by integers at least as large as their components.
$$
 \begin{array}{c|l}
 (0) & P^\ast\\
 (1,k) & \widetilde E_k\\
 (2,k,\sigma) & \text{completed node at address }\sigma\text{ in }\tau_k\\
 (3,k,\sigma) & L'\text{ of that binary node}\\
 (4,k,\sigma) & U^-\text{ of that binary node}\\
 (5,k,\sigma) & U^+\text{ of that binary node}
 \end{array}
$$
Take root address 1 and children $2\sigma,2\sigma+1$. Validity of an address, its being a leaf or a binary node, its children, root and leaf identifications, and the indicated auxiliary codes are fixed primitive recursive predicates. These predicates specify syntactic relations that imply the asserted equalities. Accidental equality in a particular table is never used as a numerical coding predicate.

An available code $i\le d_t$ with component $k$ satisfies $k+1\le t$. Its row can therefore be calculated. Relations involving more codes are used when all the indicated codes are available. Checking a numerical atom may use computations outside the finite number domain. In particular the entire tree $\tau_k$, its orbit bounds, the row numbers and the computation of the checker need not fit inside that domain. The checker has fixed syntax, so its numerical answers and their complements have rank zero.

### A single table of records

Use Cao §§15.2–15.3 with the preceding codes. Keep an early chain $O_0\to\cdots\to O_p=F'\to U$ ending at the head $U$ of the synchronized tail. Choose $p$ larger than the record cost for $\operatorname{Eq}$ plus three. For each valid code use $O_0\to O_1$ as the source, the corresponding synchronizing row, and $d=y_2$, $c=y_4$. The row sends $d$ to $y_3<c$. Use the bottom label $\beta(0)$ for invalid codes. In each future slot recompute all valid target rows with accumulated factor $\alpha_P(A)$ and form their ordinary records at that slot. Denote this record table by $\mathcal Z$.

For existing indices covariance follows from
$$
 (LC_{t,v})\triangleright(A\triangleright Q_{i,t})
       =\alpha_{(L,C_{t,v})}(A)\triangleright Q_{i,v},
$$
where $Q_{i,t}$ is the specified row before applying the local factor. The right side is also defined for a newly available index. By (10) the entire table after two transports is independent of the subdivision of the transport.

The stronger fixed-slot condition (S) of Cao §15.2 also holds. If a local row $W$ fixing everything below $w$ is inserted at an intermediate slot, then for a later arrow $E$,
$$
 \alpha_{EWP}(A)=(E\triangleright W)\alpha_{EP}(A).
$$
The new factor fixes everything below $E(w)$ and sends $E(w)$ to $EW(w)$. All early data are below $E(w)$. Apply the ordinary record fixed-slot law of Cao §13 at $E(w)$ and extend to any common legal final time at least $EW(w)$. The change of synchronizing row is precisely the transport of that record. This gives equality for every final index, even one absent at time $w$.

If $P(U_6)$ is unsaturated, all the early columns survive. At $PF'$ every target record has already passed the fixed admissibility cost. Transport the position-six witness of $F'\to U$ by $P$ to transfer admissibility to the required prefix of $PU$. This is the simultaneous rank-six test for the whole table. The finite domain of record tables is enumerated after the ordinary labels, exactly as in Cao §15.2. No record is used in the definition of its own candidate domain.

### Open conditions

We use the selection argument of Cao §16 and the coding details of Cao §35. A condition lists finitely many names, their required admissibility, tests, evaluations, pairings and record sources. Openness means existence of a realization at every requested minimum column height and tail length. The initial condition names the marked cells, their two sequences, the bottom cell, $\mathcal Z$ and the required initial numerals with their successor links. Sections 3–5 and the preceding construction make this condition open.

The extensions used are evaluation of a named table at a named index, pairing an input with its image on the next edge for a valid named row, forming a formula record for $P^\ast$ when its cutoffs permit, and deciding commands. For a command binding new names the premises include their full admissibility, with the always true test for dedicated numbers. An internal command involving only weaker admissibility can still be tested by an empty binding. The selection proof uses compression if a proposed witness extension is not open. Prior requirements survive by retaining their sources and local factors. Formula ranks and the number of edges required in these arguments depend on the given formulas. Expanding a tree of row codes creates no extra formula rank.

A realization includes the actual finite transition record from (9). Its verification is arithmetical, including every local table and test. Openness is therefore a fixed arithmetical predicate. Choosing least open extensions for the enumerated requests defines finite histories by induction in PA. Every persistent request is eventually handled and every externally finite list of selected requirements has a joint realization of arbitrarily large height and tail length. PA obtains the latter by collecting the selection stages and taking their maximum. This includes lists of variable finite length.

## 7. Output of the label and quotient arguments

We spell out the conclusions of Cao §§16.2–21.1 used in the remainder of the proof. This is the main imported part of the construction.

* The selected signs give an arithmetically interpreted auxiliary structure $\mathcal H$ with satisfaction clauses. Ordinary labels are taken modulo $\operatorname{Eq}$. Cells and sequences use their actual equalities. Table names have no equality predicate. The reading of a named entry agrees with the reading of its ordinary label. Each valid row with a named code $i$ induces a formula-preserving and reflecting map $h_i$ by pairing. These maps fix numbers and take $y_j$ to $y_{j+1}$ for $j<12$. A row fixing all positions below the first coordinate of a marked cell fixes labels below that cell. The map $h_\ast$ of $P^\ast$ thus fixes labels below $y_0$.
* Equality of rows and the two composites in (14) gives the corresponding map identities on the ordinary label quotient and on cells, by Cao Lemma 17.1. For (14) one takes both paths of paired names in a common realization and extends them to the second successor column. Equality of row numbers gives equal slot values there. Opposite signs of equivalence would then conflict. Merely agreeing on the marked orbit would not justify this step.
* Bottom numbers have successors by the second bound of Section 4 and satisfy induction for auxiliary formulas with parameters by the first bound. They carry the usual arithmetic operations, and the atom $B_\theta$ for a bounded arithmetic formula agrees with its truth there, by Cao Lemma 18.1. In finite realizations this atom is tested on the actual numerical values.
* A label is below a cell if its own cell is below it. Write $\mathcal B_j$ for the labels below $y_j$. Put $x\mathrel{\epsilon}X$ if $R(X,\beta(0),x)$ or if both labels are bottom numbers with the value of $x$ smaller than that of $X$. In the language of equality, $R$ and $\epsilon$, the inclusions of these segments are elementary. Comprehension with auxiliary parameters is available by Cao §17.2. Call a label well-founded if no coded row contains it and has the property that each member has an $\epsilon$-member in the same row. Cao §§19–20 restrict to the well-founded labels and then quotient by coded bisimulation. Write $N_j$ for the resulting set structures. Their inclusion images are transitive and elementary. The working structure $\mathcal M=N_8$ satisfies each external ZF axiom code needed below. Its $\omega$ is identified with the bottom numbers, as is that of every earlier segment.
* In $\mathcal M$ the earlier $N_j$ are represented by sets $Y_j=V_{\Lambda_j}$ for $j<8$, with strictly increasing heights. This uses Cao Lemma 20.1, with the extra segments through $y_{12}$ available. A positive cell $c$ has cutoff $\operatorname{Cut}(c)$, the initial segment of ordinals having a well-founded representative below $c$ in a suitable later segment. This definition is invariant under further elementary inclusion and strictly increasing on comparable cells. In particular $\operatorname{Cut}(y_j)=\Lambda_j$. Put $\rho_\ell=\operatorname{Cut}(z_\ell)$. Then
$$
 \rho_0<\rho_1<\rho_2<\rho_3<\Lambda_0.
 \tag{15}
$$
* The collection of Cao §21.1 forms in $N_6$ a subset of $N_5$ specified by an auxiliary formula about representatives below $y_5$, provided the condition is invariant under bisimulation of the represented element. Parameters outside $N_6$ are permitted. This follows by comprehension at $y_5$ and well-foundedness of the resulting row. In particular the four cutoffs in (15) can be collected as a sequence. The final low index 3 and the high index 12 were named with their successor chains in the initial condition.

All these uses of the source construction are uniform over the finite systems. Conditions on the order of the original Yarn recursion have disappeared. The successor and induction arguments use actual time through $d_t$. The remaining arguments use the column, arrow, admissibility and synchronization properties checked above.

## 8. All internal codes and whole graphs

We apply Cao §§21.2–22.1. Three issues need to be distinguished. A numerical code can be nonstandard from the viewpoint of external numerals. Its row graph must be available in the same set as all the others. Finally the graph of an application must cover arguments outside the range of the map acting on that graph.

### Coding inside the model

Cao §21.3 applies to the fixed primitive recursive predicates of Section 6. For any tuple of internal natural numbers a complete computation record for a predicate exists in $\mathcal M$. Choose bottom-number representatives for its inputs, record and output. The bounded verification formula for the record gives a selected numerical test by Section 7. Place it, the sign of the corresponding coding atom and any fixed numeral chains in a common realization. An internal answer different from the selected sign would produce an actual valid computation with the opposite answer from its actual decision procedure. Thus the internal and selected coding relations agree.

For any fixed finite group of codes satisfying a relation in $\mathcal M$, we can now use that relation in a common finite realization. This suffices for root and leaf identifications, the three node codes on one binary edge, its $L'$ and its two auxiliary codes. Each assertion about such a group has a fixed formula with the codes as parameters. The resulting assertions are universal in $\mathcal M$. The whole tree at an arbitrary internal $k$ will be traversed by induction **inside** $\mathcal M$.

### Collecting the maps

Let $Z_i$ denote the ordinary entry $\mathcal Z[i]$ for a valid code $i$. The two readings used in Cao §21.2 are
$$
 \begin{aligned}
 R(Z_i,x,y)&\ \longleftrightarrow\ y=h_i(x)
     &&(x<y_2,\ y<y_3),\\
 R(h_i(Z_j),x,y)&\ \longleftrightarrow\ y=h_l(x)
     &&(x<y_3,\ y<y_4,\ Q_l=Q_i\triangleright Q_j).
 \end{aligned}
 \tag{16}
$$
Here $Q_i$ denotes the synchronizing row of code $i$ in a realization. The first line follows by comparing the reading with $\operatorname{Eq}$ on the paired input. In the second line the record is transported by $Q_i$ from source $O_0\to O_1$ to $O_1\to O_2$. Its row becomes $Q_l$ and its cutoffs become $y_3,y_5$. Both source columns are still retained. Apply the same comparison one tail edge later, extending arbitrary $x,y$ to that edge. There is no restriction on when these arguments were named. For a tree edge, $l$ is the code of $L'$.

Use the collection of Section 7 for triples $(i,X,Y)$ with valid $i$ and with some well-founded representatives $x<y_2$, $y<y_3$ of $X,Y$ satisfying $R(\mathcal Z[i],x,y)$. The triples belong to $N_5$. Quantifying over the representatives makes this condition invariant under changing the representative of the triple. By (16) and preservation of the bisimulation formula by $h_i$, the relation is functional on classes. Every internal natural number has a bottom representative. Grouping the triples by first coordinate in $\mathcal M$ gives **one set of maps**
$$
 e_i\colon V_{\Lambda_2}\longrightarrow V_{\Lambda_3}
 \qquad(i\text{ any valid internal code}).
$$
The formula defining this set contains the table reading and uses no new function symbol for $h_i$.

These maps are elementary for all internal formula codes. Indeed $N_3$ contains $Y_2$, $\omega$ and its set of finite assignments from $Y_2$. By elementary inclusion and transitivity of the image, this includes all such assignments in $\mathcal M$. Use the set satisfaction formula for $Y_2$ in $N_3$ and pass to $N_4$ once by inclusion and once by the map induced by $h_i$. The latter sends $Y_2$ to $Y_3$, fixes the formula code and assignment indices, and sends assignment entries to their pointwise images. Including the resulting assertion into $\mathcal M$ proves elementarity. The cutoff formula gives $e_i(\Lambda_j)=\Lambda_{j+1}$ for $j<2$ and transports the low cutoffs by the corresponding cell images. Fixation of lower labels gives fixation of ordinals below the relevant cutoff, and then rank induction gives pointwise fixation of its entire rank segment.

### Transporting an entire graph

For $Q_l=Q_i\triangleright Q_j$ and $\mu\le\Lambda_0$, the needed assertion is
$$
 e_i(e_j\upharpoonright V_\mu)
       = e_l\upharpoonright V_{e_i(\mu)} .
 \tag{17}
$$
The graph $G=e_j\upharpoonright V_\mu$ takes values in $V_{\Lambda_1}$, so $G\in V_{\Lambda_2}$. Use the following fixed auxiliary formula in the set quotient below cell $C$, with a smaller input cutoff $B$. The parameters are $C,B,G,\mu,Z$, using representatives for the set parameters.

1. The function $G$ has domain $V_\mu$. Every element of that domain has a well-founded representative $x<B$.
2. For **every** well-founded $x<B$ representing a member of that domain, there is a well-founded $y<C$ with $R(Z,x,y)$ representing $G([x])$.

For $C=y_2$, $B=y_0$, $Z=Z_j$, the first clause holds by $V_\mu\subseteq Y_0$. The second follows from (16) by taking $y=h_j(x)<y_1$. Transport this auxiliary formula by $h_i$. Now $C=y_3$, $B=y_1$ and $Z=h_i(Z_j)$. For any new input in $V_{e_i(\mu)}$, the first clause supplies a representative $x<y_1$. The second supplies $y<y_3$. These bounds are within the second line of (16), and $x<y_2$ gives an input to $e_l$. Thus the output represents exactly $e_l([x])$. Extensionality proves (17) on the full new domain. This is the coverage argument of Cao §22.1.

## 9. Recovering the trace sequence

From here through the internal proof check we reason in $\mathcal M$. Set $\zeta=\rho_1$ and $\eta=\rho_3$. The reasoning in this section adapts Cao §§23–24. For a row symbol $X$ write $e_X$ for the map of the corresponding code. For a chain index $k$ write $a_k^\ast=e_{\widetilde E_k}$, reserving $a_k$ for its trace.

### The two ranks

The low marker computations give
$$
 \operatorname{crit}(a_0^\ast)=\rho_0,\qquad
 a_0^\ast(\rho_j)=\rho_{j+1}\quad(0\le j<3).
$$
For width one the required rank facts can be proved directly. Put $\kappa=\rho_0$ and $e=a_0^\ast$. Then $e$ fixes $\omega$ and $V_\kappa$ pointwise, and $\kappa>\omega$ is a limit ordinal. Applying $e$ to the set satisfaction formula for $V_\kappa$ with parameters in $V_\kappa$ gives $V_\kappa\prec V_{e(\kappa)}$. Transporting this assertion twice and using transitivity yields $V_\zeta\prec V_\eta$. All the relevant rank structures and their satisfaction tables lie below $\Lambda_2$ by (15).

For $\xi<\kappa$, the next limit $\xi+\omega$ is at most $\kappa$ and is fixed by $e$, hence is strictly below $\kappa$. A cofinal sequence of length $\omega$ in $\kappa$ would be unchanged pointwise by $e$ and cofinal in $e(\kappa)$, a contradiction. Transport these two properties to $\zeta$. In particular a critical orbit that stays below $\zeta$ has supremum strictly below it. Both $\zeta$ and $\eta$ are limits.

### Removing the completion

By Section 5 all completed rows have $e_{\widetilde X}(\zeta)\le\eta$ because the image of $z_1$ is below $z_3$. The two auxiliary maps fix $V_\eta$ pointwise. The composite identity (14) on labels gives for every $x\in V_\zeta$
$$
 e_{L'}(x)=e_{L'}(e_{U^-}(x))
 =e_{U^+}(e_{\widetilde Z}(x))=e_{\widetilde Z}(x).
 \tag{18}
$$
The intermediate value on the right belongs to $V_\eta$, so both composites use maps on their stated domains. Each restriction of a completed map to $V_\zeta$ is elementary into $V_{e_{\widetilde X}(\zeta)}$ by the set satisfaction formula, and its target height is a limit between $\zeta$ and $\eta$.

### First induction on the trees

We prove by induction on $k$ that $a_k^\ast$ crosses $\zeta$ in finitely many steps. The base case follows from the markers. At a binary node use (17) with $\mu=\zeta$, then (18), to get
$$
 e_{\widetilde Z}(e_{\widetilde X}(x))
   =e_{\widetilde X}(e_{\widetilde Y}(x))
 \quad\text{if }x,e_{\widetilde X}(x)\in V_\zeta .
 \tag{19}
$$
Suppose $a_k^\ast$ crosses. The tree $\tau_k$ has root map $a_k^\ast$ and every leaf map is $a_{k+1}^\ast$. If the latter fixes $V_\zeta$ pointwise, (19) gives the same property at every node by tree induction, which contradicts the root.

Otherwise there is a least moved ordinal below $\zeta$, by rank induction. If its orbit under $a_{k+1}^\ast$ never crosses, let $\chi<\zeta$ be the supremum of that orbit. The sequence lies in the domain of the full map. Its image deletes its first entry since the map fixes $\omega$. Thus the map fixes $\chi$ and moves an ordinal below $\chi$. These properties pass up the tree by (19). For fixation apply it at $\chi$. If the right child moves $\beta<\chi$, the parent moves $e_{\widetilde X}(\beta)<\chi$. The root would therefore have critical point below $\chi$ and all its critical iterates below $\chi$, again a contradiction. This proves the induction step.

### Second induction on the trees

For a completed map $e_{\widetilde X}$ write $B_X$ for its membership relation restricted to $V_\zeta^2$. At a binary node apply (17) with $\mu=\alpha<\zeta$. Passing from the graph to the relation “$y$ belongs to the output at $x$” and truncating to $V_\alpha^2$ gives
$$
 (B_Z)_\alpha=e_{\widetilde X}((B_Y)_\alpha)\cap V_\alpha^2.
 \tag{20}
$$
Indeed the transported graph is defined on $V_{e_{\widetilde X}(\alpha)}$, which contains $V_\alpha$. Equation (18) identifies its values on $V_\alpha$ with those of the completed parent. This uses the whole graph in (17), including inputs without preimages.

The first induction makes each leaf relation an allowed trace. Apply trace closure from Section 1 to the two children at any internal node. By (20) the resulting trace agrees with the parent relation on every lower section, hence everywhere. The second tree induction therefore gives $a_k=\tau_k(a_{k+1})$, where $a_k=B_{E_k}$. Both inductions use the internal finite tree generated by the fixed procedure, for arbitrary internal $k$. The set of maps from Section 8 supplies their restrictions and traces simultaneously. Since $a_0^\ast$ moves $\rho_0<\zeta$, the initial trace contains $(\rho_0,\rho_0)$ and is nontrivial. This proves
$$
 \mathcal M\models\operatorname{Tr}(D,1).
$$

## 10. Proof codes and the external witness

We finish with Cao §§25–27 specialized to the single fixed axiom (4). Three distinct steps are involved. A proof code must pass the internal checker. The internal set structure used to check the proof must satisfy even internally coded axiom instances. Finally the two numerical witnesses must be read back in PA.

### Passing a proof to the model

In external PA let $\widehat x$ be the number of $\mathcal M$ obtained by $x$ successive applications of successor to zero. For each fixed primitive recursive function $f$, PA proves
$$
 f^{\mathcal M}(\widehat x_1,\ldots,\widehat x_n)
         =\widehat{f(x_1,\ldots,x_n)} .
 \tag{21}
$$
The cases of initial functions and composition follow from the arithmetic of bottom numbers. For primitive recursion use the two recursion equations and external induction on the recursion argument, with the fixed interpreted formula for that function. This is the numeral lemma of Cao §25. It includes the functions for coding finite lists, substituting numerals, translating arithmetic and checking the entire proof.

Fix arbitrary $b,a,p$ satisfying the premise of (5). The generator of $\tau_k$ occurs inside the single fixed formula (4). Thus (21) gives
$$
 \mathcal M\models\operatorname{Prf}_T(\widehat p,q(\widehat b,\widehat a)).
$$
There is no variable list of extra widths to check here. In particular we make no assumption that every internal natural number is a numeral in the range of the hat operation.

### Soundness in an internal rank segment

Use $Y_0=V_{\Lambda_0}$ inside $\mathcal M$. The map $e_\ast$ corresponding to $P^\ast$ fixes $V_{\Lambda_0}$ pointwise and sends $\Lambda_0$ to $\Lambda_1>\Lambda_0$. Hence no $V_\alpha$ for $\alpha<\Lambda_0$ has a cofinal map into $\Lambda_0$. Such a map would be in the domain of $e_\ast$, and its image would have the same domain and pointwise values while being cofinal in $\Lambda_1$.

As in Cao Lemma 26.1, this gives Replacement in $Y_0$ for **every internal formula code**. Use the set satisfaction table of $Y_0$ to collect in $\mathcal M$ the unique outputs on the given input set. If their ranks were unbounded in $\Lambda_0$, the rank function extended by zero to a suitable $V_\alpha$ containing the inputs would contradict the preceding paragraph. A bounded range belongs to $Y_0$. Separation similarly uses the satisfaction table. The remaining ZF axioms hold by transitivity and the limit height $\Lambda_0>\omega$. In particular the internally quantified assertion about ZF axiom codes is justified inside $\mathcal M$.

The witnesses to (4) also belong to $Y_0$. The source and target ranks are bounded by $\eta<\Lambda_0$. Restriction graphs, traces, the sequence of traces and the finite evaluation relations for any tree have ranks bounded by $\eta$ plus a fixed finite amount, using coded finite lists. The same applies to the satisfaction relations for the relevant low set structures and their finite assignments. Induction on internal formula codes gives agreement of those satisfaction relations with the ones computed in $Y_0$. The natural numbers, syntactic generator and computations of sections agree as well. Therefore the witnesses of Section 9 give $Y_0\models\operatorname{Tr}(D,1)$ inside $\mathcal M$.

Use set satisfaction for $Y_0$ to induct on the lines of $\widehat p$ in $\mathcal M$. The preceding argument handles the nonlogical axioms. The logical rules preserve truth by the substitution and assignment clauses. Hence $Y_0$ satisfies $q(\widehat b,\widehat a)$. The two structures have the same natural numbers. Induction on the internal arithmetic translation and correctness of the bounded verifier give the fixed assertion
$$
 \mathcal M\models\exists w,c\,V(\widehat b,\widehat a,w,c).
 \tag{22}
$$
Only fixed ZF derivations about syntax and the satisfaction of set structures are used in this last argument. Their external instances hold in the interpreted $\mathcal M$ by Section 7. The truth predicate needed for the variable proof is the one for the set $Y_0$ inside $\mathcal M$.

### Reading back

Return to external PA. Choose bottom-number representatives of the two witnesses in (22). By the bounded arithmetic clause of Section 7 the positive test for $B_V$ is selected. Put this test, the representatives, their required identifications and the two zero-to-successor chains of lengths $b,a$ in one common realization. External induction collects the finite list, as in the openness argument. The actual endpoints of these two chains are $b,a$. If the actual witness values there are $w',c'$, the definition of the bounded truth atom gives
$$
 V(b,a,w',c').
$$
No identification of $\widehat{w'}$ or $\widehat{c'}$ with the original internal witnesses is required. Generalizing over $b,a,p$ proves (5) and discharging $\operatorname{Tot}(D)$ proves (2).

## Scope

For the BLTY stream the conclusion of this chapter is
$$
 \mathsf{PA}\vdash\operatorname{Tot}(\mathrm{BLTY}_3)\ \longrightarrow
 \operatorname{RFN}_{\Sigma^0_1}\bigl(\mathsf{ZF}+\operatorname{Tr}(D,1)\bigr).
$$
The dependence on Cao 09 concerns the finite label construction, its interpretation and the proof recovery argument specified above. The changes to the time cutoff, synchronized rows and code generator have been checked here. Obtaining a stronger set-theoretic reflection statement from the trace chain is a separate argument. No assertion about pointwise domination of a particular numerical function follows just from this chapter.
