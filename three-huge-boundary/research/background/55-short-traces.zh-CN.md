# 短定义域的成员迹也给出有限 Laver 表

[背景材料目录](../INDEX.md) · [当前结论与未决问题](../README.zh-CN.md) · [Lean 版本](../lean/README.zh-CN.md)

2026-12-13，纸面研究稿。依据《经典 Laver 表与有界 Wholeness 公理》§3，改动文稿定义 3.6 的定义域，因而要重做乘法封闭与左自分配。这一改动用于[3-huge 的上界](56-three-huge-Sigma.zh-CN.md)。

## 1. 环境与短定义域

取一个传递的集合模型 $N\models\mathrm{ZFC}$。本篇 $V_\xi$ 指 $V_\xi^N$，不是背景宇宙的秩层。取

$$
 D=V_\gamma\prec N,\qquad \operatorname{cf}(\gamma)>\omega.
$$

共尾性在背景中计。假定 $N$ 对背景中的可数序列封闭。取实现 $(a,F,P)$ 满足以下条件。

1. $a\le\gamma$，$V_a\prec D$，$a$ 的共尾性不可数。
2. $P,F\in N$，$P$ 传递，$D\prec P$，$F:V_a\to P$ 初等。
3. 或者是恒等实现 $(\gamma,\mathrm{id}_D,D)$，或者 $F$ 有首动序数 $c(F)<a$，从该点起严格抬高每个定义域中的序数，且有 $\xi<a$ 使 $F\xi\ge\gamma$。

在第 3 条中，若 $a=\gamma$，最后的越界要求由前面的要求自动得到。否则临界迭代列有上确界 $\rho<\gamma$，该列在 $N$ 中由参数 $F$ 递归形成，因而也在 $D$ 中，施 $F$ 得 $F\rho=\rho$。这与严格抬高矛盾。首动点以前逐秩固定，理由是 $P$ 是 $N$ 的传递元素并含 $D$，故在 $\gamma$ 以下秩层与 $N$ 完全相同。

对任一非恒等实现，可取充分大的极限 $\delta<a$ 满足

$$
 F\delta\ge\gamma,\qquad V_\delta\prec V_a .
 \tag{1}
$$

用文稿引理 3.5 的按公式取界证明。这里 $V_a\models\mathrm{ZFC}$ 且背景中 $\operatorname{cf}(a)>\omega$。条件 $\operatorname{cf}(a)>\omega$ 也可直接在 $N$ 中检验，因为 $N$ 对背景可数序列封闭。

## 2. 在整个 $D$ 上读数

对 $x\in D$ 用以下办法定义成员迹，$R\in N$ 为 $D^2$ 的子集，对其也定义一项操作。记 $R|\eta=R\cap V_\eta^2$。取任意极限 $\delta<a$ 使 $F\delta\ge\gamma$，置

$$
 \begin{aligned}
 (x,y)\in T_F&\iff x,y\in D\ \land\ y\in F(x\cap V_\delta),\\
 \Phi_F(R)&=F(R|\delta)\cap D^2.
 \end{aligned}
 \tag{2}
$$

恒等实现取通常成员关系和恒等操作。两个定义各自与 $\delta$ 无关。若换到较大界，先截再作用相当于作用后截到 $F(V_\delta)=V_{F\delta}^P\supseteq D$。这是把短定义域上的映射用于更高输入的关键。这里没有假设 $F(x)$ 对每个 $x\in D$ 有定义。

$T_F$ 在序数 $\theta<\gamma$ 上的输出记为 $f_F(\theta)=\{\nu<\gamma:(\theta,\nu)\in T_F\}$，等于 $\min(F\theta,\gamma)$（$\theta<a$）或 $\gamma$（$\theta\ge a$），并置 $f_F(\gamma)=\gamma$。它未饱和时严格保序，首动点可直接读出。若首动点为 $\gamma$ 就是恒等迹。

有重要的局部公式

$$
 (x,y)\in\Phi_F(R)\quad\Longleftrightarrow\quad
 (R|\eta,\langle x,y\rangle)\in T_F
 \quad(x,y\in V_\eta,\ \eta<\gamma).
 \tag{3}
$$

取 (2) 中的 $\delta$。若 $\eta\ge\delta$，用有序对在极限层 $V_\delta$ 中逐分量判定即得。若 $\eta<\delta$，则 $F(V_\eta)\supseteq V_\eta$，所以可在 $\eta$ 处提前截断。这里只要求 $\delta$ 为极限，允许 $\eta$ 是后继。故 $\Phi_F$ 只依赖 $T_F$。并且两边的迹都截到同一个极限高度时，乘积

$$
 T_F\ast T_G:=\Phi_F(T_G)
$$

在该高度以下的值只由两份截断决定。确实，若 $x,y\in V_\zeta$ 且 $\zeta$ 为极限，取 $\eta<\zeta$ 包住两者，$R|\eta$ 及 $\langle x,y\rangle$ 都属于 $V_\zeta$。式 (2)–(3) 同样适用于把 $\gamma$ 换成任意极限 $\delta$ 的局部版本。局部定义域恰为 $V_\delta$ 时可以直接用实际映射的迹，关系的像取 $\bigcup_{\eta<\delta}G(R|\eta)\cap V_\delta^2$，不要求越界。这个并与 (3) 相符。

## 3. 所需的局部近似

给非恒等 $F$ 和任意 $G$。取 (1) 中的 $\delta$，令 $S=T_G|\delta\in V_a$。存在 $\tau,G',Q\in V_a$ 满足

$$
 \begin{gathered}
 \tau\le\delta,\quad V_\tau\prec V_\delta,\quad V_\delta\prec Q,\quad
 G':V_\tau\longrightarrow Q\ \text{初等},\qquad Q\ \text{传递},\\
 T_{G'}^{[\delta]}=S.
 \end{gathered}
 \tag{4}
$$

局部迹 $T_{G'}^{[\delta]}$ 按上一节末段定义。附加要求如下。

- $G'$ 无首动序数或从其首动序数起严格抬高。
- 若 $\tau<\delta$，则 $\operatorname{cf}(\tau)>\omega$ 且有 $\xi<\tau$ 使 $G'\xi\ge\delta$。

先在 $N$ 里找。若 $G$ 的定义域高度 $a_G\ge\delta$，用 $\tau=\delta$ 并把 $G$ 限制到 $V_\delta$，目标仍用原来的 $P_G$。$V_\delta$ 与 $V_{a_G}$ 都初等于 $D$，故限制初等，实际迹截到此处正好是 $S$。若 $a_G<\delta$，直接用 $\tau=a_G,G'=G,Q=P_G$。其越界高度已达到 $\gamma$，所以也覆盖 $\delta$，短迹一致。两种情形下 $V_\delta\prec P_G$。所有对象都在 $N$，且所说的集合初等性、局部迹和转移条件都是带参数 $\delta,S$ 的集合论公式。由 $V_a\prec N$ 反射，得到 (4)。在传递集合模型间，相关集合结构的初等性和局部公式是绝对的。对 $\tau<\delta<a$，可数共尾列存在性也绝对。

这里若硬性要求 $\tau=\delta$，第二种情形就会失败。

## 4. 乘法封闭与严格下降

令

$$
 K=F(G'),\quad P'=F(Q),\quad u=\min(F\tau,\gamma),
 \qquad H=K\!\upharpoonright V_u .
$$

在 $P$ 中，$K:V_{F\tau}^P\to P'$ 初等，$V_{F\tau}^P\prec V_{F\delta}^P\prec P'$。并且 $V_{F\delta}^P\prec P$，因为 $V_\delta\prec V_a$。由 $D\prec P$ 及 $D\subseteq V_{F\delta}^P$，有 $D\prec V_{F\delta}^P$，故 $D\prec P'$。比较 $V_{F\tau}^P$ 与 $D$ 时两者均初等于 $V_{F\delta}^P$，且按秩嵌套。于是 $V_u\prec D$ 且 $H:V_u\to P'$ 初等。$P'\in P\in N$，$H\in N$。

若 $u<\gamma$，必有 $\tau<\delta$。此时转移附加要求，$u$ 共尾性不可数，且有 $\eta<u$ 使 $H\eta\ge F\delta\ge\gamma$。$P$ 对 $u$ 的共尾性判断正确，因为 $u<\gamma$。若 $u=\gamma$ 且 $H$ 非恒等，严格抬高和 §1 给出越界。若 $H$ 逐点恒等，其迹改由恒等实现表示。

按 (4) 中的局部定义把 $S$ 施 $F$。若 $F\tau\ge\gamma$，再截到 $D^2$ 上，每个 $x\in D$ 都已在 $K$ 的定义域，得到的读数就是 $y\in K(x)$。若 $F\tau<\gamma$，则转移过来的截断点可取 $F\xi$ 或一个更大的极限（仍小于 $F\tau$），$K(F\xi)\ge F\delta\ge\gamma$。因此得到的正是 (2) 的短迹。两种情况都给出

$$
 T_H=F(S)\cap D^2=\Phi_F(T_G).
 \tag{5}
$$

以所有实现的目标高度的最小值记 $r(T)$。对恒等迹也可取 $D$ 为目标。若 $T_F$ 非恒等，选其最小目标实现再作上述构造。由 $P'\in P$，$P$ 传递且满足 ZFC，得

$$
 r(T_F\ast T_G)\le\operatorname{ht}(P')<\operatorname{ht}(P)=r(T_F).
 \tag{6}
$$

恒等迹改用 $D$ 时高度只会更低。另有 $T_F\ast I=I$，例如用 (3) 转移实际成员关系。$I\ast T_G=T_G$ 由定义成立。

## 5. 左自分配的检查

关键是对 $R\in N,\ R\subseteq D^2$ 证明

$$
 \Phi_F(\Phi_G(R))=\Phi_H(\Phi_F(R)).
 \tag{7}
$$

$F$ 为恒等时直接成立。沿用 (4)–(5)，设 $A=R|\delta$。由 (3) 和局部迹相同，

$$
 \Phi_G(R)|\delta
 =\left(\bigcup_{\nu<\tau}G'(A|\nu)\right)\cap V_\delta^2.
 \tag{8}
$$

若 $\tau=\delta$，对每个查询取足够大的 $\nu$。若 $\tau<\delta$，取越界后的 $\nu<\tau$ 即可。右边随 $\nu$ 上升，取并时允许全部序数。两边在 $V_a$ 中，右边的运算可在那里计算。

把 (8) 施 $F$ 再截到 $D^2$，得到

$$
 \Phi_F(\Phi_G(R))=
 \left(\bigcup_{\eta<F\tau}K(F(A)|^P\eta)\right)\cap D^2 .
 \tag{9}
$$

若 $F\tau>\gamma$，可以把并的上界降至 $\gamma$。确实，任意被查询的有序对在某个 $V_\zeta^2$ 中，$\zeta<\gamma$，而 $K(V_\zeta)\supseteq V_\zeta$。故更大下标所得的这个读数在 $\zeta$ 已可取得。此处只在 $V_{F\tau}^P$ 内对 $F(A)$ 的各个**限制**施 $K$，没有假定 $F(A)$ 整体在定义域内。

现在并的上界为 $u$，每个 $\eta<u$ 有
$F(A)|^P\eta=\Phi_F(R)|\eta$，且 $K$ 在这些输入上就是 $H$。由 (2)–(3) 得 (7)。特别令 $R$ 为第三个迹即得左自分配。

## 6. 点作用与上确界

由 (2) 可在 $f_F(\beta)<\gamma$ 时读取

$$
 f_{F\ast G}(f_F(\beta))=f_F(f_G(\beta)).
 \tag{10}
$$

具体地取 $\delta<a$ 使 $F\delta\ge\gamma$，则 $\beta<\delta$。截断迹在 $\beta$ 的序数列为 $\min(f_G(\beta),\delta)$，沿 $F$ 后再截到 $\gamma$ 正是右边。恒等左因子平凡。尤其

$$
 c(T_F\ast T_G)=f_F(c(T_G)).
 \tag{11}
$$

若 $c(T_G)\ge\delta$，$T_G|\delta$ 是恒等迹，转移后在 $D$ 上恒等。否则 “$\theta$ 是第一个偏离恒等的序数” 可以直接在截到 $\delta$ 的迹中读取，再作转移。取恒等的 $c(I)=\gamma$。

令 $g(<\beta)=\sup_{\nu<\beta}g(\nu)$。若 $\beta$ 为极限，$f_F(\beta)<\gamma$ 且 $f_F(f_G(<\beta))<\gamma$，则

$$
 f_{F\ast G}(<f_F(\beta))= f_F(f_G(<\beta)).
 \tag{12}
$$

这次把 $T_G|\delta$ 中截至 $\beta$ 以前的整张序数读数表施 $F$。两个严格界保证 $\beta$ 和读数上确界低于 $\delta$。转移后的表覆盖 $F\beta$ 以下**全部**输入，且值均低于 $\gamma$。序数上确界在传递目标里绝对。仅转移逐点等式 (10) 不能代替这一步。

## 7. 回到有限表

任取一个非恒等生成迹。左结合幂在到达恒等以前由 (6) 严格下降，故有限步到达恒等。按文稿命题 3.11 和引理 3.2，得到带指定生成元的某个 $A_s$。按[第 52 稿 §2](52-four-huge-Sigma.zh-CN.md)，用 (3)、(11) 得到临界点的严格排序与二进赋值的对应。对截断的恒等性，短映射在首动点以下的点逐一固定，首动点自身的查询 $(c,c)$ 仍能检测严格移动。因此该节证明对短迹不变。
