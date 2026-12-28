# 一个 almost 3-huge 基数足以证明 q(5) 存在

[研究记录目录](../INDEX.md) · [当前结论与未决问题](../README.zh-CN.md) · [Lean 版本](../lean/README.zh-CN.md)

令 $A_s$ 为有 $2^s$ 个元素的普通二进制 Laver 表，末元写作 0，首行的最小正周期记为 $\pi_s(1)$。置

$$
 q(k)=\min\{s:\pi_s(1)=2^k\}.
$$

**定理。** 在 ZFC 中，存在一个 almost 3-huge 基数蕴含 $q(5)$ 存在。这里 almost 3-huge 的嵌入条件是

$$
 j:V\longrightarrow M,\qquad
 \kappa_0=\operatorname{crit}j,\quad\kappa_{i+1}=j(\kappa_i),\qquad
 {}^{<\kappa_3}M\subseteq M .
$$

采用传递目标类。这个名称的用法见 [Bagaria 与 Lücke，Huge Reflection，第 20 页脚注 6](https://www.math.uni-hamburg.de/personen/luecke/publications/HugeRefl_correction.pdf#page=20)。下面第 1 节给出只量化集合的版本，全文按该版本理解。第 6 节证明完整的 3-huge 能给出这个理论的传递集合模型。

证明沿用[原来 3-huge 证明](https://github.com/hzyhhzy/laver-table-results/blob/main/three-huge/proof.md)的树代数和单生成代数引理。原证明把最高层生成元的整张表放进目标模型。这里选一个在 $\lambda=\kappa_3$ 连续的见证，然后把最高两层的生成元留在模型外面。最容易漏掉的是只动最后一点的旧树。它会把新生成元送到另一个外加元素，因此需要两个新元素。

## 1. 测度塔及连续见证

取不可数基数 $\kappa_0<\kappa_1<\kappa_2<\lambda$，其中 $\lambda$ 强不可达。对每个序数 $\kappa_2\le\rho<\lambda$，给出 $\mathcal P(\rho)$ 上的真、正规、细、$\kappa_0$ 完备超滤子 $U_\rho$。要求如下。

1. 对 $\rho\le\tau<\lambda$，映射 $x\mapsto x\cap\rho$ 将 $U_\tau$ 推至 $U_\rho$。
2. 对 $U_\rho$ 几乎所有 $x$，

   $$
   \operatorname{otp}(x\cap\kappa_1)=\kappa_0,\qquad
   \operatorname{otp}(x\cap\kappa_2)=\kappa_1,\qquad
   \operatorname{otp}(x)<\kappa_2.
   $$

3. 对每个 $f:\mathcal P(\rho)\to\kappa_2$，有 $\rho\le\tau<\lambda$ 使

   $$
   U_\tau\text{-几乎处处}\qquad f(x\cap\rho)<\operatorname{otp}(x).
   $$

给定开头的嵌入，从种子 $j''\rho$ 派生超滤子，亦即 $A\in U_\rho$ 当且仅当 $j''\rho\in j(A)$。闭包只用到长度 $\rho<\lambda$。前两条分别由投影和种子序型得到。第 3 条只需选 $\tau$ 严格大于 $j(f)(j''\rho)<j(\kappa_2)=\lambda$。$\kappa_0$ 可测，逐次用初等性与短序列封闭性知 $\kappa_i$ 到 $\lambda$ 为止都是强不可达基数。具体而言，目标中的正则性不能被长度小于该基数的外部序列破坏。对于强极限性，每个较小序数的子集都在目标中，目标里已有把这整个幂集注入某个更小序数的函数。

反过来，用上述测度塔取超幂的直接极限，再传递化，记嵌入为 $j:V\to M$。代表元写作 $[\rho,f]$。比较有限多个代表时，全都拉回同一更高层。投影条件保证比较结果一致，各层的 Łoś 定理给出初等性。若有可数下降链，所有代表层数由某个 $\tau<\lambda$ 同时控制，就会在 $U_\tau$ 的超幂中得到下降链，违反可数完备性。每个元素的全部前驱可以用集合多的代表覆盖，因为可在各较高层限制代表函数的值域到给定代表各值的并再添一个默认值。故坍缩合法。

正规性和细性给出

$$
 [\rho,\mathrm{id}]=j''\rho .
$$

这里正规性也可在更高层用，因为一个在 $x\cap\rho$ 中取值的函数也在 $x$ 中取值。完备性固定 $\kappa_0$ 以下的序数。读出三条序型条件得到

$$
 j(\kappa_0)=\kappa_1,\qquad j(\kappa_1)=\kappa_2,\qquad
 \rho<j(\kappa_2)\quad(\kappa_2\le\rho<\lambda).
$$

而任意 $\alpha<j(\kappa_2)$ 可取值域包含于 $\kappa_2$ 的代表，第 3 条给 $\alpha<\tau<\lambda$。因此 $j(\kappa_2)=\lambda$。

若 $\eta<\lambda$ 且 $\langle y_i:i<\eta\rangle$ 是 $M$ 中元素的外部序列，可将所有代表推到同一个 $\rho\ge\eta$。写成 $y_i=j(f_i)(j''\rho)$。在 $M$ 中用 $j(\langle f_i:i<\eta\rangle)$、种子 $j''\rho$ 及 $j''\eta$ 的递增枚举就能恢复整个序列。故 $M$ 对所有长度严格小于 $\lambda$ 的序列封闭。特别地 $V_\lambda\subseteq M$，因为 $V_\lambda$ 的每个元素遗传大小都小于 $\lambda$。

此时置 $\mu=j(\lambda)$。直接极限的额外好处是

$$
 \boxed{\displaystyle\mu=\sup_{\rho<\lambda}j(\rho).}
$$

事实上 $\alpha<\mu$ 有值域包含于 $\lambda$、定义域为某个 $\mathcal P(\rho)$ 的代表。定义域大小小于 $\lambda$，由正则性值域有界。这里不要求任意给定的 almost 3-huge 嵌入都连续。取塔后改用这个新见证。

## 2. 需要的树代数事实

下面用 $X_\theta$ 记高度 $\theta$ 的树代数。$I$ 是左单位和右零元。非单位 $a$ 有严格递增的标签 $f_a:d_a\to\theta$，$d_a<\theta$，以及子树表 $\Phi_a:X_{d_a}\to X_\theta$。标签在定义域外延拓为饱和值 $\theta$。从首动点 $c(a)$ 反复施标签，在有限步内饱和。若 $c(a)=d_a$，则子树表必须是恒等包含。写 $r_\xi$ 表示向高度 $\xi$ 投影，较低层的树嵌入较高层后仍用同一个码。

这些代数满足下列性质。

- $a\ast y=\Phi_a(r_{d_a}y)$，乘积在非单位左因子时严格降低树秩。
- 投影相容，保持乘法，乘法左自分配。
- 非单位的首动点严格低于层高。向首动点及其以下投影变成单位，向更高层高投影保持首动点。
- 若 $\rho$ 强不可达，$\xi<\rho$ 时 $|X_\xi|<\rho$，且 $X_\rho\subseteq V_\rho$。若 $M$ 与背景共享 $V_\rho$ 并都认为 $\rho$ 强不可达，则 $X_\xi^M=X_\xi$ 对 $\xi\le\rho$ 成立，且 $X_{\rho+1}^M\subseteq X_{\rho+1}$。包含保持乘法和投影。

详细构造见本篇附录 A。这里采用和[原树证明](https://github.com/hzyhhzy/laver-table-results/blob/main/three-huge/proof.md)等价的集合码记法。末一句只需从内往外核对，非单位根的输入层至多为 $\rho$，所以所有全称检验遍历的是相同输入。下文只在 $\rho=\lambda$ 用这个包含。特别地不假定 $V_\mu$ 为两模型所共有，也不要求 $\mu$ 在背景中正则。

## 3. 所有严格低于 μ 的截断

对 $\xi<\mu$，令

$$
 d_\xi=\min\{\alpha:j(\alpha)\ge\xi\}.
$$

第 1 节的连续性给 $d_\xi<\lambda$。当 $\xi\le\kappa_0$ 时令 $a_\xi=I$，否则令

$$
 a_\xi=\big(j\restriction d_\xi,\quad
                  B\mapsto r_\xi^M j(B)\quad (B\in X_{d_\xi}^M)\big).
$$

此时 $d_\xi<\xi$，沿 $\kappa_0,\kappa_1,\kappa_2,\lambda,\mu$ 的有限轨道即可看出。输入均在外部 $X_{d_\xi}$ 中。两张图各自大小严格小于 $\lambda$，单项都在 $M$ 中，故图也在 $M$ 中。

由附录 B 的截断归纳得到

$$
 a_\xi\in X_\xi^M,\qquad r_\zeta^M a_\xi=a_\zeta\quad(\zeta\le\xi<\mu).
$$

具体地，标签保序及有限次到顶来自 $j$，分支保持乘法、首动点和作用来自初等性及投影。向 $\zeta$ 投影时用 $j(d_\zeta)\ge\zeta$，即可在施 $j$ 前先投到 $d_\zeta$。若 $\zeta\le\kappa_0$，$X_\zeta$ 中的码属于 $V_{\kappa_0}$，由 $j$ 固定。以上归纳只涉及比 $\mu$ 小的层高。

## 4. 用两个外加元素代替最高两张表

以下在背景宇宙中构造集合代数

$$
 S=X_{\mu+1}^M\ \sqcup\ \{b,g\}.
$$

将旧元素视为带统一标签的副本。定义投影 $P_\xi$，其中 $\xi\le\mu$。对旧元素用原投影，对新元素规定

$$
 P_\xi b=P_\xi g=a_\xi\quad(\xi<\mu),\qquad
 P_\mu b=P_\mu g=b .
$$

所有较低投影相容。在 $\mu$ 处，把 $X_\mu^M\sqcup\{b\}$ 看作 $S$ 的子集。设 $T$ 是只动 $\mu$ 的旧树。它的标签是 $\mathrm{id}_\mu$，原子树表是恒等包含。

**唯一的例外。** 若旧的非单位树 $x$ 满足 $d_x=\mu$，则 $x=T$。因为 $\mu$ 是极限序数，严格递增的 $\mu\to\mu+1$ 不可能取到 $\mu$。若首动点小于 $\mu$，从它迭代永远到不了饱和值 $\mu+1$。故 $c(x)=d_x=\mu$，由刚性条件唯一确定。这一段不用 $\mu$ 的外部正则性。

定义 $S$ 上的乘法 $\star$。右参数 $y$ 可为任何元素。

$$
\begin{aligned}
 I\star y&=y,\\
 T\star y&=P_\mu y,\\
 x\star y&=x\ast^M P_{d_x}y
       &&(x\text{ 为其他旧非单位树}),\\
 b\star y&=j(P_\lambda y),\\
 g\star y&=j(P_{\lambda+1}y).
\end{aligned}
$$

旧乘法没有改变。末两行有意义，因为 $\lambda+1<\mu$，$P_\lambda y$ 和 $P_{\lambda+1}y$ 分别在外部 $X_\lambda$ 和 $X_{\lambda+1}$ 中。两个值分别属于 $X_\mu^M$ 和 $X_{\mu+1}^M$。这里用的只是对单个集合施 $j$，没有把整张外部作用表置于 $M$。

### 投影同态

先证明对每个 $\xi<\mu$，

$$
 P_\xi(x\star y)=(P_\xi x)\ast^M(P_\xi y).
$$

左因子为 $I,T$ 直接成立。其他旧非单位 $x$ 的情形，在旧代数中计算。若 $\xi\le d_x$，则 $r_\xi^M P_{d_x}y=P_\xi y$。若 $\xi>d_x$，投影后的 $x$ 所读的输入层仍至多为 $d_x$，所以把右参数换成 $P_\xi y$ 不影响结果。

当 $x=b,g$ 时，分别令 $e=\lambda,\lambda+1$。若 $\xi>\kappa_0$，由 $d_\xi<\lambda\le e$ 有

$$
 r_\xi^M j(P_e y)
 = r_\xi^M j(P_{d_\xi} y)
 = a_\xi\ast^M P_\xi y.
$$

第一步用 $\xi\le j(d_\xi)$ 及投影相容，第二步用第 3 节的定义。若 $\xi\le\kappa_0$，先投到 $\xi$ 再用 $j$ 固定该截断，结论一样。

接着证明 $P_\mu(x\star y)=P_\mu x\star P_\mu y$。旧非例外行仍只读 $d_x<\mu$，旧投影相容即可。$I,T$ 由定义成立。对 $b,g$，左端同为 $j(P_\lambda y)$，恰好等于 $b\star P_\mu y$。这也证明 $P_\mu$ 的像对乘法封闭。

### 左自分配与停机

$S$ 上每个左乘都是同态。$I$ 和 $T$ 分别对应恒等和 $P_\mu$。其他旧行先作 $P_{d_x}$ 再作旧左乘。新行先作低投影再用 $j$，第 2 节的包含和初等性保证保持乘法。于是 $\star$ 左自分配，且 $I$ 仍为右零元。

每次非单位左乘都严格降低下列字典序中的秩。

| 元素 | 第一坐标 | 同一类内的第二坐标 |
|---|---:|---|
| $X_\mu^M$ | 0 | 原树秩 |
| $b$ | 1 | 0 |
| $T$ | 2 | 0 |
| 其余旧树 | 3 | 原树秩 |
| $g$ | 4 | 0 |

为使各类互斥，第四行只取不在前三行的旧树。低层旧非单位行与任意元素的乘积仍在低层，秩下降。$b$ 总落入低层，$T$ 至多落入 $b$ 那一层，其余旧行的结果是它的旧子树，$g$ 总落入旧代数。这证明从 $g$ 出发反复右乘 $g$ 必在有限步内到达 $I$。

## 5. 读出首行周期

令 $u_0=g,\ u_{i+1}=g\star u_i$。对 $u_1=j(a_{\lambda+1})$ 有 $c(u_1)=\kappa_1$。现在 $u_1,u_2,u_3$ 的首动点依次为 $\kappa_1,\kappa_2,\lambda$，都严格低于 $\lambda+1$。逐次先投到 $\lambda+1$，首动点不变，再施 $j$，可得

$$
 c(u_4)=\mu<\mu+1.
$$

故 $u_4\ne I$。这里保留 $\lambda+1$ 的那个额外位置正是使用 $g$ 的理由。

在任意有左单位兼右零元、满足左自分配、非单位左乘严格降秩的代数中，单个非单位元生成的有限代数是普通 $A_s$。这里的有限表引理见附录 C、[原文第 1 节](https://github.com/hzyhhzy/laver-table-results/blob/main/three-huge/proof.md)和 [Falling.period32](https://github.com/hzyhhzy/laver-table-results/blob/main/three-huge/lean/ThreeHuge/Finite.lean)。这里第一步使用的左幂是反复**右乘** $g$，用来读出首行周期的 $u_i$ 则是反复**左乘** $g$。

因 $u_3$ 在 $A_4$ 中为 0 而 $u_4$ 在所得表中非零，所得表的阶数大于 4 且首行周期不整除 16。逐层投影时周期只能保持或减半，故有某阶首行周期恰为 32。证毕。

## 6. 相对一致性强度

从完整 3-huge 测度取通常的超幂 $i:V\to N$，记 $\lambda=i^3(\operatorname{crit}i)$。$N$ 对长度 $\lambda$ 的外部序列封闭。把原测度投影到各 $\rho<\lambda$，得到第 1 节的塔。每个单独的测度都在 $V_\lambda\subseteq N$ 中，整座塔长度为 $\lambda$，因而也在 $N$ 中。

第 1 节的三条条件在 $N$ 中仍成立，所用的各个真低层集合、函数和见证在两边一致。$i(\lambda)>\lambda$ 在 $N$ 中强不可达。因此

$$
 V_{i(\lambda)}^N\models\mathrm{ZFC}+\text{存在一个 almost 3-huge 基数}.
$$

这给出通常意义下严格降低一致性强度的理由。第 1 节的连续见证是在这个较弱假设下重新由塔生成的，不要求原来的完整 3-huge 见证在 $\lambda$ 连续。

## 7. 范围

在相应塔中把 $\kappa_2$ 换成 $\kappa_{n-1}$，把 $\lambda$ 换成 $\kappa_n$，并使用相应的序型条件时，给出 almost $n$-huge 条件下第 $n+1$ 次右嵌套乘积非零，其中 $n\ge1$。本篇所需的数值结论只取 $n=3$。没有证明 almost 3-huge 是最弱的充分条件，也没有给出纯成员语言里该存在性证明的精确符号数。

### Lean 核验范围

[入口](../../lean/Almost.lean)给出两个定理。第一条由[正规细测度塔](../../lean/Almost/Measure.lean)推出普通 Laver 表中存在首行首次零点为 32 的最小阶数，第二条把[完整的 3-huge 测度](../../lean/ThreeHuge/Standard.lean)逐层截断到这个塔。

~~~lean
theorem ThreeHuge.q5_of_AH3 (h : ThreeHuge.AH3.{u}) :
    ∃ n, ThreeHuge.Q5 n

theorem ThreeHuge.H3_implies_AH3 (h : ThreeHuge.H3.{u}) :
    ThreeHuge.AH3.{u}
~~~

Lean 的塔为所有 $\rho<\lambda$ 编号，$\rho<\kappa_2$ 处的测度可由 $\kappa_2$ 处投影得到。每层写在 $\mathcal P(\lambda)$ 上，集中于 $\mathcal P(\rho)$，因此与第 1 节等价。两条固定序型只在 $\rho=\kappa_2$ 处要求，其余层的结论由投影推出。第 3 条在代码里叫 `catchUp`。给任意较低层函数，先同样在 $\kappa_2$ 处复合投影再用第 3 条即可。

- [拼接](../../lean/Almost/Family.lean)只给出一个具有指定投影的超滤子，没有假定它在全长正规或完备。[代表元](../../lean/Almost/Seed.lean)仅依赖某个有界初段，[序数坐标](../../lean/Almost/Tower.lean)与[小对象编码](../../lean/Almost/Reify.lean)用于实现第 1 节所需的直接极限操作。
- [局部生成元](../../lean/Almost/Actor.lean)、[两个外部点的乘法](../../lean/Almost/Star.lean)和[下降性](../../lean/Almost/Stop.lean)实现第 3、4 节。[首行周期](../../lean/Almost/Period.lean)和[主定理](../../lean/Almost/Conclusion.lean)完成第 5 节。[有限表递归](../../lean/ThreeHuge/Canonical.lean)给出表内的实际乘法。
- [投影定理](../../lean/Almost/Projection.lean)从原来的完整测度得到同一组基数上的塔。第 1 节中类初等嵌入与测度塔的对应、第 6 节中传递集合模型的构造和一般 $n$ 的推广为纸面论证。Lean 证明直接以集合型的测度条件为前提。

---

# 附录 A. 树代数的集合码构造

本附录的编号 (1) 到 (8) 供附录 B 引用。

## A.1. 各级作用代数的定义

对每个序数 $\theta$ 构造集合 $X_\theta$。其中每个对象 $A$ 有以下数据或派生操作。

- 一个作用 $F^\theta_A:\theta+1\to\theta+1$，将 $\theta$ 视为饱和值。
- 一个首动点 $c^\theta(A)$，恒等对象取值 $\theta$。
- 到更低级的投影 $r_\xi A\in X_\xi$（$\xi\le\theta$），$r_\theta$ 为恒等。
- 一个二元运算 $A\ast_\theta B$。

各级共享一个固定的空码 $I$。其序数作用恒等，投影仍为 $I$，$I\ast B=B$。非空码用带标记的通常集合序对表示，**码中不存 $\theta$**。因此同一个码在更高级可以原样使用。若一个对象已经属于 $X_\beta$，而要对它施以 $\xi\ge\beta$ 的投影，约定原样返回。下面同时证明嵌套和这一约定的相容性。

### A.1.1 节点及其作用

在第 $\theta$ 级，一个非空码有形式

$$
 A=(f,\Phi),\qquad f:d\longrightarrow\theta,\qquad
                  \Phi:X_d\longrightarrow X_\theta,\qquad d<\theta.
 \tag{1}
$$

其中 $f$ 严格递增，补成

$$
 F^\theta_A(\alpha)=
 \begin{cases}f(\alpha)&\alpha<d,\\ \theta&d\le\alpha\le\theta.\end{cases}
$$

令 $c=c^\theta(A)$ 是第一个不动性失败处，故 $c\le d$。要求从 $c$ 出发有限次施 $F_A^\theta$ 达到 $\theta$。特别地，从 $c$ 至 $d$ 以前都严格抬高。若 $c=d$，即 $f=\mathrm{id}_d$，强制 $\Phi(B)=B$ 对所有 $B\in X_d$ 成立。这个条件使只移动顶端的位置只有一种编码。

定义

$$
 A\ast_\theta B=\Phi(r_d B). \tag{2}
$$

式 (1) 的第二个箭头是归纳式。只能用已经构成的子码填 $\Phi$ 的值，不能自引用。

### A.1.2 投影

给 $\xi<\theta$，令 $e=\operatorname{dom}(f\upharpoonright f^{-1}[\xi])$，即满足 $f(\alpha)<\xi$ 的所有 $\alpha<d$ 组成的初段。若 $\xi\le c$，则 $e=\xi$，置 $r_\xi A=I$。若 $\xi>c$，有限次到顶保证 $e<\xi$，置

$$
 r_\xi A=(f|e,\ \ B\mapsto r_\xi(\Phi(B))\quad (B\in X_e)).
 \tag{3}
$$

这里 $e\le d$，所以 $X_e\subseteq X_d$ 已由较低级的构造给出。$r_\xi$ 在右侧只作用于子码。要求 (3) 实际属于 $X_\xi$，并要求各投影相容。序数函数的投影满足

$$
 F^\xi_{r_\xi A}(\alpha)=\min(F^\theta_A(\alpha),\xi)\quad(\alpha\le\xi).
$$

### A.1.3 接纳条件

除前面的条件外，接纳一个非空码还要求以下检验全部通过。作用和运算的级数均按各自所在集合计算。

1. $\Phi(I)=I$，对 $B,C\in X_d$，

   $$
   \Phi(B\ast_d C)=\Phi(B)\ast_\theta\Phi(C).
   \tag{4}
   $$

2. 对 $B\in X_d$ 以及 $\alpha\le d$，

   $$
   c^\theta(\Phi(B))=F_A^\theta(c^d(B)),\qquad
   F^\theta_{\Phi(B)}(F^\theta_A(\alpha))
        =F^\theta_A(F^d_B(\alpha)).
   \tag{5}
   $$

3. 对 $B\in X_d,\ \xi<\theta$，

   $$
   r_\xi(\Phi(B))=(r_\xi A)\ast_\xi (r_\xi B).
   \tag{6}
   $$

   若 $d\le\xi$，$r_\xi B$ 指同一个码。若 $\xi\le c$，右端就是 $r_\xi B$。

这里的 $I$ 和 $(f,\Phi)$ 是两种不同的标签。$X_0=\{I\}$。

### A.1.4 存在性和嵌套性

先按 $\theta$ 做普通超限递归。较低各级已给出后，在本级从 $I$ 起，自下而上接纳所有满足条件的良基树。每一节点的分支集是已经给定的某个 $X_d$。整个树可用有限路径集连同节点标签编码，所有路径取自

$$
 \left(\bigcup_{d<\theta} X_d\right)^{<\omega}
$$

的子集，可用的节点标签 $f$ 也构成集合。故可以在一个集合内筛选良基标号树，再由良基递归转为 (1) 的通常集合码。图 (4) 中的乘法只要两个已给子码，按 (2) 取左子码的某个子码，或由左恒等直接返回右子码。(5) 只读序数函数，(6) 的右端在更低级计算。所有检验都是确定的，没有假设待求的整个 $X_\theta$ 已给定。反之，若一整族子码都已接纳，把它们接在一个新根下仍是良基树，只要根满足各项检验即可接纳。

**嵌套引理。** 若 $\beta<\theta$，则 $X_\beta\subseteq X_\theta$，乘法不变，投影至 $\xi\le\beta$ 不变，而对 $\beta\le\xi\le\theta$ 的投影为码本身。

按外层 $\theta$ 归纳，本层再对子码的集合秩归纳。$I$ 直接成立。若 $A$ 来自 $X_\beta$，$f$ 及 $d$ 原样保留。原来饱和到 $\beta$ 的输出在新级改为 $\theta$，故有限次到顶仍成立。子码都已能原样使用，(4) 中的两个子码相乘按 (2) 仍给旧结果。(5) 的首动点对非恒等子码未变，对恒等子码由 $\beta$ 改为 $\theta$。第二个等式中 $\alpha<d$ 时比较的是小于 $\beta$ 的原输入上的输出，两边仅同时将可能的饱和值 $\beta$ 换为 $\theta$。$\alpha=d$ 时两边都到顶。(3) 在 $\xi<\beta$ 时照旧，在 $\xi\ge\beta$ 时 $e=d$ 且每个子码的投影均为自身，故给回 $A$。(6) 在后一区间由 $B\in X_d,\ r_d B=B$ 直接成立。由此同时得到投影相容和嵌套引理。这个证明也说明同一层有限个子码的接纳先后不影响任何读数。

## A.2. 基本恒等式

**引理。** 每个 $r_\xi:X_\theta\to X_\xi$ 都是同态，$X_\theta$ 满足

$$
 \begin{aligned}
 A\ast(B\ast C)&=(A\ast B)\ast(A\ast C),\\
 c(A\ast B)&=F_A(c(B)),\\
 F_{A\ast B}(F_A(\alpha))&=F_A(F_B(\alpha)).
 \end{aligned} \tag{7}
$$

这里省略 $\theta$，且 $A\ast I=I$。每个 $A\ne I$ 都有

$$
 \operatorname{rank}(A\ast B)<\operatorname{rank}(A).
 \tag{8}
$$

证明同态性时，若 $A\ne I$，用 (6) 于 $r_dB$，得到

$$
 r_\xi(A\ast B)=(r_\xi A)\ast_\xi r_\xi(r_dB).
$$

若 $\xi\le d$，由投影相容性即得结论。否则 $r_\xi A$ 不是恒等且其输入截断 $e\le d$。其右参数只读到 $e$，所以 $r_dB$ 与 $r_\xi B$ 给出相同结果。恒等左因子直接成立。

据此 (4) 与 (2) 给

$$
 A\ast(B\ast C)=\Phi((r_d B)\ast_d(r_d C))=(A\ast B)\ast(A\ast C).
$$

(5) 用于 $r_d B$ 即给 (7) 的其余两式，作用超过或等于 $d$ 的输入均饱和。最后 (8) 来自 $\Phi$ 的值属于码的传递闭包且具有严格较小的集合秩。证毕。

## A.3. 不可达点及其后继处的大小

以下 $\rho$ 是强不可达基数。

**引理 1。** 当 $\beta<\rho$ 时 $X_\beta\in V_\rho$，且 $X_\rho\subseteq V_\rho$。

先对 $\beta<\rho$ 归纳。所有分支标签和序数函数组成的集合属于 $V_\rho$。附录 A.1.4 节的路径、标号树、幂集与良基解码都可在 $V_\rho$ 内进行。为明确绝对性，每棵树大小小于 $\rho$，若良基则有小于 $\rho$ 的秩标号。若不良基，有一条可数下降路径，仍在 $V_\rho$ 中。解码由集合良基递归唯一决定。根的检验只针对已给的低级对象、子码和投影。于是 $X_\beta$ 本身在 $V_\rho$ 内。到 $\beta=\rho$ 时，单个非空码有 $d<\rho$，$f$ 的图和 $X_d$ 都属于 $V_\rho$。对子码用集合秩归纳，全部子码都属于 $V_\rho$，且子码数小于 $\rho$。由正则性它们的秩有共同的严格小于 $\rho$ 的上界，故该码本身也在 $V_\rho$ 中。

**引理 2。** $|X_{\rho+1}|\le\rho$。

若 $d=\rho$，则 $f:\rho\to\rho+1$ 不可能取到 $\rho$，否则后继输入无处可去。若首动点小于 $\rho$，从它出发有限步永不到顶。因而只有 $f=\mathrm{id}_\rho$，且按定义 $\Phi(B)=B$，这种码至多一个，记为 $T_\rho$。对其余非空码有 $d<\rho$。把整棵树第一次遇到的 $T_\rho$ 统一缩成一个特殊叶子。余下每个节点的分支数都小于 $\rho$，节点标签及分支标签分别只有至多 $\rho$ 种。每一有限深度有小于 $\rho$ 个节点，整棵树也有小于 $\rho$ 个节点。强不可达性给 $\rho^{<\rho}=\rho$，所以这样的树至多 $\rho$ 棵。把特殊叶子原样换回即恢复原码。证毕。

**引理 3。** 若 $M$ 为传递 ZFC 内模型，$\rho$ 在背景和 $M$ 中均强不可达且 $V_\rho^M=V_\rho$，则 $X_\beta$ 及运算、投影在两边对 $\beta\le\rho$ 完全相同，且

$$
 X_{\rho+1}^M\subseteq X_{\rho+1}
$$

并保留运算和投影。

$\beta<\rho$ 的情形由引理 1 的构造。$\beta=\rho$ 时每个候选码都在共同的 $V_\rho$ 中。对单个这样的码按子码秩归纳，其 $X_d$ 在两边相同，所有条件都在相同集合上检验。于是两边接受同样的码。$\beta=\rho+1$ 时只需从内往外。对内部已接受的码按秩归纳，分支的定义域 $X_d$ 在两边相同，子码及其投影由归纳假设一致，(4) 至 (6) 在外部原样通过。乘法由码直接计算，所以一致。此处不要求两边的 $\mathcal P(V_\rho)$ 相同。

# 附录 B. 对每个严格截断的归纳

以下令 $\kappa=\kappa_0$。在 $\kappa<\theta<\mu$ 时，令 $d=d_\theta$，$\Phi_\theta(B)=r_\theta^M j(B)$，$a_\theta$ 如第 3 节所定义。

**主引理。** $a_\theta\in X_\theta^M$ 且对所有 $\xi\le\theta$，
$r_\xi^M a_\theta=a_\xi$。

按 $\theta$ 归纳。以下关于 $X$ 的运算均在 $M$ 中进行，$j$ 只在外部用于核实这些集合的性质。

1. $f_\theta$ 严格递增，首动点为 $\kappa$。从 $\kappa$ 出发至多 $4$ 次便饱和。若 $d=\kappa$，每个 $B\in X_\kappa$ 都属于 $V_\kappa$，故 $j(B)=B$，投影仍为 $B$，满足特殊要求。
2. 由附录 A.3 引理 3，$X_d^M$ 的运算与外部一致。因此 $B\mapsto j(B)$ 是从这个代数到 $X_{j(d)}^M$ 的同态，并保留 $I$。再投影得到 (4)。
3. 对任意 $B\in X_d^M$，首动点在转移后为 $j(c^d(B))$，投影到 $\theta$ 后取与 $\theta$ 的较小者，恰是 (5) 的第一式。$\alpha<d$ 时，$j(\alpha)<\theta$，故

   $$
    F^\theta_{\Phi_\theta(B)}(j\alpha)
      =\min\{j(F^d_B(\alpha)),\theta\}
      = F^\theta_{a_\theta}(F^d_B(\alpha)).
   $$

   $\alpha=d$ 时两边都是 $\theta$。
4. 取 $\xi<\theta$。若 $\kappa<\xi$，式 (3) 中 $e=d_\xi$，对 $C\in X_e^M\subseteq X_d^M$ 有 $r_\xi^M\Phi_\theta(C)=r_\xi^M j(C)=\Phi_\xi(C)$。所以 (3) 正给出归纳假设中的 $a_\xi$。对任意 $B\in X_d^M$，由 $\xi\le j(e)$ 和投影的转移，

   $$
   r_\xi^M\Phi_\theta(B)
     =r_\xi^M j(B)=r_\xi^M j(r_eB)
     =\Phi_\xi(r_eB)=a_\xi \ast_\xi r_\xi B.
   $$

   若 $\xi\le\kappa$，则 $r_\xi a_\theta=I$。由 $j(\xi)\ge\xi$ 及 $r_\xi B\in X_\xi\subseteq V_\kappa$，
   $r_\xi^M j(B)=r_\xi^M j(r_\xi B)=r_\xi B$，也满足 (6)。各投影由归纳假设相容。

因此根的全部条件成立。每个子码 $\Phi_\theta(B)$ 已经是 $X_\theta^M$ 的元素，故根被接纳。这里 $X_\theta^M$ 是在 $M$ 中对所有序数预先定义好的代数。构造 $a_\theta$ 没有使用“它将属于这个代数”来假设子码存在。

# 附录 C. 单生成有限表

在第 4 节代数中取 $A=g$，本附录的 $a_k$ 是从 $A$ 反复右乘 $A$ 得到的幂，独立于第 3 节的截断符号。用 $\ast$ 表示 $\star$。

写 $a_1=A,\ a_{k+1}=a_k\ast A$。由第 4 节的降秩性质，必在有限步首次到达 $a_L=I$。此前每步严格降秩，因而 $a_1,\dots,a_L$ 互异，以后以 $L$ 为周期。证明它们已经封闭。$a_L$ 是左恒等。若 $i<L$，已有 $a_i\ast a_1=a_{i+1}$，且

$$
 a_i\ast a_{k+1}=(a_i\ast a_k)\ast a_{i+1}.
 \tag{10}
$$

对 $i$ 从大到小、行内对 $k$ 从小到大归纳。第 $i$ 行的值总在后面的 $a_{i+1},\ldots,a_L$ 中，任何非末值的下一项严格靠后。到达 $a_L$ 后从 $a_{i+1}$ 重新开始。因此每行的首周期严格递增并在末元结束，周期整除 $L$。编号乘法完全由 (10) 确定。

为说明 $L$ 是二幂，设 $H=2^{v_2(L)}$。若 $L\ne H$，则 $L\ge3H$。令 $b=L-2H>0$。最后 $2H$ 个点的非末行与普通 $A_{\log_2 H+1}$ 的非末行一致，输出整体平移 $b$。这里右参数仍按原正整数读。事实上这张普通表的非末行周期均整除 $H$，故 (10) 中的右参数 $b+i+1$ 与 $i+1$ 等效。当前值是末元时下一项同样重新从平移后的首项开始。由降序归纳得到所说的一致性。于是在第 $b$ 行，从 $b+1$ 起按 (10) 逐次右乘 $b+1$，在尾块的每个非末行都等效于右乘 1，恰走遍最后 $2H$ 个元素。周期 $2H$ 应整除 $L$，与 $H$ 的定义矛盾。故 $L=2^s$，按递推唯一性，这就是以 $A$ 为生成元 1 的普通 $A_s$。
