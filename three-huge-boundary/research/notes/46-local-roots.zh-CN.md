# 在同一个平方根上局部提升整张乘法表

[研究记录目录](../INDEX.md) · [当前结论与未决问题](../README.zh-CN.md) · [Lean 版本](../lean/README.zh-CN.md)

本篇接续[树代数的截断](10-cardinal-tree-extension.zh-CN.md)和[保幂测试](44-weak-tests.zh-CN.md)。以下是集合论纸面论证。只假设 ZFC 加一个 3-huge 基数。沿用第 10 篇限制不可达标签的树代数，简写为 $X$。

**结论。** 可以先固定 $b$，再任意指定一批低处的树。可以把整批树都提升到高处，保留它们之间的全部乘法、给定的投影和平方根的指定值。甚至可以在看过答案后再指定新的一批，保留原有答案。每次允许至多 $\kappa_2$ 个参数，任意有限轮均可。

下面的局部提升把高度一直取到 $\kappa_4+1$。这个高度是**值域**的高度。它没有给出这个高度上一棵可以参与任意乘法的平方根。

## 1. 同一个候选与同一族部分映射

令 $j:V\to M$ 为 3-huge 测度 $U$ 的传递超幂，$\kappa_i=j^i(\operatorname{crit}j)$，置

$$
       \lambda=\kappa_3,\quad \mu=\kappa_4,\qquad
       l=\lambda+1,\quad h=\mu+1.
$$

$w=w_h\in X_h^M$ 是[原构造](../../../three-huge/proof.zh-CN.md)的生成元，$r_\beta$ 是投影。对 $\tau=\lambda,\mu$ 取结构

$$
 \mathcal H_\tau=(H_{\tau^+},\,\in,\,\tau,\,X_{\tau+1},\,\ast,\,I,\,r,\,c,\,F).
$$

其中 $H_{\tau^+}$ 表示传递闭包大小至多为 $\tau$ 的集合构成的集合。树乘法、投影、首动点和标签作用都按关系图解释。所有较低层也可一同带上。满足关系是通常的集合结构满足关系。

**定理。** 以下对象同时存在于 $M$ 中。存在 $b\in X_l$ 及一个非空的部分初等映射族

$$
            \mathcal P\subseteq
            \{p:\mathcal H_\lambda\rightharpoonup\mathcal H_\mu\}.
$$

这里“部分初等”要求对定义域中任意有限组参数保持并反映全部一阶公式。每个 $p\in\mathcal P$ 都满足以下条件。

1. $|\operatorname{dom}p|\le\kappa_2$，且 $b$ 在定义域中，$p(b)=w$。
2. 对定义域内的 $z\in X_l$ 有

   $$
                 r_l p(z)=b\ast z.                                    \tag{1}
   $$

3. 对任意 $A\subseteq H_{\lambda^+}$，若 $|A|\le\kappa_2$，存在 $p'\in\mathcal P$ 延长 $p$ 并满足 $A\subseteq\operatorname{dom}p'$。

可以同时指定每个定义域都包含 $\kappa_0,\kappa_1,\kappa_2,\lambda$，像分别为 $\kappa_1,\kappa_2,\lambda,\mu$。从而

$$
          b\ast b=w_l,\qquad \ell(b)=2^{q(5)}.
$$

第一个等式在 (1) 中取 $z=b$。第二个等式由 $p(b)=w$、有限次左幂首次回到 $I$ 是公式、以及 $w$ 的已知幂长得到。

## 2. 证明

令 $N$ 为 $M$ 用 $j(U)$ 得到的内部传递超幂。使用以下两个事实。

- 外部的 $j\upharpoonright M:M\to N$ 初等。把每个公式相对化于用 $U$ 定义的超幂类，再施 $j$ 即得。这个映射与在 $M$ 内取超幂的映射不同。
- $N\subseteq M$，且 $M$ 认为 $N$ 对 $\mu$ 长序列封闭。因此 $H_{\mu^+}$ 在 $M,N$ 中相同。只需把元素的传递闭包编码为大小至多 $\mu$ 的带根良基外延关系。$\mu^+$ 的一致性也可由长 $\mu$ 的枚举一致性得到。

由第 10 篇第 2 节，在 $\mu+1$ 每棵树的传递闭包大小至多为 $\mu$，而且 $M,N$ 对树代数至此一致。具体来说，把只动 $\mu$ 的特殊树看成叶子，其他节点的输入截断都严格小于 $\mu$，分支数小于 $\mu$。两边对低层输入集合、投影及检验条件均一致。故

$$
                   \mathcal H_\mu^M=\mathcal H_\mu^N .
$$

同一集合结构的满足关系在这两个传递模型间绝对。

在外部看，存在初等映射

$$
  e=j\upharpoonright H_{\mu^+}^M:
            \mathcal H_\mu^N\longrightarrow\mathcal H_{j\mu}^N.
$$

这用到了 $j\upharpoonright M$ 的初等性。对每个 $z\in X_h^N$ 有

$$
 r_h^N e(z)
     =j(r_l^M z)=w\ast z.                                             \tag{2}
$$

第一步是 $j(l)=h$。第二步是 $w$ 的输入截断恰为 $l$，其分支是在低处取 $r_l z$ 后施 $j$ 并投到 $h$。$r_l z$ 的像已在 $X_h$。

在 $N$ 中考虑第 1 节命题沿 $j\upharpoonright M$ 所得到的参数。此时定义域结构为 $\mathcal H_\mu$，目标结构为 $\mathcal H_{j\mu}$，指定的目标点为 $j(w)$，每批询问大小至多为 $j(\kappa_2)=\lambda$。取候选根为 $w$。

先在外部考虑 $e$ 限制到各个 $N$ 中的至多 $\lambda$ 大小的集合 $A\subseteq H_{\mu^+}$，其中已经包括 $w,\kappa_1,\kappa_2,\lambda,\mu$。每个这样的限制本身属于 $N$。事实上，沿 $N$ 中的枚举写出图的各对，得到一列 $N$ 的元素。$M$ 对外部长 $\lambda$ 序列封闭，故此列先属于 $M$。在 $M$ 中用 $N$ 的长 $\mu$ 封闭性，得到此列属于 $N$，进而它所编码的限制也属于 $N$。这些限制都满足部分初等性、指定值和 (2)，而且随时可扩大到新的一批输入。这里没有把外部映射 $e$ 或全部这些限制组成的族当成 $N$ 的元素。

为在 $N$ 内取得所需的族，令 $P_0$ 为 $N$ 内所有满足大小、部分初等性、指定值和 (2) 的部分映射的集合。按序数递归令

$$
 P_{\alpha+1}=
 \{p\in P_\alpha:\,
    \forall A\in[H_{\mu^+}]^{\le\lambda}\,
       \exists p'\in P_\alpha\,
        (p\subseteq p'\ \land\ A\subseteq\operatorname{dom}p')\},
 \qquad P_\nu=\bigcap_{\alpha<\nu}P_\alpha
$$

（$\nu$ 为极限）。在 $N$ 内至迟在 $|P_0|^+$ 之前稳定，否则每轮至少删掉一个新元素。外部按这段良序归纳，上述 $e$ 的每个限制始终留在 $P_\alpha$ 中。后继步只要取定义域与 $A$ 的并，极限步由交集定义。稳定值因此非空，在 $N$ 内满足所需的扩张条件。沿 $j\upharpoonright M$ 反射，即得第 1 节定理。

## 3. 一次局部提升能保留多少等式

在 $M$ 中先取 $p\in\mathcal P$。给一个大小至多 $\kappa_2$ 的集合 $E\subseteq X_l$。把 $E$、旧定义域内所有树以及 $b$ 生成的子代数 $S$ 一次性加入下一批。闭包只用有限项，故大小仍至多 $\kappa_2$。得到的 $p'$ 在 $S$ 上是一个单射同态，且

$$
 \begin{aligned}
  p'(b)&=w,\\
  r_l p'(z)&=b\ast z,\\
  p'(z\ast z')&=p'(z)\ast p'(z') \quad (z,z'\in S).
 \end{aligned}
$$

如需保留低层投影，将有关参数、结果一并加入这批即可，得到 $p'(r_\xi z)=r_{p'(\xi)}p'(z)$。对任意 $l\le D\le h$，令 $\phi_D=r_D\circ p'|S$，便有

$$
    \phi_D(b)=w_D,\qquad
    r_l\phi_D(z)=b\ast z,\qquad
    \phi_D(L_i z)=L_i(\phi_D z).
$$

特别地，若有多个左幂轨道经过 $b$，这些轨道在同一次选择中都能经由同一个 $w_D$ 提升，相交处的赋值完全相同。可以在看到这批值后再要求另一批，也可以预先要求可数多条轨道。

## 4. 和 q(6) 还差什么

在 $w$ 的临界点列中取 $D=\gamma_5+1$，则 $\ell(w_D)=64$。本篇处理了第 44 篇中一个局部问题，即怎样给新根在多条相交轨道上的作用选取共同的值。

要构造可用的生成元，仍需让其他树以这个新根作为右参数取值。那些输入截断高于 $l$ 的行需要读到新根本身的高处信息。第 1 节保证能延长之前的部分映射，**没有保证**任意已经选好的增链在极限处还可延长，也没有保证对方的分支表能够读到整个部分映射族并与后来的选择相容。直接把局部同态当成一个已经在 $X_D$ 内的平方根，会遗漏这两处要求。因此尚未得到 $q(6)$ 的存在性证明。
