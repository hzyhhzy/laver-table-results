# 以 q(8) 为自变量的 3-huge 短证明障碍

[研究记录目录](../INDEX.md) · [当前结论与未决问题](../README.zh-CN.md) · [Lean 版本](../lean/README.zh-CN.md)

设 $a=q(8)$，$b=q(9)$。$q(k)$ 是普通二进制 Laver 表第一行周期首次为 $2^k$ 的阶数。沿用[第 40 篇](40-pure-nine.zh-CN.md)的记号及同一门纯成员语言的 Hilbert 演算，理论 $T_3$ 是 ZFC 加存在一个 3-huge 基数。下文 $F$ 表示该演算的见证估计中使用的 $F_{\varepsilon_0}$，见 [Cantor.lean](../../lean/Q5Bounds/Q5/Lower/Cantor.lean)。具体为 $\varepsilon_0[0]=1$，$\varepsilon_0[n+1]=\omega^{\varepsilon_0[n]}$，后继层迭代 $n+1$ 次，低层的极限取法按文件中的 `atIndex`。

## 结论

若首行曾达到周期 512，则 $a,b$ 均存在。对任意 $k\ge9$，按库中 `Cert.reach k` 指定的存在句，有

$$
 \operatorname{cost}(P)>2^{F(a)},\qquad
 \operatorname{written}(P)>F(a).
$$

前者计树形证明的符号成本，后者允许复用已经写过的行。若改为假定背景中存在一个 3-huge 基数，给定 $a=q(8)$ 即可推出以上两个界。此时任一反设的证明都通过可靠性提供首行达到周期 512 的表。

两个结论都允许更长的证明。尚未找到最小的 $k$ 使这一理论不能在原固定预算内证明 $q(k)$ 存在。下面的结果把第 9 项的证明长度下界放到了第 8 项数值的快速增长函数以上，不能倒推出第 8 项本身的证明复杂度。

## 1. 第一跳至少越过 a

记 $A_m$ 为阶数 $m$、大小 $2^m$ 的普通表，作用记为 $f_u(i)$ 或 $u(i)$。取

$$
 j=1,\quad K=j(4),\quad L=j(5),\quad
 \mu=7(2),\quad P=(3\ast2)\ast3,\quad C=P\ast1.
$$

在 $j(8)<m$ 时，$K=q(5)-1,\ L=q(6)-1,\ j(7)=a-1,\ j(8)=b-1$。由第 40 篇，

$$
 j(7)<h=P(3),\qquad C\equiv_h j\ast2.
$$

[第 43 篇](43-five-barrier.zh-CN.md)在有限表中证明 $(j\ast2)(16)>j(7)$。若 $C(16)\le j(7)$，在 $h$ 以下读数便给出矛盾。故

$$
 D=C(\mu)\ge C(16)>j(7).
$$

在第 40 篇的构造中，$X=8\ast8$，$G=(C\circ X)\ast8$，$M=C\circ7\circ11$。令 $B=(C\circ7)\ast(2^\mu-1)$。原构造给出

$$
 \sigma G=5,\qquad G(5)=D,\qquad
 G(K)<G(D)=M(1)<M(2)=B(5)<B(K)<j(8).
$$

此处 $G(K)<G(D)$ 用了 $K<D$ 和右端未饱和。

## 2. 一个能重复使用的有限表构造

下面的 $U$ 是任意一行，满足 $\sigma U\ge3$、$U(K)<m$。只假设首行至少达到周期 32，$m\ge17$。记

$$
 \theta_6=10(4),\qquad \theta_7=11(11(4)).
$$

已有 $\mu<\theta_6<\theta_7<9(4)<K$。

带插值的网格 $x_0,\ldots,x_N$ 满足 $x_0=0,\ x_1=1$，任意四点构成一行的连续临界轨道，任意 $l<i<N$ 有某行把 $0,1,2$ 分别送到 $x_l,x_i$ 和 $x_{i+1}$ 以下。具体定义为 [GridSeed](../../lean/Q5Bounds/Q5/Lower/GridBase.lean)。

**读出一般输入。** 若 $4n+130\le N$，则 $F(n)<x_N$。选择子序列，保持头两点，后面用 $x_{i+n}$ 替换 $x_i$。选择后仍能插值，因为只放松了第三个像的上界。取末下标 $124+3(n+2)$，新网格第 124 个下标对应的点至少为 $124+n$，由 [level_lt](../../lean/Q5Bounds/Q5/Lower/Diagonal.lean) 和 [level_eq](../../lean/Q5Bounds/Q5/Lower/Cantor.lean) 得出。见 [diagon](../lean/roof/GridJump.lean)。

**延长网格。** 若 $x_N\le U(\theta_6)$、$U(\theta_7)<m$，则每个 $2<t<N$ 均给出一张新网格，末下标 $v>x_t$，末点严格低于 $U(\theta_7)$。由 [lowLine](../../lean/Q5Bounds/Q5/Lower/GridLine.lean) 提取从 1 开始、根为 0、末端不超过 $x_{t+1}$ 的链，链长 $v>x_t$。由 [lineTransport](../../lean/Q5Bounds/Q5/Lower/Growth.lean) 取一行 $e$ 满足

$$
 e(0)=2,\quad e(1)=\theta_6,\quad e(\theta_6)<\theta_7.
$$

沿 $U\ast e$ 搬运这条链，根变 2，起点 $U(\theta_6)>\mu$，末点低于 $U(\theta_7)$。再用 [gridOfLine](../../lean/Q5Bounds/Q5/Lower/Grid.lean)。见 [grow](../lean/roof/GridJump.lean)。

**第一次。** 先按 [before_six](../../lean/Q5Bounds/Q5/Lower/Epsilon.lean) 取末点低于 $\theta_6$ 的 65536 个点。沿 $U$ 整体搬运后仍为带插值网格。如果 $n\le U(5)$，则 $n+6\le U(11)$，所以新网格在下标 65517 处已达到 $n+6$。用网格的间距估计 $x_{i+2}\ge 2^{x_i}$ 得

$$
 x_{65528}\ \ge\ 2^{(n+6)+9}\ \ge\ 4(n+6)+142=4n+166.
$$

取 $t=65528$ 延长。于是有末点低于 $U(\theta_7)$ 的网格 $y$，其末下标至少为 $4n+166$。详见 [prim](../lean/roof/JumpStock.lean) 和 [billStock](../lean/roof/JumpBill.lean)。

**第二次。** 取 $Y=7\ast(8\ast3)$。低位和应用公式给出

$$
 \sigma Y=3,\quad Y(4)=7(4),\quad Y(7(4))=7(8(5)).
$$

已有 $9(4)=8(8)\le8(\mu)=7(4)$ 及 $8(5)<7(3)$，后者见 [shortEighth](../../lean/NineTilt.lean)。因此

$$
 \theta_7\le Y(\theta_6),\qquad
 Y(\theta_7)\le 7(8(5))<7(7(3))=6(4)<K.
$$

于是 $U\circ Y$ 也固定 $0,1,2$，它能把上一张网格延长到 $U(K)$ 以下。见 [shiftWindow](../lean/roof/JumpTilt.lean)。

此处有两种用途。取 $i=4n+130$，则 $F(n)<y_i$。再用间距估计，在下标 $i+11$ 处可付 $4F(n)+142$。以这个点延长并再次对角化，便有 $F(F(n))<U(K)$。取 $U=G$、$n=a$，可以在第 40 篇的同一高度

$$
 d=B(K)+1
$$

之前完成两次对角化。

另一种用途是给证明检查计费。取 $n=a$ 及

$$
 L_a=\max\bigl(\text{allowance},2^{F(a)}\bigr).
$$

固定的反射推导预算 $\text{allowance}$ 严格小于 $K$，这是对 $U$ 搬运前的网格使用 [before_six](../../lean/Q5Bounds/Q5/Lower/Epsilon.lean) 的直接结果。故 $L_a\le y_{i+2}$。由 [price16](../../lean/Q5Bounds/Q5/Lower/GridCost.lean)，编译任意长至 $L_a$ 的请求所需的网格末下标 $\operatorname{bill}(L_a)$ 不超过 $y_{i+18}$。再往后取四个点即多出至少四个下标。在 $t=4a+165$ 延长，所得网格 $z$ 的末下标至少为 $\operatorname{bill}(L_a)+4$，末点严格小于 $G(K)$。

## 3. 交付同一张表，改变符号预算

取 $R=B\ast(Y\ast9)$。第 40 篇使用的 $R$ 不动。第 1 节给出的加强 $G(K)<M(2)=B(5)$ 和 $(Y\ast9)(5)<K$ 保证

$$
 R(G(K))\le B((Y\ast9)(5))< B(K)<d.
$$

原来的 $R(0)=1,R(1)=2,M(2)<R(2)$ 也保留。因此整个新网格都能进入同一个第 $d$ 阶表的图构造。投影后重做上述网格时只需要 $G(5)\ge a,G(K)<d$ 和 $a\ge\text{allowance}$，不必再在截短的表中实现首行周期 512。见 [bigReserve](../lean/roof/JumpCross.lean)、[billCross](../lean/roof/JumpBudget.lean)。

第 40 篇的证明反射是统一的。[JumpEndpoint](../lean/roof/JumpEndpoint.lean) 把原来固定的符号预算换成任意 $L\ge\text{allowance}$，使用同一份 [bounded_reflection](../lean/roof/Q5Bounds/Q5/Lower.lean)。树形成本不超过 $2^{F(a)}$ 的证明转成成本相同的内部请求。写入成本 $l\le F(a)$ 且允许引用较早的行时，[to_request](../../lean/CertShared.lean) 给出成本严格小于 $2^l$ 的请求。两者均可交给 $L_a$ 的提取器，得到严格小于 $d$ 的表阶，在这张表首行周期至少为 $2^k\ge512$。由 $d<b$ 矛盾。

## 4. 对寻找分界的作用

若把第 30 篇的分拆条件用于 $r=5$、公开行 $j$，则任意满足

$$
 \sigma U=5,\qquad j(5)\le U(5),\qquad U(j(5))\le j(7)<m
$$

的辅助行都必须满足

$$
 F(F(q(6)))< U(K) \le j(7).
$$

因为 $6\le K$ 且 $U(K)$ 未饱和，故 $q(6)\le U(6)$，上述两次对角化仍可在 $U(K)$ 之前完成。见 [costBelow](../lean/roof/JumpCross.lean)。这只限制了沿这条路线证明第 8 项的方案。它没有判定这样的行是否存在，更没有推出第 8 项有短证明。

## 5. Lean 核验

[JumpEnd.lean](../lean/roof/JumpEnd.lean) 中的 `largeBoth` 使用某张有限表的首行周期至少为 512 的事实，`largeUnderThree` 使用背景中的 3-huge。两个定理中的参数 $a$ 都按 `FirstAt 1 (2^8) a` 指定。它们不读取任何未知阈值的数值。

674 个模块已经通过编译，以上两个入口的公理列表均为 `propext`、`Classical.choice`、`Quot.sound`，见[编译日志](../records/fr_JumpEnd.log)及[公理列表](../records/JumpEnd.txt)。

`leanchecker --fresh JumpEnd` 已独立重放整个依赖闭包，退出码为 0，用时 3991.8 秒，峰值驻留内存 5234.1 MiB。详见[重放日志](../records/replayJumpEnd.log)。
