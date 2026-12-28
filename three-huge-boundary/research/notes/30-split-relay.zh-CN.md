# 不要求辅助行第二次迭代仍在表内

[研究记录目录](../INDEX.md) · [当前结论与未决问题](../README.zh-CN.md) · [Lean 版本](../lean/README.zh-CN.md)

这里给出一个比[第 13 篇](13-free-window.zh-CN.md)宽的短证障碍充分条件。使用它把 17 压到 16，还需在相应表中造出满足条件的数据。

## 1. 新的读数要求

仍在普通表 $A_m$ 中，$a(i)$ 表示行 $a$ 对第 $i$ 个临界下标的作用，饱和值为 $m$，$\sigma a$ 是其首动下标。用一行 $Y$ 满足

$$
 \sigma Y=p,\quad Y(p)=b,\quad Y(b)=q,\quad Y(q)=v,\quad Y(w)=r,\quad
 p<b<q<w<v<r.
$$

原来要有 $\sigma G=r$ 的行，使 $Y(r)\le G(r)$ 且 $G(G(r))<m$，然后把 $Y(r)$ 抬到 $G(r)$。现在可以选任意中间点

$$
 \boxed{\quad Y(r)\le D\le G(r),\qquad G(D)<m .\quad}
$$

只要 $G(Y(r))$ 未饱和，就有一个这样的 $D$。接下来仍需网格条件。最简单的版本要求表中首行周期至少 32，且有 $M,R$ 满足

$$
 M(0)=D,\quad M(1)\ge G(D),\quad
 R(0)=1,\quad R(1)=2,\quad R(2)>M(2),\quad R(9(3))<m .
$$

一般版本允许 $k$ 取任意正整数，将[第 9 篇](09-grid-two-images.zh-CN.md)中的 $E$ 换成 $G(D)$，保留那里式 (1)、(2) 和原网格要求。此时结论是可以对任意许可预算执行图反射。于是一个有界存在命题若有预算内的三重巨大基数理论证明，就有严格小于 $m$ 的见证。

## 2. 构造两条独立的辅助行

按第 13 篇先把 $Y$ 改成 $J$，只把末个指定像抬到 $J(r)=D$，其余指定边都不动。设

$$
 P=G\ast J,\qquad E=G(D),\qquad d=P(D).
$$

由于 $G$ 固定 $w$，有 $P(w)=G(r)\ge D$。又

$$
 d\le P(G(r))=G(J(r))=E<m .
$$

由严格性得 $D<d\le E$，并且 $P(r)<d$。写 $C(i,t)=2^t-2^i$。取

$$
 W=\begin{cases}P&d=E,\\ C(d,E)\ast P&d<E,\end{cases}
 \qquad U=C(D,E).
$$

$C(d,E)$ 固定 $D$，故 $W(D)=E$。同时

$$
 P\equiv_{P(r)} W,\qquad \sigma U=D,\qquad U(D)=E .
$$

这里的同余按模 $2^{P(r)}$ 计算。有限行构造见 [separate](../lean/split/SplitAlign.lean)。

## 3. 为什么低段同余足够

在[网格搬运](../lean/split/SplitGrid.lean)中比较 $W\circ M,G\circ M,U\circ M$。三者在 0 处同为 $E$，所以提升后的低段相同，仍可用原来的两次网格插值。这一步完全不用 $G(G(r))$。$P=G\ast J$ 在任何共同左乘下保留，$P\equiv_{P(r)}W$ 也沿共同左乘搬运。公开图的半径可在搬运后缩短，$r$ 及其所需的同余高度不依赖这个半径。

图的正向语义比较 $W,G$，回程比较 $G,U$。设当前图的半径为 $D'$，满足 $D'\le J(r),G(r)$，当前图的边是 $y=Jx$ 且 $y$ 的支持在 $D'$ 以下。逆推 $x$ 的支持在 $r$ 以下，从而 $Gx=x$，且

$$
 Px=(G\ast J)(Gx)=G(Jx)=Gy.
$$

这里的作用是对解释器对象整体重新命名。须检查 $P(r)$ 仍未饱和。正向比较生效时，第 0 层坐标 $z_0$ 至少是 $r$，且 $W(z_0)$ 未饱和。由同余得 $P(r)\le W(r)\le W(z_0)<m$。因而 $Px$ 的支持在 $P(r)$ 以下，两行同余足以推出 $Wx=Px$。这也适用于含有捕获参数的对象。实际比较只在许可层数为正时发生。

回程用 $U$ 固定支持在 $D'$ 以下的见证。因 $G(r)\ge D'$，同一个见证进入了沿 $G$ 搬运的调用方所要求的范围。相关核验分别在 [Dual.align](../lean/split/Two/Dual.lean)、[initialiseS](../lean/split/Q5Bounds/Q5/Lower/Graph.lean) 和 [reflectBack](../lean/split/Q5Bounds/Q5/Lower/ReflectBack.lean)。[DiagramS](../lean/split/ThirdDiagram.lean) 记录新条件，原来的 DiagramU 经 weakenU 仍然足够。

## 4. 小表中的严格区别

在 $A_{17}$ 取 $r=4,D=7,G=240$，得到 $\sigma G=4,G(4)=8,G(7)=11,G(8)=16$。若改在 $A_{12}$ 看同一组数据，$G(7)=11<12$，$G(G(4))$ 已饱和。并且首动下标为 4、首像恰为 7 的行都满足 $a\equiv112\bmod256$。这 16 条行在 $A_{12}$ 中对 7 的读数全部饱和。新条件在这些指定参数上严格放宽了选择。这是辅助行的例子，未声称该小表能装入整个证明所需的公开轨道与网格。

第 20 篇对特定复合族的排除，已只使用 $G(D)$，因而对本篇的放宽依然生效。

## 5. 完整接入

[SplitBound.lean](../lean/split/SplitBound.lean) 从新假设推出指定预算下的见证界，包含图反射到三重巨大基数理论的证明解释。Lean 4.33.1 已编译通过 492 个依赖模块，其中本次重编的 293 个模块耗时 8061.6 秒，见 [sp6.log](../records/sp6.log)。这是编译检查。尚未对这个放宽分支做单独内核重放。
