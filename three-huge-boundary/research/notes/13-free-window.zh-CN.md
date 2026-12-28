# 更宽的有限行条件与两种独立的插值

[研究记录目录](../INDEX.md) · [当前结论与未决问题](../README.zh-CN.md) · [Lean 版本](../lean/README.zh-CN.md)

本篇的含义是**充分条件**。在同一张普通有限表 $A_m$ 中，$J_i(x)$ 是 $i\ast2^x$ 的二进赋值，零的读数为 $m$。只在最终目标 $<m$ 时作严格比较。用行号代指其下标作用，写

$$
 j=J_1,\quad A=J_7(2),\quad K=j(4),\quad
 \xi=J_9(3),\quad\eta=J_9(4).
$$

下文 $X\ast Y$ 表示表乘法，$X\circ Y$ 表示下标映射复合。$N(c)$ 表示在 $A_c$ 可为所有预算内的长宽提供新窗口和带双重一致性的网格。形式定义见 [NWindow.lean](../lean/narrow/NWindow.lean)。在 [12](12-interpolation-criterion.zh-CN.md) 的宽化基础上，这次允许第一点 $p$ 任取。$N(c)$ 只需要以下边及严格不等式

$$
 \sigma Y=p,\quad Y(p)=b,\quad Y(b)=q,\quad Y(q)=v,\quad Y(u)=r,\quad
 p<b<q<u<v<r<D.
$$

另需 $Y(r)\le D$，以及后文的辅助行。[raiseWindow](../lean/narrow/NWindow.lean) 在严格不等时用首动点为 $Y(r)$、首像为 $D$ 的行左乘 $Y$，使末个像精确等于 $D$ 而不改其他边。取 $u$ 本身作为窗口数据已经用 Lean 检查 [窗口的保持与推送](../lean/narrow/Q5Bounds/Q5/Lower/Graph.lean)和[公开坐标](../lean/narrow/Q5Bounds/Q5/Lower/GraphSetup.lean)。旧式六边图蕴含本窗口，见 [weaken3](../lean/narrow/ThirdDiagram.lean)。

## 1. 把跳跃推迟到第 7 行的第二个输入

假定 $K<m$。若存在 $R$ 满足

$$
 R(1)=3,\qquad R(2)=8,\qquad j(R(3))\le R(A),\qquad R(J_9(5))<c\le m,
 \tag{1}
$$

则 $N(c)$。证明分两步。

先在 $m$ 内沿用 [12](12-interpolation-criterion.zh-CN.md) 的 $T,L,H,Y,G,M$。在高位估计处使用

$$
 M(2)<H(j(R(3)))\le H(R(A))=R(J_{10}(A))=R(\eta).
$$

最后一步因为 $A=J_9(2)$ 且 $J_{10}=9\ast1$。改取 $X=9\ast15$，于是

$$
 \sigma X=1,\qquad X(1)=\eta,\qquad X(2)=J_9(5).
$$

令 $B=R\ast X$，有 $\sigma B=3,\ B(3)=R(\eta),\ B(8)=R(J_9(5))$。由 $B(3)\ge\xi$，行 $B\ast1$ 足以将原网格首段整体搬到新高度，并在 $m$ 以前结束。具体的不等式和每个未饱和条件见 [narrowByRow 与 narrowLater](../lean/narrow/NRow.lean)。

再投影到 $c$。因 $3<A=J_9(2)<J_9(5)$，有 $j(4)\le j(R(3))\le R(A)<c$。各项在低表中的值保持，低表首行周期仍不小于 32。在 $A_c$ 重做上一步即可。这是 [cutLater](../lean/narrow/NProject.lean)。同一文件的 cutFour 给出了 [12](12-interpolation-criterion.zh-CN.md) 的投影版本，无须另外证明网格整体投影保真。

## 2. 只需要把一行送到 $j(7)$ 以下的条件

若 $j(15)<m$ 且存在一行 $S$ 满足

$$
 S(1)=3,\quad S(2)=8,\quad S(3)\le12,\quad
 S(A)\ge K,\quad S(J_9(5))<j(7),
 \tag{2}
$$

则 $N(j(15))$。这是 [cutShift](../lean/narrow/NProject.lean)。

取 $C=4080=2^{12}-2^4$。在 $A_{17}$ 低位计算给

$$
 \sigma C=4,\quad C(4)=12,\quad C(7)=15.
$$

两个乘积在 $A_{17}$ 分别为 69632 和 98304。[shift](../lean/narrow/NShift.lean) 在 Lean 中直接使用经过验证的有限表计算。令 $P=j\ast C$，则 $\sigma P=K,\ P(K)=j(12),\ P(j(7))=j(15)$。因 $K>16$，$R=P\circ S$ 的前三个指定读数不动，同时

$$
 j(R(3))\le j(12)\le R(A),\qquad R(J_9(5))<j(15).
$$

应用 (1) 即可。这里选择 4080 很关键，仅指定首像为 9 的 $2^9-2^4$ 不具备这里用到的两个端点。

## 3. 独立的方案，公开行直接用首行

设 $T=13\ast15$，其首动点为 1，$T(1)=A$。另一个充分条件只要求一行 $E$ 满足

$$
 E(1)=8,\qquad E(2)\ge j(8),\qquad E(2)\ge J_9(8),\qquad E(T(2))<m.
 \tag{3}
$$

于是 $N(m)$。这个构造不经过 (1)。取

$$
 Y=j,\quad (p,b,q,u,v,r)=(0,1,2,3,4,8),\quad D=E(2),\quad
 G=E\ast2,\quad M=E\circ 11 .
$$

$G$ 从 8 跳到 $D$，再跳到 $E(4)$，且 $Y(8)\le D$。另一方面 $M$ 的前三个像分别为 $D,E(4),E(A)$。按需使用 raiseWindow。

取 $B=E\ast T$，则 $\sigma B=8,\ B(8)=E(A),\ B(E(2))=E(T(2))<m$。用 $L=B\ast9$ 搬运网格。它把 $0,1$ 送到 $1,2$，且

$$
 L(2)=B(A)>B(8)=M(2).
$$

$\xi\le J_9(8)\le E(2)\le E(A)=B(8)$ 故

$$
 L(\xi)\le L(B(8))=B(J_9(8))\le B(E(2))<m .
$$

这满足 [09](09-grid-two-images.zh-CN.md) 中取 $k=1$ 的条件。见 [narrowEightConcrete](../lean/narrow/NEight.lean)。取任何 $\sigma T=1$、$T(1)\ge A$ 的 $T$ 同样可用。

## 4. 尚未闭合的地方

上文相应 Lean 文件均已通过检查。第 3 节的读数 $T(2)$ 严格小于 $\xi$，因为 $T(2)<T(A)=J_{13}(8)<J_{13}(16)<J_{11}(4)<\xi$。这给出了更短的输入范围，仍需控制一行在整段上的实际增长。以上尚未提供 (2) 的 $S$，也没有在 $m\le j(15)$ 的表中无条件给出 (3) 的 $E$。已完成的 $q(17)$ 结果见[独立工程](q17-obstruction.zh-CN.md)，该工程不依赖本篇和 narrow 子目录。
