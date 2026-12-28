# 低于 q(13) 的交错轨道与它的精确输入门槛

[研究记录目录](../INDEX.md) · [当前结论与未决问题](../README.zh-CN.md) · [Lean 版本](../lean/README.zh-CN.md)

本文延续 [03](03-third-diagram.zh-CN.md) 的 I3 记法。$a_n$ 是第 $n$ 个生成临界点，从零开始。$j=J_1$，$J_{k+1}=J_k(j)$，$a_K=j(a_4)$，$\bar e(t)=\sup_{x<t}e(x)$。表上读数用等价的下标记法。以下只估计普通合成，尚未构造出全部供反射用的辅助行。

## 1. 一组不同的行

取

$$
D=j(J_{14}),\qquad C=j(J_{15})=D(J_2),\qquad Y=C(j).
$$

中间等式用左自分配。$D$ 的临界点为 $a_2$，$C$ 的临界点为 $a_1$，$Y$ 的临界点为 $a_0$。$C$ 固定 $a_0$，于是 $Y^i(a_0)=C(j^i(a_0))$。头四步的终点分别为

$$
a_K,\quad ja_5,\quad C(a_4),\quad ja_8 .
$$

其中 $C(a_4)=j(J_{15}(a_2))=ja_6$。特别地 $a_0<a_1<Y(a_0)$。两条从 $a_0,a_1$ 同时出发的四步轨道交错。

## 2. 截断点的等式

记 $s=\bar j(a_1)$，$u=\bar j(s)$。由 [03 第一节](03-third-diagram.zh-CN.md) 有 $a_1<s<a_2$、$u<a_3$，且 $\operatorname{cf}(u)=a_1$。有一条有用的精确等式

$$
D(u)=\bar j(\bar j(u)).
$$

事实上，在 $A_8$，$J_{14}\circ j$ 与 $j\circ j\circ j$ 都由 239 代表。这里复合的剩余类取 $x\circ y=x\ast(y+1)-1$，理由见 [04 的复合论证](04-six-edges-q17.zh-CN.md)。对 $\delta<a_1$，$j^3(\delta)<\bar j(u)<a_8$，所以两边给出相同序数。取上确界得 $\bar J_{14}(s)=\bar j(u)$。再用 $D\circ j=j\circ J_{14}$ 和 $D$ 固定 $\operatorname{cf}(u)$，得

$$
D(u)=\bar D(u)=\bar j(\bar J_{14}(s))=\bar j(\bar j(u)).
$$

## 3. 恰好在 C(s) 两侧越过两道界

对任意 $x<C(s)$，在三个极限点依次用 $\bar Y(C(t))=C(\bar j(t))$，得到

$$
\begin{aligned}
Y(x)&< C(u),\\
Y^2(x)&< C(\bar j(u)),\\
Y^3(x)&< C(\bar j(\bar j(u)))=C(D(u))=D(J_2(u))\\
 &< D(a_6)<D(a_8)=ja_{12}.
\end{aligned}
$$

最后用了 $J_2(a_3)=a_6$ 与 $J_{14}(a_3)=a_{12}$。另一方面 $j^2s>a_8$，所以

$$
Y^3(C(s))=C(j^3s)>C(ja_8)=j(J_{15}(a_8))=ja_{16}.
$$

因此 $Y^3(x)<ja_{12}$、$Y^3(x)<ja_{16}$ 与 $x<C(s)$ 三个条件等价。特别地 $Y(a_1)<\bar Y(a_K)=C(s)$，故

$$
\boxed{ja_8=Y^4(a_0)<Y^4(a_1)<ja_{12}.}
$$

这给出了低于 $q(13)$ 的六条交错边及其下一次取像。

## 4. 一次降到低位的计算

令 $H=j(J_8)$，$S=j(J_7)$。$H$ 的临界点为 $a_8$。由 $8\ast7\equiv15\pmod{32}$，$H(S)\equiv C$ 在高度 $ja_5$。又 $H(j)$ 与 $j$ 在高度 $a_8$ 一致。$C(a_8)>C(a_2)=ja_5$，所以 $H(S(j))$ 与 $Y$ 在高度 $ja_5$ 一致。由 $S(j)\equiv J_{255}$ 在高度 $a_{16}$，有

$$
S(j)(a_1)=a_9,\qquad
a_{15}< S(s)=\overline{S(j)}(a_8)=\bar J_{255}(a_8)<a_{16}.
$$

这里最后一个严格不等式来自 $J_{255}(a_8)=a_{16}$ 的正则性。因 $s,a_1<a_8$，且 $Y(a_1)<C(s)<ja_5$，得

$$
Y(a_1)=H(a_9), \qquad H(a_{15})<C(s)=H(S(s))<H(a_{16}).
$$

因此不能简单地把辅助行也写成 $H(T)$，其中 $T$ 临界点 $a_1$、首像 $a_9$。那样 $T(a_9)$ 的下标至少 81，由 [线性界](../background/02-finite-kit.zh-CN.md)，故 $H(T)$ 的第二临界像已超过 $C(s)$。这只排除这一种搬运方式。

计算中用的低位数据可由 [inspect13.py](../checks/inspect13.py) 核对，读取一张 $A_{17}$ 的各行首周期。与 [03 的构造](03-third-diagram.zh-CN.md) 相比，新的 $Y$ 已给出低端轨道与精确截断，但仍需另找辅助行和足够长的网格。
