# 十层首行阈值与普通小行号

[背景材料目录](../INDEX.md) · [当前结论与未决问题](../README.zh-CN.md) · [Lean 版本](../lean/README.zh-CN.md)

设 $B=A(10,10)$，其中 $A$ 是标准 Ackermann–Péter 函数。$q(a,b)$ 表示普通二元 Laver 表第 $a$ 行的周期首次达到 $2^b$ 的阶数，$q(b)=q(1,b)$。记 $Q_0=5,\ Q_{d+1}=q(Q_d)$。目标是在 $1\le a,b\le B$ 内证明某个明确的 $q(a,b)>Q_{10}$。以下工作在 ZFC + I3 中进行。

在 ZFC + I3 中，两个很小的参数已经能越过三层首行阈值。下文证明

$$
Q_3<q(9,257)<q(17,4)<q(23,3)<q(22,3)<q(21,3)<Q_4.
$$

进一步的比较给出 $q(17,4)<q(37,3)<q(29,3)<q(23,3)$。前 98 行都满足 $q(a,B)<Q_4$，前 110 行都满足 $q(a,B)<Q_{10}$。见下文[第 37 行与前 98 行](#第-37-行与前-98-行)。目前用普通小整数参数得到的最大迭代层数为三。

第四层的连续排除已推进到第 4083 行，对每个 $1\le b\le A(10,10)$ 都成立，第 4085 行也已排除。[第 4082 行的上界及可复算证明](q-fourth-first-row-20261202.zh-CN.md) · [第 4083、4085 行与固定指数的精确最小行号](q-fourth-row-size-20261202.zh-CN.md)

固定三次首行迭代时，还可把内层从 5 提高到 16。第 17 行满足 $q^{\circ3}(16)<q(17,5)<q^{\circ3}(257)$，其中下界也适用于 $q(9,257)$ 和 $q(17,4)$。[内层参数的双边估计与有限表核验](q17-5-threefold-input-20261202.zh-CN.md)

## 从表阶切换到临界点

记 $J_1=j,\ J_{i+1}=J_i(j)$，$\gamma_t$ 为按升序从 0 编号的生成临界点，$\kappa_t=j^{\circ t}(\gamma_0)$。有 $\kappa_0=\gamma_0,\kappa_1=\gamma_1,\kappa_2=\gamma_2,\kappa_3=\gamma_4$，以及 $j(\gamma_3)=\gamma_8$。按自然投影以余数读取低阶表时，记首次达到周期 $2^b$ 的阶数为 $f_a(b)$。于是

$$
J_a(\gamma_{b-1})=\gamma_{f_a(b)-1},\qquad
\kappa_{d+3}=\gamma_{Q_d-1}.
$$

对于要求行号已经出现在表内的读法，只要上述阈值在该行出现后，两种读法即相同。本文列出的具体小参数等式满足此条件。对十层问题，所有允许的正行在目标阶之前很早就已出现。在 $A_{Q_{10}}$ 中，严格见证等价于 $\pi_{Q_{10}}(a)<2^b$，也等价于 $a\star_{Q_{10}}2^{b-1}=0$，这里 0 表示零余数。[Dougherty–Jech，第 4、7 节](https://arxiv.org/pdf/math/9209202)

## 把三个大参数压到指数 3

设 $p$ 是正的 16 的倍数，$k=J_p$。对 $r=5,6,7$ 和所有 $x\in V_{\gamma_3}$ 有

$$
\boxed{\quad J_{p+r}(x)=k(J_r(x)).\quad}
$$

取 $x=\kappa_2$，便有 $f_{p+r}(3)=f_p(f_r(3))$。特别地，当 $p+5\le B$ 时，按普通正行号也有 $q(p+5,3)=q(p,q(5,3))$。因为 $f_5(3)>B$，且 $f_p(t)\ge t$，两边的相关行都在阈值之前出现。

**证明。** 写 $t_i=j\restriction V_{\kappa_i}$，其中 $i=1,2$。有 $t_1\in V_{\kappa_2}$、$t_2\in V_{\kappa_3}$。$k$ 的临界点至少为 $\gamma_4=\kappa_3$，因此固定这两个集合和 $V_{\gamma_3}$ 内的每个参数。若 $e$ 是嵌入，则 $e(t_i)=e(j)\restriction V_{e(\kappa_i)}$。以下连续六次应用的右参数依次取

$$
t_2,\ t_2,\ t_2,\ t_2,\ t_1,\ t_1 .
$$

从 $j$ 开始，所得六个限制依次属于 $J_2,\ldots,J_7$，其定义域高度依次为

$$
\kappa_3,\quad \kappa_3,\quad \kappa_3,\quad
\gamma_3,\quad \gamma_3,\quad \gamma_3 .
$$

前四项由 $J_1,J_2,J_3,J_4$ 在 $\kappa_2$ 的值给出，后两项由 $J_5,J_6$ 在 $\kappa_1$ 的值给出。每一步的定义域都包含下一个右参数，故可以用限制计算下一步。[Dougherty I，第 20 页表 2](https://arxiv.org/pdf/math/9205202#page=20) · [Dougherty II，第 23 页关于限制的计算](https://arxiv.org/pdf/math/9503204#page=23)

对这个计算施加 $k$。起点变成 $k(j)=J_{p+1}$，六个右参数不变。在商表 $A_4$ 中 $J_{p+i}$ 和 $J_i$ 同余，因此它们在小于 $\kappa_3$ 的输出处取相同的值，原输出至少为 $\kappa_3$ 时新输出也至少为 $\kappa_3$。所以从 $J_{p+1}$ 开始作同样的计算，前三个定义域高度至少为 $\kappa_3$，后三个恰为 $\gamma_3$。由此 $k(J_r\restriction V_{\gamma_3})=J_{p+r}\restriction V_{\gamma_3}$ 对 $r=5,6,7$ 成立。在被 $k$ 固定的 $x$ 处取值，即得结论。

## 具体下界

令 $Y=J_5(\kappa_2),\ X=J_6(\kappa_2),\ U=J_{16}$，再令 $W=J_{17}(\gamma_3)=U(\gamma_8)$。已知

$$
\gamma_{B-1}<X<Y<\kappa_4,\qquad
\gamma_8< J_7(\kappa_2)=\gamma_{256}<X,\qquad W>j(Y).
$$

前两组比较来自 Dougherty 的排序和低端点的数量下界。最后一项由 $J_7(Y)<\kappa_4$、$J_8(\kappa_4)>J_7(j(Y))$ 以及 $J_{15}(\kappa_4)=W>J_8(\kappa_4)$ 得到。[已有二层问题笔记与引理证明](q-of-q5-small-rows-20261202.zh-CN.md) · [Dougherty I，第 23–24 页](https://arxiv.org/pdf/math/9205202#page=23) · [Dougherty II，第 25 页](https://arxiv.org/pdf/math/9503204#page=25) · [Qi，命题 2](https://arxiv.org/html/2501.06733v3#S1)

上节取 $p=16$。第 21、22、23 行在 $\kappa_2$ 的值依次为 $U(Y),U(X),U(\gamma_{256})$。由 $U$ 严格递增，有

$$
q(21,3)>q(22,3)>q(23,3)>q(17,4)>q(q(5,3))>q(B).
$$

其中内层 $q(5,3)<q(5)$。下面另外比较完整的首行迭代。

## 三层首行阈值的严格下界

记 $R_i=J_i(\kappa_4)$，$s=\sup_{\xi<\kappa_1}j(\xi)$。以下的 $j^2,j^3$ 都指通常的函数复合。桥接低点和高点的比较是

$$
R_6<j(\gamma_{256}).
$$

**对所有序数成立的一个比较。** 首先，$J_2(y)\le j(y)$。取最小的 $\beta$ 使 $j(\beta)>y$，则 $j(\xi)\le y$ 对 $\xi<\beta$ 成立。对断言中使用的集合函数 $j\restriction V_\beta$ 施加 $j$，可得 $J_2(\eta)\le j(y)$ 对 $\eta<j(\beta)$ 成立，取 $\eta=y$ 即可。协变公式继而给出 $J_3(j(y))\ge J_3(J_2(y))=j^2(y)$，以及 $J_3(j^2(y))=j^3(y)$。因此

$$
J_4(j^2(y))\le J_4(J_3(j(y)))=J_3(j^2(y))=j^3(y).
$$

第一步的逐点不等式是 Dehornoy 的命题 1.10，适用于每个 $\alpha<\lambda$，因此也可以在下面的上确界 $s$ 处使用。[Dehornoy，*Elementary embeddings and algebra*，命题 1.10](https://dehornoy.lmno.cnrs.fr/Surveys/Dgs.pdf#page=9)

**在 $s$ 处使用这个比较。** Dougherty I 证明了 $\kappa_1<s<\kappa_2$、$J_5(s)>X=J_6(\kappa_2)>\gamma_{256}$，以及 $J_{11}\restriction V_{\kappa_2}=j^2\restriction V_{\kappa_2}$。又有 $J_{11}(\kappa_2)=\gamma_{256}$，所以 $j^2(s)=J_{11}(s)<\gamma_{256}$。由于 $J_4$ 固定 $s$，有 $J_5(s)=J_4(j(s))$。最后，$J_5(\gamma_3)=\kappa_4$、$j(\gamma_3)=\gamma_8$，故 $R_6=J_5(\gamma_8)$。将这些式子代入得到

$$
\begin{aligned}
R_6=J_5(\gamma_8)&<J_5(J_4(j(s)))\\
&=J_4(j^2(s))\le j^3(s)<j(\gamma_{256}).
\end{aligned}
$$

[Dougherty I，第 20–21 页关于低点和 $J_{11}$ 的限制](https://arxiv.org/pdf/math/9205202#page=21) · [Dougherty I，第 23 页关于 $s$ 和 $J_5(s)$ 的比较](https://arxiv.org/pdf/math/9205202#page=23) · [Dougherty II，第 25 页给出的下标 256](https://arxiv.org/pdf/math/9503204#page=25)

**把比较搬到普通第 9 行。** 一方面，$J_7(R_6)=J_6(\kappa_5)=\kappa_6$，其中最后一步用 $J_a(\kappa_m)=\kappa_{m+1}$ 对 $m\ge a-1$ 成立。因此 $J_7(j(\gamma_{256}))>\kappa_6$。另一方面，$\gamma_{256}<X$，而 $J_7(X)=J_6(\kappa_3)<\kappa_4$。严格递增性给出

$$
J_8(\kappa_4)>J_8(J_7(\gamma_{256}))
=J_7(j(\gamma_{256}))>\kappa_6.
$$

最后 $J_8(\kappa_3)=\gamma_{256}$，故 $J_9(\gamma_{256})=J_8(\kappa_4)>\kappa_6$。翻译成表阶就是 $q(9,257)>Q_3$。第 17 行的 $W=J_{15}(\kappa_4)>J_8(\kappa_4)$，从而 $q(17,4)>Q_3$。[Dougherty I，第 23–24 页的端点排序](https://arxiv.org/pdf/math/9205202#page=24)

**第 17 行的直接上界。** $J_6(\kappa_4)<\kappa_5$，因为 $J_6(\kappa_4)<j(\gamma_{256})<j(\kappa_4)=\kappa_5$。由 $J_7(J_6(\kappa_4))=\kappa_6$ 得 $J_7(\kappa_5)>\kappa_6$。而 $8\le i\le15$ 时，$J_i(\kappa_5)>R_i\ge R_8>\kappa_6$。因此对 $7\le i\le14$，

$$
 J_{i+1}(\kappa_6)<J_{i+1}(J_i(\kappa_5))=J_i(\kappa_6).
$$

从 $J_7(\kappa_6)=\kappa_7$ 开始逐行比较，即得 $W=J_{15}(\kappa_4)<J_{15}(\kappa_6)<\kappa_7$。这直接证明 $q(17,4)<Q_4$。再接上第 21–23 行的排序和下节的共同上界，即得文首的严格链。

同一指数下把行号再加 16，有一个可以严格判定的例子。第 33 行满足 $q(33,4)<q(17,4)$。取 Dougherty II 引理 8.2 中的 $m=0,\ k=U$，得到 $J_{31}\restriction V_{U(\gamma_8)}=U(J_{15}\restriction V_{\gamma_8})$。在 $U(\kappa_2)=\kappa_2$ 和 $U(\kappa_3)=\gamma_5$ 处取值，分别得到 $J_{31}(\kappa_2)=U(\gamma_6)=\gamma_8$ 和 $J_{31}(\gamma_5)=U(\gamma_8)=W$。由于 $J_{32}$ 固定 $\gamma_3$，两次应用协变公式给出 $J_{33}(\gamma_3)=J_{32}(\gamma_8)=J_{31}(\kappa_3)<J_{31}(\gamma_5)=W$。[Dougherty II，引理 6.2、8.2](https://arxiv.org/pdf/math/9503204#page=23)

## 第 1 至 27 行的共同上界

设 $Z=j(X)$、$S_i=J_i(\kappa_3)$、$R_i=J_i(\kappa_4)$。对从第 9 行到第 25 行的每一行都有 $J_i(X)>Z$。分两步验证。

1. 对 $9\le i\le16$，有 $S_{i-1}<X$ 和 $R_{i-1}\ge R_8>j(Y)>Z$。其中 $S_8,S_{12},S_{13}=\gamma_{256}$，$S_{14}=\gamma_{16},\ S_{15}=\gamma_8$，而 $S_9,S_{10},S_{11}<X$ 见 Dougherty 的排序。相邻嵌入满足 $J_i(S_{i-1})=R_{i-1}$，故结论成立。[Dougherty I，第 24 页](https://arxiv.org/pdf/math/9205202#page=24) · [$R_i$ 的比较](q-of-q5-small-rows-20261202.zh-CN.md)
2. 对 $17\le i\le25$，下表列出 $t$，使得 $J_i(\gamma_t)\ge W>Z$。所有这些 $\gamma_t$ 均小于 $X$。

| $i$ | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $t$ | 3 | 5 | 8 | 6 | 2 | 2 | 2 | 5 | 5 |

第 17 行就是 $W$，第 21–23 行来自上节。其余项使用 $J_{i+1}(J_i(x))=J_i(j(x))$。具体为

$$
\begin{aligned}
J_{18}(\gamma_5)&=J_{17}(\kappa_3)>W,\\
J_{19}(\gamma_8)&=J_{18}(\gamma_8)>J_{18}(\gamma_5),\\
J_{20}(\gamma_6)&=J_{19}(\gamma_8),\\
J_{24}(\gamma_5)&=J_{23}(\kappa_2),\\
J_{25}(\gamma_5)&=J_{24}(\gamma_8)>J_{24}(\gamma_5).
\end{aligned}
$$

这里用到的低点为 $J_{17}(\kappa_2)=\gamma_5,\ J_{18}(\gamma_3)=\gamma_8,\ J_{19}(\gamma_3)=\gamma_6,\ J_{23}(\kappa_1)=\gamma_5,\ J_{24}(\gamma_3)=\gamma_5$。按各行在哪一步出现周期翻倍读取即可，最高只需普通表 $A_9$。

对 $9\le i\le25$，严格递增性和协变公式现给出

$$
J_{i+1}(Z)<J_{i+1}(J_i(X))=J_i(Z).
$$

又因 $J_{a+1}(x)\le J_a(j(x))$，有 $J_9(Z)\le J_8(j^2(X))<J_8(\kappa_6)<\kappa_7$。最后一步可直接归纳。$J_i(\kappa_m)=\kappa_{m+1}$ 对 $m\ge i-1$ 成立，而 $J_i(\kappa_{i-2})$ 与 $\kappa_{i-1}$ 的严格比较从 $i=2$ 时的小于开始逐次反转，因为 $J_{i+1}(J_i(\kappa_{i-2}))=J_i(\kappa_{i-1})=\kappa_i$。取 $i=8$ 即得。

由此 $J_a(Z)<\kappa_7$ 对第 9–26 行全部成立。第 27 行满足 $J_{27}(\gamma_{B-1})\le J_{26}(j(\gamma_{B-1}))<J_{26}(Z)<\kappa_7$。第 1–7 行在 $\kappa_6$ 的值为 $\kappa_7$，第 8 行在该处的值严格更小。合并得

$$
\boxed{\quad 1\le a\le27,\quad 1\le b\le B\quad\Longrightarrow\quad q(a,b)<Q_4.\quad}
$$

若只从正行实际出现时数起，第 1–27 行全都已在 $A_5$ 出现，故对“周期达到或超过”的阈值，上界同样成立；对于在该行出现后恰好取到的各目标周期，结论相同。

## 用相邻行的交替不等式排除前 40 行

对于允许范围内的正行号 $a$，有以下统一上界。

$$
  h\ge0,\quad a\le 28+4h
  \quad\Longrightarrow\quad q(a,B)<Q_{4+2h}.
$$

取 $h=0,1,2,3$，依次排除前 28 行达到第四层、前 32 行达到第六层、前 36 行达到第八层，以及前 40 行达到第十层。这里用最大允许周期指数 $B$ 检验每一整行。

**证明。** 先证 $J_i(\kappa_5)>\kappa_6$ 对 $7\le i\le25$ 成立。第 7 行由上节的相邻行反号公式得到。第 8 到 15 行满足 $J_i(\kappa_4)\ge R_8>\kappa_6$。第 16 行满足 $J_{16}(\gamma_8)=W>\kappa_6$。第 17 到 25 行在上节表列出的低点已经达到或超过 $W$。

对 $n\ge5$，若 $i\le n+1$，有 $J_i(\kappa_n)=\kappa_{n+1}$。对其后的 $n+2\le i\le n+20$，将证明 $J_i(\kappa_n)>\kappa_{n+1}$ 当 $n$ 为奇数，$J_i(\kappa_n)<\kappa_{n+1}$ 当 $n$ 为偶数。刚才已证 $n=5$。固定 $n$，假设 $J_i(\kappa_n)>\kappa_{n+1}$。严格递增性和相邻行恒等式给出

$$
J_{i+1}(\kappa_{n+1})<
J_{i+1}(J_i(\kappa_n))=J_i(\kappa_{n+1}).
$$

若假设中的符号反向，所得符号也反向。令 $i$ 从 $n+2$ 走到 $n+20$。起点 $J_{n+2}(\kappa_{n+1})=\kappa_{n+2}$，因此整段严格不等式具有所需符号，行号范围为 $n+3$ 至 $n+21$。这就完成了关于 $n$ 的归纳。

取偶数 $n\ge6$，写 $r=n+20$。对 $a\le r$，因 $\gamma_{B-1}<\kappa_4<\kappa_n$，已有 $J_a(\gamma_{B-1})<\kappa_{n+1}$。再利用 $J_{i+1}(x)\le J_i(j(x))$，对 $0\le u\le n-4$ 得到

$$
J_{r+u}(\gamma_{B-1})
\le J_r(j^{\circ u}(\gamma_{B-1}))
<J_r(\kappa_n)<\kappa_{n+1}.
$$

可排除的行号直到 $r+n-4=2n+16$。代入 $n=6+2h$ 并用 $\kappa_{n+1}=\gamma_{Q_{n-2}-1}$，即得结论。$a\le B$ 保证正行在周期首次达到 $2^B$ 时已经出现。

## 第 37 行与前 98 行

仍在 ZFC + I3 中工作。记 $P=J_{15}$、$U=J_{16}$、$Y=J_5(\kappa_2)$ 和 $W=U(\gamma_8)>\kappa_6$。本节证明

$$
q(17,4)<q(37,3)<q(29,3)<q(23,3),\qquad
a\le98+4h,\quad b\le B\ \Longrightarrow\ q(a,b)<Q_{4+2h}
\quad(h\ge0).
$$

这里 $a,b$ 为正整数，在后一式中 $a\le B$。三层、四层的分界指 $Q_3=q(q(q(5)))$ 和 $Q_4=q(Q_3)$。

**所用的普通限制。** 设 $p$ 是 16 的正倍数，$k=J_p$。Dougherty II 引理 8.2 取 $m=0$，得到

$$
\begin{aligned}
 J_{p+14}\restriction V_{k(\gamma_{16})}
   &= k(J_{14}\restriction V_{\gamma_{16}}),\\
 J_{p+15}\restriction V_{k(\gamma_8)}
   &= k(P\restriction V_{\gamma_8}).
\end{aligned}
$$

特别地，右式可在 $k(x)$ 处取值，条件分别是 $x\in V_{\gamma_{16}}$、$x\in V_{\gamma_8}$。另有 $J_{p+13}(\kappa_2)=k(\gamma_{16})$。这是同一引理证明里对两个函数的定义域取高度所得的等式，右参数是 $j\restriction V_{\kappa_2}$。还将用到 $P(\gamma_t)=\gamma_{4+t}$ 对 $0\le t<8$ 成立，$P(\gamma_8)=\gamma_{16}$ 和 $J_{14}(\gamma_3)=\gamma_{12}$。这些低点分别由引理 6.2、7.1 和定理 7.2 得出。第二个等式也可由 $P(J_{14}(\kappa_2))=J_{14}(\kappa_3)$ 得到。[Dougherty II，第 6–8 节](https://arxiv.org/pdf/math/9503204#page=23)

**第 37 行。** 先有 $J_{31}(\gamma_3)=U(\gamma_7)=\gamma_{16}$，以及 $J_{31}(\gamma_8)=U(P(\gamma_6))=U(\gamma_{10})$，因为 $U(\gamma_6)=\gamma_8$。由协变公式 $J_{32}(\gamma_{16})=J_{31}(j(\gamma_3))=U(\gamma_{10})$。因此

$$
 W=U(\gamma_8)<J_{32}(\gamma_{16})<J_{32}(Y)=J_{37}(\kappa_2).
$$

另一方面，$j(Y)<\kappa_5<W$，所以 $J_{31}$ 在 $j(Y)$ 处与嵌入 $U(P)$ 相等。对这个嵌入用严格单调性得到

$$
 J_{32}(Y)\le J_{31}(j(Y))=U(P)(j(Y))
 <U(P)(W)=U(\gamma_{16})=J_{29}(\kappa_2)
 <U(\gamma_{256})=J_{23}(\kappa_2).
$$

在端点 $W$ 取值的函数是 $U(P)$，普通限制的定义域只需包含 $j(Y)$。这就得到第一个结论。

**一个介于临界点之间的参数。** 取 $z=\sup_{\xi<\kappa_2}j(\xi)$。Dougherty 证明了 $z<\kappa_3$ 和 $j(z)>J_6(\kappa_3)>\gamma_{16}$。因为 $U$ 固定 $z$，上述普通限制和 $U\circ P=P\circ j$ 给出

$$
 J_{31}(\kappa_3)>J_{31}(z)=U(P(z))=P(j(z))
 >P(\gamma_{16})=J_{14}(\kappa_4)>\kappa_6.
$$

最后一个不等式来自前文 $R_{14}>R_8>\kappa_6$。又 $J_{31}(\kappa_2)=\gamma_8$，于是 $J_{32}(\gamma_8)=J_{31}(\kappa_3)>\kappa_6$。[Dougherty I，第 23–24 页对 $j(\sigma_2)$ 的估计](https://arxiv.org/pdf/math/9205202#page=23)

**五个起始行。** 对下表各列，均有 $J_p(\gamma_{t_p})>\kappa_6$。

| $p$ | 16 | 32 | 48 | 64 | 80 |
|---|---:|---:|---:|---:|---:|
| $t_p$ | 8 | 8 | 8 | 9 | 8 |

第一列为 $W>\kappa_6$，第二列刚刚证明。令 $k=J_p$，每次用 $J_{p+15}(k(\gamma_u))=k(\gamma_{4+u})$，再用一次协变公式，便得到其余三列。以下等式链给出全部中间值。

$$
\begin{aligned}
 J_{47}(\gamma_4)&=J_{32}(\gamma_8),&
 J_{48}(\gamma_8)&=J_{47}(\gamma_4),\\
 J_{63}(\gamma_6)&=J_{48}(\gamma_8),&
 J_{64}(\gamma_9)&=J_{63}(\gamma_8)>J_{63}(\gamma_6),\\
 J_{79}(\gamma_5)&=J_{64}(\gamma_9),&
 J_{80}(\gamma_8)&=J_{79}(\gamma_8)>J_{79}(\gamma_5).
\end{aligned}
$$

这里用到 $J_{32}(\gamma_4)=\gamma_4,\ J_{47}(\gamma_2)=\gamma_8,\ J_{48}(\gamma_4)=\gamma_6,\ J_{63}(\gamma_3)=\gamma_9,\ J_{64}(\gamma_5)=\gamma_5,\ J_{79}(\gamma_3)=\gamma_8$。这些有限下标最高为 9，从普通表 $A_1,\ldots,A_{10}$ 的周期翻倍位置即可独立检验。

**填满中间的每一行。** 对上表每个 $p$，对 $0\le r\le15$ 均有 $J_{p+r}(\kappa_5)>\kappa_6$。记 $k=J_p$。

* $r=0$ 由 $t_p\le9$ 得到。$r=1$ 用 $J_{p+1}(k(\kappa_3))=k(\kappa_4)>k(\gamma_{t_p})$。五个 $k(\kappa_3)$ 的下标依次为 $5,4,6,4,5$。
* $r=5,6,7,13$ 时，$J_{p+r}(\kappa_2)=k(J_r(\kappa_2))$，而四个 $J_r(\kappa_2)$ 分别为 $Y,X,\gamma_{256},\gamma_{16}$，全部大于 $\gamma_{t_p}$。若 $J_i(\kappa_2)>\kappa_6$，由 $J_{a+1}(x)\le J_a(j(x))$ 得 $J_{i-v}(\kappa_{2+v})>\kappa_6$ 对 $1\le v\le3$ 成立。分别取 $i=p+5,p+13$，覆盖 $r=2,3,4,10,11,12$。
* $r=8,9$ 时，设 $d$ 依 $p$ 取 $5,4,6,4,5$。低阶表给出 $J_{p+7}(\kappa_1)=J_{p+8}(\gamma_3)=\gamma_d$。于是 $J_{p+8}(\gamma_d)=J_{p+7}(\kappa_2)>\kappa_6$，继而 $J_{p+9}(\gamma_d)=J_{p+8}(\gamma_8)>J_{p+8}(\gamma_d)$。
* $r=14$ 时，$J_{p+14}(\gamma_3)=k(\gamma_{12})>\kappa_6$。$r=15$ 时，取 $u=t_p-4$，则 $J_{p+15}(k(\gamma_u))=k(\gamma_{t_p})>\kappa_6$。表中五种情形的 $k(\gamma_u)$ 都不超过 $\gamma_6$。

合并前文第 7 至 15 行，得到 $J_i(\kappa_5)>\kappa_6$ 对 $7\le i\le95$ 成立。现在沿用前节的逐行反号归纳。对每个 $n\ge5$，在 $n+2\le i\le n+90$ 上，$n$ 为奇数时 $J_i(\kappa_n)>\kappa_{n+1}$，$n$ 为偶数时反向。取 $n=6+2h$，再用 $j^{\circ v}(\gamma_{b-1})<\kappa_n$ 对 $b\le B,\ 0\le v\le n-4$ 成立，可排除的行号达到 $(n+90)+(n-4)=98+4h$。在这些巨大表阶之前，题设中的普通正行已经出现。上述上界来自相邻行恒等式及严格不等式，只用低阶数表核对明列的有限下标。

## 十层比较还差什么

$P=J_{15}$ 满足 $U=P(j)$，而 $U(Y)>U(\gamma_8)=P(\kappa_4)$。反复用 $U(P(x))=P(j(x))$，得到 $U^{\circ10}(Y)>P(\kappa_{13})\ge\kappa_{13}$。这里第一个 $U(Y)$ 已经由普通行 $J_{21}(\kappa_2)$ 精确实现。若能把十次复合的一个下界搬到一行 $J_a(\gamma_{b-1})$ 上，并保持 $a,b\le B$，即可达到目标。压缩引理明确要求剩余每个右参数属于前一步限制的定义域。它没有给出一般的 $J_{p+21}(\kappa_2)=J_p(J_{21}(\kappa_2))$，所以不能把第一步直接迭代十次。

有一个只需七次搬运的显式例子，而且能严格判断它为何超出行号预算。上面的压缩公式也适用于 $\kappa_1<s<\kappa_2$，故

$$
J_{21}(s)=U(J_5(s))>U(\gamma_8)=W>\kappa_6 .
$$

令 $D=J_4^{\circ7}$。它固定 $s$，并把 $\kappa_6$ 送到 $\kappa_{13}$。于是 $D(J_{21})(\kappa_2)>D(J_{21})(s)=D(J_{21}(s))>\kappa_{13}$。在 $N=Q_{10}$ 阶表中取正代表 $a=L_4^{\circ7}(21)$，这里 $L_4(x)=4\star_N x$。它对应 $D(J_{21})$ 的有限表余数，故 $q(a,3)>Q_{10}$。

然而实际行号满足 $a\ge 2^{q(5,3)-1}+6>B$。令 $H=q(5,3)$，则 $B<H<Q_1$。由递推，$4\star 2=5\star 5$。在 $A_{H-1}$ 右边为 6，在 $A_H$ 第 5 行周期刚从 4 变为 8，右边与 6 不同。由自然投影知 $4\star_H2=2^{H-1}+6$。因此 $A_N$ 第 4 行除首项 5 外，每个不同的值均至少为 $2^{H-1}+6$（一个周期内严格递增）。所得 $a$ 属于该行的像，且 $q(a,3)>N>q(5,3)$，故 $a\ne5$。这个例子满足周期指数和十层严格比较，超限的是普通正行号。

只搬运一层也有同样的障碍。令 $N'=Q_4$，则 $a'=7\star_{N'}21$ 满足 $q(a',257)>Q_4$。因为 $J_7(s)<J_7(\kappa_2)=\gamma_{256}$ 而 $J_7(\kappa_6)=\kappa_7$，上式给出 $J_7(J_{21})(\gamma_{256})>\kappa_7$。但 $H'=q(7,4)=\operatorname{idx}(X)+1>B$，其中 $J_7(\gamma_3)=X$ 由 $J_6(\kappa_1)=\gamma_3$ 和协变公式得到。在 $A_{H'-1}$ 第 7 行周期为 8，所以第 9 项为 8。在 $A_{H'}$ 周期为 16，第 9 项变为 $2^{H'-1}+8$。从 $H'<Q_1$ 投影到这一阶，并用 $q(7,B)<Q_4$ 保证第 9、21 项位于 $A_{N'}$ 的首个周期内，得到 $a'>2^{H'-1}+8>B$。
