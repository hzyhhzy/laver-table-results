# 由前 32 行左乘、再任意复合，仍不能把双跳构造降到 q(16)

[研究记录目录](../INDEX.md) · [当前结论与未决问题](../README.zh-CN.md) · [Lean 版本](../lean/README.zh-CN.md)

本文只排除一类证明方法。**$q(16)$ 能否由一个 3-huge 基数在合理篇幅内证明存在，仍然悬而未决。** [第 18 篇](18-finite-seventeen.zh-CN.md)的 $q(17)$ 短证下界不依赖本篇。

## 1. 结论

沿用 [第 19 篇](19-rows-6-32.zh-CN.md) 的约定。设 $q(k)$ 是普通 Laver 表的首行周期首次达到 $2^k$ 的表阶。对 $A_n$ 的行 $a$，记

$$
 \sigma a=v_n(a),\qquad J_a(t)=v_n(a\ast2^t),\qquad v_n(0)=n.
$$

常用 $a(t)$ 简写 $J_a(t)$。$\ast$ 表示表乘法。复合 $a\circ b$ 指满足 $J_{a\circ b}=J_a\circ J_b$ 的标准表运算，允许空复合，值为零行。

在每张表内独立定义

$$
 \mathcal L_n=\{(i_1\ast b_1)\circ\cdots\circ(i_s\ast b_s):
     s\ge0,\ 1\le i_t\le32\}.
$$

长度和所有右参数都可以随表阶任意变化。这个类在复合下封闭。每个 $b_t$ 也可以是任意复杂的表乘法式。

**定理。** 假设 $H(4)$。任取 $n\le q(16)$，$C,G\in\mathcal L_n$，令 $Y=C\ast1$。下列条件不可能同时成立。

$$
 \begin{aligned}
 C(2)&<x<C(4)<r,\qquad Y(x)=r,\\
 \sigma G&=r,\qquad Y(r)\le d<n,\qquad G(d)<n.
 \end{aligned}
 \tag{1}
$$

甚至没有要求 $G(r)=d$。因 $\sigma Y=C(0)$ 且 $Y$ 依次把 $C(0), C(1), C(2)$ 送到 $C(1), C(2), C(4)$，这直接适用于[第 13 篇的自由窗口](13-free-window.zh-CN.md)。当 $C=0$ 时也就覆盖了 $Y=1$。定理没有限制其他分解形式的行，也没有把该窗口当成短证下界的必要条件。

## 2. 为什么需要更细的分界

在 $H(4)$ 给出的[同一张大表](08-four-huge-localization.zh-CN.md) $A_m$ 中工作。记

$$
 j=J_1,\quad B=J_2,\quad R=J_3,\quad K=j(4),\qquad H=j(15)=q(16)-1.
$$

这里 $j(16)<m$。行作用在值小于 $m$ 时严格保序，在 $[0,m]$ 上逐点不小于输入，恰好固定小于其首动点的输入。两个基本公式为

$$
 (i\ast b)(i(t))=i(b(t)),\qquad \sigma(i\ast b)=i(\sigma b).
$$

若两行模 $2^s$ 同余，在一行的输出严格小于 $s$ 时可将其换成另一行。对它们同时左乘 $i$，同余的高度变成 $i(s)$。

这里需要的读数次序为

$$
 \begin{aligned}
 R(4)&=B(4)=K,\quad R(6)=B(8)=j(8),\\
 j(8)&<R(7)<B(12)<B(15)<j(9)<j(12)<H,\\
 H&<R(8),\qquad H<B(16),\qquad H<J_4(5),\qquad H<J_5(4).
 \end{aligned}
 \tag{2}
$$

还有 $J_4(4)=J_5(3)=K$。重要的是第二行里的开区间。只知道 $B(12)<j(12)$ 会留下很多复合可以穿插的位置。

### 2.1 将第 3 行和第 2 行的读数放到同一个区间

用 $a_t$ 表示大表中第 $t$ 个实际临界点，$f_i$ 表示序数作用，$f_i(a_t)=a_{J_i(t)}$。在本节下标 $j,B,R$ 也代表 $f_1,f_2,f_3$，根据输入识别。令 $s=\bar j(a_1),u=\bar j(s),v=R(s),w=B(s)$，横线表示取前面的上确界。[先前的上确界计算](08-four-huge-localization.zh-CN.md)给出

$$
 u<a_3<v<w<js<a_4,\qquad f_{14}(w)>a_{15}.
$$

由 $1\ast3\equiv_{16}14,\ 2\ast3\equiv_8 15$ 得

$$
 jv=f_{14}(js)>a_{15},\qquad Bv=f_{15}(w)<a_8.
$$

故 $R(a_8)>R(Bv)=j(jv)>j(a_{15})$。这也给出 $J_4(5)>H$，因 $J_4(5)=R(8)$。第 5 行用 [第 16 篇](16-sixth-row-plateau.zh-CN.md)中的 $V(js)>j^2w$ 即可。其余低位等式来自协变及 $A_{17}$，$B(16)>H$ 还用到 [第 18 篇](18-finite-seventeen.zh-CN.md) 的 $R(16)<B(16)$。

置 $D=2\ast14$，则

$$
 D\equiv_{B(16)}1\ast14,\qquad 1\ast14\equiv_{j(16)}3\ast(2\ast3).
$$

这里临界点作下标，$B(16)<j(16)$。两式均由 $1\ast3\equiv_{16}14$ 及左自分配律得到。在这些同余高度内，$D(5)=R(7)$ 且 $D(6)=B(12)$。第一式用 $R(3)=5$ 及 $(2\ast3)(3)=7$，第二式用 $B(3)=6$ 及 $14(3)=12$。只需先证 $B(12)<H$，便可以从 $D(6)$ 往回传递。

### 2.2 严格上界 $B(15)<j(9)$

先有

$$
 f_{14}(s)<j(u),\qquad \bar j(u)<a_5.
$$

第一式来自 $j(\bar R(a_1))=\overline{j\ast R}(a_2)=\bar f_{14}(a_2)$ 和 $\bar R(a_1)=u$。第二式由

$$
 \bar j(u)=\overline{j\ast R}(s)=\bar f_{14}(s)=\bar f_{15}(a_1)<f_{15}(a_1)=a_5.
$$

最后的严格性由 $a_5$ 的正则性。两次从 $j\ast R$ 换到 $f_{14}$ 都在 $a_{16}$ 以下完成。于是

$$
 D(w)=B(f_{14}(s))\le\bar B(ju)=j(\bar j(u))<j(a_5).
$$

同时 $D\ast2$ 与 $(1\ast14)\ast2=1\ast15$ 在 $B(16)$ 以下同余，故 $(D\ast2)(j(a_5))=j(a_9)$。再用一次协变，

$$
 B(a_{15})<B(f_{14}(w))=D(Bw)=(D\ast2)(Dw)<j(a_9).
$$

这就填上了 (2) 中最紧的一步。此段对应 [SecondGap](../../lean/SecondGap.lean)、[SecondEight](../../lean/SecondEight.lean)、[MiddleRows](../../lean/MiddleRows.lean)、[DeepCuts](../../lean/DeepCuts.lean) 和 [FirstBand](../lean/roof/FirstBand.lean)。

## 3. 哪些因子还可以移动输入

下表每格的意思是，给定输入 $t$ 且 $E(t)\le H$，则 $E=i\ast b$ 的首动点至少为表中数值。$H^+$ 表示首动点严格大于 $H$。

| 左因子 $i$ | $t=j(8)$ | $t=B(12)$ | $t=j(9)$ | $t=j(12)$ |
|---|---:|---:|---:|---:|
| 1 | $j(8)$ | $j(8)$ | $j(8)$ | $j(12)$ |
| 2 | $j(8)$ | $B(12)$ | $H^+$ | $H^+$ |
| 3 | $j(8)$ | $H^+$ | $H^+$ | $H^+$ |
| 4 至 32 | $H^+$ | $H^+$ | $H^+$ | $H^+$ |

理由如下。

- $i=1,2$ 时，$J_i(16)>H$。若 $E(J_i(k))\le H$，则 $b(k)<16$。由[低位分类](17-aligned-rows.zh-CN.md)，$k=8,12$ 时这分别迫使 $\sigma b\ge8,12$，故 $\sigma E\ge J_i(k)$。当 $i=2$ 且输入达到 $j(9)$ 时，由 $B(15)<j(9)$ 得 $b(15)<16$，所以 $\sigma b\ge16$。
- $i=3$ 时，$R(6)=j(8)$ 且 $R(8)>H$，故 $b(6)<8$。在 $A_8$ 这迫使 $b$ 是 64 的倍数，故 $\sigma E\ge R(6)$。输入达到 $B(12)$ 时用 $R(7)<B(12)$ 得 $b(7)<8$，故 $\sigma b\ge8$。
- $i=4,5$ 时分别有 $J_i(k)=K,\ J_i(k+1)>H$，其中 $k=4,3$。要让 $E(K)\le H$，就得 $b(k)\le k$，故 $\sigma b>k$。
- $6\le i\le32$ 时，由[第 19 篇](19-rows-6-32.zh-CN.md) 可知 $J_i$ 的值域完全避开 $[K,H]$。若 $\sigma E<K$，则 $E(K)>H$，所以表中的各项都成立。

证明见 [CutRules](../lean/fine/CutRules.lean)、[ActiveCuts](../lean/fine/ActiveCuts.lean)。特别地，只有首行左乘还能在输入达到 $j(9)$ 时，移动 $H$ 以下的任何东西并让该输入留在 $H$ 以下。

## 4. 任意复合的三个可能区间

设 $C\in\mathcal L_m$ 且 $C(K)\le H$。若 $C$ 没有逐点固定 $0,\ldots,8$，则必有 $C(j(8))>H$，且下列三种情况至少成立一种。

1. $C(8)<j(8)\le C(K)$。
2. $C(8)<j(12)\le C(K)$。
3. $B(12)\le C(K)$，并且存在 $P=1\ast a$ 和 $z<B(12)$ 使得

   $$
        P(j(8))<C(4),\qquad C(8)=P(z).
   $$

### 4.1 单个因子

先考虑 $C=i\ast a$。当 $3\le i\le32$，由 $C(K)\le H$ 得 $\sigma C\ge K$。第 4 至 32 行沿用第 3 节，第三行用 $a(4)<8\Rightarrow\sigma a\ge4$。余下只有 $i=1,2$，两者在 4 和 8 的读数相同。由 $a(4)<16$ 知

$$
 a(t)=s+t\quad(0\le t<4),\qquad s\in\{0,4,8\}.
$$

若 $s=0$，则 $\sigma a\ge4$，仍固定所需的输入。若 $s=4,8$，便有 $a(8)\ge16$，故 $C(j(8))>H$。而

$$
 C(4)=J_i(s+2),\qquad C(K)\ge J_i(s+4).
$$

若 $i=1$，还有 $C(8)=j(s+3)$，两种 $s$ 分别给出情况 1、2。

若 $i=2$，可用 $a(0),a(3)$ 从低表读到 $a\equiv_{s+4}2^s-1$。当 $s=4$ 时，

$$
 C(8)=(2\ast15)(8)<j(5)<j(8)
$$

给出情况 1。这里 $B(js)=j^2s>a_{16}$，而 $15(js)<ju$，故 $B(15(js))<j(a_5)$，同第 2.2 节。当 $s=8$ 时，

$$
 C(8)=(2\ast255)(8)<(2\ast255)(K)=B(12).
$$

此时 $C(4)=B(10)>j(8)$。取 $P=1\ast0$ 为零行，$z=C(8)$，就得到情况 3。见 [SingleClass](../lean/fine/SingleClass.lean)。

### 4.2 复合归纳

现在给右边已有的复合 $C$ 再加左因子 $E=i\ast b$，要求 $E(C(K))\le H$。于是 $C(K),E(K)\le H$。若 $C$ 固定 $0,\ldots,8$，只需应用 $E$ 的分类，因为新复合在低位同 $E$ 一样，在高位读数不会更低。

若 $C$ 已在情况 1 或 2，表中相应列保证 $E$ 固定 $C(8)$，故区间不变。情况 3 若 $i=1$，把 $P$ 换为 $E\circ P=1\ast(b\circ a)$ 即可。若 $i\ge2$ 且 $C(K)\ge j(9)$，则 $\sigma E>H$。最后设 $i\ge2,\ C(K)<j(9)$，此时

$$
 j(a(8))=P(j(8))<C(4)<j(9).
$$

故 $a(8)=8$，$P$ 固定 $j(9)$ 以下的所有输入。于是 $C(8)=z<B(12)$，而 $\sigma E\ge B(12)$，所以 $C(4),C(8)$ 依然不变。归纳完成。见 [Placed](../lean/fine/Placed.lean) 与 [ComposedCuts](../lean/fine/ComposedCuts.lean)。

## 5. 为什么第 3 种情况也不能插入新首动点

在情况 3 中置 $k=a(8)$。由 $P(j(8))<C(4)\le H$，有 $8\le k\le15$。我们证明

$$
                 j(k)<C(4)<C(8)<j(k+1).
                 \tag{3}
$$

前半已经成立，关键是 $C(8)=P(z)<j(k+1)$。若 $k=8$，上节已说明 $P$ 固定 $j(9)$ 以下的输入。若 $k>8$，由 $a(8)<16$ 得 $\sigma a\ge8$，从而 $\sigma a=8$。在一般的普通表里有

$$
 \sigma a=p,\ a(p)=k<m
  \quad\Longrightarrow\quad
  a\equiv_{k+1} 2^k-2^p.
$$

取 $t=\sigma(a+2^p)>p$。在 $t+1$ 级截断后，$a$ 与 $2^t-2^p$ 同余，若 $t=m$ 就只截到 $m$。后者在 $p$ 的像正好为 $t$，故 $k=t$。这是[已知精确命中公式](../../lean/Q5Bounds/Compiler/Alignment.lean)的一个逆推。

对 $9\le k\le15$，$A_{17}$ 给出 $(2^k-2^8)(9)=k+1$。故 $P$ 与 $1\ast(2^k-2^8)$ 在 $j(k+1)$ 以下同余，后者将 $j(9)$ 送到 $j(k+1)$，必把 $z<B(12)<j(9)$ 送到 $j(k+1)$ 以下，证得 (3)。见 [InitialRun](../../lean/InitialRun.lean) 与 [Placed](../lean/fine/Placed.lean)。

## 6. 排除窗口并投影

先在大表中反设满足 (1)，把 $d<n,\ G(d)<n$ 换成 $d,G(d)\le H$。由 $Y(C(4))=C(K)$，有

$$
 K\le C(K)\le Y(r)\le d.
$$

复合的首动点等于因子首动点的最小值。取 $G$ 中首动点等于 $r$ 的因子 $E=i\ast b$，则 $E(d)\le G(d)\le H$。这样的因子存在，因为 $r\le Y(r)\le d<m$。这是 [FactorWalk](../lean/fine/FactorWalk.lean) 的 firstMover。

若 $C$ 固定 $0,\ldots,8$，由 $C(2)<x<C(4)$ 得 $x=3$，$r=Y(C(3))=C(8)=8$。由[第 19 篇的因子限制](../../lean/StripExclude.lean)，$2<\sigma E=8<K$ 迫使 $E(K)>H$，矛盾。

否则 $C(j(8))>H$，而 $Y(C(8))=C(j(8))$，故

$$
 C(4)<r<C(8).
$$

在第 4 节情况 1、2 中，表格直接强迫 $\sigma E\ge j(8)$ 或 $\sigma E\ge j(12)$，都大于 $r$。情况 3 中，(3) 排除了 $i=1$，因为 $j(\sigma b)$ 无法严格介于相邻两次读数之间。如果 $i\ge2$，当 $d\ge j(9)$ 时有 $\sigma E>H$。当 $d<j(9)$ 时有 $k=8$ 且 $C(8)<B(12)$，此时 $E(d)\le H$ 和 $d\ge B(12)$ 迫使 $\sigma E\ge B(12)$。仍然矛盾。

最后，由 $n\le q(16)$，在 $A_n$ 内出现的 (1) 可将复合逐因子搬到 $A_m$。右参数取同一自然数，各个乘积和复合投影回去都等于原行。已严格小于 $n$ 的所有读数保留，尤其 $C(4)<r\le d<n$。这就与大表的排除相矛盾。

## 7. 形式化范围

[ClosedWalk.lean](../lean/fine/ClosedWalk.lean) 的 **closedBefore17** 是上面的定理，具体有限条件由 OpenWalk 定义。Lean 4.33.1 已编译通过整个 296 模块的依赖闭包。主定理的公理检查只列出 propext、Classical.choice、Quot.sound。$H(4)$ 是显式假设。

[独立内核重检](../records/replayWalk.log)也已通过，296 个模块，共用时 846.7 秒，峰值驻留内存 1699.0 MiB。
