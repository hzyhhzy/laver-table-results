# 从 4 经首行的第 5 个端点跳到第 9 个端点

[研究记录目录](../INDEX.md) · [当前结论与未决问题](../README.zh-CN.md) · [Lean 版本](../lean/README.zh-CN.md)

沿用 [第 20 篇](20-composition-window.zh-CN.md) 的下标作用记法，有限表 $A_m$ 的大小为 $2^m$，写

$$
 j=1,\quad B=2,\quad R=3,\quad U=4,\qquad K=j(4),\quad H=j(15).
$$

例如在 $q(9)\le m$ 时 $K=q(5)-1,\ j(8)=q(9)-1$。以下 $S,P,W,Q$ 只用于本篇，乘号 $\ast$ 表示表内乘法，$a(x)$ 表示 $v_m(a\ast2^x)$，零的赋值是 $m$。

取

$$
 S=R\ast B,\qquad P=S\ast R,\qquad W=P\ast B,\qquad Q=P\ast R,\qquad Y=Q\ast j.
$$

## 1. 两条在同一个终点汇合的轨道

有如下只涉及有限表的结论。对 $m\ge17$，包括末端饱和情形，

$$
 \boxed{\quad\sigma W=4,\quad W(4)=K,\quad W(K)=j(8).\quad}
$$

还可以找到 $b=P(3)$ 使得

$$
 \begin{aligned}
 \sigma Q&=2,& Q(2)&=K,& Q(4)&=b,& Q(K)&=j(8),& Q(b)&=P(5),\\
 Y(0)&=1,& Y(1)&=K,& Y(K)&=b,& Y(b)&=j(8).
 \end{aligned}
$$

首行达到 $2^9$ 时，第一条双跳轨道的三个点已经全部能读到。该行 $W$ 跳出了第 20 篇考察的那类复合的限制。

**核算。** 基本恒等式是 $(a\ast c)(a(x))=a(c(x))$ 和 $\sigma(a\ast c)=a(\sigma c)$。在低表读到 $R(1)=3,R(2)=4,R(3)=5$，以及 $B(1)=2,B(2)=4,B(3)=6$。再用 $R(4)=K,R(6)=j(8)$，得到

$$
 \sigma S=3,\qquad S(3)=4,\quad S(4)=K,\quad S(5)=j(8).
$$

由 $S$ 固定 $0,1,2$，同一恒等式给出

$$
 P(0)=2,\quad P(1)=4,\quad P(2)=K,\quad P(4)=j(8).
$$

沿 $P$ 搬运 $B,R$ 即得 $W,Q$ 的公式。$Q$ 固定 0 和 1，再沿 $Q$ 搬运首行得 $Y$ 的公式。见 [Hinge](../../lean/Hinge.lean) 与 [HingeRows](../../lean/HingeRows.lean)。

## 2. 一端在第 8 与第 9 个阈值之间，另一端越过第 16 个阈值

在 [4-huge 提供的同一张大表](08-four-huge-localization.zh-CN.md) 中有

$$
            j(7)<P(3)<j(8),\qquad H<P(5).
$$

右边的估计说明 $Q$ 虽然可以从 $K$ 跳到 $j(8)$，却不能再把输入增加到 $b$ 并指望输出仍小于 $q(16)$。

为证，令 $\delta_i$ 表示模型中的第 $i$ 个临界点，仍用行号代表相应序数函数。$\bar a x$ 表示严格下方的像的上确界。取

$$
 s=\bar j\delta_1,\quad u=\bar j s,\quad v=R(s),\quad w=B(s).
$$

已知 $\delta_2<u<\delta_3,\ \delta_7<j(u)<\delta_8$。有

$$
 P(Sx)=S(Rx)=R(Bx)=j(jx).
$$

故 $S(u)=u$ 给出 $P(\delta_3)>j(\delta_7)$。上界来自 $P(4)=j(8)$。

为证末式，先看 $Uu$。低位等式 $j\ast U\equiv_{16}14\ast B$ 和

$$
 14(s)<ju,\qquad \delta_{15}<14(w)<\delta_{16}
$$

给出

$$
             j(Uu)=(j\ast U)(ju)\ge(14\ast B)(14(s))=14(w)>\delta_{15}.
$$

又有 $Uu<\bar U\delta_3=v$ 和 $\bar B s=u$，所以

$$
 S(Uu)\le\bar S v=R(\bar B s)=R(u)<R(\delta_3)=\delta_5.
$$

回到 $P(Sx)=j(jx)$ 得 $P(\delta_5)\ge j(j(Uu))>j(\delta_{15})$，允许左侧到顶。[HingeGap](../lean/roof/HingeGap.lean) 核验了严格下界。

## 3. 中间四项

在 $j(5)<P(3)$ 时有

$$
 W(5)=R(5),\qquad W(6)=B(5),\qquad W(8)=j(5),\qquad Q(3)=R(5).
$$

设 $T=j\ast B=B\ast B=R\ast R$。由于 $S\ast c\equiv_3 c$，左乘 $P$ 给出

$$
 P\ast c\equiv_{P(3)}S\ast(R\ast c).
$$

所以 $W\equiv_{P(3)}R\ast T=B\ast T=j\ast T$，而 $Q\equiv_{P(3)}R\ast(B\ast R)$。用 $T(3)=5,(B\ast R)(1)=5$ 分别读出四个等式。这里所有被替换的读数都不超过 $j(5)$。见 [hingeRows](../../lean/HingeRows.lean)。

## 4. 为什么还没有得到第 9 个阈值的短证明障碍

[第 30 篇](30-split-relay.zh-CN.md) 的公开行若取 $j$，它的三次临界像依次是 $1,2,4$，还需要 $2<w<4<r$，其中 $j(w)=r$。于是 $w=3,\ r=8$。辅助行要固定严格低于 $r$ 的输入，且在 $r$ 跳到至少 $j(8)$。取 $W$ 时首动点是 4，故在公开行第三个像处已经动了，$W(8)=j(5)$ 也不够高。

改用 $Y$ 作为公开行，其三次像是 $1,K,b$，要在 $K$ 和 $b$ 之间再选一点，并在 $b$ 以上安排新的辅助跳跃。这里的等式把待处理的参数具体化了，不能单凭 $W(K)=j(8)$ 省去这两步。
