# 3-huge 短证见证界降到第 7 行三次作用于 4 和 5 之间

[研究记录目录](../INDEX.md) · [当前结论与未决问题](../README.zh-CN.md) · [Lean 版本](../lean/README.zh-CN.md)

## 结论

记 $A_m$ 为大小 $2^m$ 的普通 Laver 表，行号与下标作用 $f_a(t)=v_m(a\ast2^t)$ 混用。设 $Y=f_7$，$T=Y\circ Y\circ Y$，$q(k)$ 是首行周期第一次达到 $2^k$ 的阶数。取

$$
 W=7\ast(7\ast(8\ast(10\ast64))),\qquad d=\min\{m:W\ne0\text{ in } A_m\}.
$$

**有限见证界。** 在 ZFC 加一个 3-huge 的[指定纯成员语言证明系统](q17-finite.zh-CN.md)中，取树形证明预算 $f_{\varepsilon_0}(120)$ 和逐行证明预算 $f_{\varepsilon_0}(119)$。对两种预算内可证存在的有界算术请求，记其最小见证的最大值分别为 $W_t,W_l$，两者取最大值前都添入 0。任意阶数 $m$ 只要上述乘法式非零，就有

$$
                 \max(W_t,W_l)<m .
$$

这部分只用普通有限表，无需另在外部假定大基数。这里的“大”比较的是**见证界**，不把一个有限整数直接和基数作比较。

**端点定位。** 在 4-huge 给出的同一张大表中有

$$
 \boxed{ q(16)< T(3)+1<T(4)+1<d<T(5)+1<T(6)+1<d_\ast<q(17).}
$$

$d_\ast$ 是[第 15 篇](15-finer-obstruction.zh-CN.md)的端点，当时还须超过 $T(16)+1$。这里的 $T(3)=f_6(f_1(4))$，而 $T(4)=Y^4(1)$。新结论尚未判定 $q(16)$ 与 $W_t,W_l$ 的次序。

## 1. 换掉原先的辅助行

写 $A=Y(2)$，$\xi=f_9(3)$，$K=f_1(4)$，$j=f_1$，$P=Y\circ Y\circ f_8$。由首动点公式，

$$
               v_m(W)=P(f_{10}(6)).
$$

下面先假设 $m\ge9$。由 $f_8(3)=4$ 和 $Y(1)=4$ 有 $P(3)=T(1)$。协变 $f_8(Yx)=Y(jx)$ 给出 $P(A)=T(4)$。使用低表的 $f_8(2)=f_9(1)=2$ 和 $j(1)=2,j(2)=4$，连续向后读两次有 $f_{10}(2)=f_9(2)=f_8(4)=A$。因此 $K\le T(3)\le T(4)\le P(f_{10}(6))$，第一步用 $T(3)=f_6(K)$。若 $W\ne0$，便已有 $K<m$，表中首行周期至少 32。$m<9$ 时先原样升到 $m+9$ 再投影，可见这种小表不可能有非零输出。

从[已核对的低位等式](../../lean/Q5Bounds/Q5/Lower/AtlasConstants.lean)和 $W\ne0$ 得

$$
 \xi<K\le T(3)<T(4)<P(f_{11}(4))<P(f_{10}(4))<P(f_{10}(6))<m.
 \tag{1}
$$

这里用了 $A<f_{11}(4)< f_{10}(4)$。取 $H=12\ast12$，$V=H\ast7$。和[原构造](../lean/fine/FineBase.lean)一样，$H$ 的首动点为 4，$H(4)=A,H(A)=f_{11}(4)$。故

$$
                   V(0)=3,\quad V(1)=A,\quad V(2)=f_{11}(4).
$$

令 $L=P\circ V$，$G=L\ast1$。于是 $L$ 的前三个读数直接给出

$$
 \sigma G=T(1)=r,\quad G(r)=T(4)=Y(r)=D,\quad G(D)=P(f_{11}(4))=E .
$$

公开轨道仍是 $Y^i(0),Y^i(1)$，$0\le i\le3$。第一点与第二点之间有 $0<1<Y(0)=3$，整个序列的交错性由严格性和 (1) 得到。这次改变的是 $G$。原先把 $14$ 的两次跳跃沿 $T$ 搬运，第二次像为 $T(16)$，新方法把第二次像放在 $P(f_{11}(4))$。

## 2. 为新跳跃重新选择网格

对[双跳网格引理](09-grid-two-images.zh-CN.md)取 $k=1$。用第 11 行的四个读数 $2,4,A,f_{10}(4)$，输入分别为 $0,1,2,A$，得到

$$
 M=P\circ f_{11}\circ f_{11},\qquad
 M(0)=D,\quad M(1)=E,\quad M(2)=P(f_{10}(4)).
$$

定义

$$
 C=Y\circ f_8\circ f_{10}\circ f_{15},\qquad B=7\ast C,\qquad R=B\ast1 .
$$

行复合采用通常的表内复合。由 $f_{15}(0)=4,f_{15}(2)=6$，

$$
 B(3)=M(2),\qquad B(A)=P(f_{10}(6))<m .
$$

$C$ 移动 0，故 $\sigma B=3$。于是

$$
 R(0)=1,\quad R(1)=2,\quad R(2)=B(4)>M(2),\qquad
 R(\xi)<R(B(3))=B(8)<m .
$$

这正好支付原始六边图的全部条件。由[反射定理](../lean/fine/ThirdBound.lean)得到所述见证结论。未用第 30 篇的放宽假设。

## 3. 用上确界再省一个位置

[第 15 篇](15-finer-obstruction.zh-CN.md)给出了 $j(15)<T(3)$ 及 $T(6)<d_\ast-1<j(16)$（后一个链的不等式也见 [SlopeLocate](../lean/fine/SlopeLocate.lean)）。先由 $6<A=f_9(2)$ 得

$$
 f_{10}(6)<f_{10}(A)=f_9(4).
$$

要进一步定位，只须证 $f_8(f_9(4))<Y(5)$。以下在[4-huge 给出的序数模型](08-four-huge-localization.zh-CN.md)中，$\delta_i$ 是第 $i$ 个临界点，行号现在也表示真正作用于序数的函数。令

$$
 s=\bar j\delta_1,\quad u=\bar j s,\quad Q=7\ast2=8\ast8 .
$$

由 $\delta_8<\delta_{16}<Ys$ 和上确界搬运，

$$
 f_9(\delta_4)=f_8(\delta_8)<f_8(\delta_{16})
       \le\bar f_8(Ys)=Y(u).
$$

由[第 33 篇的标记](33-open-cuts.zh-CN.md)，$u=c_2$，故 $\bar f_2(u)=c_4<\delta_5$。再用 $Q$ 的两种写法，

$$
 \begin{aligned}
 f_8(f_9(\delta_4))
   &=Q(f_9(\delta_4))\\
   &\le\bar Q(Yu)=Y(\bar f_2 u)=Y(c_4)<Y(\delta_5).
 \end{aligned}
$$

第一步因为 $f_9(\delta_4)=f_8(\delta_8)$，所以 $8\ast8$ 在这里和第 8 行相同。$Y(\delta_5)$ 未到顶，由 $T(A)$ 未到顶即得。传回下标并继续施两次 $Y$ 就有

$$
                    P(f_{10}(6))<T(5).
$$

## 4. Lean 检查范围

[基本读数](../lean/fine/Slope.lean)、[网格和阈值](../lean/fine/SlopePay.lean)、[原端点比较](../lean/fine/SlopeLocate.lean)、[新见证定理](../lean/fine/SlopeResult.lean)、[上确界计算](../lean/fine/SlopeFive.lean)、[更精细定位](../lean/fine/SlopeInterval.lean) 均已由 Lean 4.33.1 编译通过，最后一个入口含 651 个本地模块。slopeWitness、shortBelowSlope 不需要 4-huge，between_16_17_slope 及 slopeInterval 的定位结论有显式外部 4-huge 前提。关于 $q(16)$ 与 $q(17)$ 之间的不确定区间，不能从 $d$ 同时大于 $W_t,W_l$ 及 $q(16)$ 推出三者相互的次序。

本入口的[依赖检查](../records/auditSl.log)枚举了 651 个本地模块、46,948 条本地定理，没有新增本地公理。定理依赖只出现 propext、Classical.choice、Quot.sound。[独立内核重放](../records/replaySl.log)使用 --fresh，3,142 秒后以状态 0 结束，峰值驻留内存约 5.14 GiB。
