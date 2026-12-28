# 首行周期从 16 走到 65536 时，第 6 行的周期保持不变

[研究记录目录](../INDEX.md) · [当前结论与未决问题](../README.zh-CN.md) · [Lean 版本](../lean/README.zh-CN.md)

下面是[较小端点](15-finer-obstruction.zh-CN.md)之外的一条结论，说明第 6 行搬运法为什么有一个硬下限。这里谈论的是普通表的周期和行作用，不直接断言 3-huge 对 $q(16)$ 的证明能力。

## 结论

写 $\pi_a(m)$ 为普通二进制 $A_m$ 中第 $a$ 行的最小正周期。令 $q_a(k)$ 为 $\pi_a$ 第一次达到 $2^k$ 的表阶，$q=q_1$。在外部假设 $H(4)$ 下，置

$$
 K=q(5)-1,\qquad 2^t=\pi_6(K).
$$

则

$$
 \pi_6(r)=2^t\qquad(K\le r\le q(16))
$$

而

$$
 \boxed{ q(16)<q_6(t+1)\ \le\ q_5(5)\ <\ q_6(q(5))\ <\ q(17) .}
$$

这里 $q_5(5)$ 是第 5 行的周期第一次达到 32。特别地，第 6 行在这个长区间之后的第一次翻倍，恰处于首行周期 65536 的区间内。证明不要求把 $t$ 的十进制值算出来。

## 1. 在一个截止高度两侧

使用[第 8 篇](08-four-huge-localization.zh-CN.md)的记号和同一份 4-huge 产生的结构。设 $a_i$ 为第 $i$ 个临界点，$f_i$ 为序数上的作用，$J_i$ 为对下标的作用，即 $f_i(a_n)=a_{J_i(n)}$。所有下标上界都在能同时看到所需端点的一张大表 $A_m$ 中读取。令

$$
 j=f_1,\quad V=f_5,\quad P=f_6=V\ast j,\quad Y=f_7,\quad
 s=\bar j(a_1),\quad u=\bar j(s),\quad w=f_2(s),
$$

其中 $\bar f(x)=\sup_{\xi<x} f(\xi)$。关键是同一位置的上确界和函数值。由协变、上确界搬运和第 8 篇的严格估计，

$$
 \bar P(Vs)=V(u)<V(a_3)=a_K,\qquad
 P(Vs)=V(js)\ge j(jw)>j(a_{15}).
$$

于是对每个下标 $i$，

$$
 J_6(i)<K \quad\text{或}\quad J_6(i)>J_1(15).
 \tag{1}
$$

第一种情况在 $a_i<Vs$ 成立，第二种在 $Vs\le a_i$ 成立。用 $V(a_3)=a_K$、$js<a_4$ 还能得到 $J_5(i)\le K$ 或 $J_5(i)>J_1(15)$。

## 2. 周期和翻倍位置

对 $r\le m$，若 $\pi_a(r)=2^e$，则

$$
 J_a(i)\ge r
 \quad\Longleftrightarrow\quad a\ast_r 2^i=0
 \quad\Longleftrightarrow\quad i\ge e .
 \tag{2}
$$

所以 $t$ 是 $J_6(i)\ge K$ 的最小输入。由 (1)，对 $K\le r\le J_1(15)+1=q(16)$，这个最小输入不变。再次应用 (2) 即得周期等式。

令 $A=Y(a_2)$。第 8 篇给出 $Y(A)\le P(u)<\bar P(a_3)=Vs$，故 $J_7(J_7(2))<t$。另一方面 $Vs<V(a_2)$ 给出 $t\le J_5(2)$。于是

$$
 \begin{aligned}
 j(a_{15})&<P(a_t)\le P(V(a_2))=V(a_4)\\
 &<V(a_8)=P(a_K)\le P(j(a_8))<j(a_{16}).
 \end{aligned}
$$

最后一式仍用第 8 篇。换成下标并各加一，即得结论中的整串阈值。等号 $q_6(t+1)=q_5(5)$ 是否成立，还需要额外判定 $a_t=V(a_2)$ 是否成立。

## 3. 一整类辅助行

这是纯有限表引理。设 $k\le h<m$，$J_a$ 的值域避开整个闭区间 $[k,h]$。若 $B=a\ast b$ 且首动下标 $\sigma B<k$，则

$$
 J_B(k)>h .
$$

证明如下。设 $i$ 是 $J_a(i)\ge k$ 的最小输入，则 $J_a(i)>h$，且 $\sigma B=J_a(\sigma b)<k$ 给出 $\sigma b<i$。由未饱和处的严格性及首动点处的移动，有 $J_b(i-1)\ge i$。于是

$$
 J_B(k)\ge J_B(J_a(i-1))=J_a(J_b(i-1))\ge J_a(i)>h .
$$

取 $a=6,\ k=K,\ h=J_1(15)$。任取右参数 $b$，只要 $B=6\ast b$ 的首动点低于 $K$，就有 $J_B(K)>J_1(15)$。特别地，若要用一条这样的辅助行，先把 $r<K$ 送到 $D\ge K$，再读它在 $D$ 的像，则第二次读数已经超过 $J_1(15)$。右参数可以任取，包含依赖表阶的参数。这排除了用此类辅助行把双跳方案压到 $q(16)$，未限制其他方法。

## Lean 核验

- [GapSix.lean](../../lean/GapSix.lean) 中的 sixth_strip、fifth_strip、strip_relay 证明 (1)、第 5 行版本和一般的有限表引理。
- [GapThreshold.lean](../../lean/GapThreshold.lean) 中的 measuredPlateau 保留 $t$ 的上下估计及辅助行限制。rowSix 只量化实际表阶和周期，前提是 ThreeHuge.H4。
- Lean 4.33.1 的 261 个模块依赖闭包检查通过。两条主定理的公理检查都只列 propext、Classical.choice、Quot.sound。$H(4)$ 是显式前提。
