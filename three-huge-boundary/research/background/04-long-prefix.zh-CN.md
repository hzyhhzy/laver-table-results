# 上一对角之后的长前缀

[背景材料目录](../INDEX.md) · [当前结论与未决问题](../README.zh-CN.md) · [Lean 版本](../lean/README.zh-CN.md)

沿用[指数对角定理](03-diagonal.zh-CN.md)及其记号，$N=n_b\ge4,\ T=N^N,\ S=T^T,\ g=2^N-3,\ a=g+1,\ q=g-1$。以下均是纯有限论证。

**定理**　对 $1\le y\le a$，在整个 $A_{S+1}$ 中有

$$
 g\ast y=P(y).
$$

特别地 $g\ast a=2^T-2^N$。注意右端的 $P$ 在这里已经不需要取余。这条结论不声称 $g\ast(a+1)=P(a+1)$。

## 1. 先用一个可检查的假设

取任意 $t\ge T+1$，假设 $h=p_t(g)<T$。若第 $g$ 行的前 $a$ 项在 $A_t$ 上与 $P$ 一致，则在 $A_{t+1}$ 仍一致。

逐一按 $r=1,\ldots,g$ 验证从 $P(r)$ 到 $P(r+1)$ 的递推。写 $A=P(r)$ 及 $K=p_t(A)$。由 $F_r(N)\ge T>h$，

$$
 p_h(r)\le N,\qquad p_{h+1}(r)\le N.
$$

用 $A=g\ast_t r$ 及协变性得 $F_A(T)=F_A(F_g(N))=F_g(F_r(N))=t$（截断），故 $K\le T$。并且

$$
 C_g=P(r+1)-1=g\ast_t(r+1)-1,\qquad p_{t+1}(C_g)\le p_{h+1}(r)\le N .
$$

这里对 $g$ 行用后缀提升，因为 $p_t(g)\ge N+1$。注意 $C_g$ 是旧余数的低提升。

在偶数 $r$ 时 $A$ 为 $2^N$ 的非零倍数，在奇数时 $A$ 的低 $Nw$ 位等于 $\ell_w$，其中 $w=N^{v_2(r+1)}$，$Nw\le T$。故 $K\ge N$。令 $C_i=A\ast_t(i+1)-1,\ 1\le i\le g$。其末项正是上段的 $C_g$。若 $K<T$，则
$p_{t+1}(C_i)\le p_{K+1}(i)\le p_T(i)\le N$。
若 $K=T$，则 $p_t(C_g)=p_T(g)=N$，而 $g$ 在 $T$ 阶翻倍。于是任何 $C_i$ 的翻倍都会迫使 $C_g$ 翻倍，矛盾。故同样

$$
 p_{t+1}(C_i)\le N\quad(1\le i\le g).
$$

这就是[指数对角定理第 3 节](03-diagonal.zh-CN.md)每次进位所需的全部外层保护。偶数 $r$ 的加法、奇数 $r$ 的 $W$ 和 $C_v$ 论证逐字适用，因只需 $Nw\le t,\ P(r+1)<2^t$，不使用 $t\le T$。从而前 $a$ 项保持。

## 2. 验证到 $S+1$ 所需的假设

在 $A_{S+1}$ 内记 $L=g\ast g,\ A=g\ast L,\ H=A\ast g$。由 $F_g(0)=1,\ F_g(1)=N,\ F_g(N)=T$ 及协变性，

$$
 \begin{array}{lll}
 c(L)=1,& F_L(1)=N,& F_L(N)=T,\\
 c(A)=N,& F_A(N)=T,& F_A(T)=F_g(T),\\
 F_H(0)=1,& F_H(1)=T,& F_H(T)=F_g(T).
 \end{array}
$$

故 $F_g(T)\ge T^T=S$。这已经确保第 1 节假设到 $t=S-1$ 都成立。所以 $g\ast_{S}a=2^T-2^N$。

反设 $F_g(T)=S$，则 $p_S(g)=T$。指数下界的取等情形迫使 $H\bmod 2^{S+1}=2^T-3$。其理由如下。对任意 $x$ 头两像为 $1,T$，若 $F_x(T)=T^T$，则所有 $F_x(i)=T^i$。对 $1\le i<T$，$Y=x\ast E_i$ 的临界下标为 1，其下标 $0,1,T$ 分别映到 $0,T^i,T^{i+1}$。线性下界取等，故 $Y$ 在 $[T^i,T^{i+1}]$ 上所有位都为 0。为看清这条取等规则，令 $z$ 的前两像为 $0,v$，$F_z(M)=Mv$。各段 $F_z(j),F_z(j+1)$ 长度都为 $v$，由 $z\ast E_j$ 把 $[0,v)$ 保序送满。$z\ast E_j$ 为奇数，且其 1 位在最低位以上包含 $z$ 的所有 1 位，因 $\operatorname{bits}(z)\subseteq\operatorname{bits}(z\ast E_j-1)$。所以 $z$ 在 $[v,Mv]$ 全为 0，末点本身也是像。一般的位包含可直接由投影、输出正序和递推归纳得到，亦见 [Dougherty II，(2.2)](https://arxiv.org/pdf/math/9503204)。再从 $Y$ 向 $x$ 转移时，$Y$ 的最低 1 位在 1，故同样保留所有这些高位。结合头两像即得 $x=2^T-3$。

但 $g\ast g$ 在 $A_T$ 是 $P(g)=2^T-2^{N^2}+2^N-2>a$。在 $A_S$ 第 $g$ 行首周期长 $2^T$，故 $A=g\ast L$ 在该表的正代表严格大于 $g\ast a=2^T-2^N$，而 $c(A)=N$ 强制 $2^N\mid A$。于是 $A\ge 2^T$。在该表中 $H=A\ast g$ 同样不可能是 $2^T-3$，矛盾。所以 $F_g(T)>S$。第 1 节可再升最后一阶，证毕。

## 3. 一个直接的后果

设 $B=2^T-2^N$。则 $F_B(T)\ge S$，因为 $B\ast g$ 的头两像为 $1,T$，且
$F_{B\ast g}(T)=F_B(F_g(N))=F_B(T)$。所以在 $S+1$ 以前，每个旧阶 $t\le S$ 都有 $p_t(B)\le T$。若对于某个 $1\le y\le a$ 已知

$$
 p_{T+1}(i)\le N\qquad(1\le i<y),
$$

则 $B\ast_{S+1}y=B+y$（这里 $y\le 2^N-2$）。从 $A_{T+1}$ 起，低加法前缀由 $p_T(i)\le N$ 得到，也可直接从 $A_T$ 的加法向上提升。在 $A_T$ 中 $B$ 为反向幂 $2^N$，故 $B\ast_T i=B+i$ 对 $1\le i<2^N$ 成立。每一次旧前缀给 $B+i=B\ast_t(i+1)-1$，后缀提升给 $p_{t+1}(B+i)\le p_{p_t(B)+1}(i)\le N$。因此下一阶递推时仍可把 $B+1$ 换成 1。
