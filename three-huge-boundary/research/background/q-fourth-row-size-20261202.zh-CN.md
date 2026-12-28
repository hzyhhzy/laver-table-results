# 越过四层首行阈值，行号要有多大？

[背景材料目录](../INDEX.md) · [当前结论与未决问题](../README.zh-CN.md) · [Lean 版本](../lean/README.zh-CN.md)

写 $q(a,b)$ 为普通二元 Laver 表第 $a$ 行周期首次达到 $2^b$ 的表阶，$q(t)=q(1,t)$。固定 $Q_0=5,\ Q_{i+1}=q(Q_i)$、$N=Q_4$、$B=A(10,10)$。比较采用严格的 $q(a,b)>N$。以下在 ZFC + I3 中工作。低阶表按余数读行；本文在 $A_N$ 判断见证时，所述最小行号均已出现。

对任意 $1\le b\le B$，前 4083 行全部排除，第 4085 行也排除。首个待定行是 4084。若允许在整个正整数范围选行、但固定 $b=1$ 或 $2$，最小行号分别恰为 $2^N-1$ 和 $2^{N-1}-1$。这两个精确值随 $b$ 的限制而变。全体 $1\le b\le B$ 的最小行号是否超过 $B$ 仍然未决。

## 任意允许指数下的第 4083 行

沿用 $J_1=j,\ J_{a+1}=J_a(j)$，递增枚举生成临界点 $\gamma_t$，以及 $\kappa_i=j^i(\gamma_0)$。幂表示通常复合。置 $x=\gamma_{B-1}$、$p=4080$、$K=J_p$、$z=\sup_{\xi<\kappa_2}j(\xi)$。先前已经证明

$$
 J_{4079}(\kappa_6)<\kappa_7,\qquad \kappa_7=\gamma_{N-1}.
$$

Dougherty 的低端点排序给出 $z<\kappa_3,\ j(z)>J_2(z)>J_6(\kappa_2)>x$。[前 4082 行的证明及核验程序](q-fourth-first-row-20261202.zh-CN.md) · [Dougherty I，第 23 页](https://arxiv.org/pdf/math/9205202#page=23) · [输入范围的估计](q-of-q5-small-rows-20261202.zh-CN.md)

因为 $K$ 的临界点是 $\kappa_3=\gamma_4$，它固定 $V_{\kappa_3}$。对 $1\le r\le4,\ y<\kappa_3$，有

$$
 J_{p+r}(y)=K(J_r(y)).
 \tag{1}
$$

为验证 (1)，置 $u=j\restriction V_{\kappa_2}\in V_{\kappa_3}$，以及 $T_r=J_r\restriction V_{\kappa_3}$。当 $1\le r\le3$ 时 $J_r(\kappa_2)=\kappa_3$，故 $T_{r+1}=T_r(u)$。又 $K(T_1)=J_{p+1}\restriction V_{K(\kappa_3)}$。归纳中 $K(u)=u$，$K(T_r)(u)=J_{p+r}(u)$，而 $J_{p+r}(\kappa_2)=K(\kappa_3)$ 对这三步成立。于是 $K(T_{r+1})=J_{p+r+1}\restriction V_{K(\kappa_3)}$。在 $K(y)=y$ 处求值即得 (1)。[Dougherty II，第 23 页的普通限制](https://arxiv.org/pdf/math/9503204#page=23)

由 (1)，$J_{p+1}(z)=K(jz)\ge jz$，且 $J_{p+2}(z)=K(J_2(z))>x$。相邻两行总有 $J_{a+1}(J_a(t))=J_a(jt)$ 和 $J_{a+1}(t)\le J_a(jt)$。因此

$$
 \begin{aligned}
 J_{p+3}(x)
  &< J_{p+2}(jz)\\
  &\le J_{p+2}(J_{p+1}(z))=J_{p+1}(jz)\\
  &\le J_{p-1}(j^3z)<J_{p-1}(\kappa_6)<\kappa_7.
 \end{aligned}
$$

这证明 $q(4083,B)<N$。关于 $b$ 的单调性给出整行排除。

## 第 4085 行，以及第 4084 行的一个判据

取 $s=\sup_{\xi<\kappa_1}j(\xi)$、$v=j(s)$、$D=j(v)$。已知 $v<z<\kappa_3$、$D<\gamma_{256}<x$，且 $J_4(v)=J_5(s)>J_6(\kappa_2)>x$。这些比较来自 Dougherty 对两个上确界的计算。另有 $J_3(jt)\ge j^2t$，因为 $J_2(t)\le j(t)$ 且 $J_3(J_2(t))=j^2t$。[低端点与逐点比较的推导](q17-5-threefold-input-20261202.zh-CN.md) · [Dougherty I，第 22–23 页](https://arxiv.org/pdf/math/9205202#page=22)

由 (1) 得到 $J_{p+4}(v)>x$ 与 $J_{p+3}(v)=K(J_3(v))\ge D$。所以

$$
 \begin{aligned}
  J_{p+5}(x)
  &< J_{p+4}(D)\\
  &\le J_{p+4}(J_{p+3}(v))=J_{p+3}(D)\\
  &< J_{p+3}(x)<\kappa_7.
 \end{aligned}
$$

同时精确知道 $J_{p+4}(K(J_3(v)))=J_{p+3}(D)<\kappa_7$。因此，若 $K(J_3(v))\ge x$，第 4084 行也可整行排除。这个额外条件尚待判定。

## 固定周期指数 1 和 2 的精确答案

在有限表 $A_n$ 中以 $0,\ldots,2^n-1$ 表示剩余类。目标阶之前已出现的行满足 $q(a,b)>n$ 当且仅当 $\pi_n(a)<2^b$，其中 $\pi_n(a)$ 为行周期。对普通整数 $a$ 的二进制写法在左侧补零，从最低位的第 0 位起计。令 $z_0(a),z_1(a)$ 分别是第一个、第二个零位。Dougherty II 命题 6.6 和临界像公式给出

$$
 J_a(\gamma_i)=\gamma_{z_i(a)},\qquad q(a,i+1)=z_i(a)+1
 \quad(i=0,1)
$$

（公式先按模行取阈值）。故 $q(a,1)>n$ 要求最低 $n$ 位全为 1，而 $q(a,2)>n$ 要求最低 $n$ 位至多有一个 0。要使后一种行号最小，应把第 $n-1$ 位置零。对 $n\ge2$ 得

$$
 \min\{a\ge1:q(a,1)>n\}=2^n-1,\qquad
 \min\{a\ge1:q(a,2)>n\}=2^{n-1}-1 .
$$

两个候选的相应阈值均恰为 $n+1$，且均已在 $A_n$ 出现。取 $n=N$ 就得到文首的精确结果。第三个临界像可以跳过零位，故同一计数不能直接用于 $b\ge3$。[Dougherty II，命题 6.6 及引理 2.9 后的说明](https://arxiv.org/pdf/math/9503204#page=19)

这也解释了为什么要求一行逐项实现四重 $q$ 的代价特别高。若按自然投影要求 $q(a,1)=q^{\circ4}(1)=Q_1$ 和 $q(a,2)=q^{\circ4}(2)=Q_2$，则前两个零位必须恰在 $Q_1-1$ 与 $Q_2-1$，从而

$$
  a\ \ge\ 2^{Q_2-1}-2^{Q_1-1}-1.
$$

原问题只要求某一个周期指数处胜过 $N$。例如在低一层的同类问题中，已经有 $q(21,3)>Q_3$，尽管保持 $b=2$ 而越过 $Q_3$ 的最小行号是 $2^{Q_3-1}-1$。[第 21 行的三层下界](q-tenfold-small-rows-20261202.zh-CN.md)

## 随 $b$ 变化的一类行

对所有 $1\le b\le n$，有另一个精确最小值：

$$
 \min\{a\ge1:2^{b-1}\mid a,\ q(a,b)>n\}=2^n-2^{b-1}.
$$

置 $r=b-1,\ c=a+2^r-1$。若 $r>0$，$2^r\mid a$ 给出 $\operatorname{crit}(J_a)\ge\gamma_r$。Dougherty II 引理 6.3 取块宽 $2^r$、截点 $J_c(\gamma_1)$，在 $\gamma_0$ 处读取块末的复合式，得 $J_c(\gamma_0)=J_a(J_{2^r-1}(\gamma_0))=J_a(\gamma_r)$。若 $r=0$，同一等式直接成立。因 $2^r\mid a$，把 $a$ 变成 $c$ 恰好填满最低 $r$ 位，其他位不动。$J_a(\gamma_r)$ 的下标便等于 $a$ 从第 $r$ 位起的第一个零的位置。要使该位置至少为 $n$，第 $r$ 至 $n-1$ 位必须全为 1。写下最小的这种 $a$ 即得公式。在原预算 $a,b\le B$ 并取 $n=N$ 时，候选必满足 $b\ge v_2(a)+2$，其中 $v_2(a)$ 为行号末尾连续零位的个数。[Dougherty II，引理 6.2、6.3 和命题 6.6](https://arxiv.org/pdf/math/9503204#page=19)

## 不限制行号时的一个构造上界

定义 $m(n,b)=\min\{a\ge1:q(a,b)>n\}$。对 $2\le b\le n,\ n\ge2$，令 $t$ 为满足 $t\ge2,\ t^{b-1}\ge n$ 的最小整数。则

$$
 m(n,b)\le 2^t-3 .
$$

这给出一个普通行号的上界，也说明仅靠展现一个巨大行号不能给最小行号提供下界。

取 $e=J_{2^t-3}$，令 $f(r)$ 为 $e(\gamma_r)$ 的下标。该行前两个零位在 1 和 $t$，故 $f(0)=1,\ f(1)=t$。对 $r\ge1$ 令 $u=J_{2^r-1}$，它在 $\gamma_0,\gamma_1$ 上的像为 $\gamma_r,\gamma_{r+1}$。嵌入 $h=e(u)$ 的临界点是 $\gamma_1$，并且 $h(\gamma_1)=\gamma_{f(r)},\ h(\gamma_t)=\gamma_{f(r+1)}$。应用 Dougherty II 引理 7.1 的线性估计：固定 $\gamma_0$、把 $\gamma_1$ 送至 $\gamma_c$ 的嵌入必把 $\gamma_t$ 送至至少 $\gamma_{tc}$。取 $c=f(r)$ 得 $f(r+1)\ge t f(r)$，于是 $f(b-1)\ge t^{b-1}\ge n$，即 $q(2^t-3,b)>n$。因 $t\le n$，该行在 $A_n$ 已出现。[Dougherty II，引理 7.1](https://arxiv.org/pdf/math/9503204#page=20)

取 $n=N,\ b=B$ 可以限制不设行号预算时的最小值。此处 $t$ 的选取依赖 $N$，上述上界尚不能给出 $a\le B$ 的四层见证。
