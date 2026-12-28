# 普通 Laver 表的小行号能否达到二重阈值

[背景材料目录](../INDEX.md) · [当前结论与未决问题](../README.zh-CN.md) · [Lean 版本](../lean/README.zh-CN.md)

令 $Q=q(5)$、$K=q(Q)$、$B=A(10,10)$，其中 $A$ 取通常的 Ackermann–Péter 约定。问题是能否找到 $1\le a,b<B$，使第 $a$ 行周期首次严格超过 $2^b$ 的阶数 $T(a,b)$ 满足 $T(a,b)\ge K$。下文在 $\mathrm{ZFC}+\mathrm{I3}$ 下记录最初得到的 $T(17,3)>q(T(5,2))>q(B)$。后续推导解决了这里曾留下的 $W$ 与 $\kappa_5$ 的比较，并证明 $q^{\circ3}(5)<T(17,3)<q^{\circ4}(5)$。[三层阈值的证明](q-tenfold-small-rows-20261202.zh-CN.md)

## 周期与下标

写 $\pi_m(a)$ 为 $A_m$ 中第 $a$ 行的周期，$J_1=j,\ J_{r+1}=J_r(j)$，按升序用 $\gamma_i$ 枚举临界点。记 $\kappa_i=j^{\circ i}(\gamma_0)$。有 $\kappa_2=\gamma_2,\ \kappa_3=\gamma_4,\ j(\gamma_3)=\gamma_8,\ \kappa_4=\gamma_{Q-1},\ \kappa_5=\gamma_{K-1}$。若 $J_a(\gamma_b)=\gamma_t$，则在各阶均按余数读取第 $a$ 行时，首次严格超过 $2^b$ 的阶数是 $t+1$。若只从正行号 $a$ 首次出现时读表，还要与该行首次出现的阶数取最大值。本题允许的全部行都已在 $A_{Q-2}$ 出现，故比较 $K$ 与比较 $Q$ 均不受这项约定影响。特别地，

$$
T(a,b)\ge K\quad\Longleftrightarrow\quad
\pi_{K-1}(a)\le 2^b\quad\Longleftrightarrow\quad
J_a(\gamma_b)\ge\kappa_5 .
$$

行周期在相邻阶之间保持或翻倍，临界像刻画它在哪一阶翻倍。[Dehornoy，第 3.2 节](https://dehornoy.lmno.cnrs.fr/Surveys/Dgs.pdf#page=35)

## 第 17 行超过一个以表周期阈值为输入的 $q$

记 $S_i=J_i(\kappa_3)$，$R_i=J_i(\kappa_4)$，$Y=J_5(\kappa_2)=\gamma_M$。在普通有限表记法下，$M+1=T(5,2)$。下面证明

$$
\boxed{T(17,3)>T(9,256)>q(T(5,2))>q(A(10,10)).}
$$

**第 9 行。** 由 $J_5(\kappa_1)=\gamma_3$ 和协变公式 $J_{i+1}(J_i(x))=J_i(j(x))$，有 $Y=J_6(\gamma_3)$。再用 $j(\gamma_3)=\gamma_8$ 得

$$
J_7(Y)=J_6(\gamma_8)
   <J_6(J_6(\kappa_2))<\kappa_4 .
$$

这里 $J_6(\kappa_2)>J_7(\kappa_2)=\gamma_{256}$，最后一个严格上界由 Dougherty I 第 23 页给出，有只涉及临界点的证明。已知 $J_8(\kappa_3)=J_7(\kappa_2)=\gamma_{256}$。两次用协变公式便得到

$$
J_9(\gamma_{256})
=R_8
>J_8(J_7(Y))
=J_7(j(Y))
\ge j(Y)=\gamma_{q(M+1)-1}.
$$

因而 $T(9,256)>q(M+1)$。[Dougherty I，第 20–24 页](https://arxiv.org/pdf/math/9205202#page=20) · [Dougherty II，第 25 页](https://arxiv.org/pdf/math/9503204#page=25)

**把参数降到 $(17,3)$。** 对 $8\le i\le14$ 均有 $S_i<\kappa_4$。具体地，$S_8=S_{12}=S_{13}=\gamma_{256}$，$S_{14}=\gamma_{16}$，另三项 $S_9,S_{10},S_{11}$ 见 Dougherty I 第 24 页的严格排序。于是

$$
R_{i+1}=J_{i+1}(\kappa_4)>J_{i+1}(S_i)=R_i.
$$

特别有 $R_{15}>R_8$。Dougherty II 引理 6.2 取位移 4 得 $J_{15}(\kappa_3)=\gamma_8$。因为 $\operatorname{crit}(J_{16})=\gamma_4$，它固定 $\gamma_3$，故

$$
J_{17}(\gamma_3)=J_{16}(j(\gamma_3))
=J_{16}(\gamma_8)=J_{15}(\kappa_4)=R_{15}.
$$

这给出 $T(17,3)>T(9,256)$。同一计算给出 $J_{17}(\gamma_2)=J_{16}(\kappa_3)=\gamma_5$，所以这行首次超过周期 4 在第 6 阶，首次超过周期 8 才出现上述大阈值。[Dougherty I，第 24 页](https://arxiv.org/pdf/math/9205202#page=24) · [Dougherty II，引理 6.2](https://arxiv.org/pdf/math/9503204#page=18)

**内层阈值的大小。** 已知 $J_{11}(\kappa_3)<Y<\kappa_4$。Qi 的命题 2 给出 $\operatorname{idx}J_{11}(\kappa_3)\ge m_{\omega+2}(2)$，其右端超过 Graham 数。Ackermann–Péter 约定下 $A(10,10)=2\uparrow^8 13-3$，它小于 Graham 数构造的第二项。因此 $A(10,10)<T(5,2)<q(5)$。若沿用 atlas 的 BMS 塔纸面结果，还可取 $C=\varepsilon_{\lim(\mathrm{BMS})+1}$，得到 $T(17,3)>q(F_C(6))$。[Qi，命题 2](https://arxiv.org/html/2501.06733v3#S1) · [atlas 端点链](https://github.com/hzyhhzy/laver-table-atlas#readme)

**冲过目标的复合式与尚缺的行号估计。** 写 $W=R_{15}=J_{17}(\gamma_3)$。协变公式给出

$$
J_{16}(W)=J_{15}(\kappa_5)>\kappa_5 .
$$

最后一个严格号也可直接从 $J_{15}(\gamma_0)=\gamma_4$ 看出。它在整条临界点列上严格递增，因此每个生成临界点的下标至少增加 4。把 $J_{16}$ 施于 $J_{17}(\gamma_3)=W$，并用它固定 $\gamma_3$，得到 $(J_{16}(J_{17}))(\gamma_3)>\kappa_5$。令 $N=K-1$，$r=16\star_N17$ 取正代表，商表等价立即给出 $T(r,3)\ge K$。这给出了指数 3 的显式见证公式，但要满足两个参数的限制，还须控制 $r$ 的数值。

可以更精确地检验这个障碍。若 $T(17,4)<K$，则在 $A_N$ 中 $\pi_N(17)>16$，所以 $16\star_N2=17\star_N17\ne18$。但在 $A_M$ 中，第 17 行的周期至多为 8，因为 $J_{17}(\gamma_3)>j(Y)>Y=\gamma_M$。所以 $16\star_M2=18$，即 $16\star_N2\equiv18\pmod{2^M}$。其正代表至少是 $2^M+18$。若同时 $T(16,4)<K$，则 $\pi_N(16)>16$，从第 2 项到第 17 项都在该行第一个严格递增周期内。因此 $r\ge2^M+18>B$。换言之，想靠这个复合式的行号直接得到小参数解，至少要使 $(16,4)$ 或 $(17,4)$ 本身就达到目标。至于 $(17,3)$，它达到目标等价于 $W\ge\kappa_5$，目前这个比较未决。

这个未决比较也有一个只含小常数的普通表表述。以下用 0 表示模 $2^n$ 的零元。元素 $J_{16}$ 的临界点是 $\kappa_3$，所以 $j(j(J_{16}))$ 的临界点是 $\kappa_5$。另一方面，$J_{17}(J_8)$ 的临界点是 $W$。在第 $n$ 阶，元素的余数为零当且仅当它的临界点至少为 $\gamma_n$。因此

$$
T(17,3)\ge q(q(5))
\quad\Longleftrightarrow\quad
\forall n\ge 1,\qquad
1\star_n(1\star_n16)=0\ \Longrightarrow\ 17\star_n8=0 .
$$

若这个蕴含有反例，其阶数至少是 $T(17,3)$。直接递推普通表的第 5 至 10 阶给出第 17 行周期依次为 $4,8,8,8,8,8$，核对了表阶和“严格超过”的起始约定。

## 首行第二项在整个区间的闭式

令 $r_m=(1\star_m2)-1$，这里乘积取 $1,\ldots,2^m$ 中的代表。则

$$
\boxed{\quad r_m=2^m-2^{256}+11\qquad(256\le m\le Q-1).\quad}
$$

证明用到两个低阶输入。第一，$r_{256}=11$，因为 $J_{11}$ 与 $j\circ j$ 在 $\gamma_{256}$ 截断相同。第二，$J_{11}(\gamma_2)=\gamma_{256}$，所以 $\pi_{256}(11)=4,\ \pi_{257}(11)=8$。Dougherty I 证明了该截断和临界像均以 $J_7(\kappa_2)$ 为端点，II 确定这个端点为 $\gamma_{256}$。[Dougherty I，第 21 页](https://arxiv.org/pdf/math/9205202#page=21) · [Dougherty II，第 25 页](https://arxiv.org/pdf/math/9503204#page=25)

给定 $m$，记 $L_x(y)=x\star_m y$。由左分配律，$L_{r_m}$ 与 $L_1\circ L_1$ 都是同态，且在生成元 1 上取同一值，故二者相等。如果 $\pi_m(1)=2^u$，$L_1$ 恰好按模 $2^u$ 的同余类识别输入。再利用投影 $A_m\to A_u$ 与乘法相容，可得

$$
\pi_m(r_m)=|\operatorname{im}(L_1\circ L_1)|=\pi_u(1).
$$

在 $256\le m<Q$ 有 $u=4$，故 $\pi_m(r_m)=\pi_4(1)=4$。

令 $d=2^{256}-11$。在反向 Laver 表中，正向 $A_{m+1}$ 的行 $2^m-d$ 对应行 $2^m+d$。Biane 命题 5.1 说明，对 $d<2^{256}$ 与 $m\ge256$，把反向行 $2^{256}+d$ 的最高位移到第 $m$ 位，整行输出只作相应的位移，周期相同。因此

$$
\pi_{m+1}(2^m-d)=\pi_{257}(11)=8.
$$

若 $r_m=2^m-d$ 且 $m+1<Q$，模投影给出的两个提升是 $2^m-d$ 和 $2^{m+1}-d$。第一个在 $A_{m+1}$ 的周期是 8，而 $r_{m+1}$ 的周期是 4，只能取第二个。这从 $m=256$ 起证明了闭式。[Biane，命题 5.1](https://www.mat.univie.ac.at/~slc/wpapers/s80biane.pdf#page=10)

取 $N=K-1$。此时 $\pi_N(1)=2^{Q-1}$，故 $\pi_N(r_N)=\pi_{Q-1}(1)=16$。在下一阶 $\pi_K(r_K)=\pi_Q(1)=32$。如果 $r_K=r_N+2^N$，上半表的这行与 $A_N$ 中原行周期相同，所以 $r_K=r_N$。因此 $T(r_N,4)=K$ 恰好取等。但由投影和闭式，

$$
r_N\equiv 2^{Q-1}-2^{256}+11\pmod {2^{Q-1}},
\qquad r_N>B.
$$

这还排除了整类候选。在 $A_N$ 中，采用正代表时，首行一个周期内严格递增，首两项是 $2$ 和 $r_N+1$。因此若 $a<B$ 且 $a+1$ 出现在首行，必有 $a=1$，而第 1 行在 $A_N$ 的周期指数已经是 $Q-1>B$。所求小行的生成元 $a+1$ 必须落在首行像以外。[Biane，第 2–3 节](https://www.mat.univie.ac.at/~slc/wpapers/s80biane.pdf#page=4) · [端点及 $Q$ 的数量下界](https://github.com/hzyhhzy/laver-table-atlas#readme)

## 可排除的正行号

对 $a\le5$ 有 $J_a(\kappa_4)=\kappa_5$。一般地，$m\ge a-1$ 时 $J_a(\kappa_m)=\kappa_{m+1}$，用 $J_{a+1}(J_a(x))=J_a(j(x))$ 归纳即可。故只要 $b<B$，就有 $T(a,b)<K$。

对 $a=6,7,8$ 甚至有 $T(a,b)<Q$。令 $x=J_6(\kappa_2)=J_7(\gamma_3)$。Dougherty 的端点排序给出 $x>J_9(\kappa_3)>J_{11}(\kappa_3)>\gamma_B$，其中最后一步使用 atlas 中远大于 $B$ 的下界。Dougherty 还在第 23 页证明 $J_6(x)<\kappa_4$。于是

$$
J_7(x)=J_6(\kappa_3)<\kappa_4,\qquad
J_8(x)=J_7(\gamma_8)<J_7(x)<\kappa_4 .
$$

这三个映射都严格递增，故对 $\gamma_b<x$ 得到所述严格上界。[Dougherty I，第 23–24 页](https://arxiv.org/pdf/math/9205202#page=23) · [atlas 端点链](https://github.com/hzyhhzy/laver-table-atlas#readme)

对 $a=10,11$ 同样有 $T(a,b)<Q$。写 $\sigma_2=\sup_{\beta<\kappa_2}j(\beta)>\gamma_3$。Dougherty 给出对 $7\le n\le13$，首个使 $J_n(\alpha)>\kappa_4$ 的序数为 $J_{n-1}(\sigma_2)$。而 $J_9(\gamma_3)>J_{10}(\gamma_3)>J_{11}(\kappa_3)>\gamma_B$。对 $n=10,11$，在 $\gamma_b$ 和该分界之间插入 $J_{n-1}(\gamma_3)$，严格单调性给出 $J_n(\gamma_b)<\kappa_4$。对原上限 $b<10^{100}$，用 $J_{11}(\gamma_3)=\gamma_{2^{2048}}$ 可同样排除 $a=12$。[Dougherty I，第 23–24 页](https://arxiv.org/pdf/math/9205202#page=24) · [atlas 精确值](https://github.com/hzyhhzy/laver-table-atlas/tree/main/exact-values/j11-gamma3)

## 两个可用小输入检验的候选行

第 17 行有一个直接判据。Dougherty 的低点给出 $J_{16}(\gamma_4)=\gamma_5$、$J_{16}(\gamma_7)=\gamma_{16}$。后一式可由 $J_{15}(\gamma_3)=\gamma_7,\ J_{15}(\gamma_8)=\gamma_{16}$ 和协变性得到。因此

$$
J_{17}(\gamma_5)=J_{16}(\kappa_4),\qquad
J_{17}(\gamma_{16})=J_{16}(j(\gamma_7)).
$$

检验 $(17,5)$ 只需比较 $J_{16}(\kappa_4)$ 与 $\kappa_5$。对于 $(17,16)$，写 $D_4=J_{15}(\kappa_4)=J_{16}(\gamma_8)$。有 $J_{16}(D_4)=J_{15}(\kappa_5)\ge\kappa_5$。若 $D_4\le j(\gamma_7)$，则 $J_{17}(\gamma_{16})\ge\kappa_5$；若 $D_4\ge\kappa_5$，因 $j(\gamma_7)>\gamma_8$，也有 $J_{17}(\gamma_{16})>D_4\ge\kappa_5$。所以这个候选要失败，必须有 $j(\gamma_7)<D_4<\kappa_5$。[Dougherty I，第 5 节](https://arxiv.org/pdf/math/9205202#page=20) · [Dougherty II，引理 6.2 及第 8 节](https://arxiv.org/pdf/math/9503204#page=24)

前面第 17 行的新下界已证明 $D_4=R_{15}>j(Y)>j(\gamma_7)$，所以第 17 行判据中的 $D_4\le j(\gamma_7)$ 分支可以排除。

令 $P=J_{255},\ e=J_{256}=P(j),\ D=P(\kappa_4)$。Dougherty II 引理 6.2 取 $s=8$ 给出 $P(\gamma_i)=\gamma_{8+i}$ 对 $0\le i<16$ 成立。由协变性

$$
e(\gamma_{12})=D,\qquad
e(\gamma_{11})=\gamma_{16},\qquad
e(D)=P(\kappa_5)\ge\kappa_5 .
$$

所以 $D\ge\kappa_5$ 时，$(a,b)=(256,12)$ 满足要求。如果 $D\le j(\gamma_{11})$，则

$$
J_{257}(\gamma_{16})=e(j(\gamma_{11}))\ge e(D)\ge\kappa_5,
$$

此时 $(257,16)$ 满足要求。它在 $D\ge\kappa_5$ 时也成立，因为 $j(\gamma_{11})>\gamma_{12}$，从而 $J_{257}(\gamma_{16})>e(\gamma_{12})=D$。两项条件都未能证明。剩余情形 $j(\gamma_{11})<D<\kappa_5$ 也不能单独排除 $(257,16)$，因为 $e(D)$ 可能严格超过 $\kappa_5$。[Dougherty II，引理 6.2](https://arxiv.org/pdf/math/9503204#page=18)

## 多层 $q$ 怎样出现在普通有限表里

本节按“首次达到”计数，写 $q(a,b)=T(a,b-1)$，其中 $b\ge1$，并令 $q(b)=q(1,b)$、$Q_0=5$、$Q_{d+1}=q(Q_d)$。算表时用模 $2^n$ 的余数，0 是普通正编号下的最后一列。若涉及尚未出现的行号，在低阶表中取其余数；本节给出的普通行见证在目标阶已经出现。

**固定常数的表内表达式。** 在每个 $A_n$ 中作同一个递推

$$
x_{0,n}=16\pmod{2^n},\qquad x_{d+1,n}=1\star_n x_{d,n}.
$$

则 $x_{d,n}$ 首次非零的阶数恰好是 $Q_d$。事实上，一族与自然投影相容的余数 $x_n$ 若首次在第 $t$ 阶非零，则 $x_t=2^{t-1}$，此后 $v_2(x_n)=t-1$。一行的周期为 2 的幂，值为零的列恰好是周期的倍数。所以 $1\star_n x_n$ 首次非零当且仅当首行周期首次达到 $2^t$，也就是第 $q(t)$ 阶。常数 16 首次非零在第 5 阶，归纳即得。把左因子 1 换为 $a$，同一证明把首次非零的阶数从 $t$ 变为 $q(a,t)$。只要相应阈值存在，推导只用有限表。[自然投影与行周期](https://dehornoy.lmno.cnrs.fr/Surveys/Dgs.pdf#page=32)

**转换为一个普通行号的代价。** 固定 $d\ge1$，在 $A_N$ 中取 $N=Q_d$，写 $L(y)=1\star_N y$。令 $a_d+1$ 为 $L^{\circ d}(1)$ 的正代表。左分配律保证每个左乘映射都是同态，而 $A_N$ 由 1 生成。左乘 $a_d$ 与 $L^{\circ d}$ 在 1 上同值，故在整个表内相等。投影到各个低阶表，得到 $a_d\star_n16=x_{d,n}$ 对 $n\le N$ 成立。因此

$$
q(a_d,5)=Q_d .
$$

行号为正，因为在 $A_1$ 中首行的值总是偶数。为估计大小，把上面的首次非零引理改从常数 1 出发。$L_n^{\circ d}(1)$ 首次非零在 $q^{\circ d}(1)$，所以 $v_2(a_d+1)=q^{\circ d}(1)-1$。小表给出 $1\mapsto2\mapsto3\mapsto5$。于是

$$
a_d\ge 2^{Q_{d-3}-1}-1\qquad(d\ge3).
$$

例如四层时，这个构造给出的行号至少是 $2^{q(5)-1}-1$。第二层也已超出 Ackermann 上限，见前面的首行第二项闭式。更一般地，当 $d\ge2$ 时，$a_d+1$ 不可能是首行的第一项 2，否则 $q(a_d,5)=q(5)<Q_d$。因此它至少是第 $N$ 阶首行的第二项，而这个数投影到 $A_{Q_1-1}$ 的正代表已超过 $A(10,10)+1$。要求整行左乘映射等于 $L^{\circ d}$ 时，生成元 1 的像唯一决定该行。因此任何逐项保留此复合的表示都有上述行号代价。只要求单个周期阈值够大时，仍可选取其他行。

**对所有普通行的必要条件。** 只要 $Q_d$ 存在，若 $b<Q_1$、$d\ge2$，则

$$
q(a,b)\ge Q_d\quad\Longrightarrow\quad a\ge 2d+2 .
$$

写 $f_a(t)=q(a,t)$。用余数读行时，缺失的阈值可暂取 $\infty$，并置 $f_a(\infty)=q(\infty)=\infty$。各 $f_a$ 单调且 $f_a(t)\ge t$。当 $f_a(t)$ 有限时，对 $u<t$ 有 $f_a(u)<f_a(t)$，因为逐阶周期至多翻倍。左分配律逐阶给出 $(a+1)\star_n(a\star_n x)=a\star_n(1\star_n x)$。取 $x=2^{t-1}$，比较两边首次非零的阶数，得到

$$
f_{a+1}\circ f_a=f_a\circ q,\qquad
f_{a+1}(t)\le f_a(q(t)),\qquad
f_a\circ q^{\circ(a-1)}=q^{\circ a}.
$$

第二式来自 $t\le f_a(t)$。第三式从 $f_1=q$ 开始归纳，在第一式右侧代入 $q^{\circ(a-1)}$ 即可。现在假设 $a\le2d+1$，取 $s=\min(a-1,d-2)$。有 $4+s\ge a-s-1$。由于 $Q_1=q^{\circ4}(1)$，反复用第二式，再用第三式，得

$$
f_a(Q_1)\le f_{a-s}(q^{\circ(4+s)}(1))
=q^{\circ(5+s)}(1)=Q_{s+2}\le Q_d.
$$

右端有限，故 $f_a(b)<f_a(Q_1)\le Q_d$。对于只从正行号实际出现时开始读表的约定，在上述反证中 $a\le2d+1$，该行也已在阈值 $Q_d$ 前出现。这个必要条件对所有允许的 $b<A(10,10)$ 都适用。例如第 17 行在这个参数范围内严格小于 $Q_8$。[有限表的定义、周期及提升](https://dehornoy.lmno.cnrs.fr/Surveys/Dgs.pdf#page=32)

对于具体的 $(17,4)$，在 I3 下还可少一层。上文已得 $q(17,4)=f_{15}(Q_1)$，且 $R_{14}>\kappa_4$，也就是 $f_{14}(Q_1)>Q_1$。故

$$
f_{15}(Q_1)<f_{15}(f_{14}(Q_1))=f_{14}(Q_2)
\le f_{10}(Q_6)=Q_7 .
$$

最后一个等号用 $Q_6=q^{\circ9}(1)$ 和 $f_{10}\circ q^{\circ9}=q^{\circ10}$。合并上下界得到 $q(q(5,3))<q(17,4)<q^{\circ7}(5)$。

当 $d$ 为偶数时，还能排除 $a=2d+2$。记 $u_i=q^{\circ i}(1)$。只要 $u_{i-1}$ 存在，$f_i(u_{i-2})$ 与 $u_{i-1}$ 的比较在偶数 $i$ 时是严格小于，在奇数 $i\ge3$ 时是严格大于。起点是 $f_2(1)=1<2=u_1$。归纳步利用 $f_{i+1}(f_i(u_{i-2}))=f_i(u_{i-1})=u_i$，严格递增性把上一步的比较方向反过来；若较大输入的值为 $\infty$，相同方向的严格不等式仍成立。对 $a=2d+2$ 取 $s=d-2$，右侧变成 $f_{d+4}(u_{d+2})<u_{d+3}=Q_d$。故对于 100 层，任一见证的行号至少为 203。

检验具体的小参数时，由两边的首次非零阶数还有精确等价式

$$
q(a,b)\ge Q_d
\quad\Longleftrightarrow\quad
\forall n\ge1,\quad x_{d,n}=0\ \Longrightarrow\ a\star_n2^{b-1}=0 .
$$

这一式只要求逐阶零值的单向蕴含，避开了整行相同所强制的巨大行号。它把前面 $(17,4)$ 的两层问题推广到了任意层数；具体小整数见证的存在性仍是待证部分。
