# 第四层首行周期阈值至少要到第 4083 行

[背景材料目录](../INDEX.md) · [当前结论与未决问题](../README.zh-CN.md) · [Lean 版本](../lean/README.zh-CN.md)

设 $q(a,b)$ 是普通二元 Laver 表第 $a$ 行的周期首次达到 $2^b$ 的表阶，$q(t)=q(1,t)$。置 $Q_0=5,\ Q_{i+1}=q(Q_i)$，并令 $B=A(10,10)$ 为 Ackermann–Péter 函数值。在 ZFC + I3 中，

$$
  1\le a\le4082,\quad 1\le b\le B
  \quad\Longrightarrow\quad q(a,b)<Q_4.
$$

因此，如果存在允许范围内严格超过 $Q_4$ 的行，则第一行至少是第 4083 行。这里 $b$ 可以取到整个允许范围的上端。下面给出数学推导及其有限核验。

后续证明也排除了第 4083 行和第 4085 行，并求出了固定 $b=1,2$ 时的最小行号。[行号规模与第 4084 行的判据](q-fourth-row-size-20261202.zh-CN.md)

## 1. 把连续多行的上界化为一串符号

令 $J_1=j,\ J_{a+1}=J_a(j)$，$\gamma_0<\gamma_1<\cdots$ 为生成临界点，$\kappa_i=j^i(\gamma_0)$，幂表示通常复合。有

$$
 J_{a+1}(J_a(x))=J_a(j(x)),\qquad
 J_{a+1}(x)\le J_a(j(x)).
 \tag{1}
$$

第二式来自 $x\le J_a(x)$。按有限表自然投影读行时，
$J_a(\gamma_{b-1})=\gamma_{q(a,b)-1}$，且 $\kappa_7=\gamma_{Q_4-1}$。本文只需在最大指数 $B$ 用这个翻译，此时所有涉及的普通正行均早已出现。再由周期阈值关于 $b$ 的单调性即得较小指数的上界。若坚持从正行实际出现时开始读表，把阈值取为“首次至少达到”即可；若还要求周期恰等于目标值，则对该阈值存在的每一项都有同一上界。[Dougherty–Jech，有限表与临界点](https://arxiv.org/pdf/math/9209202) · [本地阈值约定及 $\gamma_{B-1}<\kappa_4$ 的证明](q-of-q5-small-rows-20261202.zh-CN.md)

记 $H(a,x)$ 为 $J_a(x)>\kappa_6$。本证明的有限部分得到

$$
 H(a,\kappa_5)\quad(7\le a\le4078).
 \tag{2}
$$

对其中每一行，式 (1) 给出

$$
 J_{a+1}(\kappa_6)
 <J_{a+1}(J_a(\kappa_5))
 =J_a(\kappa_6).
$$

起点 $J_7(\kappa_6)=\kappa_7$。所以 $J_a(\kappa_6)<\kappa_7$ 对 $8\le a\le4079$ 成立。对于前七行则有 $J_a(\kappa_6)=\kappa_7$。这就解释了为何只推导“超过 $\kappa_6$”的事实，却能得出“低于 $\kappa_7$”的上界。

## 2. 用来证明式 (2) 的四种推理

程序以 $t$ 表示输入 $\gamma_t$，另有两个符号代表 $\kappa_4,\kappa_5$。它为每行保存已经证明 $H$ 的最小输入。一个位置得到更小的输入时，旧结论仍然有效。起始事实只需以下四个：

$$
 H(8,\kappa_4),\quad H(10,\kappa_4),\quad H(12,\kappa_4),\quad H(15,\gamma_{16}).
$$

前面三个用 $J_8(\kappa_4)>\kappa_6$ 和 $J_i(\kappa_4)$ 在 $8\le i\le15$ 严格递增。最后一个用 $J_{14}(\kappa_3)=\gamma_{16}$ 和 $J_{15}(\gamma_{16})=J_{14}(\kappa_4)$。[起始事实的推导](q-tenfold-small-rows-20261202.zh-CN.md) · [Dougherty II，第 20–25 页](https://arxiv.org/pdf/math/9503204#page=20)

1. **相邻两行。** 由 (1)，$H(a,j(x))$ 与 $H(a+1,J_a(x))$ 等价。依次代入 $x=\gamma_0,\dots,\gamma_4$，相应 $j(x)$ 为 $\gamma_1,\gamma_2,\gamma_4,\gamma_8,\kappa_4$。也有 $H(a+1,\kappa_4)\Longrightarrow H(a,\kappa_5)$。
2. **普通函数限制。** 取 $s\in\{0,4,8\}$、$g=2^s$、$16g\mid p$，令 $c=p+g-1>0$。对 $r=14,15$ 和相应的 $u<16,\ u<8$，有

   $$
     J_{p+rg}(J_c(\gamma_u))=J_c(J_r(\gamma_u)).
     \tag{3}
   $$

   这是 Dougherty II 引理 8.2 取 $m=s/4,\ k=J_p$ 的普通限制，在 $J_c(\gamma_u)$ 处求值。$p=0$ 时用恒等嵌入作 $k$。等式两侧可以向任一方向搬运 $H$。[Dougherty II，引理 8.2](https://arxiv.org/pdf/math/9503204#page=23)
3. **带截点的块。** 设 $s\ge1,\ g=2^s,\ g\mid p,\ p>0,\ d=2^{v_2(s)},\ m=p+g-1$。引理 6.3 给出以 $\theta=J_m(\gamma_d)$ 为截点的 Laver 限制：

   $$
    J_m\equiv_\theta J_p\circ J_{g-1},\qquad
    J_{p+y}\equiv_\theta J_p(J_y)\quad(1\le y\le g).
   $$

   当 $u<d$ 时，$J_m(\gamma_u)<\theta$，故第一式和引理 6.2 给出精确值 $J_m(\gamma_u)=J_p(\gamma_{s+u})$。这个等式可以直接使用。只有已证明 $H(m,\gamma_d)$，才使用第二式向块内传递 $H$。此时 $\theta>\kappa_6$，两侧在同一输入上的值是否大于 $\kappa_6$ 必然一致。在 $u<s$ 时 $J_p(\gamma_u)=\gamma_u$，故

   $$
      H(p+y,\gamma_u)\quad\Longleftrightarrow\quad H(p,J_y(\gamma_u)).
   $$

   这一步只用已建立的前提，所以不能靠一个块自己的待证结论启动它。[Dougherty II，引理 6.2、6.3](https://arxiv.org/pdf/math/9503204#page=19)
4. **越过块末的一次跳跃。** 取 $s>0,\ 4\mid s,\ g=2^s,\ p=(16h+1)g$，并令 $z=\sup_{\xi<\kappa_2}j(\xi)$。Dougherty I 给出

   $$
    z<\gamma_4=\kappa_3,\qquad j(z)>J_6(\kappa_3)>J_6(\kappa_2)>\gamma_{B-1}.
   $$

   写 $c=p-g$。当 $c>0$ 时，上一条的块末限制（取 $d=4$）给出
   $J_{p-1}(z)=J_c(J_{g-1}(z))=J_{g-1}(z)$。第二个等号用
   $J_{g-1}(z)<J_{g-1}(\gamma_4)=\gamma_{s+4}\le\operatorname{crit}(J_c)$；当 $c=0$ 时结论直接成立。再在起点 $p$ 应用一次同样的块末限制，得到

   $$
    J_{p+g-1}(z)=J_p(J_{g-1}(z))
       =J_p(J_{p-1}(z))=J_{p-1}(j(z)).
   $$

   因此，只要 $H(p-1,\gamma_t)$ 已对某个 $t\le4096$ 成立，便推出 $H(p+g-1,\gamma_4)$。这里 $4096<B-1$。[Dougherty I，第 23 页对 $j(\sigma_2)$ 的估计](https://arxiv.org/pdf/math/9205202#page=23) · [$J_6(\kappa_2)>\gamma_{B-1}$ 的来源](q-of-q5-small-rows-20261202.zh-CN.md)

## 3. 有限核验

若 $a\star_e2^u\ne0$，其二进制赋值 $v_2(a\star_e2^u)$ 就是 $J_a(\gamma_u)$ 的精确下标。若余数为零，只能推出下标至少为 $e$。从已知下界 $J_a(\gamma_u)\ge\gamma_v$ 还能推出 $J_a(\gamma_{u+1})\ge\gamma_{v+1}$。程序在需要精确输入时只用已证等式；由单调性向上放宽已证输入时可以用下界。

全部低值来自普通表 $A_{17}$，另外只读三个余数：

| $a$ | $u$ | 表阶 $e$ | $a\star_e2^u$ | $J_a(\gamma_u)$ |
|---:|---:|---:|---:|---|
|14|6|25|$2^{24}$|$\gamma_{24}$|
|254|3|25|$2^{24}$|$\gamma_{24}$|
|3839|3|21|$2^{20}$|$\gamma_{20}$|

$A_{17}$ 按定义逐行生成至第一个周期末尾。三个单项调用已有的 [Dougherty 压缩有限表算法](../checks/backward_oracle.py)，按指定有限表阶精确求余数。运行方式：

~~~text
python -B three-huge-boundary/research/checks/q_fourth_first_row_20261202.py
~~~

程序在第 17 轮确认闭包稳定，逐行断言第 7 至 4078 行都具有式 (2) 的证据。几个中间点依次是 $H(255,\gamma_{24}), H(511,\gamma_4), H(3839,\gamma_6), H(4064,\gamma_{12}), H(4078,\gamma_3)$。第 4079 行是这组推理第一次未能判定 $H(a,\kappa_5)$ 的地方。[完整核验程序](../checks/q_fourth_first_row_20261202.py)

## 4. 从 4079 行到 4082 行

取 $x=\gamma_{B-1}<\kappa_4$。对 $d=0,1,2$，式 (1) 给出

$$
 J_{4079+d}(x)\le J_{4079}(j^d(x))<J_{4079}(\kappa_6)<\kappa_7.
$$

第 4082 行额外用一次 $z$。由于 $16\mid4080$，$J_{4080}$ 固定 $z<\kappa_3$，所以 $J_{4081}(z)=J_{4080}(j(z))\ge j(z)>x$。因此

$$
 J_{4082}(x)
  <J_{4082}(J_{4081}(z))
  =J_{4081}(j(z))
  \le J_{4079}(j^3(z))
  <J_{4079}(\kappa_6)<\kappa_7.
$$

倒数第二步用 $z<\kappa_3$。这完成了对所有允许周期指数的排除。

第 4083 行也能排除最初 15 个周期指数。有限表给出 $J_{4082}(\gamma_3)=\gamma_{14}$；于是

$$
 J_{4083}(\gamma_{14})=J_{4082}(j(\gamma_3))
 =J_{4082}(\gamma_8)<J_{4082}(\gamma_{B-1})<\kappa_7.
$$

换回表阶即为 $q(4083,15)=q(4082,9)<Q_4$。在这行继续寻找时，可从 $b=16$ 开始。当前仍无满足参数上限并严格超过 $Q_4$ 的见证。若要最终确认第 4083 行，仅需判定 $A_{Q_4}$ 中这一行的周期是否严格小于 $2^B$。
