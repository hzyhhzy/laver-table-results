# 第 17 行周期达到 32 时，三重首行阈值的内层参数

[背景材料目录](../INDEX.md) · [当前结论与未决问题](../README.zh-CN.md) · [Lean 版本](../lean/README.zh-CN.md)

在 ZFC + I3 中，令 $q(a,b)$ 为普通二元 Laver 表第 $a$ 行周期首次达到 $2^b$ 的阶数，令 $q(t)=q(1,t)$。本文证明

$$
 \boxed{\qquad q^{\circ3}(16)<q(17,5)<q^{\circ3}(257).\qquad}
$$

因此，使 $q^{\circ3}(m)<q(17,5)$ 成立的最大正整数 $m$ 介于 16 与 256 之间。下面还证明同一个 16 的严格下界已在 $q(9,257)$ 处成立。

## 临界点与表阶

设 $J_1=j,\ J_{a+1}=J_a(j)$，其中对嵌入的括号表示 Laver 应用。对序数的括号表示通常取值，函数复合写作 $\circ$，$j^m x$ 表示 $m$ 次通常复合。记生成临界点为 $\gamma_0<\gamma_1<\cdots$，$\kappa_n=j^n\gamma_0$。$\kappa_1=\gamma_1,\ \kappa_2=\gamma_2,\ \kappa_3=\gamma_4$。按各阶的自然投影读行时，

$$
 J_a(\gamma_{b-1})=\gamma_{q(a,b)-1}.
$$

本文比较的阈值均在相应的正行已出现以后。因而只需比较 $J_{17}(\kappa_3)$ 与 $j^3(\gamma_{15})$、$j^3(\gamma_{256})$。下文反复使用

$$
 J_{a+1}(J_a(x))=J_a(j(x)).
 \tag{1}
$$

对任意序数 $x<\lambda$，有 $J_2(x)\le j(x)$，且 $J_i(j^m x)=j^{m+1}x$ 对 $m\ge i-1$ 成立。后一式由 (1) 归纳。再用 (1) 与严格单调性，每往上一行便把前一次比较的方向反过来，得到

$$
 J_3(jx)\ge j^2x,\qquad J_4(j^2x)\le j^3x,\qquad
 J_5(j^3x)\ge j^4x,\qquad J_6(j^4x)\le j^5x.
 \tag{2}
$$

[Dougherty–Jech，有限表与临界点](https://arxiv.org/pdf/math/9209202#page=30) · [Dehornoy，命题 1.10 的逐点不等式](https://dehornoy.lmno.cnrs.fr/Surveys/Dgs.pdf#page=9)

## 两个把高端点夹住的比较

写 $s=\sup_{\xi<\kappa_1}j(\xi),\ D=j^2s,\ R_i=J_i(\kappa_4)$。Dougherty 的低端点计算给出

$$
 \kappa_1<s<\kappa_2,\qquad
 \gamma_8<D<\gamma_{256}<J_5(s).
 \tag{3}
$$

具体地，$j(s)>\gamma_3,\ j(\gamma_3)=\gamma_8$，且 $D=J_{11}(s)<J_{11}(\kappa_2)=\gamma_{256}$。另有 $J_5(s)>J_6(\kappa_2)>\gamma_{256}$。因为 $J_4(s)=s$，所以 $J_5(s)=J_4(js)$。由 (1)–(3) 得

$$
 R_6=J_5(\gamma_8)<J_5(D)
 <J_5(J_4(js))=J_4(D)\le jD<j(\gamma_{256}).
 \tag{4}
$$

下文还用到

$$
 \begin{split}
 R_8&>J_7(j(\gamma_{256})),\qquad R_8>\kappa_6,\\
 R_8&<R_9<\cdots<R_{15}
   =J_{16}(\gamma_8)=J_{17}(\gamma_3)<J_{17}(\kappa_3).
 \end{split}
 \tag{5}
$$

简要验证如下。由 $\gamma_{256}<J_6(\kappa_2)$ 得 $J_7(\gamma_{256})<J_6(\kappa_3)<\kappa_4$，再用 (1) 即得第一项。而 $J_7(R_6)=J_6(\kappa_5)=\kappa_6$，结合 (4) 得第二项。对 $8\le i\le14$，已知 $J_i(\kappa_3)<\kappa_4$，故 $R_{i+1}>J_{i+1}(J_i(\kappa_3))=R_i$。最后两个等号分别用 $J_{15}(\kappa_3)=\gamma_8$ 和 $J_{16}(\gamma_3)=\gamma_3$。同样，$J_9(\gamma_{256})=R_8$。[Dougherty I，第 20–24 页](https://arxiv.org/pdf/math/9205202#page=20) · [Dougherty II，第 25 页](https://arxiv.org/pdf/math/9503204#page=25) · [各端点的详细比较](q-tenfold-small-rows-20261202.zh-CN.md)

## 使内层达到 16 的下界

对极限序数 $x$ 写 $\bar e(x)=\sup_{\alpha<x}e(\alpha)$。有 $e(\bar f(x))=\overline{e(f)}(e(x))$，以及 $\bar e(\bar f(x))=\overline{e\circ f}(x)$。若 $e$ 固定 $\operatorname{cf}(x)$，则 $e(x)=\bar e(x)$。取

$$
 u=\bar j(s),\qquad v=J_3(s),\qquad w=J_2(s).
$$

Dougherty 给出 $u<\gamma_3<v<w<j(s)$。其中 $u=\bar J_3(\kappa_1)$，因为 $j^2$ 与 $J_3$ 在 $\kappa_1$ 以下相等。$u$ 的共尾数为 $\kappa_1$，而 $J_4$ 的临界点是 $\kappa_2$。因此

$$
 J_4(u)=\overline{J_4\circ J_3}(\kappa_1)
       =\overline{J_3\circ j}(\kappa_1)=\bar J_3(s)\le v<j(s).
$$

另有

$$
 J_3(v)<\bar J_3(w)=J_2(u)\le j(u),\qquad
 J_2(w)<\bar J_2(j(s))=j(u)<j(v).
$$

依次在这些不等式上使用 (1) 得

$$
 J_5(js)>J_4(ju)>J_3(jv)>j^2w .
 \tag{6}
$$

最后一步用 $J_3(J_2(w))=J_2(jw)=j^2w$。又因 $w>u$，(6) 也给出 $J_4(jw)>j^2w$。于是

$$
 J_5(j^2w)<J_4(j^2w)\le j^3w,\qquad
 J_6(j^3w)>J_5(j^3w)\ge j^4w.
 \tag{7}
$$

另一方面，由 (4)、(6) 得 $J_6(j^2w)<J_6(J_5(js))=J_5(D)<j(\gamma_{256})$。代入 (5)、(7)，得到

$$
 R_8>J_7(j(\gamma_{256}))
    >J_7(J_6(j^2w))=J_6(j^3w)>j^4w.
 \tag{8}
$$

[Dougherty I，第 22–23 页的上确界计算](https://arxiv.org/pdf/math/9205202#page=22) · [Dougherty–Jech，定义 6.1、命题 6.2](https://arxiv.org/pdf/math/9209202#page=21)

现在证明 $jw>\gamma_{15}$。由 $w=\bar J_3(\kappa_2)$ 得 $jw=\overline{j(J_3)}(\kappa_3)$。Dougherty 证明 $j(J_3)$ 与 $J_{14}$ 的 Laver 限制在 $\gamma_{16}$ 处相同，而 $J_{14}(\kappa_3)=\gamma_{16}$。因此二者对每个 $\alpha<\kappa_3$ 取值相同。令 $\sigma_2=\bar j(\kappa_2)<\kappa_3$，则

$$
 jw=\bar J_{14}(\kappa_3)>J_{14}(\sigma_2)
   =\bar J_{15}(J_{14}(\kappa_2))=\bar J_{15}(\gamma_8).
 \tag{9}
$$

对最后一个上确界只需一次有限表核验。取 $c=J_{3840}$。因为 $v_2(3840)=8$，有 $\operatorname{crit}(c)=\gamma_8$。以零余数记最后一项，$A_{20}$ 中有

$$
 3840\star 15=3855,\qquad
 3855\star 256=0,\qquad
 3840\star32768=524288 .
 \tag{10}
$$

在 $A_n$ 中，词的余数为零等价于其临界点至少是 $\gamma_n$。所以 $(c(J_{15}))(\gamma_8)\ge\gamma_{20}>c(\gamma_{15})$。Dougherty–Jech 引理 6.6 说明，若 $\gamma=\operatorname{crit}(c)$，则 $\bar e(\gamma)\le\delta$ 等价于 $(c(e))(\gamma)<c(\delta)$。取 $e=J_{15},\delta=\gamma_{15}$，即得 $\bar J_{15}(\gamma_8)>\gamma_{15}$。由 (8)、(9) 和 (5) 得

$$
 j^3(\gamma_{15})<R_8<J_{17}(\kappa_3).
$$

[Dougherty I，第 21 页关于 $J_{14}$ 的限制](https://arxiv.org/pdf/math/9205202#page=21) · [Dougherty II，第 23 页的 $\gamma_8,\gamma_{16}$ 两个值](https://arxiv.org/pdf/math/9503204#page=23) · [Dougherty–Jech，引理 6.6](https://arxiv.org/pdf/math/9209202#page=22)

## 三重阈值的内层上限

写 $b_i=j^i s$。由 (4) 得 $J_5(b_2)<b_3$，故结合 (1)、(2) 有

$$
 J_6(b_3)>J_5(b_3)\ge b_4,\qquad
 J_7(b_4)<J_6(b_4)\le b_5 .
$$

接着对每个 $7\le i\le16$ 都有 $J_i(b_3)>\kappa_6>b_4$。第 7 行用 $b_3>R_6$ 与 $J_7(R_6)=\kappa_6$。第 8 至 15 行用 $b_3>R_6>\kappa_4$ 与 $R_i\ge R_8>\kappa_6$。第 16 行用 $b_3>\gamma_8$ 与 $J_{16}(\gamma_8)=R_{15}$。这里 $b_4<\kappa_6$ 来自 $s<\kappa_2$。

逐行应用 $J_{i+1}(b_4)<J_{i+1}(J_i(b_3))=J_i(b_4)$，得到

$$
 J_{17}(\kappa_3)<J_{17}(b_4)<J_7(b_4)<b_5
 =j^3(D)<j^3(\gamma_{256}).
$$

这证明了上界。由临界点到表阶的编号偏移是 1，因此这里对应的整数为 257。

## 自变量增长时，第 17 行和多少层首行迭代可比

记 $F(n)=q(17,n)$，$Q_0=5,\ Q_{d+1}=q(Q_d)$。以下均为严格比较。上一节其实证明了比 $F(5)<q^{\circ3}(257)$ 更强的结论。因为 $b_4=j^4s>\kappa_5=\gamma_{Q_2-1}$，同一个上界给出

$$
 q^{\circ3}(16)<F(4),\qquad F(Q_2)<q^{\circ3}(257)<Q_4.
 \tag{11}
$$

左式来自 (5)、(8)、(9)，其中 $J_{17}(\gamma_3)=R_{15}>R_8$。最右一步用 $257<q(5)$。于是

$$
 5\le n\le16\quad\Longrightarrow\quad
 q^{\circ3}(n)<F(n)<q^{\circ4}(n).
$$

对于用户举出的 $n=Q_3$，结论变为

$$
 Q_3<F(Q_3)<Q_4=q(Q_3).
$$

下界由 $F(4)>Q_3$ 及单调性得到。上界等价于 $J_{17}(\kappa_6)<\kappa_7$，可直接使用相邻行在 $\kappa_6$ 的下降链。[第 17 行和相邻行的比较](q-tenfold-small-rows-20261202.zh-CN.md)

实际上，**对每个 $n\ge257$，都有 $F(n)<q^{\circ3}(n)$**。在 $257\le n\le Q_2$ 上直接用 (11)。其余情形，写 $Q_d\le n<Q_{d+1}$，其中 $d\ge2$。相邻行的符号归纳给出 $F(Q_t)<Q_{t+1}$ 对 $t=3,5,7,9,11$ 成立；对 $t\ge13$ 则有等号，见下一段。因而对于每个 $r\ge3$ 都有 $F(Q_r)<Q_{r+2}$。当 $r=4,6,8,10,12$ 时，这是因为 $F(Q_r)<F(Q_{r+1})\le Q_{r+2}$。于是 $F(n)<F(Q_{d+1})<Q_{d+3}=q^{\circ3}(Q_d)\le q^{\circ3}(n)$。合并 (11) 还可知 $F(n)<q^{\circ4}(n)$ 对每个 $n\ge5$ 成立。[相邻行符号归纳](q-tenfold-small-rows-20261202.zh-CN.md#用相邻行的交替不等式排除前-40-行)

**充分大时可以给二层上界，而且有无穷多个参数恰好等于一层。** 按各阶自然投影记 $f_a(t)$ 为第 $a$ 行阈值。(1) 给出

$$
 f_{a+1}(f_a(t))=f_a(q(t)),\qquad
 f_a(q^{\circ(a-1)}(t))=q^{\circ a}(t).
$$

第二式由第一式对 $a$ 归纳，归纳步分别在 $t$ 和 $q(t)$ 处使用归纳假设。取 $a=17$，在这些大输入上两种正行约定一致，因此

$$
 F(q^{\circ16}(t))=q^{\circ17}(t)\qquad(t\ge1).
$$

又 $q^{\circ3}(1)=5$，所以 $F(Q_d)=Q_{d+1}$ 对每个 $d\ge13$ 成立。任取 $n\ge Q_{13}$，在 $Q_d\le n<Q_{d+1}$ 处夹住 $n$，就有

$$
 F(n)<F(Q_{d+1})=Q_{d+2}\le q^{\circ2}(n).
$$

同样，$q(n)<Q_{d+2}=F^{\circ2}(Q_d)\le F^{\circ2}(n)$。这给出两函数通过至多两次复合互相控制的精确意义；它们在上述指定的无穷子列上逐点相等。[Dougherty–Jech，有限表与临界点](https://arxiv.org/pdf/math/9209202)

## 复核式 (10)

以下代码只生成 $A_{20}$ 的每行第一个周期。按行号从大到小生成，使用 $a\star1=a+1$ 和 $a\star(b+1)=(a\star b)\star(a+1)$。在每行的首次零值处结束。程序使用 32 位无符号数，所有下标及表值均在精确范围内。

~~~javascript
const size = 2 ** 20;
const mask = size - 1;
const offset = new Uint32Array(size);
const period = new Uint32Array(size);
const chunks = [];
let used = 0;

function push(value) {
  if ((used & 65535) === 0) chunks.push(new Uint32Array(65536));
  chunks[used >>> 16][used & 65535] = value;
  used++;
}

function entry(a, b) {
  if (a === 0) return b & mask;
  const pos = offset[a] + ((b - 1) & (period[a] - 1));
  return chunks[pos >>> 16][pos & 65535];
}

for (let a = size - 1; a >= 1; a--) {
  offset[a] = used;
  let x = (a + 1) & mask;
  push(x);
  while (x !== 0) {
    x = entry(x, a + 1);
    push(x);
  }
  period[a] = used - offset[a];
}
console.log(entry(3840, 15), entry(3855, 256), entry(3840, 32768));
// 3855 0 524288
~~~
