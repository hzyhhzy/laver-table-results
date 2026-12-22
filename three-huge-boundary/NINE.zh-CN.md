# 从首行周期 512 取得 3-huge 短证明障碍所需的有限图 · [English](NINE.md)

设 $q(k)$ 是普通二进制 Laver 表首行周期首次达到 $2^k$ 的阶数。以下三个层次分开陈述。

1. **有限表。** 若某张表首行周期至少为 512，就能在严格低于 $q(9)$ 的阶数 $d$ 取得解释器所需的全部有限图。证明不用 4-huge，也不用取上确界的无穷模型。
2. **见证界。** 令 $T_3$ 为 ZFC 加存在一个 3-huge 基数。对纯成员语言的 Hilbert 推导，树形预算取 $L_t=f_{\varepsilon_0}(120)$，允许引用先前行的预算取 $L_l=f_{\varepsilon_0}(119)>2\uparrow\uparrow10$。令 $W_t,W_l$ 为相应预算内能证明的规定形式有界矩阵存在句的最小自然数见证的最大值，空集时取 0。应用文末的见证提取，得到

   $$
   \max(W_t,W_l)<d<q(9).
   $$

3. **短证明。** 假定上述有限事件发生，或者假定背景宇宙中存在 3-huge 基数。对每个 $k\ge9$，陈述“有一张有限表首行周期至少为 $2^k$”的指定存在句均没有这两种预算内的 $T_3$ 证明。在第二个前提下，假想证明本身经可靠性给出足够大的有限表，所以无需另外预设 $q(9)$ 存在。

第 3 条是证明长度结论。它允许更长的证明，也没有判定 $q(6),q(7),q(8)$。

## 1. 下标和同余

用 $A_m$ 表示大小为 $2^m$ 的表，元素用从 0 开始的余数表示。$*$ 为表乘法，$a\circ b=a*(b+1)-1$ 的加减按模 $2^m$ 理解。用行号兼作下标作用的名字

$$
 a(x)=v_m(a*2^x),\qquad \sigma a=v_m(a),\qquad v_m(0)=m.
$$

这里 $v_m$ 对非零元素取二进赋值。作用保序并在输出未饱和的范围内严格递增，固定所有 $x<\sigma a$。以下用到

$$
 (a*b)(a(x))=a(b(x)),\quad \sigma(a*b)=a(\sigma b),\quad
 (a\circ b)(x)=a(b(x)).
$$

写 $a\equiv_t b$ 表示模 $2^{\min(t,m)}$ 同余。同余允许对乘积作替换，并且

$$
 a*b\equiv_{\sigma a} b,\qquad b\equiv_t c\ \Longrightarrow\
 a*b\equiv_{a(t)}a*c .
$$

只有一边读数**严格低于**同余高度，才据此把等式搬到另一边。这些规则见 [Actions](lean/Q5Bounds/Tables/Actions.lean) 及 [AtlasBase](lean/Q5Bounds/Q5/Lower/AtlasBase.lean)。

从首行周期至少 512 的 $A_m$ 出发。置

$$
 j=1,\quad K=j(4),\quad Y=7,\quad \mu=Y(2).
$$

有 $j(8)<m$ 且 $q(9)=j(8)+1$。小表 $A_{17}$ 的首行周期整除 16，故 $m>17$。全篇只用 $\mu\ge17$，无需计算 $\mu$。由 [paylow](lean/PurePivot.lean) 和应用等式得

$$
 6(4)<K,\qquad Y(3)=6(2),\qquad Y(6(2))=6(4).
$$

所以 $\mu<6(2)$ 且 $Y(\mu+1)\le6(4)<K$。

## 2. 用有限表把第一跳推过 j(5)

令

$$
 S=3*2,\quad P=S*3,\quad C=P*1,\quad Q=P*3,\quad h=P(3).
$$

[Hinge](lean/Hinge.lean)、[HingeRows](lean/HingeRows.lean) 和 [FiveMoves](lean/FiveMoves.lean) 从低位和应用等式给出

$$
\begin{aligned}
 (S(3),S(4),S(5))&=(4,K,j(8)),\\
 (P(0),P(1),P(2),P(4))&=(2,4,K,j(8)),\\
 (C(3),C(4),C(K))&=(5,K,j(8)),\\
 (Q(2),Q(4))&=(K,h).
\end{aligned}
$$

特别地 $h<j(8)$。因 $\sigma S=3$，有 $S*b\equiv_3 b$。沿 $P$ 左乘，利用左自分配律得

$$
 P*b\equiv_h S*(3*b)=3*(2*b)=2*(1*b)=1*(1*b).
$$

由 $2(2)=4$ 知 $(Q*2)(K)=h$。由 $8<K$ 知 $(Q*2)(8)<h$。小表给 $1*3\equiv_{16}14$，沿 $j$ 左乘后同余高度至少为 $h$。于是

$$
 Q*2\equiv_h(1*14)*2=1*15.
$$

因 $j(3)=8,\ 15(3)=7$，严格小于 $h$ 的读数恰为 $j(7)$。所以

$$
 j(7)<P(3)<j(8).
$$

取 $b=1$ 得 $C\equiv_h 1*2$。又 $(1*2)(8)=j(2(3))=j(6)<h$，故

$$
 j(5)<j(6)=C(8)\le C(\mu)=:D .
$$

这是 [PureFive](lean/PureFive.lean) 的关键。有限构造只需要 $j(5)\le D$。

## 3. 两次跳跃和网格余量

取

$$
 X=8*8,\quad G=(C\circ X)*8,\qquad M=C\circ Y\circ11 .
$$

第八行将 $3,4,\mu$ 送至 $4,\mu,Y(4)$，$X$ 固定 3 且把 $4,\mu$ 送到 $\mu,Y(4)$。用 $11(0,1,2)=(2,4,\mu)$ 这种缩写，逐项读出

$$
\begin{aligned}
 \sigma G&=5,\qquad G(5)=M(0)=D,\\
 G(D)&=M(1)=C(Y(4)),\qquad M(2)=C(Y(\mu))=:\nu .
\end{aligned}
$$

定义

$$
 B=(C\circ Y)*(2^\mu-1),\qquad d=B(K)+1.
$$

$2^\mu-1$ 把 $0,1$ 送至 $\mu,\mu+1$，而 $C\circ Y$ 把 $0,1$ 送至 $5,K$。因此

$$
 \sigma B=5,\quad B(5)=\nu\ge K,\quad
 B(K)=C(Y(\mu+1))<C(K)=j(8).
$$

不等式来自第 1 节，故 $d<q(9)$。

## 4. 如何绕开第九行在 5 的未知读数

需要一行 $R$ 满足

$$
 R(0)=1,\quad R(1)=2,\quad \nu<R(2),\quad R(9(3))<d.
$$

直接取 $B*9$ 会在估计中遇到 $9(5)$。下面先把第九行左乘一次。[NineTilt](lean/NineTilt.lean) 给出了完整的有限推导。

先证 $8(5)<Y(3)$。置 $L=Y*3$，则 $L(3)=\mu,\ L(4)=Y(3)$。由 $4(3)=4$ 得

$$
 (L*4)(4)<(L*4)(\mu)=Y(3).
$$

小表同余 $3\equiv_3 j\circ j$ 沿 $Y$ 左乘给出 $L\equiv_{Y(3)}8\circ8$。故上式左端等于 $((8\circ8)*4)(4)$。分解为 $8*(8*4)$ 后，用 $8*4\equiv_{17}12,\ 12(3)=5,\ 8(3)=4$ 读出该值是 $8(5)$。

现在取

$$
 H=Y*(8*3),\qquad Z=H*9,\qquad R=B*Z.
$$

有 $\sigma H=3,\ H(3)=\mu,\ H(Y(4))=Y(8(5))\le Y(Y(3))=6(4)<K$。又

$$
 9(0,1,2)=(1,2,\mu),\qquad 9(3)\le9(4)=8(8)\le8(\mu)=Y(4)<K .
$$

所以 $Z(0,1)=(1,2),\ Z(2)=H(\mu)>5$，并且

$$
 Z(5)\le Z(\mu)=H(9(3))\le H(Y(4))<K .
$$

由于 $B$ 固定 0 到 4，$R(0,1)=(1,2)$，且

$$
 \nu=B(5)<B(Z(2))=R(2),\qquad
 R(9(3))\le R(B(5))=B(Z(5))\le B(K)<d .
$$

严格比较 $B(5)<B(Z(2))$ 时，右端至多 $B(K)<m$。整个构造见 [pureBudget](lean/PureNine.lean)。

## 5. 取小表，放宽公开图的域界

上述读数均可投影到 $A_d$。先留住 $j(5)\le D$，取 $a=2^D-2^{j(5)}$，令 $J=a*j$。若两者相等便直接用 $j$。得到

$$
 \sigma J=0,\quad J(0,1,2,3)=(1,2,4,8),\quad J(5)=G(5)=D.
$$

现在使用 [gridFlexible](lean/Flexible.lean)，初始点为

$$
 (p,b,q,w,v,r)=(0,1,2,3,4,5).
$$

网格用 [NinePay](lean/NinePay.lean) 的 $k=1$ 情形。种子的末点不超过 $9(3)$，用第 4 节的 $R$ 可使所有点落在 $d$ 以下。[pureNine](lean/PureNine.lean) 把这一结论写成对所有规定宽度、长度和分点的量化命题。

关键是把旧条件 $r=J(w)$ 放宽成 $r\le J(w)$。现在 $5<8$，旧条件不成立。在 [GraphBundle](lean/Q5Bounds/Q5/Lower/GraphBundle.lean) 中，若图把 $w$ 送至 $y$，则低于域界的对象都低于 $y$。到集合解释中，得到域界由 $y$ 覆盖。以下是取交错点的实质步骤，详见 [ForcingGraphGapChain](lean/Q5Bounds/Q5/Lower/Frontend/ForcingGraphGapChain.lean)。

由反射，先在域内取好高度 $z>v$。因 $Jq=v<z<Jv$，逆向搬运得域内好高度 $q<x<v$。考察 $y=Jx$。

- 若 $z<y$，取 $u=x,\ a=z$。
- 否则由可比性和域向下封闭，$y$ 在域内。从 $y<Jv$ 反射得域内好高度 $y<c<Jv$，再逆向搬运得到 $x<u<v$。取 $a=y$。

两种情形均有 $q<u<v<a<Ju<Ja$。这给出后续测度构造所需的交错高度。这里的好高度指图解释中的相应集合论阶段，不把有限表的整数下标当作实际集合论序数。

## 6. 从图到证明长度

[提取定理](lean/Q5Bounds/Q5/Lower.lean) 的输入是任意已具备上述有限图的阶数。其输出对每个规定形式的有界矩阵和每个预算内的证明给出一个小于 $d$ 的见证。行共享情形用 [covers](lean/CertMembershipResult.lean) 转换预算。因 $d>0$，把最小见证组成的集合添上 0 就有最大值，仍小于 $d$。

[解释和短证明推论](lean/NineCert.lean) 对每个 $k>0$ 给出纯成员语言的句子及真值等价。任一编码见证 $n$ 都包含某个 $i\le n$ 满足 $2^k\le\pi_i(1)$。对 $k\ge9$，这样的 $i$ 必满足 $q(9)\le i$。若有预算内证明，提取给 $i\le n<d<q(9)$，矛盾。这一步不要求 $q(k)$ 本身是编码见证。若用背景中的 3-huge 假设，则先对给定的假想证明使用可靠性，再应用完全相同的有限推导。

形式化入口为 [FinalNine](lean/FinalNine.lean)。其中分别列出了有限事件版本、3-huge 版本、全体 $k\ge9$ 的版本和最小见证最大值的比较。

## 来源

这份工程沿用 [laver-table-results 的 2-huge 下界](https://github.com/hzyhhzy/laver-table-results/tree/2c2f42a441600f5ccd8becdb496a7688525d76c9/two-huge) 及 [3-huge 上界](https://github.com/hzyhhzy/laver-table-results/tree/87ce95c095c13f36979001b8568db7c0a72a6381/three-huge) 的工作。Hilbert 编码、反射、强迫与有限表方法源于 [Adam P. Goucher 的 q5_bounds](https://github.com/apgoucher/q5_bounds/tree/4997b0cf25f2ae8cf2633c07cab80b379aacd09c)。一阶逻辑基础沿用 [BMS-Well-Ordering-Lean](https://github.com/EgoFakeFantasy/BMS-Well-Ordering-Lean) 分发的 YesMetaZFC 片段，附 [NOTICE](lean/Q5Bounds/Foundation/NOTICE) 与 [LICENSE](lean/Q5Bounds/Foundation/LICENSE)。

[返回概览](README.zh-CN.md) · [核验说明](VERIFICATION.md)
