# 用 4-huge 把第 7 行的六边图定位在 q(16) 与 q(17) 之间

[研究记录目录](../INDEX.md) · [当前结论与未决问题](../README.zh-CN.md) · [Lean 版本](../lean/README.zh-CN.md)

这是[04](04-six-edges-q17.zh-CN.md)的弱假设版本，纸面推导。$H(r)$ 取 ZFC 下常用的 $r$-huge 测度定义。写 $J_i(t)=v_m(i\ast2^t)$，$v_m(0)=m$。本文在某一张有限表中证明

$$
 J_1(15)<J_7^3(J_7(2))<J_7^3(J_8(6))<J_1(16)<m.
 \tag{A}
$$

幂表示复合。由此在 $\mathrm{ZFC}+H(4)$ 中有

$$
 q(16)<1+J_7^3(J_7(2))<1+J_7^3(J_8(6))<q(17).
$$

这里 $q(t)$ 是首行周期首次达到 $2^t$ 的阶数。该结论给出这条特定构造的准确位置。它没有给出 $H(3)$ 证明 $q(16)$ 存在的办法。

## 1. 截断模型

沿用[短定义域成员迹](../background/55-short-traces.zh-CN.md)以及[从超幂得到短实现](../background/56-three-huge-Sigma.zh-CN.md)的构造，后者的高度统一提高一个临界像。令 $j$ 为 $H(4)$ 的集合超幂，$\kappa_0,\ldots,\kappa_4$ 为真实宇宙的临界列，$\kappa_5=j(\kappa_4)$ 只用作目标内部的高度。取

$$
 \lambda=\kappa_4,\quad N=V_{\kappa_5}^M,\qquad
 \sup_{\xi<\kappa_3}j\xi<\beta<\alpha<\lambda,
 \qquad V_\beta,V_\alpha\prec V_\lambda,\quad
 \mathrm{cf}(\beta)=\mathrm{cf}(\alpha)=\omega_1 .
$$

$\lambda$ 正则保证有余量。$M$ 对 $\lambda$ 长序列的封闭性给出 $j|V_\alpha\in N$，而 $V_\lambda\prec N$ 由 $V_{\kappa_0}\prec V_{\kappa_1}$ 的有限次转移得到。置 $\Gamma=j\beta>\lambda$，$D=V_\Gamma^N=j(V_\beta)$，$P_0=j(V_\alpha)$。于是 $(\alpha,j|V_\alpha,P_0)$ 是 $D$ 上的短实现，$D\prec P_0\prec N$。用短迹定理得一张 $A_m$，其实际临界点为 $a_0<\cdots<a_m=\Gamma$。第 $i$ 行在序数上的作用写作 $f_i$，$f_i(a_t)=a_{J_i(t)}$，饱和后恒取 $\Gamma$。将 $f_1$ 仍写作 $j$，在 $\beta$ 以下与原嵌入相同。于是

$$
 a_0=\kappa_0,\quad a_1=\kappa_1,\quad a_2=\kappa_2,\quad
 a_4=\kappa_3,\quad a_K=\lambda,\qquad K=J_1(4)<m.
$$

记 $\bar F(x)=\sup_{\xi<x}F(\xi)$。使用短迹稿 (10)、(12)，即

$$
 (F\ast G)(Fx)=F(Gx),\qquad
 \overline{F\ast G}(Fx)=F(\bar G(x)).
 \tag{1}
$$

第一式只需 $Fx<\Gamma$，若将所有作用均延拓至饱和点则无此前提。第二式要求 $x$ 极限且 $Fx,F(\bar G(x))<\Gamma$。另有

$$
 \overline{F\ast G}(\bar F(x))=\bar F(\bar G(x))
 \tag{2}
$$

在这里使用的未饱和极限输入上成立，它只需对第一式取上确界。模 $2^i$ 同余的行在 $a_i$ 以下有相同成员读数，只要一侧的值严格小于 $a_i$ 即可换行。

## 2. 所需低位事实

记

$$
 B=f_2,\ R=f_3,\ U=f_4,\ V=f_5,\ P=f_6,\ Y=f_7,\qquad A=Y(a_2).
$$

由于 $j(a_4)=\lambda<\Gamma$，首行周期至少 32，故可用[有限表常数引理](../../lean/Q5Bounds/Q5/Lower/AtlasConstants.lean)。其证明只依赖普通表的投影、协变及低位读数。尤其

$$
 f_{11}(a_2)=f_8(a_4)=A,\quad A<P(a_2)<V(a_2)=P(a_3)<V(a_3)=\lambda,
 \qquad (3\ast2)\ast3\equiv 11\pmod {2^{\iota(A)}} .
$$

其中 $\iota(a_t)=t$。这里 $P(a_2)=Y(a_3)$，$V(a_3)=U(a_4)=\lambda$。由 $A_{17}$ 得 $\iota(A)\ge17$，故 $m>17$。本稿的其余小读数及同余均用 [check08.py](../checks/check08.py) 核对，只需 $A_{17}$。

当 $\xi<a_2$，$3\ast2$ 的首动点为 $a_3$，由 (1) 和刚才的同余得

$$
 j^2\xi=B(j\xi)=R(B\xi)=((3\ast2)\ast3)(\xi)=f_{11}(\xi)<A.
 \tag{3}
$$

中间等式可以从右端的严格界往回读。令

$$
 s=\bar j(a_1),\quad s_2=\bar j(a_2),\quad
 u=\bar j(s),\quad v=R(s),\quad w=B(s),\quad d=j^2s .
$$

在 $N$ 中，$a_1<s<a_2,\ a_2<s_2<a_4$。例如 $a_2,a_4$ 正则，上确界所用序列在 $N$ 中。$js<s_2<a_4$，所以 $d<\sup_{\xi<\kappa_3}j\xi<\beta$。又由 (3) 有 $d=f_{11}(s)<A$。

在 $x<\beta$ 时有 $B(x)\le jx$。若 $x<a_0$，双方固定。否则取最小 $\xi\le x$ 使 $j\xi>x$。将生成迹限制到 $\beta$ 以上、$\alpha$ 以下一个极限处。限制中 $\eta<\xi$ 时的输出都不超过 $x$。沿 $j$ 搬运这一断言，在 $j\xi$ 以下每个输入的输出都不超过 $jx<\Gamma$，特别包括 $x$。由短迹乘法的定义，这正是所需的不等式。

## 3. 上界所需的严格性

由 $B$ 在 $a_1$ 以下逐点固定，$R(\xi)=B(j\xi)=j^2\xi$ 对 $\xi<a_1$ 成立，故

$$
 u=\bar R(a_1)<R(a_1)=a_3<v<w=\bar R(a_2)<\bar B(a_2)=js<a_4.
 \tag{4}
$$

其中 $u<a_3$ 用 $a_3$ 在 $N$ 中正则，与[短迹低位稿 §3](../background/89-three-huge-small-points.zh-CN.md)相同。两处 $\bar R(a_2)=B(s)$、$\bar B(a_2)=j(s)$ 用 (1)。

若 $\xi<a_2$，$f_{12}$ 固定 $\xi$，且 $1\ast2\equiv12\pmod {2^{16}}$，所以

$$
 j(B\xi)=(1\ast2)(j\xi)=f_{12}(j\xi)=f_{13}(\xi)<a_{16}.
$$

由 (4) 得

$$
 \bar j(js)=\bar f_{13}(a_2)<f_{13}(a_2)=a_{16}.
 \tag{5}
$$

最后的严格性仍在 $N$ 中用正则性。每个未饱和临界点都由一短实现的首动点给出，因此在 $N$ 中不可达。也可用 $f_{13}(a_2)$ 的正则性转移。另有

$$
 d=f_{11}(s)=\bar f_{12}(a_4)>f_{12}(s_2)=\bar f_{13}(a_4)>a_{16}.
 \tag{6}
$$

两处 (1) 的界分别由 $d<A$ 和 $s_2<a_4$ 保证。现在有 $a_{16}<d<\beta$，故 $ja_{16}<\Gamma$。

由 $R(w)=B(js)=d$ 和 $jw<d$ 得

$$
 U(d)=R(jw)<\bar R(d)=B(\bar j(js))\le j(\bar j(js))<ja_{16}.
 \tag{7}
$$

右端的界先由 (5)、(6) 得到，因此 (1) 在 $F=B,x=js$ 处适用。由 $V(s)=U(js)=\bar P(a_3)>P(a_2)>A>d$ 得

$$
 V(d)<V(U(js))=U(d)<ja_{16}.
 \tag{8}
$$

这里 $U$ 固定 $s$，且 $V(s)<V(a_2)<\lambda$。

因为 $u$ 的共尾性为 $a_1<a_2$，$U$ 在 $u$ 连续。这个共尾性判断在 $N$ 中用 (4) 的第一式即可。由 (2)、(1) 和 $B\le j$，

$$
 U(u)=\bar U(\bar R(a_1))=\bar R(s)\le v<js,
 \quad R(v)<\bar R(w)=B(u)\le j(u),
 \quad B(w)<\bar B(js)=j(u)<j(v).
$$

这些上确界转移的严格界都来自 $u<a_3<a_4<\beta$ 和 $w<js$。逐项协变得到

$$
 V(js)>U(ju)>R(jv)>j^2w.
 \tag{9}
$$

确实，向左每一步分别使用 $U(u)<js$、$R(v)<ju$ 和 $B(w)<jv$。最右侧有 $R(Bw)=B(jw)=j^2w$。整串由 (8) 的上界保证未饱和。又 $jw>ja_3=a_8$，故

$$
 P(ja_8)<P(j^2w)<P(V(js))=V(d)<ja_{16}.
 \tag{10}
$$

## 4. 读出两端

用[短迹低位稿 §4](../background/89-three-huge-small-points.zh-CN.md)的链，逐次由 (1) 得

$$
 f_8(s_2)=\bar f_9(a_2)>f_9(s)
 =\bar f_{10}(a_2)>f_{10}(s)=\bar f_{11}(a_2)>d>a_{16}.
$$

第一个上界是 $f_8(a_4)=A$，后面的严格界逐次继承。由 (1)、$Y(a_1)=a_4$ 和 $s=\bar j(a_1)$ 得 $Y(s)=\bar f_8(a_4)>a_{16}$。在 $s$ 处再次使用 (1)，有 $Y(u)=\bar f_8(Y(s))$。这两次的未饱和界由 $s<a_2$、$u<a_3$ 和 $Y(a_3)=P(a_2)<\lambda$ 保证。于是

$$
 A=f_8(a_4)<f_8(a_6)<\bar f_8(Y(s))
 =Y(u)<\bar Y(a_3)=P(s).
$$

最后一步用 $P(a_1)=a_3$ 和 $P(s)<P(a_3)<\lambda$。再用 (1)，$Y(f_8(a_6))<\bar Y(P(s))=P(u)<P(a_3)$。继续两次协变，结合 (10) 得

$$
 Y^3(A)<Y^3(f_8(a_6))<P(ja_8)<ja_{16}.
$$

最后证明严格下界。由 $1\ast3\equiv14\bmod 2^{16}$，$f_{14}(a_4)=a_{16}$，故

$$
 jw=\overline{j\ast R}(a_4)=\bar f_{14}(a_4)> f_{14}(js)>f_{14}(w)
 =\overline{f_{14}\ast R}(a_8)>a_{15}.
$$

第一个上确界转移已有 $jw<d<\Gamma$。第二个用 $f_{14}(a_2)=a_8$ 及 $w<a_4$。最后一步只需 $14\ast3\equiv255\bmod 2^{16}$ 和 $f_{255}(a_7)=a_{15}$，在 $a_7$ 与 $a_8$ 间取一个更大的输入即可。无需检查 $A_{20}$。由 (9)，

$$
 Y^3(A)>Y^3(P(a_1))=P(ja_4)=V(a_8)>V(js)>j^2w>ja_{15}.
$$

这证明 (A)。所有等式中的序数点均在一份高度为 $\Gamma$ 的短迹模型中读取，特别没有把截断后的第二个饱和值当成较大的数。转回普通表时只保留下标和有限比较。
