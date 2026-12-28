# 六边图的这条构造在第 16 与第 17 个首行阈值之间

[研究记录目录](../INDEX.md) · [当前结论与未决问题](../README.zh-CN.md) · [Lean 版本](../lean/README.zh-CN.md)

使用 [03 的符号和六边图](03-third-diagram.zh-CN.md)，以下只处理上端所需的临界点比较。背景暂取通常的 I3。记 $a_i$ 为从零开始编号的生成临界点，$j=J_1$，$J_{r+1}=J_r(j)$。记 $\iota(a_i)=i$，$q(k)=1+\iota(ja_{k-1})$。定义

$$
Y=J_7,\quad A=a_{256}=Y(a_2),\quad
\nu=Y^3(A),\quad B=Y^3(J_8(a_6)).
$$

此处的幂表示普通复合。则

$$
\boxed{ja_{15}<\nu<B<ja_{16}.}
$$

所以在 $q(16)<m=1+\iota(B)<q(17)$ 的表中已能完成原构造。该构造本身无法只使用 $q(16)$ 阶的表，因为连它的内部门槛 $\nu$ 也超过 $ja_{15}$。这个结论对其他构造不作限制。

## 决定上界的低位等式

记 $\bar e(\xi)=\sup_{\eta<\xi}e(\eta)$，这里用到的 $\xi$ 均为极限。沿用

$$
s=\bar j(a_1),\quad s_2=\bar j(a_2),\quad
u=\bar j(s),\quad v=J_3(s),\quad w=J_2(s),\quad d=j^2s.
$$

先证

$$
\bar j(js)=\bar J_{13}(a_2)<a_{16}.
$$

因 $js=\bar J_2(a_2)$，左端为 $\overline{j\circ J_2}(a_2)$。限制到 $a_{16}$ 时，$j\circ J_2$ 是第 13 行。这可直接从 $A_{16}$ 的 $1\ast3=14$ 得出。具体地，将 $e\circ f$ 改写为 $e(f)\circ e$，并对两项取有限表余数。若两个余数非零，新的左项严格增加或为零，故最终左项为零。零类在这个高度以下等同恒等映射。每步均保持 $(e\circ f)(j)$ 的余数，终点的右项 $b$ 满足 $b\ast1=14$，故为 13。这里用的是 Laver 限制的同余性及有限商，参见 [Dougherty–Jech 第 2、5 节](https://arxiv.org/pdf/math/9209202)。因为 $J_{13}(a_2)=a_{16}$，输入小于 $a_2$ 时读数均严格小于 $a_{16}$，从而两个上确界相同。最后的严格性来自 $a_{16}$ 的正则性和 $a_2<a_{16}$。

注意 $J_3(w)=J_3(J_2s)=J_2(js)=d$，而 $w<js$。于是

$$
J_4(d)=J_3(jw)<\bar J_3(d)
=\bar J_3(J_2(js))=J_2(\bar j(js))\le j(\bar j(js))<ja_{16}.
$$

这里 $J_2(x)\le jx$ 沿用 [03 第 1 节的引用](03-third-diagram.zh-CN.md)。用同节已证的不等式

$$
B<J_6(ja_8)<J_5(d)<J_4(d)
$$

即得上界。注意 $J_4(d)$ 的新估计用的是 $\bar j(js)$，不能把 $d$ 本身误作小于 $a_{16}$。

## 下界

由 $J_6(a_1)=a_3<A$，$J_5(a_3)=ja_4$，$ja_3=a_8$ 得

$$
\nu>Y^3(J_6(a_1))=J_6(ja_4)=J_5(a_8)>J_5(js)>j^2w.
$$

最后一步见 [03 第 1 节](03-third-diagram.zh-CN.md)。又 $J_8(a_4)=A<J_8(a_6)$，所以 $\nu<B$。

为完整起见，$jw>a_{15}$ 的论证如下。由 $w=\bar J_3(a_2)$ 和 $j(J_3)\equiv_{a_{16}}J_{14}$ 得

$$
jw=\bar J_{14}(a_4)>J_{14}(s_2)=\bar J_{15}(a_8).
$$

前一个等式还使用 $J_{14}(a_4)=a_{16}$，后一个用 $J_{14}(a_2)=a_8$。令 $C=J_{3840}$，则 $\operatorname{crit}C=a_8$。在 $A_{20}$ 逐项有

$$
3840\ast15=3855,\quad 3855\ast256=0,\quad 3840\ast32768=524288.
$$

从而 $C(J_{15})(a_8)\ge a_{20}>a_{19}=C(a_{15})$。由 [Dougherty–Jech 引理 6.6](https://arxiv.org/pdf/math/9209202#page=22)，$\bar J_{15}(a_8)>a_{15}$。于是 $j^2w>ja_{15}$。

[有限表检查脚本](../checks/check17.py) 核验这里的低位输入。$J_{13}(a_2)=a_{16}$ 和 $J_{14}(a_4)=a_{16}$ 在 $A_{17}$ 检查，保证没有把截断零当作精确值。所用上确界与同余也可对照 [Dougherty I 的计算](https://arxiv.org/pdf/math/9205202#page=21) 与[先前的三重复合推导](../background/q17-5-threefold-input-20261202.zh-CN.md)。
