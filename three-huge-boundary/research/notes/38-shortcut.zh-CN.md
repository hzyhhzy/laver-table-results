# 把反射论证里的“恰好命中”换成“从上面覆盖”

[研究记录目录](../INDEX.md) · [当前结论与未决问题](../README.zh-CN.md) · [Lean 版本](../lean/README.zh-CN.md)

这篇处理从公开图取得两组交错高度的步骤。下面的纯序引理已用 Lean 检查，见 [ShortCut.lean](../lean/fine/ShortCut.lean)。尚未把它换入带成本的集合论推导，也没有借此得到新的首行阈值。

## 图上需要什么

把定义了图作用的高度称为在域内。用 $Jx$ 表示像，用“好高度”表示 [dcStage](../../lean/Hub/GraphCertificate.lean) 一类在图下保持的序数。假定域向下封闭，$J$ 在域内严格递增，并有两条性质。

- 如果 $x,y$ 在域内，且 $Jx,Jy$ 之间存在好高度，那么 $x,y$ 之间也有好高度。这是对存在式 [boundedStage](../../lean/Hub/GraphCertificate.lean) 的逆向搬运。
- 如果 $x$ 在域内且有比 $x$ 更大的好高度，那么域内就有比 $x$ 更大的好高度。这是 [stageAbove 的反射](../lean/fine/Hub/ForcingGraphGapReflect.lean)。

设 $p$ 是好高度，且

$$
 p<b=Jp<q=Jb<v=Jq<t=Jv.
$$

假定 $v$ 在域内，域内所有好高度都严格小于 $t$。在一个全序中，只要域内外的好高度可以比较且域向下封闭，就有最后会用到的蕴涵

$$
 z\text{ 在域内且好},\quad y\text{ 好}\quad\Longrightarrow\quad
 z<y\ \text{或}\ y\text{ 在域内}.
$$

Lean 把这个蕴涵直接列作假设，因而可用于两种高度的比较已经单独证明的情形。

## 取交错点

**结论。** 可以找到域内的好高度 $u,a$，满足

$$
             q<u<v<a<Ju<Ja.
$$

此外还能找到 $d$ 使 $p<d<b<Jd<q<J^2d<v$，其中出现的高度都好，$d,Jd$ 都在域内。

**证明。** 因 $t$ 好且高于 $v$，反射得域内好高度 $z>v$。有 $Jq=v<z<t=Jv$，逆向搬运可得好高度 $q<x<v$。它在域内，故 $y=Jx$ 好，且 $v<y<t$。

1. 若 $z<y$，取 $a=z,u=x$。
2. 否则 $y$ 在域内。现在从 $y<t$ 再反射一次，得域内好高度 $c>y$。由于 $Jx<c<t$，再逆向搬运一次得好高度 $x<u<v$。取 $a=y$。

两种情形都有 $u<v<a<Ju$，因而 $Ju<Ja$。最后，从 $q<u<v$ 经 $b\mapsto q,\ q\mapsto v$ 逆推一次，再经 $p\mapsto b,\ b\mapsto q$ 逆推一次，即得到 $d$。证毕。

## 对 3-huge 位置的意义

[原来的取点步骤](../lean/fine/Q5Bounds/Q5/Lower/Frontend/ForcingGraphGapChain.lean)要用域界 $r=Jw$，其中 $q<w<v$。引理揭示只要能对好高度建立

$$
                         v<r\le Jv,
$$

即域内含 $v$ 而所有域内好高度都在 $Jv$ 以下，就够了。新取法容许 $a$ 直接等于第一次反射得到的高度，最终的 [Premise.arrows](../../lean/Hub/GraphNameSet.lean) 只要求 $a$ 有像，并不要求 $a$ 自己是像。

具体取有限表的首行 $j$ 时，$(p,b,q,v)=(0,1,2,4)$。过去 $w$ 只能取 3，域界为 8。现在可以先测试 $r=5$，对应 $D=j(5)$。这里 $v,r$ 是外部支持下标，它们不直接等于内部集合模型中的序数。还须把内部“域内的高度低于 $Jv$”从支持界推出，并接通上述比较、推导计价和图的辅助行。只降低域界并未完成这些工作。
