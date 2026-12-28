# 第八个位移处的上确界与任意候选的必要条件

[研究记录目录](../INDEX.md) · [当前结论与未决问题](../README.zh-CN.md) · [Lean 版本](../lean/README.zh-CN.md)

本篇沿用[第 43 篇](43-five-barrier.zh-CN.md)从 4-huge 取得的图。以下所有不等式均在同一张有限表中，证明使用图上的序数作用。$a(t)$ 表示行在下标 $t$ 上的作用，$\delta_t$ 表示实际临界点。当参数是序数时 $a$ 表示相应的序数作用。记 $j=1,\ K=j(4),\ L=j(5),\ H=j(7)$。在这些记号里 $H+1=q(8)$。

## 两个结论

1. 若 $\sigma z=3$，$a=j\ast z$，则在 $A_{j(16)}$ 中

$$
 a\ast i=a+i \qquad (1\le i\le240).
$$

对 $1\le i<240$ 还有 $(a+i)(8)\ge j(16)$。因此在 $q(8)$ 的表中，任何这样的平移行都不能作为[第 47 篇](47-normalize.zh-CN.md)的 $U$。加法可按模读。对 $z=8$，位置 240 恰好例外，$(a+240)(8)=L$，见下文。
2. 设 $\sigma U=5,\ D=U(5)>K$ 且 $U(8)$ 未饱和。令

$$
 X=U+16,\qquad B=U+30,\qquad Z=U+31.
$$

则

$$
\begin{aligned}
 \sigma X&=4,& X(4)&=D,&\quad X(k)&< U(8)\quad(k+1<D),\\
 \sigma B&=1,& B(1)&=D,& B(D)&=X(16),\\
 Z(0)&=D,& Z(D)&=X(8)& &<X(16)<U(8).
\end{aligned}
$$

这组必要条件不要求 $U$ 有任何乘法分解。在第 47 篇的候选中还有 $U(8)<U(K)\le j(h)$，所以 $X,B,Z$ 都必须容纳在候选截止处。同时 $X$ 不能在高度 $H+1$ 与 $1\ast12$ 同余，因为

$$
                    (1\ast12)(16)>H.
$$

## 1. 第 15 个位置与前 239 个位置

置 $s=\bar j\delta_1,\ R=3,\ v=R(s),\ w=2(s)$，横线表示严格下方的像的上确界。已知

$$
 \delta_{15}<jv<jw\le\delta_{16},\qquad
 14(s)<\delta_8,\qquad 15(14(s))=14(js)=jv.
$$

首动下标为 3 的任意 $z$ 均满足 $z(v)\ge\delta_{16}$，见第 43 篇。因而 $\sigma a=8$ 且

$$
                   a(jv)=j(zv)\ge j(\delta_{16}).
$$

先证对每个 $1\le i<240$，存在 $x<\delta_8$ 使 $i(x)\ge jv$。

- $i=15$ 用 $x=14(s)$，取等号。
- $i$ 不是 16 的倍数且不等于 15 时，$A_{16}$ 的第 16 列直接给 $i(4)\ge16$。
- $i=16n,\ 1\le n\le14$ 时，$i\equiv_{16}15\ast n$。由[第 19 篇](19-rows-6-32.zh-CN.md)的 earlyLarge 取 $y<\delta_4$ 使 $n(y)\ge\delta_8$。则 $x=15(y)<\delta_8$，$(15\ast n)(x)\ge15(\delta_8)=\delta_{16}$，同余足以给出 $i(x)\ge\delta_{16}$。

因此对**任意**首动下标为 8 的 $a$，

$$
            \delta_{(a\ast i)(8)}\ \ge\ a(jv)\qquad(1\le i<240).
$$

事实上 $a$ 固定刚才的 $x$，只须应用一次左分配。若在某高度 $r$ 内所有这些行在 8 的读数都饱和，则从 $a\ast1=a+1$ 开始，在 $1\le i<240$ 时依次有

$$
             a\ast(i+1)=(a\ast i)\ast(a+1)=(a\ast i)\ast1=(a\ast i)+1 .
$$

第二个等号因为 $a$ 的低 8 位全零。在 $a=j\ast z$ 情形可以取 $r=j(16)$。一般情形得到

$$
            \delta_{(a+i)(8)}\ge a(jv)\qquad(1\le i<240).
$$

反设有一处严格小于，在该处读数加一的高度重复同一归纳即得矛盾。

## 2. 从上确界回到 $U+16$

有

$$
 \overline{240}\,\delta_8=jv .
$$

因为 $240\equiv_{16}15\ast15$，

$$
 \overline{15}\,\delta_4=14(s),\qquad
 \overline{15\ast15}\,\delta_8=15(14(s))=jv<\delta_{16}.
$$

故对首动下标为 8 且 $a(jv)$ 未饱和的 $a$，

$$
 \overline{a\ast240}\,\delta_{a(8)}=a(jv).
$$

取 $k+1<a(8)$，得 $(a\ast240)(\delta_k)<a(jv)$。在此读数加一的高度，上一节的平移归纳仍成立，遂得

$$
                (a+240)(k)<(a+i)(8)\qquad(1\le i<240).
$$

令 $a=U-224$。由首动点后的连续 1 块，$\sigma a=8,\ a(8)=D$。取 $i=224$ 即得 $X$ 的断言，$\sigma X=4,\ X(4)=D$ 也由同一个连续 1 块得出。

## 3. 后面的 14 格

把第 19 篇的 earlyLarge 限制到 $1\le i\le13$，其证明实际给出存在 $x<\delta_4$ 使 $i(x)\ge\delta_{16}$。所以 $(X\ast i)(4)>X(16)$，严格性用 $X(16)$ 未饱和及 $X$ 固定 $x$。再作平移归纳，到 $X(16)+1$ 的高度都有 $X\ast14=X+14=B$。因 $14(1,2,4)=(4,8,16)$，所以 $B(1,2,D)=(D,X(8),X(16))$。由 $Z=B\ast1$ 得出 $Z$ 的两个读数。

## 4. 首行的两个特例

$T=1\ast8$ 时，由低表 $1\ast4\equiv_{16}240$、$8\ast4\equiv_{16}12$，得

$$
 T+240\equiv_{j(16)} T\ast240\equiv_{j(16)}j\ast12.
$$

因此 $(T+240)(8)=j(12(3))=L$。再记 $E=j\ast2=2\ast2$。有 $E(w)=2(w)$，且

$$
       2(w)>2(v)=(2\ast3)(w)>(2\ast3)(\delta_3)=\delta_7
$$

（若上值饱和，只需保留严格大于 $\delta_7$）。由 $E\equiv_{16}12$ 得 $12(w)>\delta_7$。从 $jw\le\delta_{16}$ 得 $(j\ast12)(16)>H$。于是后 14 格的平移也可在 $H+1$ 的高度使用。用 $1\ast3\equiv_8 14$、$12\ast3\equiv_8 15$ 和 $j(8)>H$，给出

$$
       (1\ast8)+254\equiv_{H+1} (1\ast12)\ast14\equiv_{H+1}1\ast15.
$$

最后一步只将小表等式提升到 $j(8)$。实际 $12\ast3\equiv_{16}65295$，不能在这一步直接提升至 $j(16)$。

## 范围

Lean 文件 [TileHigh](../lean/roof/TileHigh.lean)、[TileSmall](../lean/roof/TileSmall.lean)、[TileConsecutive](../lean/roof/TileConsecutive.lean)、[TileCut](../lean/roof/TileCut.lean)、[TileOpening](../lean/roof/TileOpening.lean)、[TileBraid](../lean/roof/TileBraid.lean) 对应高侧不等式、小表、普通平移、上确界和任意 $U$ 的必要条件。第 4 节的两条首行加法同余在这里是纸面推导。仍未判定 $q(6),q(7),q(8)$ 之中哪一项可以用 3-huge 短证。
