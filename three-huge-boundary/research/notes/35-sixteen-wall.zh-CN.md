# 公开行取首行时，再多一层左乘仍有障碍

[研究记录目录](../INDEX.md) · [当前结论与未决问题](../README.zh-CN.md) · [Lean 版本](../lean/README.zh-CN.md)

仍在[4-huge 给出的模型](08-four-huge-localization.zh-CN.md)内讨论定位。记 $K=f_1(4),\,H=f_1(15)$。同一行号同时表示表中元素及其下标作用，$j=1,B=2,R=3,U=4$。$\ast$ 是表运算，$\sigma a$ 是首动下标。

## 对两个任意参数的结论

取任意两行 $Z,b$，令

$$
 L=j\ast Z,\qquad G=L\ast b .
$$

则

$$
 \boxed{\sigma b<8,\quad\sigma G=8,\quad G(8)\ge16
        \quad\Longrightarrow\quad G(K)>H.}
$$

这里 $\sigma b<8$ 表示最后的临界点 8 是由 $L$ 从下方搬上来的。若 $L$ 固定 8，取 $Z=0$ 便容许任意 $G$，该分支不能用下述证明处理。

[第 30 篇](30-split-relay.zh-CN.md)的公开行取 $j$ 时，依次有 $0,1,2,4$，中间只能用 $3$，所以 $r=8$。需要 $G(8)\ge j(8)$ 以及 $G(j(8))$ 在目标上限以下。本篇对 $G$ 的跳跃只要求到 16，对后一个输入只要求到 $K$，已经排除了这整类候选。[第 20 篇](20-composition-window.zh-CN.md)直接处理的因子为 $i\ast b$，这里 $L$ 本身可以是极大的行。

## 1. 在第 15 格和第 16 格之间越过全部余量

令 $E=j\ast R,\ D=j\ast U$。先证

$$
 D(8)=K,\quad D(15)<j(5),\quad D(16)>H,\quad E(16)>H .
$$

第一式为 $U(3)=4$ 的协变。后三式使用[前面的上确界计算](20-composition-window.zh-CN.md)。记 $\delta_i$ 为临界点，式子里的行号表示模型中真正的序数作用，置

$$
 s=\bar j\delta_1,\quad u=\bar j s,\quad
 v=R s,\quad w=B s,\quad c=j s,\quad d=jc .
$$

已有 $u<\delta_3,\ v<w<c,\ \delta_{15}<jv,\ \delta_{16}<d$。由于 $w=\bar R\delta_2$，

$$
 jw=\bar E\delta_4\le\delta_{16}.
$$

这里 $E$ 与第 14 行在 $\delta_{16}$ 以下同余，而 $14(\delta_4)=\delta_{16}$。故 $\delta_4$ 以下的输入全部落在 $\delta_{16}$ 以前。注意不能把 $\delta_{15}<jv$ 换成 $\delta_{16}<jv$。

由 $R w=j^2s=d$ 和 $Uv=Rc$，得到

$$
 E(\delta_{16})\ge E(jw)=j(Rw)=jd>j(\delta_{15}),\qquad
 D(\delta_{16})\ge D(jv)=j(Rc)\ge jd.
$$

反方向只用一次开区间的余量，

$$
 D(\delta_{15})\le\bar D(jv)=j(\bar U v)
       =j(Ru)<j(R(\delta_3))=j(\delta_5).
$$

两侧均用到了 $jv$，但在低侧取其前方像的上确界，在高侧使用函数值本身。这是 [SixteenWall](../lean/roof/SixteenWall.lean) 的计算。

## 2. 低位分解

下面三种情况都允许 $T$ 取任意高位。表中若 $T\equiv x\bmod 2^t$，则存在 $\sigma C\ge t$ 的 $C$，使

$$
               T\equiv C\ast x\pmod {2^{16}} .
$$

| $t$ | 可用的 $x$ |
|---:|:---|
| 2 | 2 |
| 4 | 3、4、5、6、7、12 |
| 8 | 240 |

实际上，在 $A_{16}$ 中取 $C=(T\bmod 2^{16})-x$，就有 $C\ast x=C+x$。只需检查 $C$ 在相应粒度的所有倍数。[WallCheck](../lean/roof/WallCheck.lean) 在内核中验证了它们，[WallAdd](../lean/roof/WallAdd.lean) 给出投影。

设 $s_0=\sigma b$。则 $L(s_0)=8$。在 $A_{16}$ 中首行周期为 16，穷举 $Z$ 的 16 个余数和 $s_0<8$，得下表。末列同时给出 $L(t-1)$。

| $Z\bmod16$ | $s_0$ | $t=2s_0$ | $L(t-1)$ |
|:--:|--:|--:|--:|
| 7 | 1 | 2 | 8 |
| 3 | 2 | 4 | 12 |
| 5 | 2 | 4 | 10 |
| 6 | 2 | 4 | 9 |
| 4 | 4 | 8 | 11 |

另外 $L(t)\ge K$。取 $i=0,1,2$ 中使 $j(i)=s_0$ 的数，则 $j(i+1)=t$。由 $j(Zi)=8$ 得 $Zi=3$，从而 $Z(i+1)\ge4$，再协变即可。

在每一行都有 $L(16)>H$，并且余数为 7 时 $L(4)>H$。理由如下。

- 余数 $x$ 为 3 或 4 时，用上表的低位分解写 $Z\equiv C\ast x\bmod2^{16}$，则 $L$ 与 $(j\ast C)\ast(j\ast x)$ 同余到 $j(16)>H$。$j\ast C$ 的首动点至少为 $K$，固定 16，故原读数 $(j\ast x)(16)>H$ 不会变小。
- 余数为 5、6 或 7 时，$x(2)\ge16$，且 $C$ 固定 2，故 $Z(2)\ge16$。所以 $L(4)=j(Z(2))\ge j(16)$。

证明细节见 [WallShape](../lean/roof/WallShape.lean)、[WallHigh](../lean/fine/WallHigh.lean) 和 [WallStep](../lean/fine/WallStep.lean)。

## 3. 处理最后一个右参数

反设 $G(K)\le H$。由 $8<K$ 及 $G(8)=L(b(s_0))\ge16$，知 $b(s_0)$ 未饱和且至少为 $t$。

若 $L(t)=K$，则 $G(K)=L(b(t))$。$s_0=1$ 时低表给出 $b(2)\ge4$，其余情形 $b(4)\ge16$ 或 $b(8)\ge16$，见[对齐分类](17-aligned-rows.zh-CN.md)。与上节的高侧估计矛盾。

若 $L(t)>K$，由首动点的第一段连续 1 有

$$
 b\equiv 2^t-2^{s_0}\pmod {2^t}.
$$

这个右端依次为 $2,12,240$，在 $A_{16}$ 分别就是 $j\ast1,j\ast2,j\ast4$。再次应用低位分解，得 $\sigma C'\ge t$ 且 $b\equiv C'\ast(j\ast2^i)\pmod {2^{16}}$。于是

$$
 G\equiv (L\ast C')\ast\big(j\ast(Z\ast2^i)\big)\pmod{2^{L(16)}} .
$$

内层 $j\ast(Z\ast2^i)$ 的首动点为 8，故它在 $K$ 处的读数已大于 $H$，这是[第 19 篇](19-rows-6-32.zh-CN.md)的结论。外层 $L\ast C'$ 的首动点至少为 $L(t)>K$，所以读数只会更大或相同。又 $L(16)>H$，同余足以反驳 $G(K)\le H$。

上述主结论见 [twiceObstruct](../lean/fine/WallMain.lean)。Lean 4.33.1 已编译通过 315 个模块的依赖闭包，主定理的依赖检查只列出 propext、Classical.choice、Quot.sound。本篇没有排除无法按要求分解的 $G$，也没有由此证明 3-huge 能推出 $q(16)$ 存在。
