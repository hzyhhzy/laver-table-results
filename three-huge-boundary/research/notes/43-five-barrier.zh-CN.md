# 为什么域界改成 5 后仍难以降到 q(8)

[研究记录目录](../INDEX.md) · [当前结论与未决问题](../README.zh-CN.md) · [Lean 版本](../lean/README.zh-CN.md)

沿用[第 40 篇](40-pure-nine.zh-CN.md)的记号。$A_m$ 为普通二进制 Laver 表，$\ast$ 是表乘法，行号也表示它在下标上的作用 $a(t)=v_m(a\ast2^t)$。零的读数是 $m$。记 $\sigma a=v_m(a)$，$j=1$，$K=j(4)$。$q(k)$ 是首行周期首次达到 $2^k$ 的表阶，只要 $j(k-1)<m$ 就有 $q(k)=j(k-1)+1$。

第 40 篇用 $r=5$ 和首行 $j$。即使按[第 30 篇](30-split-relay.zh-CN.md)拆分跳跃，若要把同样的参数安排在 $q(8)$ 以下，首先需要

$$
 \sigma G=5,\qquad j(5)\le D\le G(5),\qquad G(D)\le j(7). \tag{1}
$$

这里暂不加网格要求，所以排除 (1) 也排除了再加上那些要求的方案。与第 30 篇相比，公开图只要求 $r\le j(3)$，不要求两者相等。

## 1. 结论

**有限表结论。** 只设 $m\ge17,\ j(7)<m$。取 $E=j\ast2$，则

$$
 E(16)>j(7),\qquad
 \sigma b=3\ \Longrightarrow\ (E\ast b)(K)>j(7).
$$

因此 $G=E\ast b$ 对任何 $b$ 均不能满足 (1)。这部分不用大基数。

**加上区间内的序数作用。** 在[第 8 篇](08-four-huge-localization.zh-CN.md)由 4-huge 给出的同一份图上，允许任意大小的行 $Z,b$，取

$$
 L=j\ast Z,\qquad G=L\ast b .
$$

有

$$
 \boxed{\sigma Z\le3,\quad \sigma G=5,\quad G(5)\ge8
        \quad\Longrightarrow\quad G(K)>j(7).}
$$

特别地，若 (1) 成立，必有

$$
    \sigma L\ge K,\qquad \sigma b=5,\qquad b(5)\ge K .
$$

此时 $L$ 固定所有小于 $K$ 的输入。若允许 $Z=0$，则 $L=0$ 是左单位，$G=b$ 可为任意行。这个分支未被排除。

这里 4-huge 只用于取得图，作为排查构造的条件。下面证明的内容限于 (1) 和所写的行族。它还没有判定 3-huge 能否短证 $q(8)$ 存在。

## 2. 第 16 个读数的有限证明

用 $E(4)=K$ 及 $14(4)=16$ 得

$$
                (E\ast14)(K)=E(16).
$$

若 $E(16)=m$，结论直接成立。否则 $8<K$，所以 $(E\ast14)(8)<E(16)$。低表给出 $j\ast3\equiv_{16}14$，沿 $E$ 左乘可把 $E\ast14$ 换成 $E\ast(j\ast3)=j\ast(2\ast3)$，同余到 $E(16)$。又 $j(3)=8$，$(2\ast3)(3)=7$，故

$$
              j(7)=(E\ast14)(8)<E(16).
$$

若 $\sigma b=3$，有 $b(4)\ge16$。否则[第 17 篇的分类](17-aligned-rows.zh-CN.md)给 $b(0)=0,b(3)=3$，违反首动点条件。因此 $(E\ast b)(K)=E(b(4))\ge E(16)$。由 $E(3)=5$ 和未饱和处的严格性，$\sigma(E\ast b)=5$ 强制 $\sigma b=3$。[FiveLimit](../lean/roof/FiveLimit.lean) 核对了两个不等式。

## 3. 一个对所有首动点 3 的行都适用的位置

用 $\delta_i$ 表示图上第 $i$ 个临界点，在有序数参数时用行号表示实际序数作用。置

$$
 R=3,\quad B=2,\quad s=\sup j''\delta_1,\quad
 v=R(s),\quad w=B(s),\quad d=j(js),\quad S=3\ast2 .
$$

由已有的[低段关系](../../lean/Rich/Chain.lean)和[第 35 篇](35-sixteen-wall.zh-CN.md)，

$$
 v<w<js<\delta_4,\qquad j(v)\le j(w)\le\delta_{16},
 \qquad S(v)=R(w)=d>\delta_{16}.
$$

低表中 $S\equiv_{16}8$，所以 $8(v)\ge\delta_{16}$。否则同余会迫使 $S(v)=8(v)$。

若 $\sigma b=3$，总能取 $\sigma D'\ge4$ 使

$$
                         b\equiv_{16}D'\ast8. \tag{2}
$$

先用[低位分解](../lean/roof/WallAdd.lean)给 $b-1\equiv_{16}D'\ast7$。因 $D'$ 固定 $0,3$，$(D'\ast7)(0)=3$，据第 17 篇有 $(D'\ast7)(4)\ge16$。用 $D'\ast1\equiv_4 1$ 和左自分配律，

$$
 b\equiv_{16}(D'\ast7)\ast1\equiv_{16}(D'\ast7)\ast(D'\ast1)=D'\ast8.
$$

由 $D'$ 固定 $v$ 以及 (2) 便得 $b(v)\ge\delta_{16}$。特别地

$$
                   \sigma Z=3\quad\Longrightarrow\quad
                   (j\ast Z)(16)\ge j(16), \tag{3}
$$

因为 $(j\ast Z)(j(v))=j(Z(v))\ge j(\delta_{16})$。

## 4. 左乘时把更低的首动点送到了 5

先设 $\sigma b<5$。在 $A_{16}$ 中检查 $Z$ 的 16 种余数，$L(\sigma b)=5$ 强制

$$
               \sigma b=3,\qquad Z\equiv 2\ \text{或}\ 10\pmod {16}.
$$

第 16 阶首行周期仅为 16，上式是完全分类，见 [FiveEntry](../lean/roof/FiveEntry.lean)。由低位分解，存在 $\sigma U\ge3$ 使 $Z\equiv_{16}U\ast2$。

若 $\sigma U=3$，则 $U(4)\ge16$ 且 $U$ 固定 2，从而 $Z(2)\ge16$。所以 $G(5)=L(b(3))\ge L(4)=j(Z(2))\ge j(16)$。

若 $\sigma U\ge4$，则 $H=j\ast U$ 的首动点至少为 $K$，且

$$
                       L\equiv_{j(16)} H\ast E .
$$

任取 $x$ 满足 $v\le x<\delta_4$。由 $E(4)=K$，$H$ 固定 $x,E(x)$，故

$$
          L(x)=E(x)<\delta_K,\qquad L(\delta_{16})>j(\delta_7).
$$

右边用 $H$ 固定 $\delta_{16}$、$H$ 不降低 $E(\delta_{16})$ 及第 2 节。结合第 3 节就有

$$
         G(\delta_K)\ge G(L(x))=L(b(x))\ge L(\delta_{16})>j(\delta_7).
$$

Lean 中取 $x=\sup j''\delta_2$，在 [FiveCut](../lean/roof/FiveCut.lean) 里从已有的不等式独立证明 $b(x)\ge\delta_{16}$。见 [FiveThird](../lean/roof/FiveThird.lean)。

## 5. 首动点 5 原本就在右参数上

设 $\sigma b\ge5$ 且 $\sigma Z\le3$。$L(\sigma b)=5$ 给出 $\sigma b=5,\ \sigma L>5$。由 $j(2)=4,j(3)=8$ 得 $\sigma Z=3,\ \sigma L=8$。因为 $G(5)=L(b(5))\ge8$，有 $b(5)\ge8$。

这时 $b(6)\ge16$。若 $b(5)$ 已饱和则显然。否则首动点之后的连续 1 块给 $b\equiv 224\pmod{256}$。在 $A_{16}$ 中的 256 个余数 $224+256i$ 均在第 64 列给零，见 [FiveSix](../lean/roof/FiveSix.lean)。$L$ 固定 6，故由 (3) 得

$$
                    G(K)\ge G(6)=L(b(6))\ge j(16)>j(7).
$$

最后，若 (1) 成立则 $\sigma Z>3$，所以 $\sigma L\ge K$。$L$ 固定小于 $K$ 的输入，$G(5)=L(b(5))\ge j(5)$ 又使 $b(5)\ge K$。这就证明了必要条件。

## 6. 形式化范围

[FiveBarrier.lean](../lean/roof/FiveBarrier.lean) 中的 `activeFive` 和 `activeNecessary` 以同一份带序数作用的图为输入。320 个本地模块编译通过，依赖仅列出 Lean 标准的三个公理。第 2 节的 `fiveFixedLeft` 从有限表假设开始，不要求这份图。

第 40 篇的左因子 $C$ 也能用第 2 节处理。在 $j(8)$ 未饱和的表中有 $C\equiv_h E$ 且 $h>j(7)$。所以不论怎样改变右因子 $b$，只要 $\sigma(C\ast b)=5$，都必有 $(C\ast b)(K)>j(7)$。若只想改动 $C\circ X$ 中的 $X$，由 $(C\circ X)\ast b=C\ast(X\ast b)$ 可见也有同样限制。这条是同余的直接纸面推论。
