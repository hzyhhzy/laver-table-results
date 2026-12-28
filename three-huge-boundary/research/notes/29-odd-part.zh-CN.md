# 相邻两个首行阈值与奇数部分

[研究记录目录](../INDEX.md) · [当前结论与未决问题](../README.zh-CN.md) · [Lean 版本](../lean/README.zh-CN.md)

在普通二进制 Laver 表中，首行最小正周期第一次达到 $2^n$ 的阶数记作 $q(n)$。对 $n\ge5$，只要右端所涉及的阈值存在，记

$$
 c=q(n)-1,\quad L=q(n+1)-1,\quad c=w v,\quad
 w=2^r,\quad v\text{ 为奇数}.
$$

这里 $r$ 取使 $2^r\mid c$ 的最大整数。

**定理。** 若 $v>1$，则

$$
 \boxed{L\ge w\,2^{v+1}.}
$$

| $v$ | $L/c$ 的下界 |
|---:|---:|
| 1 | $2$（一般翻倍界） |
| 3 | $16/3$ |
| 5 | $64/5$ |
| 7 | $256/7$ |
| 9 | $1024/9$ |
| $c$ 为奇数，即 $w=1$ | $2^{c+1}/c$ |

特别地，若 $q(5)$ 是偶数，则 $q(6)>2^{q(5)}$。若 $q(5)-1$ 不是二幂，则 $3(q(6)-1)\ge16(q(5)-1)$。目前还不知道 $q(5)-1$ 的奇数部分。若该数是二幂，是否恰好翻倍有[第八项判据](28-eighth-entry.zh-CN.md)。

**两个连续的近邻。** 若 $L<4c$ 且 $3(q(n+2)-1)<16L$，则 $L=2c$。这是因为定理迫使 $c,L$ 都是二幂，而一般翻倍界已给 $L\ge2c$。因此稍偏离精确翻倍，代价就可能出现在下一步。例如 $c$ 为二幂、$L=2c+1$ 时，下一步直接有 $q(n+2)>2^{L+1}$。这些界没有断定哪一对实际发生近似翻倍。

## 1. 只用到的平移

在同一张 $A_m$ 内写 $a(t)=v_m(a\ast2^t)$，$v_m(0)=m$。临界下标 $\sigma a=v_m(a)$。行作用在未饱和时严格递增，临界下标以下为恒等，满足 $(a\ast b)(a(t))=a(b(t))$。行作用可以复合。由[第 24 篇](24-stretch-and-short-successor.zh-CN.md)，对 $j=1,\ G=1\ast(2^{n-1}-1),\ x=G\ast1$ 有

$$
  x(0)=c,\qquad x(c)=L.
$$

以下对任意满足这两个等式的行证明。取 $m>L$，因 $L\ge2c$，全程都有 $2c<m$。

对二幂 $w$ 及 $w$ 的非负倍数 $a\le c$，可以用行在 $0\le t\le w$ 上实现 $t\mapsto a+t$。的确，对单个二幂 $b\le c$，行 $E_b=2^b-1$ 将 $0,b$ 送至 $b,2b$，所以在这段上加 $b$。把 $a$ 的二进制非零位对应的二幂由小到大逐次加上。要加 $b$ 时，前面已经加的量至多是 $b-w$，故当前各输入都不超过 $b$。$a=0$ 用恒等行。

## 2. 一个区间上的两种放大

设 $v\ge3$，令 $s=c-w$，所以 $2w\mid s$。设 $i$ 是 $w$ 的非负倍数，$i+w\le c$。取上节中的平移 $P$ 在 $[0,w]$ 上加 $i$，$S$ 在 $[0,2w]$ 上加 $s$。设

$$
 Y=x\ast P,\qquad H=Y\circ S .
$$

因 $\sigma Y=x(\sigma P)\ge c$，它固定 $s$。协变和 $x(w)\ge c+w$ 给出

$$
 H(0)=s,\qquad H(w)=Y(c)=x(i),\qquad H(2w)=Y(c+w)\le Y(x(w))=x(i+w).
$$

现在 $H\ast E_w$ 将 $s,x(i)$ 送到 $x(i),H(2w)$，间距不减，故

$$
 x(i+w)-s\ \ge\ 2(x(i)-s). \tag{1}
$$

另一方面，若 $D$ 为二幂，$s<D\le x(i)$，则 $H(0)<D\le H(2w-1)$。由[跨越引理](24-stretch-and-short-successor.zh-CN.md)得到

$$
 x(i+w)\ \ge\ H(2w)\ \ge\ 2D . \tag{2}
$$

## 3. 跨过第一个二幂之后

由 (1) 迭代得

$$
 x(tw)\ge (v-1)w+2^t w\qquad (0\le t\le v).
$$

取 $k$ 满足 $2^k\le v-1<2^{k+1}$。于是

$$
 x(kw)\ge 2^{k+1} w > s.
$$

右侧中间这项是二幂。余下的 $v-k$ 次，每次依 (2) 将已达到的二幂翻倍，最后得 $x(c)\ge2^{v+1} w$。

## 核验

[BlockTranslate.lean](../lean/fine/BlockTranslate.lean) 处理平移和跨度，[OddStretch.lean](../lean/fine/OddStretch.lean) 给出同一个 $H$ 以及 (1)，[OddBarrier.lean](../lean/fine/OddBarrier.lean) 给出 (2) 和主定理。Lean 中使用 $j(k)=q(k+1)-1$ 的有限表读数，前提为 $17\le m,\ k+1\le m,\ j(k+1)<m$，不加大基数公理。

[OddRatio.lean](../lean/fine/OddRatio.lean) 的 ratioBarrier 和 closePair 还检查了比例小于 $16/3$ 的必要条件和两次相邻的推论。四个文件均由 Lean 4.33.1 编译通过。主定理列出的依赖为 propext、Classical.choice、Quot.sound。

[独立内核重检](../records/replay29.log)已通过，耗时 838.2 秒，峰值约 1760 MiB。
