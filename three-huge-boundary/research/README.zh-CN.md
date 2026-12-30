# 3-huge 的分界在何处 · [English](README.md)

[新联合定理](../doubling/EightNine.lean) · [正式证明](../README.zh-CN.md) · [全部笔记](INDEX.md) · [恢复 Lean 源码](lean/README.zh-CN.md) · [有限表检验](checks/README.md)

**历史记录。** 现已通过[三次倍增](../doubling/README.zh-CN.md)，从 almost 3-huge 下的周期 32 推出周期 64、128、256。证明长度下界从周期 512 开始。以下保留此前的探索过程、当时的假设和未决问题。

## 1. 已完成的三段比较

设 $q(k)$ 是首行最小正周期首次等于 $2^k$ 的表阶，$T_3$ 是 ZFC 加存在一个 3-huge 基数。下表的三行对应 Lean 中的 [Q5Bounds.Boundary.comparison](../lean/Boundary.lean)。

| 问题 | 已有结论 | 证明 |
| --- | --- | --- |
| $q(9)$ 与 $T_3$ | 若背景中存在 3-huge 基数，或有限表首行曾达到周期 512，则每个固定 $k\ge9$ 的指定存在句都超过两种 $T_3$ 短证明预算。 | [有限表与证明长度](../NINE.zh-CN.md) · [Lean](../lean/FinalNine.lean) |
| 两种大基数 | 每个 3-huge 基数以下都有无界多个 almost 3-huge 基数。因而最小的 almost 3-huge 严格小于最小的 3-huge，只要后者存在。 | [向下反射](../DESCENT.zh-CN.md) · [Lean](../lean/Boundary/Minima.lean) |
| almost 3-huge 与 $q(5)$ | 一个 almost 3-huge 基数就足以证明存在首行周期为 32 的有限表。 | [测度塔与树代数](../ALMOST.zh-CN.md) · [Lean](../lean/Almost.lean) |

只有中间一行是基数的大小比较。第一行使用指定的纯成员语言 Hilbert 演算，树形证明成本大于 $f_{\varepsilon_0}(120)$，允许引用旧行时的书写成本大于 $f_{\varepsilon_0}(119)$。这个下界仍允许更长的证明。第三行是存在性蕴含，尚未把它换算成这套演算里的具体符号成本。[正式核验范围](../VERIFICATION.md)给出了大基数假设、演算和依赖审计的边界。

**另存的加强。** 设 $a=q(8)$。若周期曾达到 512，或在已给定 $a$ 的前提下假设背景中有 3-huge，则对每个 $k\ge9$ 的同一存在句，树形成本大于 $2^{f_{\varepsilon_0}(a)}$，逐行成本大于 $f_{\varepsilon_0}(a)$。见[第 45 篇](notes/45-wide-cross.zh-CN.md)、[Lean 入口](lean/roof/JumpEnd.lean)和[独立重放记录](records/replayJumpEnd.log)。这里的 $a$ 是预算的自变量。该定理没有给出证明 $q(8)$ 存在的长度下界。正式版的固定预算保持不变。

## 2. 从存在性一侧推进到 $q(6)$

1. **需要补的对象。** 用 [3-huge 的树代数](../../three-huge/proof.zh-CN.md)中的投影 $r$，设 $w$ 是原生成元，$\gamma_i$ 从零起枚举它的临界点。跨过 $\gamma_5$ 后，$r_{\gamma_5+1}w$ 的左幂长由 32 变成 64。若能在高度 $\gamma_5$ 找到 $b$ 满足 $b\ast b=r_{\gamma_5}w$，则[第 6 篇](notes/06-last-step-root.zh-CN.md)给出 $q(6)$。
2. **已有的根能到哪里。** 写 $\lambda=\gamma_4=\kappa_3$。[第 10 篇](notes/10-cardinal-tree-extension.zh-CN.md)把根提升到 $\lambda^+$。[第 23 篇](notes/23-first-four-cuts.zh-CN.md)说明所需的稳定高度超过这一点，并给出额外闭包足够时如何依次读到 64、128、256。单独的 3-huge 假设尚未提供这些额外闭包。
3. **旧试验的极限。** 令 $K=q(5)-1$，$B$ 为不超过 $K$ 的最大二幂。[第 37 篇](notes/37-first-cut.zh-CN.md)证明，[第 2 篇](notes/02-external.zh-CN.md)的外部生成元试验可以推进到表阶 $K+B+1$，也定位了第一次需要更高输入的位置。表阶变大时，首行周期可能保持不变。
4. **下次优先检查相容性。** [第 44 篇](notes/44-weak-tests.zh-CN.md)把所需的等式缩到同一轨道上的保幂测试。[第 46 篇](notes/46-local-roots.zh-CN.md)给出一个共同的低层根，允许有限多轮扩充，每轮最多加入 $\kappa_2$ 个指定参数。缺口在于让高处的行把这个根当作右参数，并在不同轨道相交时保持同一取值。不能仅将所有局部选择取并。

[第 42 篇](notes/42-bounded-square.zh-CN.md)另有一条降低 $q(5)$ 所需闭包的纸面论证。它没有跨到 $q(6)$，也没有列入联合定理。

## 3. 从短证明障碍一侧下探到 $q(8)$

在 $A_m$ 中，记 $v_m$ 为二进赋值，约定 $v_m(0)=m$。写 $a(i)=v_m(a\ast2^i)$，以 $\sigma a$ 表示首动下标。记 $j=1$，$K=j(4)$，$L=j(5)$。一般地，在 $j(i)<m$ 时有 $q(i+1)=j(i)+1$，因为 $1\ast 2^i$ 正好在第 $j(i)+1$ 阶第一次非零。

- **已成功的构造。** [第 30 篇](notes/30-split-relay.zh-CN.md)把辅助行的两个要求分开。[第 39 篇](notes/39-five-guard.zh-CN.md)用 4-huge 定位所需的行，[第 40 篇](notes/40-pure-nine.zh-CN.md)把第九项所需的计算改成了纯有限表论证。
- **还要找的行。** 对 $h=7,6,5$ 依次考察 $q(8),q(7),q(6)$。先尝试在 $m\ge17$ 且 $j(h)<m$ 的有限表里找行 $C,Y=C\ast1,G$ 和下标 $r,D$，满足

$$
 C(4)<r<D,\qquad \sigma G=r,\qquad Y(r)\le D\le G(r),\qquad G(D)\le j(h).
$$

找到这些行后还要补上第 30 篇的公开窗口和网格。只验证上式还不够。

- **可用的筛选条件。** [第 47 篇](notes/47-normalize.zh-CN.md)证明，在 $C(4)\le9(3)$ 或某个 $C(t)\in[5,9(3)]$（$t\le4$）时，必有 $\sigma U=5$、$U(5)\ge D>K$、$U(K)\le j(h)$。若 $C(5)\le r$，还能得到 $L\le D$ 和 $U(L)\le j(h)$。两种结论不能混用。
- **已经排除的方案。** [第 43 篇](notes/43-five-barrier.zh-CN.md)排除了若干用首行左乘得到的族。[第 48 篇](notes/48-translate.zh-CN.md)给任意这类 $U$ 加上邻行检验，涉及 $U+16,U+30,U+31$。部分检验使用 4-huge 提供的序数作用。它们没有排除任意形式的 $G$，也不能据此推出存在短证明。

## 4. 最后留下的有限表问题

[第 49 篇](notes/49-one-level.zh-CN.md)将翻倍拆成旧行的临界点读数和新表中的一个高位条件。旧周期为 32 时，取 $c=1\ast_s3$。要在下一阶达到 64，等价于在 $A_{s+1}$ 中同时有

$$
         1\ast_{s+1}3<2^s,\qquad v_{s+1}(c\ast_{s+1}2^8)=s.
$$

用旧表递归预测翻倍的判据已在 $A_1$ 到 $A_{17}$ 的 16 次过渡中逐行核对，共 131054 个旧行实例。一般充分性仍是猜想。实验没有到达首行周期 32。可在仓库根目录运行

~~~sh
python -B three-huge-boundary/research/checks/period_probe.py
~~~

## 5. 如何使用存档

[中英对照目录](INDEX.md)保留 48 篇编号工作稿、两份早期 $q(17)$ 证明和 19 份背景材料。各篇保存原有符号和写作时的判断，后续版本可能已推进了其中的问题。中文底稿中的 Lean 链接指向对应版本，个别文件由正式工程共享。编译早期版本时请按[源码说明](lean/README.zh-CN.md)单独恢复。核验记录只对应各自列出的入口，不能据此把整篇研究稿当作已形式化证明。
