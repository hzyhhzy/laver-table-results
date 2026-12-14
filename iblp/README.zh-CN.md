# IBLP 研究 · [English](README.md)

[返回 Laver 表研究结果](../README.zh-CN.md) · [原版展开程序](code/iblp_original.py) · [复核](#复核)

**Lean 已证明不超过 $I[0][3][0]$ 的标准图案构成良序，无需大基数公理。** 另有[中文论文](030/paper/IBLP-030-Z3-equality.zh-CN.pdf)给出严格低于该端点的序型等于三阶算术 $Z_3$ 的证明论序数。等式尚未形式化。[证明导读与 Lean 复验](030/README.zh-CN.md)

这里还研究第一个无法完成复制的图案，以及一次展开的行数最早在哪里开始以三次、四次或指数速度增长。第一问有一份 65 行坏图案的最小性纸面证明。三类增长均已定位到首次出现的分支，分支内的最小图案仍未知。最小性和增长的论证附有有限检查，尚未完整形式化。

## 约定

从原始图案 $I$ 出发，$A[n]$ 表示按指标 $n$ 展开一次，$[j]^k$ 表示重复同一操作 $k$ 次。只考察有限次标准操作得到的图案。比较使用原程序的 `compare_patterns`，先比较首个不同的行键，只有前面都打平才比较长度。由此，65 行图案可以小于 64 行图案。

记 $R=I[0][3][0]$，$T=R[2]$。令 $h_A(n)=|A[n]|$，行数不包括存储步长的第 0 行。数学定义中的追溯没有固定长度上限。实现中达到 200000 项保护上限或自动回退到删行，都不能单独判定图案坏。[长追溯实例](ordinary/deep-case.zh-CN.md)解释了这一区别。

## 第一个坏图案

在非零、非后继图案上，首次完整复制若必须引用一个没有像的点，就称这个图案坏。[65 行图案 $U$](minimum/U.txt) 的切点是 5。需要复制的第 5 行引用了 4，但末行没有给出 4 的像。

从 $I$ 出发，下面这 174 步得到 $U$。

~~~text
I[0][3][1][2][0]^3[2][0]^4[3][1]^3[2][0]^17[2][1]^2[2][0]^26[1]^109[2]
~~~

| 问题 | 结论与证明 |
|---|---|
| 为什么 `030` 是分界线？ | $R$ 是第一个不满足普通归纳条件的标准图案。它自己仍可安全展开，且 $A\le I[0][3][1][1]$ 的标准图案都不坏。[分界线](ordinary/boundary.zh-CN.md) · [普通图案证明](ordinary/README.zh-CN.md) |
| 怎样排除全部 $A<U$？ | 先把所有更早的分支归约到 $U$ 的真前缀，再证明对任意展开和截断保持安全。[证明导读](minimum/README.zh-CN.md) · [合订版](minimum/proof.zh-CN.md) · [同键唯一性](minimum/audit.zh-CN.md) |
| 程序能验证哪些部分？ | 原版与无上限实现分别重放操作，检查真前缀及缺像位置。[有限证书与反例测试](minimum/checks.zh-CN.md) |

## 一次展开的行数

左端点及所有更小的标准图案都被相应的上界排除。右端点是已复核的见证。若有更小的同类见证，它必须在两端点之间。

| 增长 | 已排除到此，含端点 | 最靠前的已知见证 | $n\ge2$ 的精确行数 |
|---|---|---|---|
| 三次 | $T[2][0][1][2][0]^6$ 及以前至多二次 | [C · 27 行](growth/C27.txt) | $26+21(n-1)+10\binom n2+2\binom n3$ |
| 四次 | $T[3][0][1]^3$ 及以前至多三次 | [Q · 47 行](growth/Q.txt) | $46+38(n-1)+46\binom n2+17\binom n3+2\binom n4$ |
| 指数 | $T$ 及以前每个固定图案都有多项式上界 | [E · 27 行](growth/E.txt) | $12\cdot2^n+7n-5$ |

三个见证在 $n=0$ 时少一行，在 $n=1$ 时行数不变。它们的[操作串与递推推导](growth/README.zh-CN.md)说明，三次例中一个间隙读取另一个间隙，指数例则在每一块里读取自身两次。$T$ 以下已经能构造[任意高次的多项式](growth/family.zh-CN.md)，所以次数上界需要依赖具体图案。

- [标号与次数上界](growth/bounds.zh-CN.md)和[更早的任意次构造](growth/sharper.zh-CN.md)给出首次分支。三次增长的排除范围又从 $C$ 的前 8 行推进到[前 11 行](search/cubic.zh-CN.md)。
- [任意指标的路径排除](search/one.zh-CN.md)处理 1,703 个起点。取任意正指标，再截到任意新行，所得图案的下一次展开至多二次。
- [最小性搜索](search/README.zh-CN.md)列出仍未覆盖的情形。29 行以内检查至多 3 次净增，52 行以内检查至多 2 次净增，两档都允许任意多次同高改写。[62 行反向依赖例](search/back62.txt)说明只凭间隙编号的方向无法排除反馈环。

## 与 Laver 表下界的联系

旧下界论文从原版 IBLP 图案构造初值，然后研究带标记的短操作及删行次数。使用的规则与上面的单次行数问题有区别。相应假设和范围见 [modify 与 cut 的次数界](03-iblp-modify.zh-CN.md)、[IBLP 和 pIBLP 证明底稿](proofs/README.zh-CN.md)及 [Laver 表下界的依赖关系](../laver_table_lower_bounds/PROOF_DEPENDENCIES.zh-CN.md)。

## 复核

在仓库根目录运行以下命令，只依赖 Python 3 标准库。第一条会核对原版程序的 SHA-256。最后一条复核反向依赖例的行数。

~~~sh
python -B -X utf8 iblp/ordinary/verify.py
python -B -X utf8 iblp/minimum/verify65.py
python -B -X utf8 iblp/minimum/uncapped65.py --against
python -B -X utf8 iblp/growth/verify.py
python -B -X utf8 iblp/search/audit.py
python -B -X utf8 iblp/search/back.py
~~~

[普通图案的计算实验](ordinary/experiments.zh-CN.md)和[增长搜索的复核命令](search/README.zh-CN.md#复核方法)另附 C++ 源码和运行记录。它们给出有限搜索的覆盖范围。
