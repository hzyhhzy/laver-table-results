# 分支 Laver Table Yarn（BLTY） · [English](README.md)

[仓库首页](../README.zh-CN.md) · [Python 定义](blty.py) · [有限检验](check.py) · [下界证明](finite.md) · [上界证明](upper.md)

**只在普通有限 Laver 表里搜索，就能得到一个全停性强度严格介于 I1 和 I0 之间的短程序。** 这里的强弱按下文的理论比较来理解。程序维护一列行号，每个行号旁有一个决定如何分支的标记。证明下界时，把初始标记固定为 $3$ 就够了。上界则同时覆盖所有有限标记。

## 规则

给定自然数 $n,x$，从 $s=x+1$ 开始依次试表，返回第一个成功的阶数 $s$，记作 $\mathrm{BLTY}_n(x)$。用大小为 $2^s$ 的普通二进制 Laver 表，行列号模 $2^s$，末行末列写成 $0$。每次换表时，从单独一格 $(1,n)$ 和主数 $y=2^x$ 重新开始。

只要 $y$ 是正偶数，就做一轮。

1. **分裂。** 把标记为正的每个 $(a,d)$ 同时换成 $(a,d-1),(a,d)$。保留所有 $(a,0)$。
2. **扫描。** 从左往右读新列表。读到 $(a,d)$ 时，计算 $r=a\star((a\star a)-1)$。把 $y$ 换成 $r\star y$，并把从当前格到最右格的每个行号 $u$ 换成 $r\star u$，标记不动。读下一格时用更新后的值。
3. **减半。** 整排读完，只把 $y$ 除以二一次。

$y$ 变成奇数就成功，变成零就换下一张表。比如初始标记为 3，分裂两轮后的标记依次是 $1,2,2,3$。五轮后，标记 $3,2,1,0$ 的格数依次为 $1,5,10,10$。每张表至多试 $2s$ 轮就有结果，真正的问题在于能否找到一张成功的表。

[blty.py](blty.py) 中的 `BLTY(n, x)` 计算 $\mathrm{BLTY}_n(x)$，`BLTY(x)` 计算对角函数 $B(x)=\mathrm{BLTY}_x(x)$。这段递归代码用来给出数学定义。即使输入很小，直接运行也可能超过 Python 的递归深度限制。

## 上下界的准确含义

令 $\operatorname{Tot}(f)$ 表示“$f$ 在每个自然数输入上都停机”，记 $L=\mathsf{ZFC}+I1$，$H=\mathsf{ZFC}+I0$。I0 所用的嵌入及其集合限制见[上界](upper.md)。下界用一致 $\Sigma^0_1$ 反射表述，即 $L$ 证明的每个可用有界公式验证的存在性算术结论都确有有限见证。

$$
 \mathsf{PA}\vdash
 \operatorname{Tot}(\mathrm{BLTY}_3)
 \quad\longrightarrow\quad
 \operatorname{RFN}_{\Sigma^0_1}(L).
$$

每个固定 $n\ge3$ 以及对角函数 $B$ 都满足同样的蕴含。PA 还证明，$B$ 全停等价于**所有**输入对 $(n,x)$ 都停机。这份证明尚未把 I1 下界推到标记 $0,1,2$。

上界只需在 ZFC 上增加一个集合论句子 $S_{\rm crit}$，要求嵌入把一段真谓词层级映到更长的一段。令 $S=\mathsf{ZFC}+S_{\rm crit}$，则

$$
 S\vdash I1\ \land\ \forall n\ \operatorname{Tot}(\mathrm{BLTY}_n),
 \qquad
 H\vdash \exists M\ (M\text{ is a transitive set model of }S).
$$

对上述已得下界的任一全停命题 $P$，$L+P$ 能证明 $\operatorname{Con}(L)$，而 $H$ 能证明 $L+P$ 有传递集合模型。特别地，只要 $L$ 一致，$L$ 就无法证明 $P$。这里比较的是理论的证明能力。由全停这个算术命题本身推出一个真实的 I1 嵌入，是另一回事。格子的序型 $\omega^n$ 只描述它们的排列方式，也不能单凭这个序型判断上述强度。

## 下界证明怎么连起来

1. [有限表比较](finite.md)说明怎样跳过部分格子、减弱部分读操作，从而得到两个参数的单调性。标记 1 已经能容纳任意固定有限阶 Laver Table Yarn 的数值搜索。
2. [同步构造](synchronization.md)从标记 3 取出固定计算流 $D$。一排格子按自然数对编号，另一排使每轮的所有子项都满足同一个临界轨道平移条件。
3. [算术反射](reflection.md)把曹知秋的有限模型构造适配到 $D$。在 PA 内，从 $D$ 全停推出理论 $T=\mathsf{ZF}+\operatorname{Tr}(D,1)$ 的反射。额外的句子只要求一条反向迹链。
4. [从迹链提取嵌入](cones.md)在 $T$ 内构造一族相容的初等嵌入，定义域和值域是实际的秩初段。
5. [恢复选择公理](choice.md)用同一个力迫构造同时提升这族映射，得到自然数不变的 ZFC 传递模型。
6. [提升引理](lifting.md)和[三角阵列](triangle.md)利用不同截点处的映射，每次多得到两级二阶初等性，最终得到 I1。[恢复选择公理的最后一节](choice.md)由此推出 $T\vdash\operatorname{RFN}_{\Sigma^0_1}(L)$。

最后一步在算术中完成。固定第 6 步在 $T$ 中的证明和[反射章节](reflection.md)里的验证公式 $V$。若给定一份 $L$ 对编码为 $(b,a)$ 的算术实例的证明，就能生成一份 $T$ 对 $\exists w,c\,V(\bar b,\bar a,w,c)$ 的证明。只需把公式、赋值、证明的编码代入固定的反射定理，附上语法和证明检查通过的有限计算。这个转换是原始递归的，PA 可对计算过程归纳验证。第 3 步只需对带这些数值参数的**固定验证公式**用一次 $T$ 的反射，就得到所需见证。

[上界证明](upper.md)独立于这条下界路线。它也说明为什么只把标记推广到 $\varepsilon_0$ 之类的有效序数仍然落在同一个上界之内。

## 来源与检验

这是供复核的**纸面证明**，尚未做 Lean 形式化。证明引用了[曹知秋关于 Yarn 全停性和反射的文稿](https://github.com/ZhiqiuCao/AI-for-googology/blob/main/googology-related-en/09_Yarn_Function_Totality_and_Uniform_Arithmetical_Reflection.pdf)，尤其是第 10–22、25–27 节，引用范围和这里所需的改动详见反射章节。原版 Yarn 见 [《Notes on Laver Tables》定义 4.13–4.14](https://arxiv.org/pdf/2501.06733#page=39)。恢复选择公理的论证借鉴了 [Boyang Hu 第 15–16 节](https://hexagonmath.org/pdf/2612.03816v1#page=41)，提升论证借鉴了 [Dimonte 第 6 节](https://arxiv.org/pdf/1707.02613#page=25)。

从仓库根目录运行 `python blty/check.py`。有限检验覆盖 1 至 16 阶表、0 至 6 的初始标记、每个小于表阶的位置，以及有限轮同步恒等式。例如 $\mathrm{BLTY}_0(1)=3$。这些测试只核对有限规则。
