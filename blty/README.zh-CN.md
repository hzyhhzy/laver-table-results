# 偏移拉弗扫描（OLS）和分支 Laver Table Yarn（BLTY） · [English](README.md)

[仓库首页](../README.zh-CN.md) · [OLS 程序](ols.py) · [BLTY 程序](blty.py) · [两者的比较](ols.md) · [I1 下界](one-row.md) · [OLS 上界](ols-upper.md) · [BLTY 上界](upper.md)

**两个只用普通有限 Laver 表的搜索程序，全停性的证明强度都介于 I1 和 I0 之间。** OLS 只维护一排数。BLTY 给每格附上标记，用它决定如何分裂。把标记固定为 1 就能得到反射下界，而 OLS 每两轮可以模拟这样的 BLTY 一轮。

## 偏移拉弗扫描（Offset Laver Scan）

输入自然数 $n$，从 $s=n+1$ 起依次试表。每换一张大小为 $2^s$ 的普通 Laver 表，就用两个工作格 $3,3$ 和主数 $y=2^n$ 重新开始。当 $y$ 是正偶数时，执行一轮。

1. 从左往右扫描。读到当前值 $a$，取 $r=a\star(a-2)$，把从当前格起的每个数 $u$ 换成 $r\star u$，同时把 $y$ 换成 $r\star y$。读下一格时用更新后的数。
2. 复制更新后的最右格，追加到末尾。把 $y$ 除以二。

若 $y$ 是奇数，就返回 $s$。若 $y=0$，就换下一张表。[OLS](ols.py) 的第 0、1、2 项依次为 $1,2,5$。[只要第 3 项有值](ols.md#7-why-input-3-already-reaches-a-large-threshold)，就已经超过 $q(q(5))$，其中 $q(k)$ 表示首行周期首次达到 $2^k$ 的表阶。

## 分支 Laver Table Yarn

给定自然数 $n,x$，从 $s=x+1$ 开始依次试表，返回第一个成功的阶数 $s$，记作 $\mathrm{BLTY}_n(x)$。用大小为 $2^s$ 的普通二进制 Laver 表，行列号模 $2^s$，末行末列写成 $0$。每次换表时，从单独一格 $(1,n)$ 和主数 $y=2^x$ 重新开始。

只要 $y$ 是正偶数，就做一轮。

1. **分裂。** 把标记为正的每个 $(a,d)$ 同时换成 $(a,d-1),(a,d)$。保留所有 $(a,0)$。
2. **扫描。** 从左往右读新列表。读到 $(a,d)$ 时，计算 $r=a\star((a\star a)-1)$。把 $y$ 换成 $r\star y$，并把从当前格到最右格的每个行号 $u$ 换成 $r\star u$，标记不动。读下一格时用更新后的值。
3. **减半。** 整排读完，只把 $y$ 除以二一次。

$y$ 变成奇数就成功，变成零就换下一张表。比如初始标记为 3，分裂两轮后的标记依次是 $1,2,2,3$。五轮后，标记 $3,2,1,0$ 的格数依次为 $1,5,10,10$。每张表至多试 $2s$ 轮就有结果，真正的问题在于能否找到一张成功的表。

[blty.py](blty.py) 中的 `BLTY(n, x)` 计算 $\mathrm{BLTY}_n(x)$，`BLTY(x)` 计算对角函数 $B(x)=\mathrm{BLTY}_x(x)$。两个程序的递归代码都用来给出数学定义。即使输入很小，直接运行也可能超过 Python 的递归深度限制。

## 上下界的准确含义

令 $\operatorname{Tot}(f)$ 表示“$f$ 在每个自然数输入上都停机”，记 $L=\mathsf{ZFC}+I1$，$H=\mathsf{ZFC}+I0$。I0 所用的嵌入及其集合限制见[上界](upper.md)。下界用一致 $\Sigma^0_1$ 反射表述，即 $L$ 证明的每个可用有界公式验证的存在性算术结论都确有有限见证。

$$
 \mathsf{PA}\vdash
 \operatorname{Tot}(\mathrm{OLS})
 \ \longrightarrow\ \operatorname{Tot}(\mathrm{BLTY}_1)
 \ \longrightarrow\ \operatorname{RFN}_{\Sigma^0_1}(L).
$$

每个固定标记 $n\ge1$ 以及对角函数 $B$ 的全停性都能推出同一个反射结论。PA 还证明，$B$ 全停等价于所有输入对 $(n,x)$ 都停机。标记 0 能否给出这个下界仍待解决。

[两轮模拟](ols.md#5-matching-histories-and-decrements)还给出从标记 1 的位置序到 OLS 位置序的保序嵌入。比较返回值则要换输入，得到 $\mathrm{BLTY}_1(n)\le\mathrm{OLS}(\ell(n)+1)$。这里 $\ell(n)$ 是高阶表中 $2\star 2^n$ 的二进制末尾零数的稳定值。同输入时这个不等式未必成立。两者的序型是否相等、OLS 与更高标记的大小关系，目前都没定。

两个程序的上界可以用同一个传递模型表述。

$$
 H\vdash \exists M\ \bigl(M\text{ is a transitive set model of }
 L+\operatorname{Tot}(\mathrm{OLS})+\forall n\in\omega\ \operatorname{Tot}(\mathrm{BLTY}_n)\bigr).
$$

[BLTY 上界证明](upper.md)给出一个在 ZFC 上增加一条真谓词层级公理的理论，在其中证明 BLTY 全停，并在 I0 下构造该理论的传递模型。[OLS 上界证明](ols-upper.md)另外处理查表里的减法。全停性是算术命题，因此两个结论在同一个传递模型里成立。

对上面有反射下界的任一全停命题 $P$，$L+P$ 能证明 $\operatorname{Con}(L)$，而 $H$ 能证明 $L+P$ 有传递集合模型。特别地，若 $L$ 一致，它就不能证明 $P$。这里比较的是理论的证明强度。单独的算术命题没有断言真实宇宙里存在 I1 嵌入。

## 下界证明怎么连起来

1. [将 OLS 的两轮合并](ols.md)，从中取出标记 1 的 BLTY 所需的读取。第 2 行的位置映射把相邻位置拉开，足以抵消多做的一次除二。
2. [在标记 1 里选出单排计算](one-row.md)。新格前两次读取都用自乘，借此控制下一步要用的形式表达式的深度。
3. [算术反射](reflection.md)把曹知秋的有限模型构造用于同步计算流 $D$。由 $D$ 全停得到对 $T=\mathsf{ZF}+\operatorname{Tr}(D,1)$ 的一致反射。
4. [在每个有限截点提取映射](one-row.md#3-elementary-maps-for-all-finite-cuts)，再用[同一个力迫构造](choice.md)同时提升这些映射。
5. [相邻截点引理](adjacent.md)每次多得到两级二阶初等性，归纳得到 I1。最后用[证明编码的转换](one-row.md#6-the-last-two-steps)在 PA 里合并两次反射。

原来的**标记 3** 证明也保留在这里。它用[单独一排格子做同步](synchronization.md)，再用[相容的秩初段映射](cones.md)、[提升引理](lifting.md)和[三角阵列](triangle.md)得到同一反射下界。[有限表比较](finite.md)还说明了标记 1 与任意固定有限阶 Laver Table Yarn 的数值搜索之间的关系。

## 来源与检验

这是供复核的**纸面证明**，尚未做 Lean 形式化。证明引用了[曹知秋关于 Yarn 全停性和反射的文稿](https://github.com/ZhiqiuCao/AI-for-googology/blob/main/googology-related-en/09_Yarn_Function_Totality_and_Uniform_Arithmetical_Reflection.pdf)，尤其是第 10–22、25–27 节，引用范围和这里所需的改动详见反射章节。原版 Yarn 见 [《Notes on Laver Tables》定义 4.13–4.14](https://arxiv.org/pdf/2501.06733#page=39)。恢复选择公理的论证借鉴了 [Boyang Hu 第 15–16 节](https://hexagonmath.org/pdf/2612.03816v1#page=41)，提升论证借鉴了 [Dimonte 第 6 节](https://arxiv.org/pdf/1707.02613#page=25)。

从仓库根目录运行下面两个有限检验。

```sh
python blty/check.py
python blty/check_ols.py
```

两者都覆盖 1 至 16 阶表和每个小于表阶的位置。前者检查初始标记 0 至 6 和标记 3 的同步计算。后者核对 OLS 规则、26,745 个两轮读取分解、3,906 个变动生成元分解和 80 轮深度估计。这些测试只检验有限计算。
