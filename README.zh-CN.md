# [Laver 表研究结果](https://github.com/hzyhhzy/laver-table-results) · [English](README.md)

本仓库的大部分结果由 GPT Astra 完成。下界证明的思路借鉴了 `@test_alpha0` 提出的 Basic Laver Pattern（BLP），见[《Notes on Laver Tables》](https://arxiv.org/abs/2501.06733)。

## 主要结果

- **偏移拉弗扫描（OLS）和分支 Laver Table Yarn（BLTY）的全停性介于 I1 和 I0 之间。** OLS 全停或标记 1 的 BLTY 全停，任一条件都推出 $\mathsf{ZFC}+I1$ 的一致 $\Sigma^0_1$ 反射。在 I0 下存在一个 $\mathsf{ZFC}+I1$ 的传递模型，其中 OLS 和所有有限标记的 BLTY 都全停。[程序和纸面证明](blty/README.zh-CN.md)

- **$\mathrm{LTY}_1 > \mathrm{PTO}(\mathrm{ZFC}+I3)$**，前提是一阶迹链理论对原始递归良序断言可靠。**纸面证明由[曹知秋](https://github.com/ZhiqiuCao)完成，Lean 4 形式化由曹知秋与 [hzyhhzy](https://github.com/hzyhhzy) 共同完成。** [定理与复核](lty-i3/README.zh-CN.md) · [Lean 主定理](lty-i3/bridge/YarnBridge/Conclusion.lean)

- **一个 almost 3-huge 基数足以推出 $q(8)$ 存在。** 若 $s=q(5)$ 存在，则 $q(6)=2s-1$，$q(7)=4s-3$，$q(8)=8s-7$。[三次倍增与 Lean 审计](three-huge-boundary/doubling/README.zh-CN.md) · [两类基数的严格比较](three-huge-boundary/DESCENT.zh-CN.md)

- **即使有 3-huge 基数，$q(9)$ 的存在性也没有短证明。** 假设存在 3-huge 基数，或某张表的首行周期达到 512。对每个 $k\ge9$，在 ZFC 加一个 3-huge 基数的指定演算中证明“$q(k)$ 存在”都需要超过下文的预算。[证明与 Lean 形式化](three-huge-boundary/README.zh-CN.md)

- **若 $q(5)$ 存在，即使给 ZFC 加上真类多个 2-superhuge 基数，也无法用短证明推出它存在。** 在指定演算中，每份证明的成本都超过 $f_{\varepsilon_0}(2^{2046})$。[见证下界与 Lean 证明](two-superhuge/README.zh-CN.md)

- **Laver 表的下界**

  - 在 I3 下，写 $J_{13}(\gamma_{16})=\gamma_N$，则 $q(5)>N>F_{\varepsilon_{\lim(\mathrm{BMS})+1}}(6)$。[BMS 指数塔与端点比较](endpoints/README.zh-CN.md)
  - 在 I3 下，$J_{13}(\gamma_{16})$ 以下可实现 25 行 BLP 图案 $P_{25}$，由此得 $q(5)>2^{f(P_{25},8)}$。[25 行 BLP 证明](laver_table_lower_bounds/lower_endpoints/blp.zh-CN.md)
  - 若第 11 行第 16 列非零，其二进赋值大于 $F_{\lim(\mathrm{BMS})+1}(120)$。[有限表定理（Lean）](laver_table_lower_bounds/lower_endpoint_lean/README.zh-CN.md)
  - 在 I3 下，第 17 行周期首次达到 16 的阶数满足 $q(17,4)>q(q(q(5)))$。[Lean 定理](period-thresholds/row-17/Row17.lean#L251) · [周期 16 和 32 的上下界（英文证明）](period-thresholds/row-17/proof.md)

- **Zermelo 集合论不能证明 Laver 表的首行周期无界**，即使加入所有真的 $\Pi^0_1$ 算术句也一样。[证明与 Lean 形式化](zermelo/README.zh-CN.md)

- **Laver 表的精确值**

  - 在 I3 下，$J_{11}(\gamma_3)=\gamma_{2^{2048}}$。[精确值证明](exact-values/j11-gamma3/README.zh-CN.md)

- **I3 下的忙碌海狸下界。** $BB(s,k)$ 表示 $s$ 态 $k$ 色机的最大停机步数，二色时简记为 $BB(s)$。这里 $\mathrm{idx}(\gamma_i)=i$，$C=\varepsilon_{\lim(\mathrm{BMS})+1}$。[机器及证明](busy-beaver/README.zh-CN.md)

  - **$BB(37)>q^{\circ q(5)}(5)$**。从 5 开始，迭代次数本身就超过 $q(5)$。[37 态机及更强的下界](busy-beaver/critical-sequence-iterates/bb37/README.zh-CN.md) · [转移表](busy-beaver/critical-sequence-iterates/bb37/transitions.txt)
  - $`BB(34)>\#\{i\in\omega\mid\gamma_i\le\kappa_{128}\}=q^{\circ125}(5)`$ [34 态独立词条](busy-beaver/critical-sequence-iterates/bb34/README.zh-CN.md) · [转移表](busy-beaver/critical-sequence-iterates/bb34/transitions.txt)
  - $BB(34+n)>q^{\circ(2^{7+n}-3)}(5)$，对每个整数 $n\ge0$ 成立。[通项及证明](busy-beaver/critical-sequence-iterates/family/README.zh-CN.md) · [转移表生成器](busy-beaver/critical-sequence-iterates/family/generate.py)
  - $`BB(30)>\#\{i\in\omega\mid\gamma_i\le\kappa_{32}\}=q^{\circ29}(5)`$ [30 态转移表](busy-beaver/critical-sequence-iterates/markerless/R33-30.txt) · [证明](busy-beaver/critical-sequence-iterates/markerless/README.zh-CN.md)
  - $`BB(29)>\#\{i\in\omega\mid\gamma_i\le\kappa_{16}\}=q^{\circ13}(5)`$ [29 态转移表](busy-beaver/critical-sequence-iterates/markerless/R17-29.txt) · [证明](busy-beaver/critical-sequence-iterates/markerless/README.zh-CN.md)
  - $`BB(27)>\#\{i\in\omega\mid\gamma_i\le\kappa_{8}\}=q^{\circ5}(5)`$ [27 态转移表](busy-beaver/critical-sequence-iterates/markerless/R9-27.txt) · [证明](busy-beaver/critical-sequence-iterates/markerless/README.zh-CN.md)
  - $BB(26)>q(17,5)=1+\mathrm{idx}(J_{17}(\gamma_4))\in\bigl(q^{\circ3}(16),q^{\circ3}(257)\bigr)$
  - $BB(25)>q(6,3)>\mathrm{idx}(J_6(\gamma_2))>F_C(6)$
  - $BB(15,3)>q(5)>F_C(6)$
  - $BB(10,4)>q(5)>F_C(6)$

- **IBLP 的 $D=I[0][3][0]$ 初段。** Lean 已证明不超过 $D$ 的标准图案构成良序，无需大基数公理。另有纸面证明给出严格低于 $D$ 的序型等于 $Z_3$ 的证明论序数。[论文与 Lean 证明](iblp/030/README.zh-CN.md) · [IBLP 目录](iblp/README.zh-CN.md)

## 首行周期达到 32 需要多高的阶数？

记 $q_a(k)$ 为普通二元 Laver 表中第 $a$ 行的周期首次达到 $2^k$ 的阶数。第 $d$ 阶表有 $2^d$ 个元素，$q(5)=q_1(5)$。

**2-superhuge 下界。** 令 $T$ 为 ZFC 加上存在真类多个 2-superhuge 基数。考虑有界算术公式 $\delta$ 构成的句子 $\exists n\,\delta(n)$。对每条有成本不超过 $L$ 的 $T$ 证明的句子取最小见证，再取这些见证与零的最大值，记为 $W_T(L)$。若 $q(5)$ 存在，则

$$
\max\{W_T(d_4),W_T(f_{\varepsilon_0}(2^{2046}))\}
<d_{64}-1<d_{64}<q_{13}(17)<q_{11}(5)<q(5).
$$

$d_4$ 和 $d_{64}$ 都取自同一行。令 $B_d=((13\ast_d14)\ast_d12)\ast_d7$，记 $d_j$ 为 $B_d\ast_d j\ne0$ 首次成立的阶数。在指定演算中，首行周期达到 32 这一编码命题的每份 $T$ 证明，成本都必须**同时超过** $d_4$ 和 $f_{\varepsilon_0}(2^{2046})$。Lean 已核验树形证明和允许复用旧行的逐行证明。[定义](two-superhuge/README.zh-CN.md) · [证明](two-superhuge/PROOF.zh-CN.md) · [Lean 定理](two-superhuge/lean/SuperConclusion.lean) · [核验记录](two-superhuge/VERIFICATION.md) · [单个 2-huge 基数的旧版结果](two-huge/README.zh-CN.md)

**从周期 256 到周期 512。** 一个 almost 3-huge 基数提供相容测度塔，足以推出某张有限表满足 $A_m(1,16)\ne0$，从而得到 $q(5)$ 存在。再用 [Discord 上的 AstraDoubling 证明](https://discord.com/channels/960643023006490684/1587253080695509295/1587940418195038420)，$q(k)-1$ 从 $k=5$ 到 $k=8$ 恰好连续翻倍三次。每个 3-huge 基数以下都有无界多个 almost 3-huge 基数。[测度塔证明](three-huge-boundary/ALMOST.zh-CN.md) · [向下反射](three-huge-boundary/DESCENT.zh-CN.md) · [早先的完整测度证明](three-huge/README.zh-CN.md)

假设存在 3-huge 基数，或某张表的首行周期达到 512。在 ZFC 加一个 3-huge 基数的指定演算中，要证明“$q(9)$ 存在”，树形证明成本必须大于 $f_{\varepsilon_0}(120)$，允许逐行引用时也必须大于 $f_{\varepsilon_0}(119)>2\uparrow\uparrow10$。该结论允许更长的证明。$q(8)$ 的存在性证明尚未估算在这套演算中的长度。[证明长度](three-huge-boundary/NINE.zh-CN.md) · [Lean 联合定理](three-huge-boundary/doubling/EightNine.lean) · [核验](three-huge-boundary/doubling/README.zh-CN.md)

## Zermelo 集合论不能证明 Laver 表的首行周期无界

记 $p_m$ 为 $2^m$ 元普通 Laver 表中第 1 行的最小正周期。即使加入所有真的 $\Pi^0_1$ 算术句，仍有

$$
\boxed{Z+\mathrm{Th}_{\Pi^0_1}(\mathbb N)\nvdash\forall x\,\exists m\;(p_m>x).}
$$

这里的 $Z$ 是带完整分离模式的 Zermelo 集合论。按[一致性强度](zermelo/README.zh-CN.md#公理体系)排列，$Z>Z_\omega>Z_2$。

证明构造了一个模型，其中**所有阶数的 Laver 表首行都有同一个正周期**。有限表本身提供了控制模型内算术的递增映射，内部良基图则用来构造集合及其幂集。论证无需 I3，也不依赖与 BMS 的比较。[证明导读](zermelo/README.zh-CN.md) · [Lean 定理](zermelo/lean/ZConclusion.lean) · [内核复核记录](zermelo/lean/verification.txt)

## BMS 给 $q(5)$ 的下界极为宽松，远在首行周期达到 32 之前，端点 $J_{13}(\gamma_{16})$ 就已容纳远超 BMS 的结构

这里 $F$ 是 FGH（fast-growing hierarchy，快速增长层级），$\lim(\mathrm{BMS})$ 是 BMS（Bashicu matrix system）的极限。把生成临界点从零开始递增编号为 $\gamma_0,\gamma_1,\ldots$。$J_a$ 表示生成嵌入 $j$ 的第 $a$ 个左幂。写 $J_{13}(\gamma_{16})=\gamma_N$，则在 ZFC + I3 下，

$$
\boxed{\displaystyle q(5)>N>F_C(6),\qquad C=\varepsilon_{\lim(\mathrm{BMS})+1}.}
$$

$\varepsilon_{\lim(\mathrm{BMS})}=\lim(\mathrm{BMS})$，所以 $C$ 是 BMS 极限之上的第一个 $\varepsilon$ 数。$F_C$ 取塔下界证明中的基本列。实际给出这个下界的是更小的端点 $b(\gamma_3)$，其中 $b=(J_{11}(J_3))(J_7)$。[FGH 下界](laver_table_lower_bounds/lower_endpoints/bms.zh-CN.md)

写 $\kappa_i$ 为 $j$ 的临界序列，其中 **$\kappa_2=\gamma_2$，$\kappa_3=\gamma_4$**。从 $q(5)$ 对应的临界点往下逐项比较，得到

$$
\begin{aligned}
\gamma_{q(5)-1}=\kappa_4
 &> J_5(\kappa_2)>J_7(\gamma_{256})>J_7(\kappa_3)\\
 &> J_9(\kappa_3)>J_{11}\bigl(J_{11}(\kappa_3)\bigr)>J_{10}(\kappa_3)\\
 &> J_{11}(\kappa_3)>J_{13}(\gamma_{16})\\
 &> b(\kappa_3)>b(\gamma_3)>\gamma_{F_C(6)}.
\end{aligned}
$$

整条链及最后的 FGH 下界有 ZFC + I3 下的纸面证明。高段若干比较另有有限表的 Lean 证明。[逐段出处](endpoints/README.zh-CN.md) · [最后一段的证明](laver_table_lower_bounds/lower_endpoints/bms.zh-CN.md)

### 同一问题的 BLP 下界

从 $b(\gamma_3)$ 继续往下，令 $e=b(j)$，可以逐一定位实际的 BLP 图案。

$$
\begin{aligned}
b(\gamma_3)
 &>\underbrace{b(\kappa_2)}_{25\text{ 行 BLP}}
  >\underbrace{e(\gamma_{1024})}_{7\text{ 行}}
  >\underbrace{e(\gamma_{513})}_{4\text{ 行}}\\
 &>\underbrace{e(\gamma_{512})}_{3\text{ 行}}
  >J_{11}(\gamma_3)=\gamma_{2^{2048}}.
\end{aligned}
$$

25 行端点 $b(\kappa_2)$ 的编号至少为 $2^{f(P_{25},8)}$，其中 $f$ 计入普通 BLP 后续规则的作用，包括补全。**我们猜想，反复补全会使 BLP 的实际增长远超 BMS。** 已经证明这些操作可以在该端点内实现。要比较两条下界的数值，还需要量化补出的行经过后续复制和修改，累计能贡献多大的增长。[25 行 BLP 及带标记版本](laver_table_lower_bounds/lower_endpoints/blp.zh-CN.md) · [七行、四行、三行的端点证明](endpoints/lower-blp-points.zh-CN.md)

## 第 11 行第 8 列的精确值

在 I3 下，$\displaystyle J_{11}(\gamma_3)=\gamma_{2^{2048}}$。把这个点的编号简写为 $11_{2.5}$，就有 $11_{2.5}=2^{2048}$。换成有限表的语言，采用模 $2^m$ 的编号，**第 11 行第 8 列恰在第 $2^{2048}+1$ 阶第一次非零**。这个等号已经 Lean 核验。[纸面证明](exact-values/j11-gamma3/proof.zh-CN.md) · [Lean 定理与重建方法](exact-values/j11-gamma3/README.zh-CN.md)

## 相关结果

- **第 11 行第 16 列。** 若第 $m$ 阶该表项非零，则 $F_{\lim(\mathrm{BMS})+1}(120)<v_2(A_m(11,16))<m$。只需该表项非零，已有 Lean 证明。[定理与假设](laver_table_lower_bounds/lower_endpoint_lean/README.zh-CN.md)
- **更大输入和基础引理。** 纸面证明还给出 $\lim(\mathrm{BMS})+\omega+1$ 层级上的大输入下界，以及从固定指标的 BMS 展开次数到增长函数值的比较。[动态 BMS 证明](laver_table_lower_bounds/02-bms-feedback.zh-CN.md) · [固定指标引理](laver_table_lower_bounds/common/bms-fixed-index.zh-CN.md)

下界论文与原有 Lean 工程取自序数记号仓库的同一个版本。本仓库收录了论文、较小端点 PDF 及辅助底稿的中英两版。[下界资料总目录](laver_table_lower_bounds/README.zh-CN.md) · [较小端点 PDF](laver_table_lower_bounds/lower_endpoints/README.zh-CN.md) · [来源版本](https://github.com/hzyhhzy/column-ordinal-notations-hzy/tree/dd652aea4ac52d901b22eeff83b4196f9e5f6312/laver_table_lower_bounds)
