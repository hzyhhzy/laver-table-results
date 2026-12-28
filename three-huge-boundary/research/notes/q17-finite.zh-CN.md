# 单靠有限表即可得到 q(17) 的 3-huge 短证明下界

[研究记录目录](../INDEX.md) · [当前结论与未决问题](../README.zh-CN.md) · [Lean 版本](../lean/README.zh-CN.md)

本工程在有限表里直接证明短证明下界。所有有限表引理和两条逻辑推论已在 Lean 中验证。

## 结论

令 $q(k)$ 为普通二进制 Laver 表首行周期首次达到 $2^k$ 的阶数。固定理论 $T_3=\mathrm{ZFC}+\text{存在一个 3-huge 基数}$，用[纯成员语言的 Hilbert 证明](../../lean/CertMembershipResult.lean)。两种预算分别是

$$
 L_t=f_{\varepsilon_0}(120),\qquad L_l=f_{\varepsilon_0}(119).
$$

$L_t$ 用于树形推导，$L_l$ 用于允许引用已有行的证明。后者超过 $2\uparrow\uparrow10$。记 $W_t,W_l$ 为相应预算内可证明的有界矩阵算术存在句的最小见证数的最大值，空集时添 0。

1. **假设某张有限表首行周期达到或超过 $2^{17}$。** 令 $r$ 为表乘积 $6\ast(3\ast128)$ 首次非零的表阶。则 $r$ 存在，且

   $$
   \max(W_t,W_l)<r<q(17).
   $$

   因此规定的 $q(17)$ 存在句在 $T_3$ 中没有预算内的证明。此断言不含任何外部大基数假设。
2. **只假设一个 3-huge 基数存在。** 不预设事件发生，也可断言该存在句没有预算内的 $T_3$ 证明。理由是任何这样的证明都将由可靠性给出第 1 条所需要的有限事件。
3. 若还希望直接保证 $q(17)$ 存在，另有一份以 4-huge 为前提的证明，本包仅收录有限比较和短证明下界。上两条不需要这一保证。

本文的证明长度下界允许更长的证明。它没有判定 $T_3$ 还能用短证明解决 $q(6),\ldots,q(16)$ 中的哪几项。

## 1. 约定及基本等式

在 $A_m$ 中记 $f_a(k)=v_m(a\ast2^k)$，零的读数为 $m$。同一行也用于表示它的作用。串写表示作用复合，$\ast$ 是表乘法。取

$$
 j=1,\quad B=2,\quad R=3,\quad U=4,\quad V=5,\quad P=6,\quad Y=7,\quad
 K=j(4),\quad A=Y(2).
$$

例如 $P(R(7))$ 就是 $6\ast(3\ast128)$ 的二进赋值。读数在投影中截断，行作用保序、在输出未到顶时严格保序。写 $\sigma a=v_m(a)$，$a\equiv_t b$ 表示模 $2^t$ 同余。会用到

$$
 \sigma(a\ast b)=a(\sigma b),\qquad (a\ast b)(a(i))=a(b(i)).
$$

$a$ 固定小于 $\sigma a$ 的下标，$a\ast b\equiv_{\sigma a} b$。若 $b\equiv_t c$，则 $a\ast b\equiv_{a(t)}a\ast c$。同余到 $t$ 的两行只要一边的读数**严格小于** $t$，就能原样换到另一边。见 [Actions](../../lean/Q5Bounds/Tables/Actions.lean)、[AtlasBase](../../lean/Q5Bounds/Q5/Lower/AtlasBase.lean)。

为给出最上端的估计，设 $j(16)<m$，于是 $17\le m$。在 $A_{17}$ 核对的低位值包括

$$
\begin{aligned}
 &(j(0),j(1),j(2),j(3))=(1,2,4,8),\\
 &B(2)=R(2)=4,\quad B(3)=6,\quad R(1)=3,\quad R(3)=5,\\
 &U(2)=3,\quad U(3)=4,\quad V(1)=P(1)=3,\quad Y(0)=3,\quad Y(1)=4.
\end{aligned}
$$

协变性逐行给出 $B(4)=R(4)=U(4)=V(3)=K$ 和

$$
 P(3)=V(2),\qquad Y(3)=P(2),\qquad R(6)=B(8)=j(8),\qquad U(5)=R(8).
$$

以下不必算出 $A$ 的精确值，用 $A\ge17$ 即可。

## 2. 首行到第 3 行

置

$$
 T=j\ast B=B\ast B=R\ast R,\quad S=j\ast T=B\ast T=R\ast T,\quad X=T\ast j.
$$

这些乘法等式来自左自分配。由 $A_{17}$ 有 $T\equiv_{17}12,\ X(2)=16,\ T(2)=4$。因此 $\sigma S=4,\ S(4)=K$。分别沿 $j,B,R$ 搬运 $X(2)=16$，得到

$$
 j(16)=(S\ast B)(4),\quad B(16)=(S\ast R)(4),\quad R(16)=(S\ast U)(4).
$$

依次取 $H=S\ast B,S\ast R$。两次都有 $H(2)=K>4$。只要 $H(4)<m$，

$$
 (H\ast j)(4)<(H\ast j)(H(2))=H(4).
$$

又 $S\ast j\equiv_4 j$，沿 $H$ 搬运后，上式左侧可以换成 $(H\ast(S\ast j))(4)$，这就是下一行的值。由此

$$
 R(16)<B(16)<j(16).
$$

对应 [RowSixteen.lean](../../lean/RowSixteen.lean)。

## 3. 第 4、5 行的关键一步

小表有 $j\ast R\equiv_{16}14$，且 $14(4)=16$。对任意 $a$，令 $b=a\ast j$，则

$$
 Z=a\ast(j\ast R)=b\ast(a\ast R)\equiv_{a(16)}a\ast14=Z'.
$$

这里把 $j\ast R$ 换成 $14$ 的目的，是使上界在输入 4 处**恰为** 16。两者模 $2^{17}$ 已经不同。

先取 $a=R,b=U$。此时 $Z=U\ast T$，$Z(3)=U(4)=K$。因 $K<R(16)$，故 $Z'(3)=K$。而

$$
 Z'(K)=R(14(4))=R(16)<m .
$$

使用 $V(3)=K$，

$$
 (Z'\ast V)(3)<(Z'\ast V)(Z'(3))=Z'(K)=R(16).
$$

取得这个严格界后，才把 $Z'$ 换回 $Z$。由 $(Z\ast V)(3)=U((T\ast j)(2))=U(16)$，得 $U(16)<R(16)$。

再取 $a=U,b=V$。此时 $Z=V\ast(U\ast R)$，$Z'(K)=U(16)$，且 $V(2)<V(3)=K$。于是

$$
 V((U\ast R)(2))=Z(V(2))=Z'(V(2))<U(16).
$$

还需 $A\le (U\ast R)(2)$。由 $A\le P(2)\le V(2)$ 及 $\sigma U=2$，两次用 $U\ast j\equiv_2 j$ 搬运，有 $U\ast2\equiv_A6$，再有 $U\ast3\equiv_A7$。若 $(U\ast3)(2)<A$，就与 $7(2)=A$ 矛盾。合起来

$$
 V(A)<U(16)<R(16).
$$

对应 [Flip14.lean](../../lean/Flip14.lean)。

## 4. 把第 6 行的两个读数放进来

小表等式 $R\equiv_3 j\circ j$ 和 $R(1)=3$ 给出以下双重迭代界。若 $\beta<E(1)$ 且 $E(3)<m$，

$$
 (E\ast j)^2(\beta)=(E\ast R)(\beta)<(E\ast R)(E(1))=E(3).
$$

先证右侧的严格不等式，再用同余搬运得到左端等式。取 $(E,\beta)=(V,2),(P,2)$。因 $P(2)\ge A>4$，有

$$
 P(4)<K,\qquad Y(A)<P(3).
$$

关键的小表值是 $(j\ast V)(3)=10$。由 $V\ast V=U\ast B$ 及 $U(3)=4$，得 $(V\ast V)(4)=U(6)$。于是

$$
\begin{aligned}
 P(U(6))&=(P\ast(V\ast V))(P(4))\\
        &=(V\ast(j\ast V))(P(4))\\
        &<(V\ast(j\ast V))(V(3))=V(10)<V(A).
\end{aligned}
$$

由于 $R(8)=U(5)\le U(6)$，已经有 $P(R(7))<P(R(8))<V(10)$。另一方面，给 $Y(A)<P(3)$ 再施两次 $Y$，得

$$
 Y^3(A)<P(j(8))=P(R(6)).
$$

合并得纯有限表不等式

$$
\boxed{\begin{aligned}
 Y^3(A)&<P(R(6))<P(R(7))<P(R(8))\\
       &<V(10)<V(A)<U(16)<R(16)<B(16)<j(16).
\end{aligned}}
$$

对应 [PurePivot.lean](../../lean/PurePivot.lean) 与 [R7Relay.lean](../../lean/R7Relay.lean)。这些比较都以最右端未饱和为条件，所需的严格性从右向左依次获得。

## 5. 用 $6\ast(3\ast128)$ 支付全部证明解释所需的有限图

上面已经能比较 $Y^3(A)$ 与 $j(16)$，但还需要在其上方作插值。原证明的代价用到了 $Y^3(f_8(6))$。这里使用不同的两段行作用。

在任意一张满足 $P(R(7))<m$ 的表里工作。此条件自动给出 $17\le m$，因为在 $A_{17}$ 中 $j(8)$ 已经饱和，而高表中 $j(8)=R(6)\le P(R(7))$。还可得 $K\le j(8)<m$。故第 1 节的低位事实、第 4 节的双重迭代界以及 $Y^3(A)<P(R(6))$ 都可使用。置 $\xi=f_9(3)$。

**第一段。** 取 $F=Y\ast15,\ L=F\ast j$。由 $\sigma F=3$，$F$ 固定 $0,1,2$，且

$$
 F(3)=Y(4),\quad F(4)=Y(5),\quad F(A)=Y(6).
$$

这是因为第 15 行从 0 开始的三个读数是 $4,5,6$。因此

$$
 L(0)=1,\quad L(1)=2,\quad L(2)=Y(5)>Y(3)=P(2).
$$

再由 $f_8(3)=4$ 及协变性，

$$
 \xi\le f_9(4)=f_8(8)\le f_8(A)=Y(4)=F(3).
$$

于是

$$
 L(\xi)\le L(F(3))=F(8)\le F(A)=Y(6)\le Y(A)<P(3).
$$

**第二段。** 取 $D=(P\circ R)\ast63$。第 63 行首动点为 0，最初两个读数是 6、7。结合 $R(0)=2,R(1)=3$，恰有

$$
 \sigma D=P(2),\qquad D(P(2))=P(R(6)),\qquad D(P(3))=P(R(7)).
$$

所以 $E=D\circ L$ 满足

$$
 E(0)=1,\qquad E(1)=2,\qquad Y^3(A)<E(2),\qquad E(\xi)<m .
$$

这一构造只需要 $E$ 在原网格的最后一个点有余量。原网格终点至多 $\xi$，即使 $E(Y^3(A))$ 无法保证未饱和也不影响证明。

[原六边图引理](../lean/fine/ThirdDiagram.lean)的 grid3 使用上面四条条件以及原有的四点网格和分点插值。把 $E$ 用于首段的插入，在 $E(2)$ 的下方保留公开图，在 $E(\xi)$ 的下方保留整个网格。具体实现见 [R7Funding.lean](../lean/fine/R7Funding.lean) 的 scaleR7、fundedR7 和 r7funding。这里直接复用原反射解释器，没有修改被计价的理论和语句。

## 6. 逻辑推论

假设 $q(17)$ 存在，在首次达到该周期的表中用第 4 节的严格界。$r=P(R(7))+1$ 是 $6\ast(3\ast128)$ 首次非零的阶数，因为读数在投影时取最小值。故 $r<j(16)+1=q(17)$。第 5 节给出阶数 $r$ 处的全部有限图，依[原反射定理](../lean/fine/FinalThird.lean)，两种预算内的有界存在句都有严格小于 $r$ 的见证。由此得 $W_t,W_l<r$。

[具体存在句](../../lean/CertCases.lean)中的每个真实见证都给出某个表阶 $d$，满足 $d$ 不大于该见证且首行周期至少 $2^{17}$。因此这个见证至少是 $q(17)$，与上述严格界矛盾。这一步只用有限事件作前提。

在外部假设 $H(3)$ 时，若有一份预算内的证明，[可靠性](../../lean/CertSound.lean)给出同一个存在句的真实见证，由上一段即得矛盾。逻辑上这个推论不要求事先知道事件为真，也不声称从 $H(3)$ 推出了它的真假。

## 7. 形式化范围

[FiniteSeventeen.lean](../lean/fine/FiniteSeventeen.lean) 的三个主定理为 pure17、long_if_exists、long_under_three。前两条分别以单张有限表的未饱和读数、某张表的周期达到阈值为前提。最后一条以一个 3-huge 基数为前提，结论按纯成员语言计价。573 个本地模块已通过 Lean 4.33.1，三个定理的公理清单只有 propext、Classical.choice、Quot.sound。[依赖审计](../records/q17-finite-dependencies.txt)检查了 45,701 个本地定理，新增公理数为零。

## 精确量词与预算

[Theory3](../../lean/CertMembershipTheory.lean) 是带等号的纯隶属语言中的一阶理论。除 ZFC 外，唯一增加的非逻辑公理是一个 3-huge 基数的测度表述。[theory_in_sets](../../lean/CertMembershipSemantics.lean) 在 Lean 的集合宇宙中核对了其语义。

- 树形 Hilbert 推导按 [cost](../../lean/CertMembershipCost.lean) 计，预算 $L_{\rm tree}=f_{\varepsilon_0}(120)$。
- 允许复用已有行的 Hilbert 证明按 [Written](../../lean/CertMembershipLines.lean) 的总书写成本计，预算 $L_{\rm lines}=f_{\varepsilon_0}(119)$。这里计入公式、上下文和必要的推理数据。允许多次引用同一行。该预算已超过 $2\uparrow\uparrow10$。
- 两个数中的 $f_{\varepsilon_0}$ 都用 [Hierarchy.fastEpsilon](../../lean/Q5Bounds/Q5/Lower/Cantor.lean) 的基本列和迭代约定。

[具体编码](../../lean/CertCases.lean)中的矩阵 seventeen 经存在量词封闭后得到目标语句。[Long](../../lean/CertMembershipResult.lean) 还包括该句大小严格小于 $2^{64}$。原命题与目标语句在 Lean 集合宇宙中的等价性由 [seventeen_in_sets](../../lean/CertMembershipSemantics.lean) 核对。证明长度结论只对这里指定的语句与演算作断言。

## 当时的核验

见[记录](../records/q17-finite-dependencies.txt)。本文的源文件按当时的版本单独存档。

## 来源

这份工程沿用 [laver-table-results 的 2-huge 下界](https://github.com/hzyhhzy/laver-table-results/tree/2c2f42a441600f5ccd8becdb496a7688525d76c9/two-huge) 及 [3-huge 上界](https://github.com/hzyhhzy/laver-table-results/tree/87ce95c095c13f36979001b8568db7c0a72a6381/three-huge) 的工作。Hilbert 编码、反射、强迫与有限表方法源于 [Adam P. Goucher 的 q5_bounds](https://github.com/apgoucher/q5_bounds/tree/4997b0cf25f2ae8cf2633c07cab80b379aacd09c)。一阶逻辑基础沿用 [BMS-Well-Ordering-Lean](https://github.com/EgoFakeFantasy/BMS-Well-Ordering-Lean) 分发的 YesMetaZFC 片段，附 [NOTICE](../../lean/Q5Bounds/Foundation/NOTICE) 与 [LICENSE](../../lean/Q5Bounds/Foundation/LICENSE)。
