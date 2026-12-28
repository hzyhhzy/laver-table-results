import F1PA.RenderPure

/-! Replace the temporary equality with the numeral formula, and move
the two existential quantifiers into translation order. -/
namespace F1PA.ZF
open LTF.A.Model
open LTF.B.FromTape.Source
open Formula
noncomputable section
set_option maxHeartbeats 1100000
variable {M : Type} [Ops M] {k : Kind} {x y i j u v p q r t z : M}
local infixr:40 " ⇒ " => Formula.imp

variable [IsPA M]
theorem fromEx (h : Formed k (exS x p)) : Formed k p :=
  of_neg (of_all (of_neg h))

theorem fromAnd (h : Formed k (andS p q)) : Formed k p ∧ Formed k q := by
  obtain ⟨l,r⟩ := of_imp (of_neg h)
  exact ⟨l,of_neg r⟩

theorem fresh_nat : Fresh .seg (num 2 : M) (Span.value Span.nat0) := by
  have a : (num 0 : M) ≠ num 2 := different zero_lt_two
  have b : (num 1 : M) ≠ num 2 := different (num_lt.mpr (by decide))
  rw [Span.value,Span.nat0,LaverReflection.natZ,LaverReflection.allZ,
    LaverReflection.joinZ,LaverReflection.inductiveSet,LaverReflection.joinZ,
    LaverReflection.inSet,LaverReflection.onSet,LaverReflection.exZ,LaverReflection.allZ,
    LaverReflection.memZ,ZCode.v_all,ZCode.v_imp,ZCode.v_and,ZCode.v_ex,ZCode.v_all,
    ZCode.v_mem,Sequence.v_inc,Sequence.v_inc,Sequence.v_inc,Span.vN]
  rw [← numeral,← numeral]
  exact ((Fresh.binder _ _ _).both (bound _ _ _) |>.imp (Fresh.mem a b)).all _

theorem displace {a g n p : Formula M k}
    (fa : Fresh k z a.code) (fg : Fresh k i g.code) (fn : Fresh k z n.code)
    (d : Pr (a ⇒ eqn k i z ⇒ g)) :
    Pr (ex i (conj a (ex z (conj (eqn k i z) (ex i (conj n p))))) ⇒
      ex i (conj n (ex z (conj g p)))) := by
  let R := ex i (conj n (ex z (conj g p)))
  let B := conj (eqn k i z) (ex i (conj n p))
  have fR : Fresh k i R.code := Fresh.binder k _ _
  have fZ : Fresh k z R.code := (fn.both (Fresh.binder k _ _)).ex _
  have h : Pr (g ⇒ ex i (conj n p) ⇒ R) := by
    apply use_ex _ fg fR
    apply Local.close; apply Local.discharge; apply Local.discharge
    have v := Local.first (conj n p) [g]
    have w := (Local.first g []).add (conj n p)
    exact .mp (.known (introEx _ _)) (v.left.pair
      (.mp (.known (introEx _ _)) (w.pair v.right)))
  have c : Pr (a ⇒ ex z B ⇒ R) := by
    apply use_ex _ fa fZ
    apply Local.close; apply Local.discharge; apply Local.discharge
    have v := Local.first B [a]
    have w := (Local.first a []).add B
    exact .mp (.mp (.known h) (.mp (.mp (.known d) w) v.left)) v.right
  apply elimEx _ fR
  apply Local.close; apply Local.discharge
  have v := Local.first (conj a (ex z B)) []
  exact .mp (.mp (.known c) v.left) v.right

theorem relocate {a g : M}
    (fa : onlyAt .seg (num 0) a) (fg : onlyAt .seg (num 2) g)
    (d : TheoremOf .seg (impS a (impS (equal (num 0) (num 2)) g)))
    (pr : TheoremOf .seg (guarded a Span.shifted)) :
    TheoremOf .seg (Span.output g) := by
  have eq : (closedCode Span.shifted : M) = exS (num 2) (andS (equal (num 0) (num 2))
      (exS (num 0) (andS (Span.value Span.nat0) (Span.value Span.rest)))) := by
    change Span.value Span.shifted = _
    unfold Span.value
    rw [Span.shifted,ZCode.v_ex,ZCode.v_and,ZCode.v_eq,ZCode.v_ex,ZCode.v_and,Span.vN,Span.vN]
    rfl
  rw [guarded,eq] at pr
  have wd := of_imp (typed d)
  have wp := fromAnd (fromEx (fromAnd (fromEx (fromAnd (fromEx (typed pr))).2)).2)
  have nz := different (zero_lt_two (M:=M))
  let A : Formula M .seg := ⟨a,wd.1⟩
  let G : Formula M .seg := ⟨g,(of_imp wd.2).2⟩
  let N : Formula M .seg := ⟨_,wp.1⟩
  let P : Formula M .seg := ⟨_,wp.2⟩
  exact MP (displace (a:=A) (g:=G) (n:=N) (p:=P) (i:=num 0) (z:=num 2)
    (fa _ nz) (fg _ nz.symm) fresh_nat d) pr

end
end F1PA.ZF
