import YarnBridge.RankTotal

/-! Collect least stages into a graph by separation on a product. This construction uses the ground extension's ZF operations and does not require choice in that extension. -/
namespace YarnBridge
open F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.B LTF.B.Fm
open LaverReflection (N T Z)
open LTF.CHOICE
open YarnI3 YarnI3.FiniteLift
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
variable {X Y U : Type} {r : X → X → Prop} {s : Y → Y → Prop} {t : U → U → Prop}

namespace Tree
variable {x y z a b c f g p q v w A B D W H : X}
open Collapse
variable {δ i j h : X} {B₀ : Collapse.Sets r}

theorem scoring (S : Collapse.Sets r) (reg : RegularOn r A δ) (o : LTF.G.Ordinal r δ)
    (nonempty : ∃ b, r b δ) (wf : WF r w A) : ∃ f, Score r w A δ f := by
  obtain ⟨h,v,m⟩ := peel S o w A
  have k := total S reg o nonempty wf v m
  have someFirst (x) (a : r x A) : ∃ i, r i δ ∧ First r (Appears r h) x i :=
    S.least (P:=Appears r h x) (appearsDef h (.param x) .root) o.1 (k x a)
  have one (x) (_ : r x A) i j (l : r i δ) (b : r j δ)
      (u : First r (Appears r h) x i) (t : First r (Appears r h) x j) : i = j := by
    rcases o.2.2 i j l b with e|e|e
    · exact e
    · exact (t.2 _ e u.1).elim
    exact (u.2 _ e t.1).elim
  obtain ⟨f,g,d⟩ := S.collect (firstFormula (appearsDef h)) someFirst one
  refine ⟨f,maps.mpr g,?_⟩
  intro x y a b u t e
  obtain ⟨_,la,⟨z,q,p⟩,_⟩ := (d _ _).mp u
  obtain ⟨ya,lb,_,no⟩ := (d _ _).mp t
  obtain ⟨i,l,c⟩ := ((before S v q).mp p).2 _ ya e
  rcases o.2.2 i b (o.1 _ la _ l) lb with eq|a|a
  · rwa [← eq]
  · exact (no _ a c).elim
  exact o.2.1 _ la _ l _ a

end Tree

end
end YarnBridge
