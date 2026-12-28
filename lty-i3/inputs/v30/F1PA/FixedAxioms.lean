import F1PA.OuterViews
/-! Seven fixed axioms using precisely the codes in the proof predicate. -/
namespace F1PA.Reading
open LTF.A.Model
open LTF.A.Model.Sequence
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
variable {M : Type} [Ops M]
variable {a b c d e f g h i j k l n m x y z q t u : M}

open LTF.HUGE.Standard.Template
open LaverReflection (fixedZF N)
open F1PA.Sets (Ind Sub Empty Pair view_Pair view_Sub view_Ind view_Empty)
open LTF.B.FromTape.Source (Fixed closedCode)
namespace Interpretation
variable {X : Type}

structure Basic (r : X → X → Prop) : Prop where
  ext : ∀ x y, (∀ z, r z x ↔ r z y) → x = y
  empty : ∃ x, Empty r x
  pairing : ∀ x y, ∃ z, Pair r z x y
  unions : ∀ x, ∃ y, ∀ z, r z y ↔ ∃ u, r u x ∧ r z u
  power : ∀ x, ∃ y, ∀ z, r z y ↔ Sub r z x
  infinity : ∃ x, Ind r x
  foundation : ∀ x, ¬Empty r x → ∃ y, r y x ∧ ∀ z, r z y → ¬r z x

variable (V : Interpretation M X) [IsPA M]
theorem fixed_ok (B : Basic V.mem) (p : M) (e : Fixed p) : V.TrueAtAll p := by
  obtain ⟨a,h,rfl⟩ := e
  intro s g
  simp only [fixedZF,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine (V.view g (p:=fixedZF[0]) (i:=N 0) ?_).mpr B.ext
    apply View.all
    intro x
    apply View.all
    intro y
    apply View.imp
    · apply View.all
      intro z
      exact (View.mem Slot.top Slot.top.wk.wk).iff (View.mem Slot.top Slot.top.wk)
    exact View.eq Slot.top.wk Slot.top
  · refine (V.view g (p:=fixedZF[1]) (i:=N 0) ?_).mpr B.empty
    apply View.ex
    intro o
    exact view_Empty Slot.top
  · refine (V.view g (p:=fixedZF[2]) (i:=N 0) ?_).mpr B.pairing
    apply View.all
    intro x
    apply View.all
    intro y
    apply View.ex
    intro z
    exact view_Pair Slot.top Slot.top.wk.wk Slot.top.wk
  · refine (V.view g (p:=fixedZF[3]) (i:=N 0) ?_).mpr B.unions
    apply View.all
    intro x
    apply View.ex
    intro y
    apply View.all
    intro z
    apply View.iff (View.mem Slot.top Slot.top.wk)
    apply View.ex
    intro u
    exact (View.mem Slot.top Slot.top.wk.wk.wk).both (View.mem Slot.top.wk Slot.top)
  · refine (V.view g (p:=fixedZF[4]) (i:=N 0) ?_).mpr B.power
    apply View.all
    intro x
    apply View.ex
    intro y
    apply View.all
    intro z
    exact (View.mem Slot.top Slot.top.wk).iff (view_Sub Slot.top Slot.top.wk.wk)
  · refine (V.view g (p:=fixedZF[5]) (i:=N 0) ?_).mpr B.infinity
    apply View.ex
    intro x
    exact view_Ind Slot.top
  refine (V.view g (p:=fixedZF[6]) (i:=N 0) ?_).mpr B.foundation
  apply View.all
  intro x
  apply View.imp (view_Empty Slot.top).neg
  apply View.ex
  intro y
  apply View.both (View.mem Slot.top Slot.top.wk)
  apply View.all
  intro z
  exact (View.mem Slot.top Slot.top.wk).imp (View.mem Slot.top Slot.top.wk.wk).neg

end Interpretation

end
end F1PA.Reading

