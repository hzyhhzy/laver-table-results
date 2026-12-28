import YarnI3.RowSyntax

/-! The seven standard axioms at a label quotient. The slot proofs follow v30, F1PA/FixedAxioms. -/
namespace YarnI3
open F1PA.Labels F1PA.Labels.Board
open LTF.B LTF.B.Fm
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 9000
variable {X Y Z : Type} {B : Board X} {C : Board Y} {f : X → Y} {n : Nat}


open LaverReflection (N fixedZF)
open LTF.HUGE.Finite LTF.HUGE.Standard LTF.HUGE.Standard.Template
open LTF.B.FromTape.Source (Fixed)
open F1PA.Sets

theorem checked_fixed {r : X → X → Prop} (G : F1PA.Reading.Interpretation.Basic r)
    (p : Fm) (a : Fixed p.code) : TrueIn r p := by
  obtain ⟨z,h,e⟩ := a
  intro s
  have via {P : Prop} (g : P) (v : View r (N 0) s z P) : Holds r s p :=
    (v.atForm (e.trans (valNat F1PA.StdN.empty _))).mpr g
  simp only [fixedZF,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine via G.ext ?_
    apply View.all
    intro x
    apply View.all
    intro y
    apply View.imp
    · apply View.all
      intro z
      exact (View.mem Slot.top Slot.top.wk.wk).iff (View.mem Slot.top Slot.top.wk)
    exact View.eq Slot.top.wk Slot.top
  · refine via G.empty ?_
    apply View.ex
    intro o
    exact view_Empty Slot.top
  · refine via G.pairing ?_
    apply View.all
    intro x
    apply View.all
    intro y
    apply View.ex
    intro z
    exact view_Pair Slot.top Slot.top.wk.wk Slot.top.wk
  · refine via G.unions ?_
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
  · refine via G.power ?_
    apply View.all
    intro x
    apply View.ex
    intro y
    apply View.all
    intro z
    exact (View.mem Slot.top Slot.top.wk).iff (view_Sub Slot.top Slot.top.wk.wk)
  · refine via G.infinity ?_
    apply View.ex
    intro x
    exact view_Ind Slot.top
  refine via G.foundation ?_
  apply View.all
  intro x
  apply View.imp (view_Empty Slot.top).neg
  apply View.ex
  intro y
  apply View.both (View.mem Slot.top Slot.top.wk)
  apply View.all
  intro z
  exact (View.mem Slot.top Slot.top.wk).imp (View.mem Slot.top Slot.top.wk.wk).neg


end
end YarnI3
