import F1PA.GraphFromRecords
/-! The internal set of formulas exists even before we know that
there is a single elementary set map. -/
namespace F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.A.Model (Ops IsPA num S add le lt lt_succ_self lt_succ le_of_lt le_trans le_refl
  le_of_not_lt lt_of_lt_of_le lt_of_le_of_lt zero_le add_zero zero_add add_succ succ_add
  add_comm lt_trans add_le_add_left le_add_left le_add_right lt_irrefl not_lt_of_le
  zero_or_succ succ_inj)
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500
variable {X M I : Type} {r : X → X → Prop} {w v l k p g f u x y z a b c e j : X}
variable {Γ : Scope I X} [Ops M] {A : Presentation r w M}
variable {i n t m o d : M}

variable {D E Y Z B U V W F H J L N P Q T : X}

open LTF.HUGE.Standard.Template (View Slot)
open LaverReflection (joinZ impS iffS allZ maps onSet atZ satisfaction)
local infixr:30 " →ₛ " => joinZ impS

open LaverReflection (closedUnder memZ)

theorem Frame.available (H : Frame r V) : Available r := by
  intro a h
  obtain ⟨D,g⟩ := cut H.zf V (i:=LaverReflection.N 2) (s:=fun _ => a)
    (φ:=allZ fun b => closedUnder (LaverReflection.N 1) b →ₛ memZ (LaverReflection.N 0) b)
    (P:=fun x => ∀ b, Closed r a b → r x b) (by
      intro x
      apply View.all; intro b
      apply View.imp
      · exact view_Closed ⟨by decide,rfl⟩ Slot.top
      exact View.mem ⟨by decide,rfl⟩ Slot.top)
  have u := H.closed_self (H.trans _ (H.nat_mem h))
  refine ⟨D,⟨?_,?_,?_,?_⟩,fun b q x e => ((g x).mp e).2 b q⟩
  · intro x y z t
    exact (g _).mpr ⟨u.1 _ _ _ t,fun b q => q.1 _ _ _ t⟩
  · rintro x y ⟨e,t⟩
    obtain ⟨p,w⟩ := (g _).mp e
    exact (g _).mpr ⟨u.2.1 _ _ ⟨p,t⟩,fun b q => q.2.1 _ _ ⟨w b q,t⟩⟩
  · rintro x y z ⟨e,f,t⟩
    obtain ⟨p,w⟩ := (g _).mp e
    obtain ⟨m,n⟩ := (g _).mp f
    exact (g _).mpr ⟨u.2.2.1 _ _ _ ⟨p,m,t⟩,fun b q => q.2.2.1 _ _ _ ⟨w b q,n b q,t⟩⟩
  rintro x y z ⟨e,f,t⟩
  obtain ⟨m,n⟩ := (g _).mp f
  exact (g _).mpr ⟨u.2.2.2 _ _ _ ⟨e,m,t⟩,fun b q => q.2.2.2 _ _ _ ⟨e,n b q,t⟩⟩


end
end F1PA.Sets

