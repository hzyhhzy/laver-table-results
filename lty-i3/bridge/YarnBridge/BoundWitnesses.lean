import YarnBridge.Formula

/-! Bound the witnesses for a binary pure predicate in one critical stage, with no uniformization or choice inside the ground. -/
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

open LTF.B.ZFHelpers (span above)
open scoped F1PA.Sets.World
attribute [local instance] World.pa
variable {A : World X} (C : Witness A)

theorem collect_binary {P : InSet A.rel C.v → InSet A.rel C.v → Prop}
    (d : TypedPure (Rel A.rel C.v) id (fun z : InSet A.rel C.v × InSet A.rel C.v => P z.2 z.1)) (a : InSet A.rel C.v) :
    ∃ b, ∀ x, Rel A.rel C.v x a → (∃ y, P x y) → ∃ y, Rel A.rel C.v y b ∧ P x y := by
  obtain ⟨v,p,h⟩ := binary_image a d
  obtain ⟨i,s,t⟩ := C.tuple (setAt v 0 a) (span p + 1)
  let J := C.groundMap i
  have e : J.fn (s 0) = a := by simpa [setAt] using t 0 (Nat.zero_lt_succ _)
  have l : A.rel a.val (C.V i) := by rw [← e]; exact (s 0).property
  refine ⟨⟨C.V i,C.chain.inside i⟩,fun x hx g => ?_⟩
  let u : InSet A.rel (C.V i) := ⟨x.val,(C.frame i).trans _ l _ hx⟩
  have b (y : InSet A.rel C.v) :
      Holds (Rel A.rel C.v) (setAt (fun j => J.fn (setAt s 0 u j)) 1 y) p ↔ P x y := by
    refine (holds_congr p ?_).trans (h x y)
    intro j f
    have l' : j < span p := Nat.lt_of_not_le fun k => by rw [above k] at f; contradiction
    by_cases w : j = 1
    · simp [w,setAt]
    by_cases z : j = 0
    · subst j
      rfl
    have o : J.fn (s j) = v j := by
      simpa only [setAt,ite_eq_right z] using t j (Nat.lt_succ_of_lt l')
    simp [setAt,w,z,o]
  obtain ⟨y,m⟩ := g
  obtain ⟨z,vz⟩ := (isElem J).reflect (setAt s 0 u) p 1 ⟨y,(b _).mpr m⟩
  exact ⟨J.fn z,z.property,(b _).mp vz⟩

end
end YarnBridge
