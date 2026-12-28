import YarnBridge.BaseSets
import YarnBridge.BoundWitnesses
import YarnHu.LTF.CHOICE.Collection

/-! Hu's Base holds both on the union and on every critical stage. At a stage the corresponding collection assertion is reflected from the union. -/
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

open scoped F1PA.Sets.World
attribute [local instance] World.pa
variable {A : World X} (C : Witness A)

open LTF.B.ZFHelpers (span above exF andF)

theorem groundBase : Base C.mem := by
  refine ⟨ground_sets C,?_⟩
  intro P d a
  exact collect_binary C (P:=P) (d (.wk .root) .top) a

def CollectAx (p : Fm) : Fm :=
  exF (span p + 3) (.all 0 (.imp (.mem 0 (span p + 2)) (.imp (exF 1 p)
    (exF 1 (andF (.mem 1 (span p + 3)) p)))))

theorem collectAx (a : X) (p : Fm) (v : Nat → X) :
    Holds r (setAt v (span p + 2) a) (CollectAx p) ↔
      ∃ b, ∀ x, r x a → (∃ y, Holds r (setAt (setAt v 0 x) 1 y) p) →
        ∃ y, r y b ∧ Holds r (setAt (setAt v 0 x) 1 y) p := by
  have e (b x y : X) :
      Holds r (setAt (setAt (setAt (setAt v (span p + 2) a) (span p + 3) b) 0 x) 1 y) p ↔
        Holds r (setAt (setAt v 0 x) 1 y) p := by
    apply holds_congr
    intro j f
    have m : j < span p := Nat.lt_of_not_le fun k => by rw [above k] at f; contradiction
    simp [setAt,show j ≠ span p + 3 by omega,show j ≠ span p + 2 by omega]
  simp only [CollectAx,Holds,holds_exF,holds_andF,e]
  simp [setAt]

theorem stage_collect (i : A.NatIn) : Collect (Rel A.rel (C.V i)) := by
  intro P d a
  obtain ⟨v,p,t⟩ := binary_image a (P:=P) (d (.wk .root) .top)
  simp only [← t]
  apply (collectAx a p v).mp
  let J := C.groundMap i
  apply (J.preserves _ _).mpr
  have e : (fun j => J.fn (setAt v (span p + 2) a j)) =
      setAt (fun j => J.fn (v j)) (span p + 2) (J.fn a) := by
    funext j
    unfold setAt
    split <;> rfl
  rw [e,collectAx]
  refine ⟨C.stage i,fun x hx h => ?_⟩
  let u : InSet A.rel (C.V i) := ⟨x.val,(C.frame i).trans _ a.property _ hx⟩
  have w : setAt (fun j => J.fn (v j)) 0 x = (fun j => J.fn (setAt v 0 u j)) := by
    funext j
    unfold setAt
    split <;> rfl
  rw [w] at h ⊢
  obtain ⟨y,g⟩ := (isElem J).reflect (setAt v 0 u) p 1 h
  exact ⟨J.fn y,y.property,g⟩

theorem stageBase (i : A.NatIn) : Base (Rel A.rel (C.V i)) :=
  ⟨stage_sets C i,stage_collect C i⟩

end
end YarnBridge
