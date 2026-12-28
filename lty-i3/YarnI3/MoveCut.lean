import YarnI3.Stability
import YarnI3.RelativeMap
import YarnI3.Transitive

/-! Relativization for moved cutoffs. Only the classes of the two bounds have to agree. -/
namespace YarnI3
open YarnI3.Dyadic F1PA.Machine Scene LTF.HUGE.Finite Label
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {H : Periods} {P Q S T : Domain H} {W : Scene H} {i j k : W.Ix}
  {n m a q : Nat}

namespace SortOf
variable {A B C D : SortOf H} {u : Coordinated P}

open F1PA.Labels F1PA.Labels.Cut F1PA.Labels.Board
namespace Ambient
variable (V : Ambient u) {x y : Obj u}

def move (h : (V.h x).Same y) (t : Seg V.space x) : Seg V.space y :=
  ⟨V.h t.val,(Obj.same_lower (Obj.same_rfl _) h).mp ((V.lower _ _).mp t.property)⟩

theorem boundary_congr {Y : Type} {p : Cut.Formula Y (Obj u) Unit n}
    (h : Cut.Test V.space.bare p) (e : x.Same y) (r : Y → Obj u) (s : Vars (Obj u) n) :
    p r s x () ↔ p r s y () := by
  induction h with
  | eq | mem | tri | atom => rfl
  | neg _ a => exact not_congr (a s)
  | both _ _ a b => exact and_congr (a s) (b s)
  | either _ _ a b => exact or_congr (a s) (b s)
  | arr _ _ a b => exact imp_congr (a s) (b s)
  | iff _ _ a b => exact iff_congr (a s) (b s)
  | ex _ a => exact exists_congr fun t =>
      and_congr (Obj.same_lower (Obj.same_rfl t) e) (a (Cut.bind s t))
  | all _ a => exact forall_congr' fun t =>
      imp_congr (Obj.same_lower (Obj.same_rfl t) e) (a (Cut.bind s t))

theorem transported (h : (V.h x).Same y) :
    RowModel.IsMap (V.space.board x) (V.space.board y) (V.move h) := by
  intro P Q m
  obtain ⟨T,k,a,b⟩ := RelativeMap.relativize (A := V.space) (E := V.space.bare)
    (f := V.move h) (p := ()) m
  obtain ⟨l,z⟩ := k.slots
  let Γ : Slots Bool (Obj u) := fun p => V.h (p false) = p true
  let r : Bool → Seg V.space x → Obj u := fun i t => if i then V.h t.val else t.val
  let c : Bool → Obj u := fun i => if i then V.h x else x
  have g := z (Γ := Γ) r (fun _ => Fin.elim0) c (fun _ _ => rfl) (fun j => j.elim0) rfl
  have d := V.mirror g false true (fun _ e => e)
  have nil : ∀ t : Obj u, unbox (A := V.space) (c := t)
      (Fin.elim0 : Vars (Seg V.space t) 0) = Fin.elim0 := fun _ => funext fun i => i.elim0
  specialize a Fin.elim0
  specialize b Fin.elim0
  rw [nil] at a b
  exact a.trans (d.trans ((V.boundary_congr k h (r true) Fin.elim0).trans b.symm))

end Ambient

end SortOf

end
end YarnI3
