import YarnI3.SetDigits

/-! Unary formulas on a bounded board give observed numerical predicates. In particular membership in an arbitrary parameter set is covered. -/
namespace YarnI3
open YarnI3.Dyadic F1PA.Machine Scene LTF.HUGE.Finite Label
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {H : Periods} {P Q T : Domain H} {W : Scene H} {i j k : W.Ix}
  {n m a q : Nat} {C : Nat → Nat → Nat} {D : W.Route i j} {E : W.Route j k}

namespace ArrayRows
variable {G : Matrix H} {b : Bool} {U V : Col}

open Concrete SortOf
variable {u : Coordinated (names H)}

namespace Model
variable (M : Model H)

open LTF.A.Model (S le lt pair mul)

open F1PA.Sets
open F1PA.Labels F1PA.Labels.Board

theorem unary_test (n : Nat) (p : M.Ln n → Prop)
    (k : Rows.Same (M.Bn n) (M.Bn n) id (n := 1) (fun e => p (e 0)) (fun e => p (e 0))) :
    ∃ q : Obj M.u → Prop, Ambient.Testable q ∧ ∀ x, p x ↔ q x.val := by
  obtain ⟨T,h,e,_⟩ := RelativeMap.relativize (A := M.base.space)
    (E := M.base.space.bare) (c := M.pilot.step n) (d := M.pilot.step n) (p := ()) (f := id) k
  obtain ⟨_,a⟩ := h.slots
  let q (x : Obj M.u) := T Subtype.val (Cut.unitVec x) (M.pilot.step n) ()
  refine ⟨q,M.base.ordinary ?_,fun x => ?_⟩
  · exact a (fun _ => Subtype.val) (fun x => Cut.unitVec x) (fun _ => M.pilot.step n)
      (fun _ _ => Cut.One.lit _) (Cut.index_one .self) (.lit _)
  apply (e (Cut.unitVec x)).trans
  have s : Cut.unbox (A := M.base.space) (c := M.pilot.step n)
      (Cut.unitVec x) = Cut.unitVec x.val := by
    funext i; exact Fin.cases rfl (fun j => j.elim0) i
  rw [s]

theorem unary_observed (n : Nat) (p : M.Ln n → Prop)
    (k : Rows.Same (M.Bn n) (M.Bn n) id (n := 1) (fun e => p (e 0)) (fun e => p (e 0))) :
    M.arith.Observed (fun i => p (M.numeralLabel n i)) := by
  obtain ⟨q,h,e⟩ := M.unary_test n p k
  exact (M.observed h).congr (fun i => (e (M.numeralLabel n i)).symm)

theorem in_observed (n : Nat) (x : M.N n) :
    M.arith.Observed (fun i => M.R n (M.bar n i) x) := by
  obtain ⟨a,g,rfl⟩ := (M.pilot.row n).represent x
  have k : Rows.Same (M.Bn n) (M.Bn n) id (n := 1)
      (fun e => (M.Bn n).Member (e 0) a) (fun e => (M.Bn n).Member (e 0) a) := by
    unfold Member Sim Bisim Matches Board.rel
    mirror_formula
  exact (M.unary_observed n (fun b => (M.Bn n).Member b a) k).congr fun i =>
    ((M.pilot.row n).in_set (M.numerals_well n i) g).symm

theorem contained (n : Nat) {t : M.N n} (h : Ind (M.R n) t) (x : M.arith.X) :
    M.R n (M.bar n x) t := by
  apply (M.in_observed n t).induction _ _ x
  · obtain ⟨a,e,g⟩ := h.1
    exact g.unique (M.pilot.pure n) (M.bar_empty n) ▸ e
  intro i l
  obtain ⟨a,e,g⟩ := h.2 _ l
  exact g.unique (M.pilot.pure n) (M.bar_succ n i) ▸ e

end Model

end ArrayRows

end
end YarnI3
