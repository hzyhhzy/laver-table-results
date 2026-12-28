import YarnI3.NaturalIso

/-! A predicate on stage digits may also use the stage certificate stream. The same predicate is readable on every bottom label. -/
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
variable (D : Scene H → Nat → Prop)

def flagged (D : Scene H → Nat → Prop) : Atom (obj H) where
  test := fun {W} t => ∃ n, Atom.digit t = some n ∧ D W n
  shift := by
    intro W i j f v w x g s
    apply exists_congr; intro n
    change (Atom.digit (Label.move f v w x) = some n ∧ _) ↔ _
    rw [Atom.digit_shift g s]
  same := by
    intro W i v x y _ _ p
    rw [Atom.digit_same p]

def passes (x : Obj M.u) := x.rep.holds (flagged D).form

theorem passes_at (x : Raw M.u) : M.passes D x.point ↔ x.holds (flagged D).form := by
  apply M.u.local_congr
  apply M.u.mono (Obj.rep_eq x).2.1
  intro r e
  apply exists_congr
  intro n
  exact and_congr_left' (iff_of_eq (congrArg (fun v => v = some n) e))

theorem passes_test : Ambient.Testable (M.passes D) := by
  let t := (Term.snd (obj H) (obj H)).comp (Term.snd (one H) (SortOf.pair H))
  refine ⟨_,Env.unit M.u,(flagged D).form.pull t,fun x y => ?_⟩
  rw [M.passes_at,Env.pull]
  apply Env.by_value
  intro r
  change (((Env.unit M.u).pair (x.pair y)).val r).2.2 = y.val r
  rw [Env.at_pair,Env.at_pair]

def accepted (x : M.arith.X) := M.u.yes (fun r => D r.W (M.digit x r))

theorem passes_digits (x : M.arith.X) : M.passes D (M.betaN x) ↔ M.accepted D x := by
  apply M.u.local_congr
  apply M.u.mono (M.beta_at x)
  intro r e
  change (∃ n, Atom.digit ((M.betaN x).rep.label r) = some n ∧ D r.W n) ↔ _
  rw [e]
  simp

theorem passes_bottom {x : Obj M.u} (e : M.passes D x) : ∃ i, M.betaN i = x := by
  apply M.has_digit
  apply M.u.mono (M.u.and e M.base.base)
  rintro r ⟨⟨i,h,_⟩,q⟩
  exact ((Env.bottom_iff _ _).mp h).1.trans ((Env.bottom_iff _ _).mp q).1.symm

end Model

end ArrayRows

end
end YarnI3
