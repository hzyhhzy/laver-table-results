import YarnI3.MapSlice
import YarnI3.Work

/-! Bottom labels are in bijection with the selected arithmetic. Realizing a numerical term need not commute definitionally with a choice of representative. -/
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

def rawN (x : M.arith.X) : Raw M.u :=
  (Env.named (u := M.u) (covers_object H) (M.arg x)).choose
def betaN (x : M.arith.X) := (M.rawN x).point

theorem bottomN (x : M.arith.X) : (M.rawN x).bottom (M.arg x) :=
  (Env.named (u := M.u) (covers_object H) (M.arg x)).choose_spec

theorem by_digit {r : Raw M.u} {x : M.arith.X} (h : r.bottom (M.arg x)) :
    r.point = M.betaN x := Env.eq_point.mpr (Env.unique (covers_object H) h (M.bottomN x))

theorem beta_at (x : M.arith.X) :
    M.u.yes (fun r => Atom.digit ((M.betaN x).rep.label r) = some (M.digit x r)) := by
  apply M.u.mono (M.u.and (Obj.rep_eq (M.rawN x)).2.1 (M.bottomN x))
  rintro r ⟨a,b⟩
  exact Eq.trans a b

theorem beta_bottom (x : M.arith.X) : (M.betaN x).Same M.base.zero := by
  apply M.u.mono (M.u.and (M.beta_at x) M.base.base)
  rintro r ⟨a,b⟩
  exact ((Env.bottom_iff _ _).mp a).1.trans ((Env.bottom_iff _ _).mp b).1.symm

theorem beta_below (n : Nat) (x : M.arith.X) : (M.betaN x).Lower (M.pilot.step n) :=
  (Obj.same_lower (M.beta_bottom x) (Obj.same_rfl _)).mpr (M.pilot.above_zero n)

def numeralLabel (n : Nat) (x : M.arith.X) : M.Ln n := ⟨M.betaN x,M.beta_below n x⟩

theorem beta_inj {x y : M.arith.X} (e : M.betaN x = M.betaN y) : x = y := by
  have h := M.beta_at x
  rw [e] at h
  apply (M.arith.eq_iff _ _).mpr
  exact M.u.mono (M.u.and h (M.beta_at y)) fun _ t => Option.some.inj (t.1.symm.trans t.2)

theorem beta_fixed (f : NumArg (names H)) (x : M.arith.X) :
    M.action f (M.betaN x) = M.betaN x := Obj.at_number (covers_object H) f (M.bottomN x)

theorem beta_zero : M.betaN (LTF.A.Model.num 0) = M.base.zero := by
  have p : M.base.zero.rep.bottom (M.arg (LTF.A.Model.num 0)) := by
    have k : M.u.yes (fun r => M.digit (LTF.A.Model.num 0) r = 0) := M.arith.numeral 0
    apply M.u.mono (M.u.and M.base.base k)
    rintro r ⟨a,b⟩
    exact a.trans (congrArg some b.symm)
  exact (M.by_digit p).symm.trans (Obj.point_rep _)

end Model

end ArrayRows

end
end YarnI3
