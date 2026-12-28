import YarnI3.AllDigits

/-! Any testable unary property of bottom labels admits induction with parameters. -/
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

theorem numeric_formula {A : SortOf H} (v : Env M.u A) (F : Formula (A.prod (number H))) :
    M.arith.Observed (fun i => (v.pair (Env.numeral (M.arg i))).holds F) := by
  refine ⟨A.dom,v.arg,F.data.pos,fun i => ?_⟩
  exact (M.arith.holds_iff v.arg F.data.pos i).symm

theorem observed {p : Obj M.u → Prop} (s : Ambient.Testable p) :
    M.arith.Observed (fun i => p (M.betaN i)) := by
  obtain ⟨A,v,F,t⟩ := s
  let x := Term.snd (A.prod (number H)) (obj H)
  let n := (Term.snd A (number H)).prev (obj H)
  let a := (Term.fst A (number H)).prev (obj H)
  let E := (Atom.numbered H).form.pull (x.pair n)
  let G := F.pull (a.pair (x.pair x))
  apply (M.numeric_formula v (E.and G).ex).congr
  intro i
  let w := v.pair (Env.numeral (M.arg i))
  have k (y : Raw M.u) : (w.pair y).holds E ↔ y.bottom (M.arg i) := by
    apply M.u.congr
    intro r
    rw [show (w.pair y).arg.atRun r = (w.arg.atRun r,y.arg.atRun r) from w.at_pair _ _]
    change _ = some (Prod.snd (w.val r)) ↔ _
    rw [show w.val r = (v.val r,(M.arg i).atRun r) from v.at_pair _ _]
    exact Iff.rfl
  have r (y : Raw M.u) : (w.pair y).holds G ↔ p y.point := by
    apply Iff.trans _ (t y y)
    apply M.u.congr
    intro r
    rw [show (w.pair y).arg.atRun r = (w.arg.atRun r,y.arg.atRun r) from w.at_pair _ _]
    rw [show w.arg.atRun r = (v.arg.atRun r,(M.arg i).atRun r) from v.at_pair _ _]
    rw [show (v.pair (y.pair y)).arg.atRun r = (v.arg.atRun r,(y.pair y).arg.atRun r) from v.at_pair _ _]
    rw [show (y.pair y).arg.atRun r = (y.arg.atRun r,y.arg.atRun r) from y.at_pair _ _]
    exact Iff.rfl
  rw [Env.ex _ (covers_object H)]
  constructor
  · rintro ⟨y,g⟩
    obtain ⟨l,b⟩ := ((w.pair y).and E G).mp g
    rw [← M.by_digit ((k y).mp l)]
    exact (r y).mp b
  intro e
  exact ⟨M.rawN i,((w.pair _).and E G).mpr ⟨(k _).mpr (M.bottomN i),(r _).mpr e⟩⟩

end Model

end ArrayRows

end
end YarnI3
