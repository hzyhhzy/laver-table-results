import YarnI3.Lookup

/-! Reading a single object at the fifth upper cutoff recovers the chart for each arithmetic parameter. -/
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
theorem is_lookup (x y : Raw M.u) (i : M.arith.X) (h : x.point = M.betaN i) :
    (M.askEnv x y).holds (lookup H) ↔ y.point = (M.chart (M.arg i)).point := by
  have cover : Covered (names H) (number H) :=
    ⟨(digits H).get,fun W j z l a p => (digits H).onto W j z a l p⟩
  have bot : x.bottom (M.arg i) := M.u.mono
    (M.u.and (Env.eq_point.mp h).2.1 (M.bottomN i)) fun _ e => e.1.trans e.2
  rw [lookup,Env.ex _ cover]
  constructor
  · rintro ⟨w,p⟩
    rw [Env.and,M.asking_for,M.answering_with] at p
    apply p.2.trans
    apply M.eventual_point
    apply M.u.mono (M.u.and p.1 bot)
    intro r k
    have v : w.arg.atRun r = (M.arg i).atRun r := Option.some.inj (k.1.symm.trans k.2)
    exact (M.entry_value true w.arg r).trans ((congrArg (Plot.chosen r true).get v).trans
      (M.entry_value true (M.arg i) r).symm)
  intro p
  refine ⟨Env.numeral (M.arg i),?_⟩
  rw [Env.and,M.asking_for,M.answering_with]
  exact ⟨bot,p⟩

theorem directory_exists : ∃ t : Obj M.u, t.Same (M.pilot.step (M.extra+5)) ∧
    ∀ (i : M.arith.X) (y : Obj M.u), t.R (M.betaN i) y ↔ y = (M.chart (M.arg i)).point := by
  let v := M.tables true
  let c := M.pilot.step (M.extra+5)
  obtain ⟨g,d⟩ := covers_object H
  obtain ⟨z,q,m,j⟩ := Coordinated.comprehension (F := (lookup H).clause)
    d v.good c.free (M.base.permit_zero (M.pilot.above_zero (M.extra+5)))
  let w : Raw M.u := ⟨z,q⟩
  refine ⟨w.point,Env.Same.trans (Obj.rep_eq w).1 m,fun i y => ?_⟩
  let x := M.betaN i
  let s := Obj.image (covers_object H) M.base.e x.rep
  have e := Obj.image_link (covers_object H) M.base.e x.rep
  have eq : w.point.R x y ↔ w.R x.rep y.rep :=
    (Obj.rep_eq w).read (Env.Equiv.refl _) (Env.Equiv.refl _)
  have valid := j x.rep.arg s.arg y.rep.arg e x.rep.full y.rep.full
  have a : s.point = M.betaN i := M.beta_fixed M.base.e i
  have b := (v.clause (lookup H) s y.rep).symm.trans (M.is_lookup _ _ i a)
  rw [Obj.point_rep] at b
  apply eq.trans
  apply valid.trans
  rw [b]
  refine ⟨fun h => h.2.2,fun h => ⟨M.u.mono (M.beta_bottom i) (fun _ l => Or.inl l),?_,h⟩⟩
  have p := (M.chart_at (M.arg i)).lt (M.at_step (by omega : M.extra+5 < M.extra+6)) (by omega) (by omega)
  rw [← h] at p
  exact p

def directory := M.directory_exists.choose

theorem find_chart (i : M.arith.X) (y : Obj M.u) :
    M.directory.R (M.betaN i) y ↔ y = (M.chart (M.arg i)).point :=
  M.directory_exists.choose_spec.2 i y

end Model

end ArrayRows

end
end YarnI3
