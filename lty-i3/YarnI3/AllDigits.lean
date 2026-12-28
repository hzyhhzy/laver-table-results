import YarnI3.NamedDigits

/-! The bottom cell has no extra elements, even when its labels were produced after any fixed list of names. -/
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

theorem has_digit {z : Obj M.u} (e : z.Same M.base.zero) :
    ∃ x, M.betaN x = z := by
  let g := (digits H).get
  let f := Domain.Map.comp g (Domain.Map.component (n := 1) (names H) 0)
  let T := (Atom.numbered H).yes.pull (Domain.Map.along f (Label.space H))
  have h : ¬ M.u.rapid.check z.rep.arg (Request.forbid T) := by
    intro k
    have w : M.u.test z.rep.arg (Request.forbid T) := k
    obtain ⟨r,l,t,b,d⟩ := M.u.get (M.u.and (M.u.high (T.rank+1))
      (M.u.and w (M.u.and e M.base.base)))
    have bot : (z.rep.label r).cell = .bottom := Eq.trans b ((Env.bottom_iff _ _).mp d).1
    have full : Domain.Map.Onto g := fun W i z l y p => (digits H).onto W i z y l p
    have onto := (Domain.Map.onto_one _).trans full
    obtain ⟨a,p,q⟩ := onto r.W r.i (r.U 0) (z.rep.valid r).form.room
      (z.rep.label r).num ((z.rep.valid r).form.number bot)
    apply Test.clash (T.test r.W) (Scene.lower (r.o.block.1 0 (Nat.zero_le _)).column l)
      (z.rep.arg.valid r) t p
    exact (Env.bottom_iff _ _).mpr ⟨bot,q.symm⟩
  obtain ⟨a,v⟩ := Classical.byContradiction (fun t => h ((M.u.rapid.check_forbid _ T).mpr t))
  let x := M.arith.point (a 0)
  have q : M.u.yes (fun r => Atom.digit (z.rep.label r) =
      some (M.arith.D.read r.toSample (a 0))) := v
  have c : z.rep.bottom (M.arg x) := by
    have p : M.u.yes (fun r => M.digit x r = M.arith.D.read r.toSample (a 0)) :=
      M.arith.point_real _
    exact M.u.mono (M.u.and q p) fun _ t => t.1.trans (congrArg some t.2.symm)
  exact ⟨x,(M.by_digit c).symm.trans z.point_rep⟩

theorem digits_below (x y : M.arith.X) :
    (M.betaN x).rep.Digits (M.betaN y).rep Atom.before ↔ lt x y := by
  change _ ↔ M.u.yes (fun r => M.digit x r < M.digit y r)
  apply M.u.local_congr
  apply M.u.mono (M.u.and (M.beta_at x) (M.beta_at y))
  rintro r ⟨p,q⟩
  rw [p,q]
  simp [Atom.before]

theorem child_number {x : M.arith.X} {z : Obj M.u} :
    M.base.zero.child z (M.betaN x) ↔ ∃ i, lt i x ∧ M.betaN i = z := by
  constructor
  · rintro (k|k)
    · have h := (Env.range k).2
      obtain ⟨r,g,d⟩ := M.u.get (M.u.and h (M.beta_at x))
      change Cell.below _ ((M.betaN x).rep.label r).cell at g
      rw [((Env.bottom_iff _ _).mp d).1] at g
      exact g.elim
    have q : z.Same M.base.zero := Env.Same.trans (Env.dig_equal k) (M.beta_bottom x)
    obtain ⟨i,rfl⟩ := M.has_digit q
    exact ⟨i,(M.digits_below _ _).mp k,rfl⟩
  rintro ⟨i,h,rfl⟩
  exact .inr ((M.digits_below _ _).mpr h)

end Model

end ArrayRows

end
end YarnI3
