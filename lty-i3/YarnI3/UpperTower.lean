import YarnI3.TwoTables

/-! The selected upper positions are iterates of the same map. Every row in the array takes exactly the same steps on their positions. -/
namespace YarnI3
open YarnI3.Dyadic F1PA.Machine Scene LTF.HUGE.Finite Label
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {H : Periods} {P Q S T : Domain H} {W : Scene H} {i j k : W.Ix}
  {n m a q : Nat} {C : Nat → Nat → Nat} {D : W.Route i j} {E : W.Route j k}

namespace ArrayRows
variable {G : Matrix H} {b : Bool} {U V : Col}

open Concrete SortOf
variable {u : Coordinated (names H)}

namespace Model
variable (M : Model H)

def AtBand (x : Obj M.u) (a : Nat) :=
  M.u.yes (fun r => ∀ p : Output M.extra r, x.place.atRun r = upper p.path a)

def start := (M.entryAt false (rowZero _)).point

theorem begins : M.AtBand M.start 0 := by
  apply M.u.mono (M.place false (rowZero _))
  intro r h p
  apply (h p).trans
  change lower p.path 0 = upper p.path 0
  have k : ¬ ∃ a, tag a (a+1) = 0 := by
    rintro ⟨a,t⟩
    have := tag_big a (a+1)
    omega
  simp only [lower,upper,date,dite_eq_right k,sky,Nat.zero_mul,Nat.add_zero]

variable {M}

theorem AtBand.rise {x : Obj M.u} (e : M.AtBand x a) (l : a+1 < M.extra+6)
    (q : NumArg (names H)) : M.AtBand (M.action q x) (a+1) := by
  apply M.u.mono (M.u.and e (Obj.action_cell (covers_object H) q x))
  rintro r ⟨h,k⟩ p
  apply k.symm.trans
  change Cell.map (r.R.now _) _ = _
  rw [h p,p.row (q.atRun r)]
  exact p.room.advance (q.valid r) l

theorem AtBand.lt {x y : Obj M.u} (e : M.AtBand x a) (g : M.AtBand y n)
    (l : a < n) (r : n < M.extra+6) : x.Lower y := by
  apply M.u.mono (M.u.and M.init (M.u.and e g))
  rintro t ⟨⟨p⟩,k,f⟩
  change Cell.below (x.place.atRun t) (y.place.atRun t)
  rw [k p,f p]
  exact p.room.above l r

theorem AtBand.same {x y : Obj M.u} (e : M.AtBand x a) (g : M.AtBand y a) : x.Same y := by
  apply M.u.mono (M.u.and M.init (M.u.and e g))
  rintro t ⟨⟨p⟩,k,f⟩
  exact (k p).trans (f p).symm

theorem AtBand.zero {x : Obj M.u} (e : M.AtBand x a) : M.base.zero.Lower x := by
  apply M.u.mono (M.u.and M.init (M.u.and e M.base.base))
  rintro t ⟨⟨p⟩,k,g⟩
  have b : M.base.zero.place.atRun t = Cell.bottom := ((Env.bottom_iff _ _).mp g).1
  change Cell.below (M.base.zero.place.atRun t) (x.place.atRun t)
  rw [b,k p]
  trivial

variable (M)

def pilot : Pilot M.base where
  first := M.start
  positive := M.begins.zero
  rise := M.begins.lt (M.begins.rise (by omega) (rowZero _)) (by omega) (by omega)
  fixed := by
    intro x e
    have k : M.u.yes (fun r => (r.row 0).Fixes (x.rep.label r).cell.depth) := by
      apply M.u.mono (M.u.and M.init (M.u.and M.begins e))
      rintro r ⟨⟨p⟩,a,h⟩
      change Cell.below (x.place.atRun r) (M.start.place.atRun r) at h
      rw [a p] at h
      change (r.R.now _).Fixes _
      rw [p.row]
      exact fun _ t => p.room.fixed_upper _ (Nat.lt_of_lt_of_le t (Cell.depth_start h))
    have z := Obj.fixed (covers_object H) (rowZero _) k
    rwa [Obj.point_rep] at z

theorem at_step (l : n < M.extra+6) : M.AtBand (M.pilot.step n) n := by
  induction n with
  | zero => exact M.begins
  | succ a ih => exact (ih (by omega)).rise l (rowZero _)

theorem shifted (l : n+1 < M.extra+6) (q : NumArg (names H)) :
    (M.action q (M.pilot.step n)).Same (M.pilot.step (n+1)) :=
  ((M.at_step (by omega : n < M.extra+6)).rise l q).same (M.at_step l)

end Model

end ArrayRows

end
end YarnI3
