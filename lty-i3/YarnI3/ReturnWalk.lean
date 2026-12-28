import YarnI3.Fourth

/-! The seven pairs on page 13. All six comparisons are checked at
one time after the two-step transport; each of the fourteen entries
has both a slot validity proof and a low-admissibility proof. -/
namespace YarnI3.Label
open YarnI3.Dyadic F1PA.Machine LTF.HUGE.Finite Scene
noncomputable section
set_option maxHeartbeats 3100000
set_option maxRecDepth 10000
variable {H : Periods} {W : Scene H} {i j k : W.Ix} {u v w : Nat} {P : Domain H}
  {F : Clause P} {x x' y y' z : Label W} {U V T : Col} {b : Bool}
  {D : W.Route i j} {E : W.Route j k} {L M Q : W.Local i}

namespace Turn
variable {a : Seed F i} (r : Turn a T)
abbrev entry (x y : Label W) := (r.byZ (r.byQ x),r.finish (r.byQ y))
abbrev terminal (x y : Label W) := (r.finish (r.byI x),r.finish (r.byI y))

theorem return_walk (h : Focus a U T x y)
    (px : low i T (prolong i (U 0) (T 0) x))
    (py : low i T y) (p' : low i T (move a.R (U 0) (T 0) x)) :
    ∃ X, From i r.B (r.entry (prolong i (U 0) (T 0) x) y) X ∧
      X 6 = r.terminal (move a.R (U 0) (T 0) x) y := by
  have x₀ : Lit i T (prolong i (U 0) (T 0) x) := ⟨h.first_ok,px⟩
  have x₁ : Lit i T (move a.R (U 0) (T 0) x) := ⟨h.second_ok,p'⟩
  have y₀ : Lit i T y := ⟨h.second,py⟩
  have dx := depth_below a.gc (Cell.lower_le a.gd h.fits.2.2.1 a.dc)
  have dy := depth_below a.gc h.lower
  have dx' := depth_below a.gc h.domain
  have a₀ := r.litF (r.litQ y₀)
  have a₁ := r.litF (r.litE y₀)
  have a₂ := r.litF (r.litI y₀)
  have f₀ := r.litZ (r.litQ x₀)
  have f₁ := r.litZ (r.litE x₀)
  have f₂ := r.litZ (r.litI x₀)
  have f₃ := r.litThrough x₀
  have f₄ := r.litF (r.litQ x₁)
  have f₅ := r.litF (r.litE x₁)
  have f₆ := r.litF (r.litI x₁)
  exact seven (f₀.pair a₀) (f₁.pair a₁) (f₂.pair a₂) (f₃.pair a₂)
    (f₄.pair a₂) (f₅.pair a₂) (f₆.pair a₂)
    ⟨r.z_cmp (r.litQ x₀) (r.litE x₀) (r.q_cmp x₀ dx),
      r.finish_cmp (r.litQ y₀) (r.litE y₀) (r.q_cmp y₀ dy)⟩
    ⟨r.z_cmp (r.litI x₀) (r.litE x₀) (r.i_cmp x₀ dx),
      r.finish_cmp (r.litI y₀) (r.litE y₀) (r.i_cmp y₀ dy)⟩
    ⟨r.third_here h x₀,Pre.refl _⟩
    ⟨r.fourth h,Pre.refl _⟩
    ⟨r.finish_cmp (r.litQ x₁) (r.litE x₁) (r.q_cmp x₁ dx'),Pre.refl _⟩
    ⟨r.finish_cmp (r.litI x₁) (r.litE x₁) (r.i_cmp x₁ dx'),Pre.refl _⟩

theorem base_acts (g : r.M.go a.r < W.cap i) (px : ok i (T 0) x) (py : ok i (T 0) y) :
    push r.Q ((a.lift r.M g).next 0) (r.Q.go ((a.lift r.M g).next 0))
      ((a.lift r.M g).start x y) = r.entry x y := by
  let c := a.lift r.M g
  have e : c.O 0 = T 0 := r.action.zero
  have l : r.Q.go c.r < W.cap i := by unfold c; rw [a.lift_r]; exact r.endLive
  have h : r.Q.go (c.next 0) = r.B 0 := by
    unfold c
    rw [a.lift_next]
    rfl
  have p : ok i (c.O 0) x := e.symm ▸ px
  have q : ok i (c.O 0) y := e.symm ▸ py
  have z := c.start_lift l p q
  have u : (c.lift r.Q l).R = r.Z := r.Q.distribute _ _
  have v : (c.lift r.Q l).O 0 = r.A 0 := rfl
  have w : (c.lift r.Q l).next 0 = r.B 0 := (congrFun (c.lift_next l) 0).trans h
  have d : r.Q.go (c.O 0) = r.A 0 := rfl
  rw [← z,Seed.start,u,w,v,d,e]

end Turn

end
end YarnI3.Label
