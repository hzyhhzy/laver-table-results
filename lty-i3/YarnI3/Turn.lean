import YarnI3.Forward

/-! The short return comparison. Only the position width+1 of the
long edge is used. In particular no argument assumes that Q leaves
the entire last column unsaturated. -/
namespace YarnI3.Label
open YarnI3.Dyadic F1PA.Machine LTF.HUGE.Finite Scene
noncomputable section
set_option maxHeartbeats 3100000
set_option maxRecDepth 10000
variable {H : Periods} {W : Scene H} {i j k : W.Ix} {u v w : Nat} {P : Domain H}
  {F : Clause P} {x x' y y' z : Label W} {U V T : Col} {b : Bool}
  {D : W.Route i j} {E : W.Route j k} {L M Q : W.Local i}

structure Turn (a : Seed F i) (T : Col) where
  M : W.Local i
  Q : W.Local i
  before : a.Prior T
  action : a.Reach M T
  fix : Q.Fixes (a.O 0)
  hit : ∀ k, k ≤ F.width → Q.go (a.O k) = T k
  last : Q.go (T F.width) ≤ T (F.width+1)

namespace Turn
variable {a : Seed F i} (r : Turn a T)

abbrev I := r.Q.raise r.M
abbrev J := r.Q.raise a.R
abbrev Z := r.I.raise r.J
abbrev A := r.Q.go ∘ r.M.go ∘ a.O
abbrev B := r.Q.go ∘ r.M.go ∘ a.next
abbrev C := r.Q.go ∘ a.next

theorem two (F : Clause P) : 2 ≤ F.width := by have := F.six; omega
theorem qt : r.Q.go (T F.width) < W.cap i :=
  Nat.lt_of_le_of_lt r.last (inside r.before.column r.before.high)
theorem allow : r.Q.go (T 2) < W.cap i :=
  r.Q.take r.qt (Scene.below r.before.before.right (two F))
theorem mLive : r.M.go a.r < W.cap i := Nat.lt_trans r.action.last (r.Q.source r.allow)
theorem qLive : r.Q.go a.r < W.cap i :=
  r.Q.take r.qt (Nat.le_trans (Nat.le_of_lt r.before.fits.1) (Scene.below r.before.before.right
    (Nat.zero_le _)))
theorem endLive : r.Q.go (r.M.go a.r) < W.cap i :=
  r.Q.take r.allow (Nat.le_of_lt r.action.last)

theorem image : Ray.Edge (W.cap i) F.width r.A r.B :=
  carry_edge r.Q (carry_edge r.M a.edge r.mLive) r.endLive

theorem qEdge : Ray.Edge (W.cap i) F.width r.C (r.Q.go ∘ T) :=
  carry_edge r.Q r.before.before r.qt

theorem O0 : r.Q.go (a.O 0) = T 0 := r.hit _ (Nat.zero_le _)
theorem A0 : r.A 0 = r.Q.go (T 0) := congrArg r.Q.go r.action.zero
theorem A1 : r.A 1 = r.Q.go (T 1) := congrArg r.Q.go r.action.one

theorem match_A (n : Nat) (l : n ≤ 1) : r.Q.go (T n) = r.A n := by
  cases n with
  | zero => exact r.A0.symm
  | succ n =>
    have : n = 0 := by omega
    subst n
    exact r.A1.symm

theorem middle_edge : Ray.Edge (W.cap i) 1 r.C r.A :=
  replace_edge (prefix_edge r.qEdge (Nat.le_trans (by decide : 1 ≤ 2) (two F)))
    (fun _ _ => rfl) r.match_A

theorem i_cut : r.I.Fixes a.c.cut := by
  have k := r.Q.transport_fix r.M r.action.fix (Nat.le_of_lt (Nat.lt_trans a.cut a.edgeSlot.source))
  rwa [r.fix _ a.cut] at k

theorem i_hits (n) (l : n ≤ F.width) : r.I.go (T n) = r.A n := by
  rw [← r.hit n l]
  exact r.Q.raise_go r.M _

theorem j_hits (n) (l : n ≤ F.width) : r.J.go (T n) = r.C n := by
  rw [← r.hit n l]
  exact r.Q.raise_go a.R _

theorem z_hits (n) (l : n ≤ F.width) : r.Z.go (r.A n) = r.B n := by
  rw [← r.i_hits n l]
  unfold Z
  rw [Route.raise_go,r.j_hits _ l]
  exact r.Q.raise_go r.M _

theorem i_step : Step r.I F.width T r.A :=
  ⟨r.before.before.right,r.image.left,fun n t => r.i_hits n (Nat.le_of_lt t),
    Nat.le_of_eq (r.i_hits _ (Nat.le_refl _))⟩

theorem j_step : Step r.J F.width T r.C :=
  ⟨r.before.before.right,r.qEdge.left,fun n t => r.j_hits n (Nat.le_of_lt t),
    Nat.le_of_eq (r.j_hits _ (Nat.le_refl _))⟩

theorem z_step : Step r.Z F.width r.A r.B :=
  ⟨r.image.left,r.image.right,fun n t => r.z_hits n (Nat.le_of_lt t),
    Nat.le_of_eq (r.z_hits _ (Nat.le_refl _))⟩

theorem q_step : Step r.Q 1 T r.A :=
  ⟨lower r.before.before.right (by have := F.six; omega),r.middle_edge.right,
    fun n t => r.match_A n (Nat.le_of_lt t),Nat.le_of_eq r.A1.symm⟩

theorem self_step : Step (r.Q.raise r.Q) 1 T r.A := by
  have e (k) (l : k ≤ 1) : (r.Q.raise r.Q).go (T k) = r.A k := by
    have m := Nat.le_trans l (Nat.le_trans (by decide : 1 ≤ 2) (two F))
    rw [← r.hit _ m,Route.raise_go,r.hit _ m]
    exact r.match_A _ l
  exact ⟨r.q_step.left,r.q_step.right,fun _ l => e _ (Nat.le_of_lt l),
    Nat.le_of_eq (e _ (Nat.le_refl _))⟩

theorem self_fix : (r.Q.raise r.Q).Fixes (T 0) := by
  rw [← r.O0]
  exact r.Q.transport_fix _ r.fix (Nat.le_of_lt a.edgeSlot.source)

theorem i_cross : Slot r.I (r.C 0) (r.B 0) :=
  ⟨Nat.le_of_eq (r.Q.raise_go r.M (a.next 0)),r.z_step.slot.room⟩

end Turn

end
end YarnI3.Label
