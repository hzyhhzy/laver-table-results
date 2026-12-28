import YarnI3.ForwardBlock

/-! The forward comparison of Lemma 14.1. All the points strictly
before the terminal column survive the witness at position two.
An initially rejected reading contradicts the reading at the far end. -/
namespace YarnI3.Label
open YarnI3.Dyadic F1PA.Machine LTF.HUGE.Finite Scene
noncomputable section
set_option maxHeartbeats 3100000
set_option maxRecDepth 10000
variable {H : Periods} {W : Scene H} {i j k : W.Ix} {u v w : Nat} {P : Domain H}
  {F : Clause P} {x x' y y' z : Label W} {U V T : Col} {b : Bool}
  {D : W.Route i j} {E : W.Route j k} {L M Q : W.Local i}

namespace Focus
variable {a : Seed F i} {C : Nat → Col} {n : Nat}
variable (h : Focus a U (C 0) x y)

include h

theorem realize_witness (g : Block W i n C) (m : F.cost ≤ n) (l : n ≤ W.h) (r : n ≤ W.d i)
    (k : F.active.rank ≤ W.h) (t : a.active (C 0))
    (z : ((F.B b).test W).holds i (C 0) (a.args (C 0 0),move a.R (U 0) (C 0 0) x,y))
    (f : Q.Fixes (a.O 0)) (s : Slot (Route.refl i) (C 0 0) (Q.go (a.O 0)))
    (q : Q.go a.r < W.cap i) (w : Nat) (last : Q.go (C n W.h) < w) (low : w < W.cap i) :
    (a.lift Q q).block b w (prolong i (U 0) (Q.go (a.O 0)) x) (prolong i (C 0 0) (Q.go (a.O 0)) y) := by
  have live := Nat.lt_trans last low
  have room := Q.take live (g.below (Nat.zero_le _) (Nat.le_refl _))
  have slot := Slot.arrive (Q.take room (Scene.below h.edge.right (Nat.zero_le _)))
  have p := h.now.lift Q room q
  have b' := g.map W.total (W.index_large _) Q.arrow live
  have e : (P W).move Q (a.O 0) (Q.go (C 0 0)) a.p = (a.lift Q q).args (Q.go (C 0 0)) :=
    ((P W).before a.param h.now.base slot).symm.trans (a.args_move h.now.fits slot q)
  have t' : (a.lift Q q).active (Q.go ∘ C 0) := by
    have j : (F.active.test W).holds i (Q.go ∘ C 0)
        ((P W).move Q (a.O 0) (Q.go (C 0 0)) a.p) := Seed.active_transfer h.now room k t
    rw [e] at j
    exact j
  have z' := Seed.sign_transfer (b := b) h.now room h.valid.2 z
  rw [e] at z'
  intro j D
  exact Seed.close_block (b := b) (C := fun j => Q.go ∘ C j) p b' m l r k t' last
    ((Pair H W).valid h.valid.2 slot) z'
    (h.first.extend (Slot.extend (Nat.le_trans (edge_slot h.edge).inc s.inc) s.room))
    (h.second.extend s)
    ⟨h.first_half slot.room f s q,h.second_half slot.room f s q⟩ D

theorem forward_end (g : Block W i n C) (m : F.cost ≤ n) (l : n ≤ W.h) (r : n ≤ W.d i)
    (k : F.active.rank ≤ W.h) (t : a.active (C 0))
    (z : ((F.B b).test W).holds i (C 0) (a.args (C 0 0),move a.R (U 0) (C 0 0) x,y))
    (s : Ray.Edge (W.cap i) W.h (C 0) V) (e : Ray.Edge (W.cap i) W.h (C n) V) :
    a.claim b V (prolong i (U 0) (V 0) x) (prolong i (C 0 0) (V 0) y) := by
  have prior := h.now.late s
  have hb := F.six
  obtain ⟨Q,f,atO,late⟩ := prior.bring (n := 1) (by omega)
  have top : V 2 < W.cap i := inside e.right W.high
  have q : Q.go (V 1) < W.cap i := Nat.lt_of_le_of_lt late top
  have last : Q.go (C n W.h) < V 2 := Nat.lt_of_lt_of_le (Q.strict
    (Nat.lt_of_lt_of_le e.gap (ascending e.right (Nat.zero_le _) (by have := W.high; omega : 1 ≤ W.h))) q) late
  have t' : Q.go a.r < V 2 := Nat.lt_of_le_of_lt (Q.mono (Nat.le_trans
    (Nat.le_of_lt h.now.fits.1) (Nat.le_trans
      (Scene.below h.edge.right (Nat.zero_le _)) (g.below (Nat.zero_le _) (Nat.le_refl _))))) last
  have room := Nat.lt_trans t' top
  have fix : Q.Fixes a.c.cut := fun _ p => f _ (Nat.lt_trans p a.cut)
  refine ⟨Q,room,⟨fix,atO _ (by decide),atO _ (by decide),t'⟩,?_⟩
  have slot : Slot (Route.refl i) (C 0 0) (Q.go (a.O 0)) := by
    rw [atO _ (by decide)]
    exact edge_slot s
  have j : (a.lift Q room).block b (V 2) (prolong i (U 0) (Q.go (a.O 0)) x)
      (prolong i (C 0 0) (Q.go (a.O 0)) y) := h.realize_witness g m l r k t z f slot room _ last top
  rwa [atO 0 (by decide)] at j

theorem forward (g : Block W i (n+1) C) (m : F.cost ≤ n) (l : n ≤ W.h) (r : n ≤ W.d i)
    (k : F.active.rank ≤ W.h) (t : a.active (C 0))
    (z : ((F.B b).test W).holds i (C 0) (a.args (C 0 0),move a.R (U 0) (C 0 0) x,y))
    (no : reject i (C 0) (a.record h.now.fits) b (prolong i (U 0) (C 0 0) x) y) : False := by
  let V := C (n+1)
  have e : Ray.Edge (W.cap i) W.h (C 0) V := g.2 _ _ (Nat.zero_lt_succ _) (Nat.le_refl _)
  have p := h.now.late e
  have s := edge_slot e
  have z' := h.forward_end (g.truncate (Nat.le_succ n)) m l r k t z e
    (g.2 _ _ (Nat.lt_succ_self _) (Nat.le_refl _))
  have first := edge_slot (h.edge.trans e)
  have r' : a.eligible V (prolong i (U 0) (V 0) x) (prolong i (C 0 0) (V 0) y) :=
    ⟨h.first.extend first,h.second.extend s,by rw [stable h.first first]; exact h.small,
      by rw [stable h.second s]; exact h.lower⟩
  have yes := (a.record_reply p.fits).mpr ((a.reply_yes r').mpr z')
  have good : (Triple H W).ok i (C 0 0)
      (a.record h.now.fits,prolong i (U 0) (C 0 0) x,y) :=
    ⟨a.record_ok _,h.first_ok,h.second⟩
  have rank : 3 ≤ W.h := Nat.le_trans (by decide : 3 ≤ 6) p.six
  have f : reject i V (move (Route.refl i) (C 0 0) (V 0) (a.record h.now.fits)) b
      (move (Route.refl i) (C 0 0) (V 0) (prolong i (U 0) (C 0 0) x))
      (prolong i (C 0 0) (V 0) y) :=
    ((reading H b).reject.test W).pass e rank good no
  rw [a.record_ext h.now.fits p.fits s.inc,before h.first (edge_slot h.edge) s] at f
  have w := f _ _ (Step.ident (Scene.lower e.right rank))
  rw [self,self,self] at w
  exact w yes

end Focus

end
end YarnI3.Label
