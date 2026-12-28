import YarnI3.ReviewCosts

/-! The old parameter tuple is preserved from one synchronized edge
to the next, with the new immediate predecessor serving as witness.
The head may therefore advance across an arbitrarily long segment. -/
namespace YarnI3.Label
open YarnI3.Dyadic F1PA.Machine LTF.HUGE.Finite Scene
noncomputable section
set_option maxHeartbeats 3100000
set_option maxRecDepth 10000
variable {H : Periods} {W : Scene H} {i j k : W.Ix} {u v w : Nat} {P : Domain H}
  {F : Clause P} {x x' y y' z : Label W} {U V T : Col} {b : Bool}
  {D : W.Route i j} {E : W.Route j k} {L M Q : W.Local i}

def Aligned (R : W.Local i) (n : Nat) (C : Nat → Col) :=
  ∀ k, k < n → Sync R (C k) (C (k+1))

variable {n m : Nat} {C : Nat → Col}

theorem Aligned.initial (h : Aligned L n C) (l : m ≤ n) : Aligned L m C :=
  fun k t => h k (Nat.lt_of_lt_of_le t l)

theorem Aligned.tail (h : Aligned L n C) {k} (l : k+m ≤ n) :
    Aligned L m (fun j => C (k+j)) :=
  fun j t => h (k+j) (by omega)

theorem Aligned.image (h : Aligned L n C) (D : W.Route i j) :
    Aligned (D.raise L) n (fun k => D.go ∘ C k) :=
  fun k t => (h k t).image D

namespace Seed
variable (a : Seed F i)

def displays (T : Col) (v : (Review P W).α) :=
  ∃ (U : Col) (x y : Label W) (p : Focus a U T x y), v = p.fields

theorem follow {v} (g : a.displays T v) (e : Ray.Edge (W.cap i) W.h T V)
    (s : Sync a.R T V) :
    a.displays V ((Review P W).move (Route.refl i) (T 0) (V 0) v) := by
  obtain ⟨U,x,y,p,rfl⟩ := g
  exact ⟨_,_,_,p.later e s,p.prolong_fields e s⟩

theorem appears {v} (g : a.displays (C 0) v) (t : Block W i n C)
    (h : Aligned a.R n C) (p : m ≤ n) :
    a.displays (C m) ((Review P W).move (Route.refl i) (C 0 0) (C m 0) v) := by
  have f : (Review P W).ok i (C 0 0) v := by
    obtain ⟨_,_,_,z,rfl⟩ := g
    exact z.fields_ok
  induction m with
  | zero =>
    rwa [(Review P W).stay f (Block.slot t p).source]
  | succ m ih =>
    have l := Nat.le_of_succ_le p
    have e := t.2 m (m+1) (Nat.lt_succ_self _) p
    have z := a.follow (ih l) e (h m p)
    rwa [(Review P W).before f (Block.slot t l) (edge_slot e)] at z
end Seed

namespace Focus
variable {a : Seed F i} (h : Focus a U (C 0) x y)
variable (g : Block W i n C) (r : n ≤ W.h) (d : n ≤ W.d i)
def sample (h : Focus a U (C 0) x y) (g : Block W i n C) (r : n ≤ W.h)
    (d : n ≤ W.d i) : Instance (Review P) n :=
  ⟨W,i,C,h.fields,r,d,g,h.fields_ok⟩

theorem common_frame (t : Aligned a.R n C) :
    (h.sample g r d).Has F.frame.every := by
  apply F.frame.of_all
  intro k l
  obtain ⟨T,p,q,c,e⟩ := a.appears (v := h.fields) ⟨_,_,_,h,rfl⟩ g t l
  exact ⟨_,_,_,_,c,e⟩

include h g r d in
theorem consistent (t : Aligned a.R n C) (l : F.length ≤ n) (p : a.active (C 0))
    (lx : low i (C 0) (prolong i (U 0) (C 0 0) x))
    (ly : low i (C 0) y) (lp : low i (C 0) (move a.R (U 0) (C 0 0) x))
    (no : ((conflict H b).test W).holds i (C 0)
      (a.record h.now.fits,prolong i (U 0) (C 0 0) x,y)) : False :=
  F.eliminate (F.limit.2.2 b).1 l (h.sample g r d) (h.common_frame g r d t)
    ⟨⟨p,lp,ly⟩,lx,ly⟩ no

include h g r d in
theorem consistent_formula (t : Aligned a.R n C) (l : F.length ≤ n) (p : a.active (C 0))
    (lx : low i (C 0) (prolong i (U 0) (C 0 0) x))
    (ly : full i (C 0) y) (lp : full i (C 0) (move a.R (U 0) (C 0 0) x))
    (yes : ((F.origin b).test W).holds i (C 0)
      (a.args (C 0 0),move a.R (U 0) (C 0 0) x,y))
    (no : value (a.record h.now.fits) (!b) (C 0) (prolong i (U 0) (C 0 0) x) y) : False :=
  F.eliminate (F.limit.2.2 b).2 l (h.sample g r d) (h.common_frame g r d t)
    ⟨⟨p,lp.1,ly.1⟩,lx,ly.1⟩ ⟨⟨yes,lp.2,ly.2⟩,no⟩

end Focus

end
end YarnI3.Label
