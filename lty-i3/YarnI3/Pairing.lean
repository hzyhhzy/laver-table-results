import YarnI3.Output
import YarnI3.Routes

/-! Pairing at the current edge. The synchronized row can be applied before or after an arbitrary change of stage, and a pairing can be retained while the head advances. -/
namespace YarnI3
open YarnI3.Dyadic F1PA.Machine Scene LTF.HUGE.Finite
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {H : Periods} {P Q S T : Domain H} {W : Scene H} {i j k : W.Ix}
  {n m a q : Nat} {C : Nat → Nat → Nat} {D : W.Route i j} {E : W.Route j k}

variable {U V Z : Nat → Nat} {R : Roster i} {L : W.Local i}


namespace Scene.Params
variable {A : Params W} {x y : A.α} {u v w t : Nat}

def Matches (A : Params W) (L : W.Local i) (u v : Nat) (x y : A.α) :=
  A.move L u v x = A.stretch i u v y

namespace Matches
variable (h : A.Matches L u v x y)
include h

theorem further (g : A.ok i u x) (f : A.ok i u y) (s : Slot L u v)
    (l : Slot (Route.refl i) v w) : A.Matches L u w x y := by
  have r := Slot.extend s.inc s.room
  unfold Matches stretch at h ⊢
  rw [← A.after g s l,← A.after f r l,h]

theorem later (g : A.ok i u x) (f : A.ok i u y) (s : Slot L u v)
    (l : Slot (Route.refl i) u t) (k : Slot L t w) (p : Slot (Route.refl i) v w) :
    A.Matches L t w (A.stretch i u t x) (A.stretch i u t y) := by
  unfold Matches stretch
  rw [A.before g l k,A.before f l (Slot.extend k.inc k.room)]
  exact h.further g f s p

theorem transport (g : A.ok i u x) (f : A.ok i u y) (s : Slot L u v)
    (l : Slot D u t) (p : Slot D v w) (k : Slot (D.raise L) t w) :
    A.Matches (D.raise L) t w (A.move D u t x) (A.move D u t y) := by
  unfold Matches stretch at h ⊢
  rw [← A.slide g s p l k,h,A.before f (Slot.extend s.inc s.room) p,
    A.after f l (Slot.extend k.inc k.room)]

end Matches
end Scene.Params

namespace Roster.Ready
variable (r : R.Ready n C)
include r

theorem at_slot (b : Block W i n C) (h : q ≤ W.d i) (l : a < n) :
    Slot (R.now q) (C a 0) (C (a+1) 0) :=
  ⟨Nat.le_of_eq (r.sync b h l _ (Nat.zero_le _)),
    inside (b.1 _ l).column (Nat.zero_le _)⟩

end Roster.Ready

namespace Pairing

def request (P : Domain H) : Marked (((Domain.number H).prod P).prod P) where
  holds := fun W i n C R x => 0 < n →
    (P W).Matches (R.now x.1.1) (C 0 0) (C 1 0) x.1.2 x.2
  tail := by
    rintro W i n C R ⟨⟨q,x⟩,y⟩ a m b ⟨⟨d,g⟩,f⟩ r t p z
    have l : 0 < n := by omega
    have s := r.at_slot b d l
    have k := r.at_slot b d (by omega : a < n)
    have v : Slot (Route.refl i) (C 1 0) (C (a+1) 0) := by
      rcases Nat.eq_zero_or_pos a with rfl|u
      · exact Slot.refl s.room
      exact edge_slot (b.2 1 (a+1) (by omega) (by omega))
    exact (t l).later g f s (Block.slot b (by omega : a ≤ n)) k v
  image := by
    rintro W i j n C R ⟨⟨q,x⟩,y⟩ D b ⟨⟨d,g⟩,f⟩ r t p l
    have s := r.at_slot b d l
    have z := Block.entry b p
    have h := Slot.arrive (D.take p (Nat.le_trans (Scene.below (b.1 1 l).column (Nat.zero_le _))
      (b.below l (Nat.le_refl _))))
    have k : Slot (D.raise (R.now q)) (D.go (C 0 0)) (D.go (C 1 0)) := by
      refine ⟨?_,h.room⟩
      rw [Route.raise_go]
      exact D.mono s.reach
    change (P W).Matches ((R.push D).now q) _ _ _ _
    rw [← r.shift z.low d]
    exact (t l).transport g f s z h k

theorem spend (P : Domain H) :
    (request P).Spend 1 (Request.truth ((Domain.number H).prod P)) := by
  rintro W i n C ⟨q,x⟩ R b ⟨d,g⟩ r _ _ _
  have l : 0 < 1+n := by omega
  have s := r.at_slot b d l
  let y := (P W).move (R.now q) (C 0 0) (C 1 0) x
  refine ⟨y,(P W).valid g s,?_⟩
  intro p
  have k := r.at_slot b d (by omega : 1 < 1+n)
  change (P W).move (R.now q) (C 1 0) (C 2 0)
    ((P W).move (Route.refl i) (C 0 0) (C 1 0) x) = (P W).move (Route.refl i) _ _ y
  unfold y
  rw [(P W).before g (Block.slot b l) k,(P W).after g s (Slot.extend k.inc k.room)]

end Pairing

end
end YarnI3
