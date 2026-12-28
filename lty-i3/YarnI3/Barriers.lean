import YarnI3.SeedActions

/-! The rank-two reading command after the local witness has acted.
The last tested point controls the allowed future directions. -/
namespace YarnI3.Label
open YarnI3.Dyadic F1PA.Machine LTF.HUGE.Finite Scene
noncomputable section
set_option maxHeartbeats 3100000
set_option maxRecDepth 10000
variable {H : Periods} {W : Scene H} {i j k : W.Ix} {u v w : Nat} {P : Domain H}
  {F : Clause P} {x x' y y' z : Label W} {U V T : Col} {b : Bool}
  {D : W.Route i j} {E : W.Route j k} {L M Q : W.Local i}

namespace Seed
variable (a : Seed F i)

def start (x y : Label W) : Duo W :=
  (move a.R (a.O 0) (a.next 0) x,move (Route.refl i) (a.O 0) (a.next 0) y)

theorem start_ok (h : ok i (a.O 0) x) (g : ok i (a.O 0) y) :
    (Pair H W).ok i (a.next 0) (a.start x y) :=
  ⟨h.extend a.edgeSlot,g.extend (Slot.extend a.edgeSlot.inc a.edgeSlot.room)⟩

theorem start_cmp (h : ok i (a.O 0) x) (g : ok i (a.O 0) y)
    (h' : ok i (a.O 0) x') (g' : ok i (a.O 0) y')
    (p : Pre i (a.O 0) x x') (q : Pre i (a.O 0) y y') :
    cmp i (a.next 0) (a.start x y) (a.start x' y') :=
  ⟨p.extend h h' a.edgeSlot,q.extend g g' (Slot.extend a.edgeSlot.inc a.edgeSlot.room)⟩

theorem goalSlot (g : D.go a.r < W.cap j) : Slot D (a.next 0) (D.go (a.next 0)) :=
  Slot.arrive (D.take g (a.bound 0))

theorem start_lift (g : D.go a.r < W.cap j) (p : ok i (a.O 0) x) (q : ok i (a.O 0) y) :
    (a.lift D g).start (move D (a.O 0) (D.go (a.O 0)) x) (move D (a.O 0) (D.go (a.O 0)) y) =
      push D (a.next 0) (D.go (a.next 0)) (a.start x y) := by
  have s := (a.lift D g).edgeSlot
  rw [a.lift_next] at s
  have e := Slot.extend a.edgeSlot.inc a.edgeSlot.room
  have t := Slot.extend s.inc s.room
  rw [start,start,push,a.lift_next]
  apply Prod.ext
  · exact (p.comp (a.baseSlot g) s).trans
      ((congrArg (fun E : W.Route i j => move E (a.O 0) (D.go (a.next 0)) x)
        (D.exchange a.R).symm).trans (p.comp a.edgeSlot (a.goalSlot g)).symm)
  exact (q.comp (a.baseSlot g) t).trans
    ((congrArg (fun E : W.Route i j => move E (a.O 0) (D.go (a.next 0)) y)
       (D.id_last.trans D.id_first.symm)).trans (q.comp e (a.goalSlot g)).symm)

/-- An attempted counterexample after one more direction. -/
def block (b : Bool) (w : Nat) (x y : Label W) :=
  ∀ {j} (D : W.Route i j), D.go w < W.cap j → ∀ X,
    From j (D.go ∘ a.next) (push D (a.next 0) (D.go (a.next 0)) (a.start x y)) X →
    ¬ ((F.KB b).test W).holds j (D.go ∘ a.next)
      ((P W).move D (a.O 0) (D.go (a.next 0)) a.p,X 6)

theorem block_mono (s : a.r < w) (h : ok i (a.O 0) x) (g : ok i (a.O 0) y)
    (h' : ok i (a.O 0) x') (g' : ok i (a.O 0) y')
    (p : Pre i (a.O 0) x x') (q : Pre i (a.O 0) y y')
    (z : a.block b w x y) : a.block b w x' y' := by
  intro j D l X f t
  apply z D l X _ t
  have e := cmp.extend (a.start_cmp h g h' g' p q) (a.start_ok h g) (a.start_ok h' g')
    (a.goalSlot (D.take l (Nat.le_of_lt s)))
  exact ⟨cmp.trans e f.1,f.2⟩

theorem block_fixed (g : L.go a.r < W.cap i) (e : L.go a.r = a.r)
    (h : ok i (a.O 0) x) : (a.lift L g).block b w x y ↔ a.block b w x y := by
  unfold block start
  rw [a.same_next g e,a.same_p g e,a.same_O g e]
  change (∀ {j} (D : W.Route i j), D.go w < W.cap j → ∀ X,
    From j (D.go ∘ a.next) (push D (a.next 0) (D.go (a.next 0))
      (move (L.raise a.R) (a.O 0) (a.next 0) x,move (Route.refl i) (a.O 0) (a.next 0) y)) X →
    ¬ ((F.KB b).test W).holds j (D.go ∘ a.next)
      ((P W).move D (a.O 0) (D.go (a.next 0)) a.p,X 6)) ↔ _
  rw [a.same_apply e h]

theorem block_lift (g : D.go a.r < W.cap j) (p : ok i (a.O 0) x) (q : ok i (a.O 0) y)
    (l : a.r < w) (k : D.go w ≤ v) (z : a.block b w x y) :
    (a.lift D g).block b v (move D (a.O 0) (D.go (a.O 0)) x) (move D (a.O 0) (D.go (a.O 0)) y) := by
  intro m E h X f t
  have live := E.take h k
  have low := E.take live (D.mono (Nat.le_trans (a.bound 0) (Nat.le_of_lt l)))
  have s := Slot.arrive low
  have r := a.start_ok p q
  rw [a.start_lift g p q,a.lift_next] at f
  change From m (E.go ∘ D.go ∘ a.next)
    (push E (D.go (a.next 0)) (E.go (D.go (a.next 0)))
      (push D _ _ (a.start x y))) X at f
  have c : (D.thenDo E).go ∘ a.next = E.go ∘ D.go ∘ a.next := funext fun _ => D.chain E _
  have e : push E (D.go (a.next 0)) (E.go (D.go (a.next 0))) (push D _ _ (a.start x y)) =
      push (D.thenDo E) (a.next 0) (E.go (D.go (a.next 0))) (a.start x y) :=
    (Pair H W).compose r (a.goalSlot g) s
  rw [e] at f
  have k' := z (D.thenDo E) (by rwa [Route.chain])
  rw [c,Route.chain] at k'
  apply k' X f
  rw [a.lift_next] at t
  have q' : Slot E (D.go (a.O 0)) (E.go (D.go (a.next 0))) :=
    ⟨E.mono (D.mono a.edgeSlot.inc),low⟩
  rw [← (P W).compose a.param (a.baseSlot g) q']
  exact @t

end Seed

end
end YarnI3.Label
