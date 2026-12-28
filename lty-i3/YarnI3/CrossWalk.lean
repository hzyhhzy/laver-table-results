import YarnI3.EarlierComparison

/-! Moving the counterexample supplied by the reading command along
the shorter edge. The initial comparison can be strengthened before
the move, while the final six links need only rank one. -/
namespace YarnI3.Label
open YarnI3.Dyadic F1PA.Machine LTF.HUGE.Finite Scene
noncomputable section
set_option maxHeartbeats 3100000
set_option maxRecDepth 10000
variable {H : Periods} {W : Scene H} {i j k : W.Ix} {u v w : Nat} {P : Domain H}
  {F : Clause P} {x x' y y' z : Label W} {U V T : Col} {b : Bool}
  {D : W.Route i j} {E : W.Route j k} {L M Q : W.Local i}

variable {a d : Duo W} {X : Road W} {n : Nat}

theorem ready_cross (p : Ready i U a) (e : Ray.Edge (W.cap i) n U V) (l : 1 ≤ n) :
    Ready i V (push (Route.refl i) (U 0) (V 0) a) :=
  ⟨p.1.extend (edge_slot e),p.2.1.extend (edge_slot e),
    pass_low p.1 e l p.2.2.1,pass_low p.2.1 e l p.2.2.2⟩

theorem walk_cross (p : walks i U X) (e : Ray.Edge (W.cap i) n U V) (l : 1 ≤ n) :
    walks i V (carry (Route.refl i) (U 0) (V 0) X) :=
  ⟨fun k => ready_cross (p.1 k) e l,p.slot (edge_slot e)⟩

theorem cross (e : Ray.Edge (W.cap i) n U V) (l : 1 ≤ n)
    (g : (Pair H W).ok i (U 0) a) (h : (Pair H W).ok i (V 0) d)
    (t : cmp i (V 0) d (push (Route.refl i) (U 0) (V 0) a))
    (s : D.go (V n) < W.cap j)
    (p : From j (D.go ∘ U) (push D (U 0) (D.go (U 0)) a) X) :
    From j (D.go ∘ V) (push D (V 0) (D.go (V 0)) d)
      (carry (Route.refl j) (D.go (U 0)) (D.go (V 0)) X) := by
  have r := Slot.arrive (D.take s (Scene.below e.right (Nat.zero_le _)))
  have q := edge_slot (carry_edge D e s)
  have k := Slot.arrive (D.take r.low (edge_slot e).inc)
  have eq : push D (V 0) (D.go (V 0)) (push (Route.refl i) (U 0) (V 0) a) =
      push (Route.refl j) (D.go (U 0)) (D.go (V 0)) (push D (U 0) (D.go (U 0)) a) :=
    ((Pair H W).before g (edge_slot e) r).trans ((Pair H W).after g k q).symm
  have z := cmp.extend t h ((Pair H W).valid g (edge_slot e)) r
  rw [eq] at z
  exact ⟨cmp.trans z (cmp.extend p.1 ((Pair H W).valid g k) (p.2.1 0).ok q),
    walk_cross p.2 (carry_edge D e s) l⟩

namespace Seed
variable (a : Seed F i)

theorem carry_KB (e : Ray.Edge (W.cap i) F.width a.next T)
    (s : D.go (T F.width) < W.cap j) {d : Duo W}
    (p : (Pair H W).ok j (D.go (a.next 0)) d)
    (h : ((F.KB b).test W).holds j (D.go ∘ a.next)
      ((P W).move D (a.O 0) (D.go (a.next 0)) a.p,d)) :
    ((F.KB b).test W).holds j (D.go ∘ T)
      ((P W).move D (a.O 0) (D.go (T 0)) a.p,push (Route.refl j) (D.go (a.next 0)) (D.go (T 0)) d) := by
  have t := carry_edge D e s
  have l := edge_slot t
  have r : Slot D (a.O 0) (D.go (a.next 0)) :=
    ⟨D.mono a.edgeSlot.inc,l.source⟩
  have g : (Input P W).ok j ((D.go ∘ a.next) 0)
      ((P W).move D (a.O 0) (D.go (a.next 0)) a.p,d) := ⟨(P W).valid a.param r,p⟩
  have z : ((F.KB b).test W).holds j (D.go ∘ T)
      ((P W).move (Route.refl j) (D.go (a.next 0)) (D.go (T 0))
        ((P W).move D (a.O 0) (D.go (a.next 0)) a.p),
       push (Route.refl j) (D.go (a.next 0)) (D.go (T 0)) d) :=
    ((F.KB b).test W).pass t (Nat.le_of_lt (F.below_bar b)) g h
  have r' : Slot (Route.refl j) (D.go (a.next 0)) (D.go (T 0)) := l
  rw [(P W).after a.param r r'] at z
  exact @z

end Seed

end
end YarnI3.Label
