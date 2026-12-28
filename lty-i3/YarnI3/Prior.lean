import YarnI3.Routes

/-! The first column is retained only as a witness to the long edge.
The second column is needed only through the shorter width. Neither
one needs to be consecutive with the current column. -/
namespace YarnI3.Label
open YarnI3.Dyadic F1PA.Machine LTF.HUGE.Finite Scene
noncomputable section
set_option maxHeartbeats 3100000
set_option maxRecDepth 10000
variable {H : Periods} {W : Scene H} {i j k : W.Ix} {u v w : Nat} {P : Domain H}
  {F : Clause P} {x x' y y' z : Label W} {U V T : Col} {b : Bool}
  {D : W.Route i j} {E : W.Route j k} {L M Q : W.Local i}

def Sync (R : W.Local i) (U V : Col) := ∀ k, k ≤ W.h → R.go (U k) = V k

theorem Sync.step (e : Sync L U V) (r : Ray.Edge (W.cap i) W.h U V)
    {n} (l : n ≤ W.h) : Step L n U V :=
  ⟨lower r.left l,lower r.right l,fun _ h => e _ (Nat.le_trans (Nat.le_of_lt h) l),
    Nat.le_of_eq (e _ l)⟩

theorem Sync.image (e : Sync L U V) (D : W.Route i j) :
    Sync (D.raise L) (D.go ∘ U) (D.go ∘ V) :=
  fun m p => (D.raise_go L _).trans (congrArg D.go (e m p))

namespace Seed
variable (a : Seed F i)

structure Prior (a : Seed F i) (U : Col) : Prop where
  high : F.width < W.h
  before : Ray.Edge (W.cap i) F.width a.next U
  long : ∃ A, Ray.Edge (W.cap i) W.h A U ∧ ∀ k, k ≤ F.width → a.O k = A k

namespace Prior
variable {a : Seed F i} (p : a.Prior U)
include p

theorem fits : a.Fits (U 0) :=
  ⟨p.before.gap,inside p.before.right (Nat.zero_le _)⟩

theorem late (h : Ray.Edge (W.cap i) W.h U V) : a.Prior V := by
  obtain ⟨A,e,r⟩ := p.long
  exact ⟨p.high,p.before.trans (prefix_edge h (Nat.le_of_lt p.high)),A,e.trans h,r⟩

theorem lift (D : W.Route i j) (l : D.go (U W.h) < W.cap j)
    (g : D.go a.r < W.cap j) : (a.lift D g).Prior (D.go ∘ U) := by
  obtain ⟨A,e,r⟩ := p.long
  refine ⟨p.high,?_,D.go ∘ A,carry_edge D e l,fun n t => congrArg D.go (r n t)⟩
  rw [a.lift_next]
  exact carry_edge D p.before (D.take l (Scene.below e.right (Nat.le_of_lt p.high)))

theorem bring {n} (h : n ≤ F.width) :
    ∃ Q : W.Local i, Q.Fixes (a.O 0) ∧ (∀ k, k ≤ n → Q.go (a.O k) = U k) ∧
    Q.go (U n) ≤ U (n+1) := by
  obtain ⟨A,e,r⟩ := p.long
  obtain ⟨Q,f,z,t⟩ := witness e (Nat.lt_of_le_of_lt h p.high)
  exact ⟨Q,by rwa [r _ (Nat.zero_le _)],fun k y => by rw [r _ (Nat.le_trans y h)]; exact z _ y,t⟩

theorem column : Ray.Column (W.cap i) W.h U := by
  obtain ⟨A,e,_⟩ := p.long
  exact e.right

theorem six : 6 ≤ W.h := Nat.le_trans (Nat.le_of_lt F.six) (Nat.le_of_lt p.high)

theorem upper : a.O 0 < U 0 := Nat.lt_trans (a.before _) p.before.gap

theorem base : Slot (Route.refl i) (a.O 0) (U 0) := a.from_base p.fits

end Prior

def args (u : Nat) := (P W).move (Route.refl i) (a.O 0) u a.p
theorem args_ok (f : a.Fits u) : (P W).ok i u (a.args u) := (P W).valid a.param (a.from_base f)
theorem args_ext (f : a.Fits u) (s : Slot (Route.refl i) u v) :
    (P W).move (Route.refl i) u v (a.args u) = a.args v :=
  (P W).after a.param (a.from_base f) s

theorem args_move (f : a.Fits u) (s : Slot D u v) (g : D.go a.r < W.cap j) :
    (P W).move D u v (a.args u) = (a.lift D g).args v := by
  have e := (a.lift D g).from_base (a.lift_fits f s g)
  exact ((P W).before a.param (a.from_base f) s).trans
    ((P W).after a.param (a.baseSlot g) e).symm

def active (U : Col) := (F.active.test W).holds i U (a.args (U 0))

theorem active_pass (f : a.Fits (U 0)) (l : F.active.rank ≤ W.h)
    (e : Ray.Edge (W.cap i) W.h U V) (h : a.active U) : a.active V := by
  have p : (F.active.test W).holds i V
      ((P W).move (Route.refl i) (U 0) (V 0) (a.args (U 0))) :=
    (F.active.test W).pass e l (a.args_ok f) h
  rw [a.args_ext f (edge_slot e)] at p
  exact p

end Seed

end
end YarnI3.Label
