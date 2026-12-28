import YarnI3.Signs

/-! Monotonicity of tests with respect to a persistent relation.
Each command reverses the variance, so the formula operations retain it. -/
namespace YarnI3
open YarnI3.Dyadic Scene F1PA.Machine LTF.HUGE.Finite
noncomputable section
set_option maxHeartbeats 2600000
variable {H : Periods} {P Q R : Domain H}

structure Comparison (P : Domain H) where
  le : ∀ {W : Scene H}, W.Ix → Nat → (P W).α → (P W).α → Prop
  refl : ∀ {W : Scene H} {i u x}, (P W).ok i u x → le i u x x
  extend : ∀ {W : Scene H} {i j} {D : W.Route i j} {u v x y},
    (P W).ok i u x → (P W).ok i u y → Slot D u v → le i u x y →
    le j v ((P W).move D u v x) ((P W).move D u v y)

namespace Comparison
variable (A : Comparison P) (B : Comparison Q)

def eq (P : Domain H) : Comparison P where
  le := fun _ _ => Eq
  refl := fun _ => rfl
  extend := fun _ _ _ h => congrArg _ h

def dual : Comparison P where
  le := fun i u x y => A.le i u y x
  refl := A.refl
  extend := fun g h s => A.extend h g s

def prod : Comparison (P.prod Q) where
  le := fun i u x y => A.le i u x.1 y.1 ∧ B.le i u x.2 y.2
  refl := fun g => ⟨A.refl g.1,B.refl g.2⟩
  extend := fun g h s t => ⟨A.extend g.1 h.1 s t.1,B.extend g.2 h.2 s t.2⟩

def respects (f : Domain.Map P Q) :=
  ∀ {W : Scene H} {i u x y}, (P W).ok i u x → (P W).ok i u y → A.le i u x y →
    B.le i u ((f W).fn x) ((f W).fn y)

def grows (T : Request P) :=
  ∀ {W : Scene H} {i : W.Ix} {U x y}, (P W).ok i (U 0) x → (P W).ok i (U 0) y →
    A.le i (U 0) x y → Ray.Column (W.cap i) T.rank U →
    (T.test W).holds i U x → (T.test W).holds i U y

def increasing (S : Signs P) := A.grows S.pos ∧ A.grows S.neg

variable {A B} {S T : Request P}

theorem grows.pull {f : Domain.Map Q P} (h : A.grows T) (g : B.respects A f) :
    B.grows (T.pull f) :=
  fun a b l r => h ((f _).valid a) ((f _).valid b) (g a b l) r

theorem grows.both (h : A.grows T) (g : A.grows S) : A.grows (T.both S) :=
  fun a b l r p => ⟨h a b l (lower r (Nat.le_max_left ..)) p.1,
    g a b l (lower r (Nat.le_max_right ..)) p.2⟩

theorem grows.reject (h : A.grows T) : A.dual.grows T.reject := by
  intro W i U x y a b l _ p j D V s q
  exact p D V s (h ((P W).valid b s.slot) ((P W).valid a s.slot)
    (A.extend b a s.slot l) (lower s.right (Nat.le_succ _)) q)

theorem grows.forbid {T : Request (P.prod Q)} (h : (A.prod (eq Q)).grows T) :
    A.dual.grows (Request.forbid T) := by
  intro W i U x y a b l _ p j D V s z g q
  exact p D V s z g (h (x := ((P W).move D (U 0) (V 0) y,z)) (y := ((P W).move D (U 0) (V 0) x,z)) ⟨(P W).valid b s.slot,g⟩ ⟨(P W).valid a s.slot,g⟩
    ⟨A.extend b a s.slot l,rfl⟩ (lower s.right (Nat.le_succ _)) q)

theorem grows.eq (T : Request P) : (Comparison.eq P).grows T := by
  intro W i U x y _ _ l _ t
  change x = y at l
  subst y
  exact t

theorem grows.fresh (A : Comparison P) (t : Request Q) :
    (A.prod (Comparison.eq Q)).grows (t.pull (P.second Q)) :=
  grows.pull (B := A.prod (Comparison.eq Q)) (f := P.second Q) (grows.eq t) (fun _ _ h => h.2)

variable {S T : Signs P}

theorem increasing.get (h : A.increasing S) (b : Bool) : A.grows (S.get b) := by
  cases b
  · exact h.2
  exact h.1

theorem increasing.flip (h : A.increasing S) : A.increasing S.flip := ⟨h.2,h.1⟩

theorem increasing.meet (h : A.increasing S) (k : A.increasing T) :
    A.increasing (S.meet T) :=
  ⟨grows.reject (grows.reject (grows.both h.1 k.1)),grows.reject (grows.both (grows.reject h.2) (grows.reject k.2))⟩

theorem increasing.guard {G : Request P} (h : A.increasing S) (e : A.grows G)
    (f : A.dual.grows G) : A.increasing (S.guard G) :=
  ⟨grows.reject (grows.reject (grows.both e h.1)),grows.reject (grows.both f (grows.reject h.2))⟩

theorem increasing.pull {f : Domain.Map Q P} (h : A.increasing T) (g : B.respects A f) :
    B.increasing (T.pull f) := ⟨grows.pull h.1 g,grows.pull h.2 g⟩

theorem increasing.bind (G : Request Q) {V : Signs (P.prod Q)}
    (h : (A.prod (Comparison.eq Q)).increasing V) : A.increasing (Signs.bind G V) := by
  refine ⟨grows.reject (grows.forbid (grows.both (grows.fresh A G) h.1)),?_⟩
  have r : (A.dual.prod (Comparison.eq Q)).grows V.neg.reject := by
    intro W i U x y a b l
    exact grows.reject h.2 a b ⟨l.1,Eq.symm l.2⟩
  intro W i U x y a b l
  exact grows.forbid (grows.both (grows.fresh A.dual G) r) a b l

end Comparison
end
end YarnI3
