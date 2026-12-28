import YarnI3.UniformTrials

/-! Finite systems with typed arrows. An index belongs to the retained
part of a single system. A local direction retains its exact row number. -/
namespace YarnI3
open YarnI3.Dyadic F1PA F1PA.Machine F1PA.Machine.Ray LTF.HUGE.Finite
noncomputable section
set_option maxHeartbeats 1800000

/- An interpreted model can also be built for an individual presentation, independently
of whether the presentation comes with a denial proof. Only a certified batch may be
used as a source of proof certificates for the strict comparison. -/
namespace Universal
structure Batch (H : Periods) (h s b : Nat) where
  D : YarnI3.Presentation
  A : Trial H D h s b
  cert : Nat → Nat
  ready : ∀ i, i < A.L → ∀ j, j ≤ A.depth i → cert j ≤ A.depth (i+1)

variable {H : Periods} {h s b : Nat}

def SystemFor.batch {P : LTF.B.Fm} (U : SystemFor P H h s b) : Batch H h s b := ⟨U.p.D,U.A,U.cert,U.ready⟩

namespace Batch
variable (U : Batch H h s b) {i j k l w v : Nat}

def For (P : LTF.B.Fm) := ∃ V : SystemFor P H h s b, U = V.batch
abbrev Verified := U.For head
def G (i j w : Nat) := j ≤ U.A.depth i ∧ w ≤ U.A.depth i ∧ w = U.cert j
def Fast (f : Nat → Nat) := ∀ i, i < U.A.L → ∀ j, j ≤ U.A.depth i → f j ≤ U.A.depth (i+1)

variable {P : LTF.B.Fm}

theorem correct (h : U.For P) (a : i < U.A.L) (p : U.G i j w) : Matches P w := by
  obtain ⟨V,rfl⟩ := h
  exact V.correct a p

theorem common (h : U.For P) (p : U.G i j w) (q : U.G k l v) : Same w v := by
  obtain ⟨V,rfl⟩ := h
  exact V.common p q

theorem linked (h : U.For P) (p : U.G i j w) (q : U.G k (j+1) v) : Link w v := by
  obtain ⟨V,rfl⟩ := h
  exact V.linked p q

end Batch

abbrev Condition (H : Periods) := ∀ {h s b}, Batch H h s b → Prop

def Abundant (R : Condition H) := ∀ (f : Nat → Nat) (h k n : Nat), 2 ≤ h →
  ∃ U : Batch H h (time h k) (c H (time h k + width h n)), U.Fast f ∧ R U

end Universal

structure Scene (H : Periods) where
  h : Nat
  s : Nat
  b : Nat
  sys : Universal.Batch H h s b
  total : Total
  high : 2 ≤ h
  clock : time h 0 ≤ s

namespace Scene
variable {H : Periods} (W : Scene H)

abbrev Ix := Fin W.sys.A.L
abbrev stage (i : W.Ix) := W.sys.A.atStage i
abbrev cap (i : W.Ix) := (W.stage i).cap
abbrev d (i : W.Ix) := W.sys.A.depth i
abbrev Used (i : W.Ix) (U : Nat → Nat) :=
  Usable H W.h (W.stage i).t (W.cap i) U

theorem starts (i : W.Ix) : time W.h 0 ≤ (W.stage i).t :=
  Nat.le_trans W.clock (W.sys.A.run.starts (Nat.le_of_lt i.isLt))

theorem index_large (i : W.Ix) : W.h < (W.stage i).t :=
  Nat.lt_of_lt_of_le (by unfold time; omega) (W.starts i)

structure Route (i j : W.Ix) where
  later : i.val ≤ j.val
  arrow : Dir H (W.stage i) (W.stage j)

variable {W} {i j k : W.Ix} {U V : Nat → Nat} {r m n x y : Nat}

namespace Route

def refl (i : W.Ix) : W.Route i i := ⟨Nat.le_refl _,Dir.identity H _⟩

def row (i : W.Ix) (q : Nat) (v : Valid (size (W.cap i)) q) : W.Route i i :=
  ⟨Nat.le_refl _,Dir.localAt H _ q v⟩

def pure (a : i.val ≤ j.val) : W.Route i j :=
  ⟨a,Dir.pure (W.sys.A.reach a (Nat.le_of_lt j.isLt))⟩

variable (D : W.Route i j) (E : W.Route j k)

def thenDo : W.Route i k := ⟨Nat.le_trans D.later E.later,D.arrow.thenDir E.arrow⟩

abbrev go (x : Nat) := D.arrow.go x

include D in
theorem depth : W.d i ≤ W.d j := W.sys.A.run.depth_mono D.later (Nat.le_of_lt j.isLt)

theorem same (i : W.Ix) (l : x < W.cap i) : (refl (W := W) i).go x = x :=
  Dir.go_identity _ (Nat.le_of_lt l)

theorem at_row {q} (v : Valid (size (W.cap i)) q) (x : Nat) :
    (row (W := W) i q v).go x = act (W.cap i) q x := Dir.go_local v x

theorem chain (x : Nat) : (D.thenDo E).go x = E.go (D.go x) :=
  D.arrow.go_composite E.arrow W.total x

theorem mono (a : x ≤ y) : D.go x ≤ D.go y := D.arrow.go_mono a

theorem strict (a : x < y) (b : D.go y < W.cap j) : D.go x < D.go y :=
  D.arrow.go_strict a b

theorem source (b : D.go x < W.cap j) : x < W.cap i := D.arrow.go_source W.total b

theorem take (g : D.go y < W.cap j) (l : x ≤ y) : D.go x < W.cap j :=
  Nat.lt_of_le_of_lt (D.mono l) g

theorem image (a : Ray.Column (W.cap i) r U) (l : D.go (U r) < W.cap j) :
    Ray.Column (W.cap j) r (D.go ∘ U) := by
  refine ⟨l,?_⟩
  intro x y p q
  exact D.strict (a.ordered _ _ p q) (D.take l (pa_le.mp (a.high q)))

theorem used (a : W.Used i U) (l : D.go (U W.h) < W.cap j) :
    W.Used j (D.go ∘ U) := D.arrow.usable W.total (W.index_large _) a l

def Fixes (D : W.Route i i) (u : Nat) := ∀ x, x < u → D.go x = x

end Route

/-- Basic facts on the initial parts used in tests. -/
theorem lower {z : Nat} (a : Ray.Column z r U) (l : m ≤ r) : Ray.Column z m U :=
  a.lower (pa_le.mpr l)

theorem inside {z : Nat} (a : Ray.Column z r U) (l : m ≤ r) : U m < z :=
  a.inRange (pa_le.mpr l)

theorem below {z : Nat} (a : Ray.Column z r U) (l : m ≤ r) : U m ≤ U r :=
  pa_le.mp (a.high (pa_le.mpr l))

theorem ascending {z : Nat} (a : Ray.Column z r U) (l : m ≤ n) (g : n ≤ r) :
    U m ≤ U n := pa_le.mp (a.mono (pa_le.mpr l) (pa_le.mpr g))

/-- Witness at position r+1. Bounds include points preceding the next
column that are not part of either named prefix. -/
theorem witness (e : Ray.Edge (W.cap i) n U V) (l : r < n) :
    ∃ Q : W.Route i i, Q.Fixes (U 0) ∧
      (∀ m, m ≤ r → Q.go (U m) = V m) ∧ Q.go (V r) ≤ V (r+1) := by
  obtain ⟨q,v,h,a,b⟩ := e.witness r l
  refine ⟨Route.row i q v,?_,?_,?_⟩
  · intro x hx
    rw [Route.at_row]
    exact fixed v (LTF.A.Model.lt_of_lt_of_le hx h)
  · exact fun m t => (Route.at_row v (U m)).trans (a m (pa_le.mpr t))
  · rw [Route.at_row]
    exact pa_le.mp b

end Scene
end
end YarnI3
