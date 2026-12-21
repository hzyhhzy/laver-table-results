import SuperData

/-! # Preservation of the local 2-huge assertion

The normal sample is required for the points, their subsets and sets of
subsets. Each use of a higher type is explicit below. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Cardinal Ordinal ThreeHuge ThreeHuge.Standard Set
universe u v w
namespace Q5Bounds.Targets

variable {ι X : Type u} {U : Ultra ι} {Y : ι → Type u} [LinearOrder X]
  [∀ i, LinearOrder (Y i)]

structure Window (U : Ultra ι) (X : Type u) (Y : ι → Type u) [LinearOrder X]
    [∀ i, LinearOrder (Y i)] where
  r : Rep U X Y
  lt : ∀ a b, Valid U (a < b) (fun i => r.val a i < r.val b i)
  s : Sample U X
  t : Sample U (Set X)
  z : Sample U (Tests X)

namespace Window

variable (P : Window U X Y)
def sets := P.r.subsets P.s
def tests := P.sets.subsets P.t
def weights := P.tests.subsets P.z
def maps := P.r.arrow P.r P.s
def arrays := P.r.arrow P.tests P.s

theorem ltMatch {a b : X} {g h : ∀ i, Y i} (e : P.r.Matches a g) (f : P.r.Matches b h) :
    Valid U (a < b) (fun i => g i < h i) := by
  exact (P.lt a b).congr (U.mono₂ e f fun i u v => by rw [u,v])

theorem eqMatch {a b : X} {g h : ∀ i, Y i} (e : P.r.Matches a g) (f : P.r.Matches b h) :
    Valid U (a = b) (fun i => g i = h i) := by
  exact (P.r.eq a b).congr (U.mono₂ e f fun i u v => by rw [u,v])

theorem lists {x : Set X} {d : X} {e : ∀ i, Set (Y i)}
    (hx : P.sets.Matches x e) :
    Valid U (Lists x d) (fun i => Lists (e i) (P.r.val d i)) := by
  unfold Lists
  apply P.maps.ex
  intro f
  have ev (a : X) : P.r.Matches (f a) (fun i => P.maps.val f i (P.r.val a i)) :=
    P.r.app P.r P.s (P.maps.self f) (P.r.self a)
  refine Valid.and (P.r.all ?_) (Valid.and (P.r.all ?_) (P.r.all ?_))
  · exact fun a => (P.lt a d).imp (P.r.mem P.s hx (ev a))
  · intro b
    refine (P.r.mem P.s hx (P.r.self b)).imp (P.r.ex ?_)
    exact fun a => (P.lt a d).and (P.eqMatch (ev a) (P.r.self b))
  intro a
  refine (P.lt a d).imp (P.r.all ?_)
  exact fun b => (P.lt b d).imp ((P.lt a b).imp (P.ltMatch (ev a) (ev b)))

variable {W : Weights X} {H : ∀ i, Weights (Y i)} (hw : P.weights.Matches W H)
include hw

theorem many {p : Tests X} {q : ∀ i, Tests (Y i)}
    (e : ∀ x, Valid U (x ∈ p) (fun i => P.sets.val x i ∈ q i)) :
    Valid U (p ∈ W) (fun i => q i ∈ H i) :=
  P.tests.mem P.z hw (P.sets.setOf P.t e)

theorem filter : Valid U (FilterPart W) (fun i => FilterPart (H i)) := by
  unfold FilterPart
  refine Valid.and (P.many hw ?_) (Valid.and (Valid.neg (P.many hw ?_))
    (Valid.and (P.tests.all ?_) (Valid.and (P.tests.all ?_) (P.tests.all ?_))))
  · exact fun _ => Valid.const U True
  · exact fun _ => Valid.const U False
  · intro p
    apply P.tests.all
    intro q
    refine (P.tests.mem P.z hw (P.tests.self p)).imp (Valid.imp (P.sets.all ?_)
      (P.tests.mem P.z hw (P.tests.self q)))
    exact fun x => (P.sets.mem P.t (P.tests.self p) (P.sets.self x)).imp
      (P.sets.mem P.t (P.tests.self q) (P.sets.self x))
  · intro p
    apply P.tests.all
    intro q
    refine (P.tests.mem P.z hw (P.tests.self p)).imp
      ((P.tests.mem P.z hw (P.tests.self q)).imp (P.many hw ?_))
    exact fun x => (P.sets.mem P.t (P.tests.self p) (P.sets.self x)).and
      (P.sets.mem P.t (P.tests.self q) (P.sets.self x))
  intro p
  refine (P.tests.mem P.z hw (P.tests.self p)).or (P.many hw ?_)
  exact fun x => (P.sets.mem P.t (P.tests.self p) (P.sets.self x)).neg

theorem normal : Valid U (NormalPart W) (fun i => NormalPart (H i)) := by
  unfold NormalPart
  refine Valid.and (P.r.all ?_) (P.arrays.all ?_)
  · intro a
    refine P.many hw ?_
    exact fun x => P.r.mem P.s (P.sets.self x) (P.r.self a)
  intro A
  have app (a : X) : P.tests.Matches (A a) (fun i => P.arrays.val A i (P.r.val a i)) :=
    P.r.app P.tests P.s (P.arrays.self A) (P.r.self a)
  refine Valid.imp (P.r.all (fun a => P.tests.mem P.z hw (app a))) (P.many hw ?_)
  intro x
  refine P.r.all ?_
  exact fun a => (P.r.mem P.s (P.sets.self x) (P.r.self a)).imp
    (P.sets.mem P.t (app a) (P.sets.self x))

theorem complete (k : X) :
    Valid U (CompletePart W k) (fun i => CompletePart (H i) (P.r.val k i)) := by
  unfold CompletePart
  apply P.r.all
  intro d
  refine (P.lt d k).imp (P.arrays.all ?_)
  intro A
  have app (a : X) : P.tests.Matches (A a) (fun i => P.arrays.val A i (P.r.val a i)) :=
    P.r.app P.tests P.s (P.arrays.self A) (P.r.self a)
  refine Valid.imp (P.r.all (fun a => (P.lt a d).imp (P.tests.mem P.z hw (app a)))) (P.many hw ?_)
  intro x
  refine P.r.all ?_
  exact fun a => (P.lt a d).imp (P.sets.mem P.t (app a) (P.sets.self x))

theorem types (k l : X) :
    Valid U (TypePart W k l) (fun i => TypePart (H i) (P.r.val k i) (P.r.val l i)) := by
  unfold TypePart
  refine P.many hw ?_
  intro x
  refine Valid.and (P.lists (d:=k) (P.r.setOf P.s ?_)) (P.lists (d:=l) (P.sets.self x))
  exact fun a => (P.r.mem P.s (P.sets.self x) (P.r.self a)).and (P.lt a l)

omit hw in
theorem hit (k l : X) : Valid U (Hit k l) (fun i => Hit (P.r.val k i) (P.r.val l i)) := by
  unfold Hit
  apply P.weights.ex
  intro W
  have h := P.weights.self W
  exact (P.filter h).and ((P.normal h).and ((P.complete h k).and (P.types h k l)))

#print axioms hit
end Window
end Q5Bounds.Targets
