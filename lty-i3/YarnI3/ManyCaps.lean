import YarnI3.WidthOne

/-! Arbitrary standard finite cap lists inside the original grid, with the exact square law below each requested level. -/
namespace YarnI3
open F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.B LTF.B.Fm
open LaverReflection (N T Z)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 9800
variable {X Y U : Type} {r : X → X → Prop} {s : Y → Y → Prop} {t : U → U → Prop}

namespace Interval
open LTF.A.Model (Ops IsPA num add S lt le le_refl le_trans zero_le lt_succ_self
  numeral num_inj num_lt lt_succ lt_num_iff)
variable {M : Type} [Ops M] [IsPA M] {w : X}
  {A : F1PA.Sets.Presentation r w M} {D : Scheme A} {m : Nat}

structure Caps (D : Scheme A) (m : Nat) where
  rank : Nat → X
  first : rank 0 = D.a
  contains : ∀ t, t ≤ m → F1PA.Sets.Sub r (rank t) D.src
  advance : ∀ i n t, t ≤ m → At r (D.row i n) (rank t) (rank (t+1))
  commute : ∀ i n t, t < m → ∀ x y z u v, r x (rank t) →
    At r (D.row (add i (S n)) (num 0)) x y → At r (D.row i (S n)) x z →
    At r (D.row i n) y u → At r (D.row (add i (S n)) (num 0)) z v → u = v

namespace Caps
variable (C : Caps D m)

open scoped Classical in
def atIndex (i : M) := if h : ∃ t : Nat, num t = i then C.rank h.choose else D.a

theorem standard (t : Nat) : C.atIndex (num t) = C.rank t := by
  have h : ∃ s : Nat, num s = (num t : M) := ⟨t,rfl⟩
  rw [atIndex,dite_eq_left h]
  exact congrArg _ (num_inj.mp h.choose_spec)

theorem get {i : M} (l : le i (num m)) : ∃ j : Nat, j ≤ m ∧ i = num j := by
  rcases l with l|rfl
  · obtain ⟨j,t,rfl⟩ := lt_num_iff.mp l
    exact ⟨j,Nat.le_of_lt t,rfl⟩
  exact ⟨_,Nat.le_refl _,rfl⟩

theorem list : ∃ d, ∀ i, le i (S (num m)) → ∀ y, At r d (A.bar i) y ↔ y = C.atIndex i := by
  obtain ⟨d,h,p⟩ := finite_list A C.atIndex (m+2)
  refine ⟨d,fun i l y => ?_⟩
  have z : lt i (num (m+2)) := by rw [A.numeral (m+1),A.numeral m]; exact lt_succ.mpr l
  exact ⟨fun q => h.unique q (p _ z),fun q => q.symm ▸ p _ z⟩

def rows (B : D.Peak) {d : X}
    (h : ∀ i, le i (S (num m)) → ∀ y, At r d (A.bar i) y ↔ y = C.atIndex i) :
    (D.grid d).Rows (num m) B.l B.k where
  src := D.src
  dst := D.dst
  cap := C.atIndex
  high := fun i l => (h i l _).mpr rfl
  height := fun i t x => (h i t x).mp
  startBelow := by rw [C.standard,C.first]; exact B.sup.below
  contains := by
    intro t l
    obtain ⟨j,q,rfl⟩ := get l
    rw [C.standard]
    exact C.contains _ q
  present := fun _ _ _ => ⟨_,(D.entry _ _ _ _).mpr rfl⟩
  unique := fun _ _ _ _ a b => ((D.entry _ _ _ _).mp a).trans ((D.entry _ _ _ _).mp b).symm
  elementary := by
    intro i n f t
    rw [(D.entry _ _ _ _).mp t]
    exact D.elem _ _
  advance := by
    intro i n f t j l
    obtain ⟨k,q,rfl⟩ := get l
    rw [(D.entry _ _ _ _).mp t,← A.numeral k,C.standard,C.standard]
    exact C.advance i n _ q
  commute := by
    intro i n t f g b _ e u j k x y z v w l
    rw [(D.entry _ _ _ _).mp u,(D.entry _ _ _ _).mp j,(D.entry _ _ _ _).mp k]
    obtain ⟨s,q,rfl⟩ := lt_num_iff.mp e
    rw [C.standard] at l
    exact C.commute i n _ q x y z v w l
  fixed := by
    intro i f a t y x p
    rw [(B.at_iff _ _).mp y] at p
    rw [(D.entry _ _ _ _).mp t]
    exact D.fixed i _ _ ((D.rank i).contains A.U (D.la.1.lower (D.low i)).1 _ p)
  shift := by
    intro i n f z t e a b p k
    rw [(D.entry _ _ _ _).mp z,(B.at_iff _ _).mp p,(B.at_iff _ _).mp k]
    exact D.move i n t e

end Caps

end Interval

end
end YarnI3
