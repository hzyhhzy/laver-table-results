import Budget
import Diagonal
set_option autoImplicit false
namespace LaverCPS
open InnerInduction FiniteTypes
variable {s : System} {j : s.M} {f : Nat → Nat}

theorem iter_long (l : ∀ i, i ≤ f i) {x a b} (h : a ≤ b) :
    iter f a x ≤ iter f b x := by
  induction b with
  | zero => rw [show a=0 by omega];exact Nat.le_refl _
  | succ b ih =>
    by_cases eq : a = b+1
    · subst a; exact Nat.le_refl _
    exact Nat.le_trans (ih (by omega)) (l _)

theorem monotone_many (m : ∀ a b, a ≤ b → f a ≤ f b) (l : ∀ i, i ≤ f i)
    (a b : Nat) (h : a ≤ b) : many f a ≤ many f b :=
  Nat.le_trans (iterMono m a h) (iter_long l h)

theorem iter_many (m : ∀ a b, a ≤ b → f a ≤ f b) (l : ∀ i, i ≤ f i) (n x) :
    iter f (n*x) x ≤ iter (many f) n x := by
  induction n with
  | zero => rw [Nat.zero_mul]; exact Nat.le_refl _
  | succ n ih =>
    have add (a b) : iter f (a+b) x = iter f b (iter f a x) := by
      induction b with
      | zero => rfl
      | succ b hb => rw [←Nat.add_assoc,iter,hb];rfl
    have ge : x ≤ iter f (n*x) x := iter_long l (Nat.zero_le _)
    rw [Nat.succ_mul,add]
    exact Nat.le_trans (iterMono m x ih) (iter_long l (Nat.le_trans ge ih))

theorem enough (H n : Nat) :
    ∃ x, H+(x+1+n)*weight H (H+1) ≤ x*x := by
  let u := weight H (H+1)
  let x := u+1+H+(1+n)*u
  refine ⟨x,?_⟩
  have h : u+1 ≤ x := by unfold x;omega
  have k := Nat.mul_le_mul_left x h
  rw [Nat.mul_succ] at k
  change H+(x+1+n)*u ≤ x*x
  rw [Nat.add_assoc x,Nat.add_mul]
  have b : H+(1+n)*u ≤ x := by unfold x;omega
  omega

theorem longPath (j0 : 0 < s.pt j 0) :
    Sat (diag (many (many (s.pt j)))) := by
  intro n
  let d := n+1
  let H := d+1
  obtain ⟨x,hx⟩ := enough H n
  let z := many (many (s.pt j)) x
  let w := frame j0 (d:=d) (by omega) z
  have good (i) : Hop s H (orbit j) (grid j H (x+1+i)) := by
    have e := gridHop j0 H (by omega : 0 < x+1+i)
    rw [grid0] at e;exact e
  let Y : Path w n := {
    y := fun i => grid j H (x+1+i)
    good := fun i _ => ⟨gridAsc j0 H _,good i⟩
    step := fun i k l _ => ⟨(good i).1 _ (Nat.le_refl _),gridHop j0 H (by omega)⟩ }
  have a : cost j0 d x ≤ grid j H x d :=
    cheap j0 (gridEnds j0 (by omega : d ≤ H) _)
  refine ⟨w,show n ≤ H by omega,Y,x,Nat.lt_of_le_of_lt a
    ((gridStep j0 H x).1 d (by omega)),(fun _ h => h),?_⟩
  change ¬z < grid j H (x+1+n) H
  rw [gridTop]
  have oe (i) : orbit j i = iter (s.pt j) i 0 := by
    induction i with
    | zero => exact orb0 _
    | succ i ih => rw [orbS,ih];rfl
  rw [oe]
  have m : ∀ a b, a ≤ b → s.pt j a ≤ s.pt j b := fun _ _ h => ptMono j h
  exact Nat.not_lt.mpr (Nat.le_trans (iter_long (ptInfl j) hx)
    (Nat.le_trans (iterMono m _ (Nat.zero_le x)) (iter_many m (ptInfl j) x x)))

theorem impossible (j0 : 0 < s.pt j 0) (h : Grow (s.pt j)) : False := by
  have m : ∀ a b, a ≤ b → s.pt j a ≤ s.pt j b := fun _ _ h => ptMono j h
  have a : Grow (many (s.pt j)) := h.many m
  exact Grow.contra (a.many (monotone_many m (ptInfl j))) (longPath j0)

theorem growThreshold {R : Nat → Nat → Prop} (d : Proves (bound R))
    (le : ∀ x y z, 2^x ≤ y → R y z → f x ≤ z) : Grow f := by
  intro P G s x
  let e := snd P N
  have u := growPow s x
  let D := fun i => Classical.choose (hasLeast (trueBound d i))
  have d' : Grow D := fromProof (f:=D) d (by
    intro i y h
    exact (Classical.choose_spec (hasLeast (trueBound d i))).2 _ h)
  apply (d' u e).forget
  intro w p t hp v
  refine ⟨(p.1.1,p.2),avPair.mpr ⟨(avPair.mp (avPair.mp hp).1).1,(avPair.mp hp).2⟩,v.1.1,?_⟩
  have hr : R p.1.2 (D p.1.2) := by
    exact (Classical.choose_spec (hasLeast (trueBound d _))).1
  exact Nat.le_trans (le _ _ _ v.1.2 hr) v.2
end LaverCPS
