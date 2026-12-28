set_option autoImplicit false

namespace ThreeHuge.Acyclic
universe u
structure Algebra (A : Type u) where
  unit : A
  op : A → A → A
  comp : A → A → A
  right : ∀ x, op x unit = unit
  ld : ∀ x y z, op x (op y z) = op (op x y) (op x z)
  base : ∀ x, comp unit x = x
  roll : ∀ x y, comp x y = comp (op x y) x
  down : WellFounded (fun z x => x ≠ unit ∧ ∃ y, z = op x y)

variable {A : Type u} (L : Algebra A)

def iterate (x : A) : Nat → A
  | 0 => L.unit
  | k+1 => L.op (iterate x k) x

theorem trans_iter (x y : A) (k : Nat) :
    iterate L (L.op x y) k = L.op x (iterate L y k) := by
  induction k with
  | zero => exact (L.right x).symm
  | succ k ih =>
    rw [iterate,iterate,ih,L.ld x (iterate L y k) y]

def Bound (k : Nat) (x : A) : Prop :=
  iterate L (L.op x x) k = L.unit

theorem op_bound {x y : A} {k : Nat} (h : Bound L k y) :
    Bound L k (L.op x y) := by
  unfold Bound at *
  rw [← L.ld,trans_iter,h,L.right]

theorem comp_closed {V : A → Prop} (stable : ∀ x y, V x → V y → V (L.op x y))
    {x y : A} (u : V x) (v : V y) : V (L.comp x y) := by
  induction x using L.down.induction generalizing y with
  | h x ih =>
    by_cases e : x = L.unit
    · rw [e,L.base]
      exact v
    · rw [L.roll]
      exact ih (L.op x y) ⟨e,y,rfl⟩ (stable x y u v) u

theorem comp_bound {x y : A} {k : Nat} (hx : Bound L k x) (hy : Bound L k y) :
    Bound L k (L.comp x y) :=
  comp_closed L (fun _ _ _ h => op_bound L h) hx hy

inductive Generated (S : A → Prop) : A → Prop
  | start {x} : S x → Generated S x
  | op {x y} : Generated S x → Generated S y → Generated S (L.op x y)
  | comp {x y} : Generated S x → Generated S y → Generated S (L.comp x y)
  | map {x} (f : A → A) : f L.unit = L.unit →
      (∀ a b, f (L.op a b) = L.op (f a) (f b)) →
      Generated S x → Generated S (f x)

theorem transfer {B : Type u} (M : Algebra B) (f : A → B)
    (z : f L.unit = M.unit) (o : ∀ a b, f (L.op a b) = M.op (f a) (f b))
    {x : A} {k : Nat} (h : Bound L k x) : Bound M k (f x) := by
  have t (a : A) : iterate M (f a) k = f (iterate L a k) := by
    clear h
    induction k with
    | zero => exact z.symm
    | succ k ih => rw [iterate,iterate,ih,o]
  unfold Bound at *
  rw [← o,t,h,z]

theorem no_gain {S : A → Prop} {k : Nat} (base : ∀ a, S a → Bound L k a)
    {x : A} (g : Generated L S x) : Bound L k x := by
  induction g with
  | start h => exact base _ h
  | op _ _ _ f => exact op_bound L f
  | comp _ _ h f => exact comp_bound L h f
  | map f z o _ h => exact transfer L L f z o h

#print axioms no_gain
end ThreeHuge.Acyclic
