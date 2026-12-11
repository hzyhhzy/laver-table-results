import Rows
import Subtable
import Obstruction
set_option autoImplicit false
namespace StableRows
open LaverLowerBounds FiniteTable LaverCPS Third

noncomputable def system (T : BinaryFamily) : System where
  M := { J : Nat → Nat // Real T J }
  e := ⟨id,realId T⟩
  mul j k := ⟨_,realComp j.property k.property⟩
  app j k := ⟨_,(Classical.choose_spec (appExists j.property k.property)).1⟩
  pt j := j.val
  mul_e _ := Subtype.ext rfl
  e_mul _ := Subtype.ext rfl
  assoc _ _ _ := Subtype.ext rfl
  pt_e _ := rfl
  pt_mul _ _ _ := rfl
  strict j := by
    obtain ⟨a,_,h⟩ := j.property; exact h.strict
  square j k := Subtype.ext (funext (Classical.choose_spec (appExists j.property k.property)).2.1)
  transport j k := (Classical.choose_spec (appExists j.property k.property)).2.2

/-- Ordinary period of the first row is strictly bigger than x. -/
def Above (x m : Nat) : Prop :=
  ∃ T : FiniteTable (2^m), ∀ p, 0 < p → (∀ b, T.mul 1 (p+b) = T.mul 1 b) → x < p

theorem firstZero_iff (x m : Nat) :
    Above x m ↔ ∃ T : FiniteTable (2^m), ∃ p, T.FirstZero 1 p ∧ x < p := by
  constructor
  · rintro ⟨T,h⟩
    obtain ⟨p,u⟩ := T.exists_firstZero 1
    exact ⟨T,p,u,h p u.1 (T.firstZero_is_period u).1⟩
  rintro ⟨T,p,u,h⟩
  exact ⟨T,fun k l d => Nat.lt_of_lt_of_le h ((T.firstZero_is_period u).2 k l d)⟩

theorem tables (u : ∀ x, ∃ m, Above x m) : Nonempty BinaryFamily := by
  have each (n : Nat) : Nonempty (FiniteTable (2^n)) := by
    obtain ⟨m,v⟩ := u (2^n)
    obtain ⟨T,p,h,l⟩ := (firstZero_iff _ _).mp v
    have hi := Nat.le_of_dvd (Nat.two_pow_pos _) (T.firstZero_dvd_size h)
    have le : n ≤ m := by
      apply Classical.byContradiction
      intro i
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : m ≤ n)
      omega
    exact ⟨Subtable.restrict T le⟩
  exact ⟨fun n => Classical.choice (each n)⟩

theorem room (T : BinaryFamily) {x y m} (h : 2^x ≤ y) (v : Above y m) :
    act T m 1 x < m := by
  obtain ⟨U,p,hp,l⟩ := (firstZero_iff _ _).mp v
  have nz := hp.2.2 (2^x) (Nat.two_pow_pos _) (by omega)
  have eq := U.projection (T m) (Nat.dvd_refl _) 1 (2^x)
  rw [Nat.mod_eq_of_lt (U.mul_lt ..)] at eq
  exact Nat.lt_of_not_le fun ge => nz (eq.trans ((le_act_iff T m 1 x m (Nat.le_refl _)).mp ge))

theorem seed (T : BinaryFamily) (u : ∀ x, ∃ m, Above x m) :
    ∃ j : (system T).M, 0 < (system T).pt j 0 ∧
      ∀ x y m, 2^x ≤ y → Above y m → (system T).pt j x ≤ m := by
  let a := fun _ : Nat => 1
  have c : Coherent a := fun _ _ _ => rfl
  have bnd (x) : ∃ m, act T m (a m) x < m := by
    obtain ⟨m,z⟩ := u (2^x)
    exact ⟨m,room T (Nat.le_refl _) z⟩
  obtain ⟨J,r⟩ := real T c bnd
  refine ⟨⟨J,a,c,r⟩,?_,?_⟩
  · have p := (le_act_iff T 1 1 0 1 (Nat.le_refl _)).mpr (by
      rw [Nat.pow_zero,(T 1).mul_one])
    change 1 ≤ act T 1 (a 1) 0 at p
    rw [r] at p
    change 0 < J 0
    omega
  · intro x y m l v
    have g := room T l v
    change act T m (a m) x < m at g
    rw [r] at g
    change J x ≤ m
    omega

theorem noProof : ¬ Proves (bound Above) := by
  intro d
  have u := trueBound d
  obtain ⟨T⟩ := tables u
  obtain ⟨j,h,b⟩ := seed T u
  exact impossible h (growThreshold d b)
#print axioms noProof
end StableRows
