import BinarySlices
/-! A local sufficient condition for keeping any low segment of a
geometric row intact, even well beyond the first diagonal degree. -/
set_option autoImplicit false
namespace Gamma11
open LaverLowerBounds LaverLowerBounds.FiniteTable

def NativeBound (B M g : Nat) : Prop :=
  ∀ i, 1 ≤ i → i ≤ g → (tables B).mul i (2^M) = 0

def Protected (t M g A : Nat) : Prop :=
  ∀ p, (tables t).FirstZero A p → g < p →
    ∀ i, 1 ≤ i → i ≤ g → (tables (t+1)).mul ((tables t).comp A i) (2^M) = 0

theorem protect_low {B t M g A : Nat} (low : t ≤ B) (native : NativeBound B M g)
    (positive : 0 < A) (small : A < 2^t) : Protected t M g A := by
  intro p hp stop i lo hi
  exact protect_from_numeral tables hp positive small (Nat.lt_of_le_of_lt hi stop)
    (zero_down tables low (native i lo hi))

theorem protect_via_last {B t M g A : Nat} (native : NativeBound B M g)
    (read : Reading g M B)
    (last : (tables (t+1)).mul ((tables t).comp A g) (2^M) = 0) :
    Protected t M g A := by
  intro p hp stop i lo hi
  apply finite_protect tables hi hp stop last
  intro d _ z
  exact zero_down tables ((read.zero_iff d).mp z) (native i lo hi)

theorem comp_commute (t g r : Nat) :
    (tables t).comp ((tables t).mul g r) g = (tables t).comp g r := by
  rw [comp,comp,← (tables t).row_recurrence g r]

theorem protect_child {B t M g r k : Nat} (native : NativeBound B M g)
    (read : Reading g M B) (period : (tables t).FirstZero g (2^k))
    (inside : r < 2^k) (src : (tables (k+1)).mul r (2^M) = 0) :
    Protected t M g ((tables t).mul g r) := by
  apply protect_via_last native read
  rw [comp_commute]
  exact (Window.mk g period : Window tables k t).protect inside src

theorem protect_prefix {B t M g r : Nat} (native : NativeBound B M g)
    (read : Reading g M B) (rp : 1≤r) (rg : r≤g)
    (inside : ∀ p, (tables t).FirstZero g p → r < p)
    (short : ∃ x, x < B ∧ (tables t).mul g (2^x)=0) :
    Protected t M g ((tables t).mul g r) := by
  obtain ⟨x,l,z⟩ := short
  obtain ⟨p,hp⟩ := (tables t).exists_firstZero g
  obtain ⟨k,_,rfl⟩ := period_is_power_two tables t g p hp
  have e := (tables t).firstZero_le_of_zero hp (Nat.two_pow_pos x) z
  have kx := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp e
  exact protect_child native read hp (inside _ hp) (zero_down tables (by omega) (native r rp rg))

theorem protect_even {t M g A : Nat} (gate : Protected t M g A) (cap : M ≤ t)
    (aligned : 2^M ∣ A) (fit : g+1 < 2^M)
    (sum : A + (g+1) < 2^t) (old : ∀ v, 1≤v → v≤g+1 → (tables t).mul A v=A+v) (y : Nat) (yp : 1 ≤ y) (yl : y ≤ g+1) :
    (tables (t+1)).mul A y = A + y := by
  have nz (i : Nat) (lo : 1≤i) (hi : i≤g+1) : (tables t).mul A i ≠ 0 := by
    intro z
    have pr := zero_down tables cap z
    rw [← (tables M).mul_mod_left A,Nat.mod_eq_zero_of_dvd aligned,(tables M).zero_mul,
      Nat.mod_eq_of_lt (by omega)] at pr
    omega
  obtain ⟨p,hp⟩ := (tables t).exists_firstZero A
  have stop : g < p := Nat.lt_of_not_ge fun h => nz p hp.1 (by omega) hp.2.1
  have high := Nat.pow_lt_pow_succ (n:=t) (by decide : 1<2)
  have first : (tables (t+1)).mul A 1 = A+1 := by
    rw [(tables _).mul_one, Nat.mod_eq_of_lt (by omega)]
  induction y with
  | zero => omega
  | succ i ih =>
    by_cases low : i = 0
    · subst i; exact first
    have earlier := ih (by omega) (by omega)
    have z := gate p hp stop i (by omega) (by omega)
    have next := old (i+1) yp yl
    rw [comp_at_pos (show 0<(tables t).mul A (i+1) by rw [next];omega),
        next,show A+(i+1)-1=A+i by omega] at z
    rw [(tables _).row_recurrence,earlier,add_period_background aligned z,
      (tables _).mul_one,Nat.add_assoc,Nat.mod_eq_of_lt (by omega)]

end Gamma11
