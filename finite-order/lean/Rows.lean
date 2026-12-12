import Columns
import LaverLowerBounds.FiniteCongruence
import LaverLowerBounds.SignatureMovement

/-! Construct a monoid of genuine total actions by taking stable values
    of compatible rows. All operations are justified at finite caps. -/
set_option autoImplicit false
namespace StableRows
open LaverLowerBounds FiniteTable LaverCPS
variable {T : BinaryFamily} {a b J K : Nat → Nat}

def Coherent (a : Nat → Nat) :=
  ∀ r m, r ≤ m → a m % 2^r = a r % 2^r
def Reads (T : BinaryFamily) (a J : Nat → Nat) :=
  ∀ m x, act T m (a m) x = min (J x) m
def Real (T : BinaryFamily) (J : Nat → Nat) :=
  ∃ a, Coherent a ∧ Reads T a J

theorem agrees {r m x} (h : Coherent a) (l : r ≤ m) (T : BinaryFamily) :
    r ≤ act T m (a m) x ↔ (T r).mul (a r) (2^x) = 0 := by
  rw [le_act_iff _ _ _ _ _ l,←(T r).mul_mod_left (a m),h _ _ l,(T r).mul_mod_left]

theorem stabilizes (T : BinaryFamily) (h : Coherent a) {m x}
    (l : act T m (a m) x < m) (k) :
    act T k (a k) x = min (act T m (a m) x) k := by
  have same (r) (u : r ≤ k) (v : r ≤ m) :
      r ≤ act T k (a k) x ↔ r ≤ act T m (a m) x :=
    (agrees h u T).trans (agrees h v T).symm
  have u := act_le T k (a k) x
  have v : act T k (a k) x ≤ m := by
    by_cases e : k ≤ m
    · omega
    have := same m (by omega) (by omega)
    omega
  have l₁ := same _ u v
  have l₂ := same (min (act T m (a m) x) k) (by omega) (by omega)
  omega

theorem real (T : BinaryFamily) (h : Coherent a)
    (bnd : ∀ x, ∃ m, act T m (a m) x < m) : ∃ J, Reads T a J := by
  refine ⟨fun x => act T (Classical.choose (bnd x)) (a (Classical.choose (bnd x))) x,?_⟩
  exact fun _ x => stabilizes T h (Classical.choose_spec (bnd x)) _

theorem Reads.infl (h : Reads T a J) (x) : x ≤ J x := by
  have u := le_act T x (a x) x (Nat.le_refl _)
  rw [h] at u;omega

theorem Reads.strict (h : Reads T a J) {x y} (l : x < y) : J x < J y := by
  let m := J y + 1
  have k : act T m (a m) y < m := by rw [h]; unfold m;omega
  have u := act_strict_below_cap T m (a m) _ _ l k
  rw [h,h] at u
  unfold m at u;omega

theorem realId (T : BinaryFamily) : Real T id := by
  refine ⟨fun _ => 0,fun _ _ _ => rfl,?_⟩
  intro m x
  by_cases h : x < m
  · rw [fixes_below_signature _ _ _ _ (by rw [signature_zero]; exact h)]
    exact (Nat.min_eq_left (Nat.le_of_lt h)).symm
  have u := (le_act_iff T m 0 x m (Nat.le_refl _)).mpr (by
    rw [(T m).zero_mul]; exact (pow_mod_zero_iff x m).mpr (by omega))
  have := act_le T m 0 x
  change act T m 0 x = min x m; omega

theorem realComp (u : Real T J) (v : Real T K) : Real T (J ∘ K) := by
  obtain ⟨a,c,h⟩ := u
  obtain ⟨b,d,k⟩ := v
  refine ⟨fun m => (T m).comp (a m) (b m),?_,?_⟩
  · intro r m l
    rw [(T m).comp_projection (T r) (Nat.pow_dvd_pow 2 l),
      Nat.mod_eq_of_lt (show (T r).comp (a r) (b r) < 2^r from Nat.mod_lt _ (Nat.two_pow_pos r)),
      ←(T r).comp_mod_left (a m), ←(T r).comp_mod_right _ (b m),c _ _ l,d _ _ l,
      (T r).comp_mod_left,(T r).comp_mod_right]
  intro m x
  rw [act_composition,k,h,Function.comp_apply]
  by_cases l : K x ≤ m
  · rw [Nat.min_eq_left l]
  rw [Nat.min_eq_right (by omega : m ≤ K x)]
  have := h.infl m;have := h.infl (K x);omega

def times (T : BinaryFamily) (a b : Nat → Nat) (m) := (T m).mul (a m) (b m)
theorem coherentMul (T : BinaryFamily) (c : Coherent a) (d : Coherent b) :
    Coherent (times T a b) := by
  intro r m l
  unfold times
  rw [(T m).projection (T r) (Nat.pow_dvd_pow 2 l),
    Nat.mod_eq_of_lt ((T r).mul_lt (a r) (b r)),
    ←(T r).mul_mod_left (a m), ←(T r).mul_mod_right _ (b m),c _ _ l,d _ _ l,
    (T r).mul_mod_left,(T r).mul_mod_right]

theorem appBound (h : Reads T a J) (k : Reads T b K) (x) :
    ∃ m, act T m (times T a b m) x < m := by
  let m := J (K x) + 1
  have hx := k.infl x
  have h₁ := h.infl (K x)
  have h₂ : J x ≤ J (K x) := by
    rcases Nat.eq_or_lt_of_le hx with e|l
    · exact Nat.le_of_eq (congrArg J e)
    exact Nat.le_of_lt (h.strict l)
  refine ⟨m,Nat.lt_of_le_of_lt (act_mono _ _ _ (le_act T m (a m) x (by unfold m;omega))) ?_⟩
  rw [times,act_application,k,h,Nat.min_eq_left (by unfold m;omega : K x ≤ m)]
  unfold m;omega

theorem appExists (u : Real T J) (v : Real T K) :
    ∃ L, Real T L ∧ (∀ x, L (J x) = J (K x)) ∧
      ∀ c, (∀ i, i < c → K i = i) → ∀ i, i < J c → L i = i := by
  obtain ⟨a,c,h⟩ := u
  obtain ⟨b,d,k⟩ := v
  have e := coherentMul T c d
  obtain ⟨L,r⟩ := real T e (appBound h k)
  refine ⟨L,⟨_,e,r⟩,?_,?_⟩
  · intro x
    let m := L (J x) + J (K x) + J x + K x + 1
    have eq := act_application T m (a m) (b m) x
    rw [h,k,h,Nat.min_eq_left (by unfold m;omega : K x ≤ m),
      Nat.min_eq_left (by unfold m;omega : J x ≤ m)] at eq
    have bnd := r m (J x)
    rw [times,eq] at bnd
    unfold m at bnd;omega
  intro n fix i hi
  let m := J n + n + L i + 1
  have ge : n ≤ signature m (b m) := by
    apply Classical.byContradiction
    intro hn
    have l : signature m (b m) < n := by omega
    have bad := signature_lt_act T m (b m) (Nat.lt_trans l (by unfold m;omega))
    rw [k,fix _ l] at bad;omega
  have gt : i < signature m (times T a b m) := by
    rw [times,signature_mul]
    apply Nat.lt_of_lt_of_le _ (act_mono _ _ _ ge)
    rw [h];unfold m;omega
  have eq := fixes_below_signature T _ _ _ gt
  rw [r] at eq;unfold m at eq;omega
end StableRows
