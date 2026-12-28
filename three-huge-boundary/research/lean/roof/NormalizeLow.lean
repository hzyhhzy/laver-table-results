import WideBand
import PurePivot
set_option autoImplicit false
set_option maxHeartbeats 4800000
noncomputable section
namespace Q5Bounds.FiniteTable.JWindow
open LowProducts A17
variable {F : BinaryFamily} {m a b i k z : Nat}
local notation "f" => act F m
local notation "j" => act F m 1
local notation "K" => j 4
local notation "σ" => signature m
set_option quotPrecheck false
local infixl:70 " ⋆ " => (F m).mul

open Q5.Lower Q5.Lower.Two Q5.Lower.Two.Small Q5.Lower.Third
local infixl:65 " ⊚ " => (F m).comp
open Q5Bounds.Q5.Lower.Hierarchy
namespace WideReserve

variable {C G r D h : Nat}
local notation "Z" => (G ⊚ C)
local notation "Y" => (C ⋆ 1)
local notation "A" => (f 7 2)

theorem lowDouble (hm : 17 ≤ m) {t : Nat} (a : 5 ≤ t) (b : t ≤ 6) :
    ∃ T, σ T = t ∧ f T t = t+1 ∧ f T (t+1) = 8 := by
  rcases (show t=5 ∨ t=6 by omega) with rfl | rfl
  · refine ⟨32,signature_from_nine m 32 5 (by omega) (by decide) (by decide),?_,?_⟩
    · exact aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
    · exact aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  · refine ⟨64,signature_from_nine m 64 6 (by omega) (by decide) (by decide),?_,?_⟩
    · exact aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
    · exact aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)

variable (X : Cross F m C G r D h) (hm : 17 ≤ m)
include X hm

theorem eightBelow : 8 < K := by
  have a : j 3 = 8 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  exact a.symm.trans_lt (act_strict_below_cap F m 1 3 4 (by decide) (crossLeft X).2.2)

theorem lowNormal (hh : h ≤ 7) {t : Nat} (b : 5 ≤ t) (c : f C t ≤ r) :
    ∃ V, (∀ i, i < t → f V i = f C i) ∧ D ≤ f V t ∧ f V (j t) ≤ f G D := by
  have cap := (order X).2.2.2
  have th : t < h := by
    by_contra! u
    exact (sandwich X).1.not_ge ((act_mono F m C u).trans c)
  generalize eq : 7 - t = n
  induction n using Nat.strong_induction_on generalizing t with
  | h n ih =>
    by_cases e : f C t = r
    · have u := (show f C (j t) ≤ D from by
        rw [← act_application F m C 1 t,e]
        exact X.near)
      refine ⟨Z,fun i hi => agree X i ((act_strict_below_cap F m C _ _ hi
        (e.trans_lt (X.above.trans cap))).trans_eq e),?_,?_⟩
      · rw [act_composition,e]
        exact X.jump
      · rw [act_composition]
        exact act_mono F m G u
    have lt := lt_of_le_of_ne c e
    have vv : ∃ V, (∀ i, i ≤ t → f V i = f C i) ∧ D ≤ f V (t+1) ∧ f V 8 ≤ f G D := by
      by_cases r' : r ≤ f C (t+1)
      · refine ⟨Z,fun i hi => agree X i ((act_mono F m C hi).trans_lt lt),
          (braced X lt r').2.2.1,?_⟩
        exact (act_mono F m Z (eightBelow X hm).le).trans (crossLeft X).2.1.le
      · have t' : t+1 < h := by
          by_contra! u
          exact r' ((sandwich X).1.le.trans (act_mono F m C u))
        obtain ⟨V,iv,dv,gv⟩ := ih (7-(t+1)) (by omega) (t:=t+1)
          (by omega) (le_of_not_ge r') t' rfl
        exact ⟨V,fun i hi => iv i (by omega),dv,(act_mono F m V
          ((eightBelow X hm).le.trans (act_mono F m 1 (by omega : 4 ≤ t+1)))).trans gv⟩
    obtain ⟨V,iv,dv,gv⟩ := vv
    obtain ⟨T,sig,one,eight⟩ := lowDouble (F:=F) hm b (by omega)
    let W := V ⋆ T
    have key : σ W = f C t := by rw [show W = V ⋆ T from rfl,signature_mul,sig,iv t le_rfl]
    have go : D ≤ f W (f C t) := by
      unfold W
      rw [← iv t le_rfl,act_application,one];exact dv
    have paid : f W D ≤ f G D := by
      refine (act_mono F m W dv).trans ?_
      unfold W
      rw [act_application,eight]
      exact gv
    refine ⟨W ⊚ C,?_,by rw [act_composition];exact go,?_⟩
    · intro i hi
      rw [act_composition]
      exact fixes_below_signature F m W _ ((act_strict_below_cap F m C _ _ hi
        (lt.trans (X.above.trans cap))).trans_eq key.symm)
    · rw [act_composition]
      exact (act_mono F m W (reaches X t lt).2.1.le).trans paid

end WideReserve
end Q5Bounds.FiniteTable.JWindow
