import NormalizeLow
import NormalizeLift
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

local notation "B" => (f 9 3)
variable (X : Cross F m C G r D h) (hm : 17 ≤ m) (hh : h ≤ 7)
include X hm hh

theorem raisedFive {t : Nat} (lo : t ≤ 4) (hit : 5 ≤ f C t) (small : f C t ≤ B) :
    ∃ U, σ U = 5 ∧ D < f U 5 ∧ f U D < f Z K := by
  have paid := aliveShort (F:=F) le_rfl (crossLeft X).2.2
  obtain ⟨T,sT,e8,eK⟩ := fromFour hm paid lo
  have zt := agree X t ((act_mono F m C lo).trans_lt X.cut)
  have high := (sandwich X).2.2.trans_le (act_mono F m Z (le_trans hh (by decide : 7 ≤ 8)))
  let V := Z ⋆ T
  have v : σ V = f C t := by unfold V;rw [signature_mul,sT,zt]
  have a1 : f Z 8 ≤ f V (f C t) := by
    unfold V
    rw [← zt,act_application]
    exact act_mono F m _ e8
  have a2 : f V (f Z 8) < f Z K := by
    unfold V
    rw [act_application]
    exact act_strict_below_cap F m Z _ _ eK ((crossLeft X).2.1.trans (order X).1)
  rcases hit.eq_or_lt with h5|h5
  · exact ⟨V,v.trans h5.symm,high.trans_le (a1.trans_eq (congrArg (f V) h5.symm)),
      (act_mono F m V high.le).trans_lt a2⟩
  obtain ⟨L,sL,l5,lB⟩ := lowLift hm paid
  have s5 := fixes_below_signature F m V _ (h5.trans_eq v.symm)
  have jump : f Z 8 ≤ f (V ⋆ L) 5 := by
    rw [application_at F m V L s5 l5]
    exact a1.trans (act_mono F m V small)
  have goal : f (V ⋆ L) (f V (f C t)) < f Z K := by
    rw [act_application]
    have ll := (act_mono F m L small).trans_lt lB
    exact (act_mono F m V (ll.trans ((crossLeft X).1.trans high)).le).trans_lt a2
  exact ⟨V ⋆ L,by rw [signature_mul,sL,s5],high.trans_le jump,
    (act_mono F m _ (high.le.trans a1)).trans_lt goal⟩

theorem fifth (ok : f C 4 ≤ B ∨ ∃ t, t ≤ 4 ∧ 5 ≤ f C t ∧ f C t ≤ B) :
    ∃ U, σ U = 5 ∧ D ≤ f U 5 ∧ f U K ≤ f G D ∧
      (f C 5 ≤ r → j 5 ≤ D ∧ f U (j 5) ≤ f G D) := by
  have covers (c : f C 5 ≤ r) : j 5 ≤ D := by
    have v := (act_mono F m Y c).trans X.near
    rw [act_application] at v
    exact (le_act F m C _ (act_le ..)).trans v
  have four := le_act F m C 4 (by omega)
  have easy : f C 4 = 4 ∨ ∃ t, t ≤ 4 ∧ 5 ≤ f C t ∧ f C t ≤ B := by
    rcases ok with b|b
    · rcases four.eq_or_lt with eq|lt
      · exact .inl eq.symm
      · exact .inr ⟨4,le_rfl,lt,b⟩
    exact .inr b
  rcases easy with low|⟨t,lo,hit,small⟩
  · have fixes (i : Nat) (u : i < 5) : f C i = i := by
      have fixed : 4 < σ C := by
        by_contra! e
        have mov := signature_lt_act F m C (show σ C < m by omega)
        have t := act_strict_below_cap F m C
        have g : ∀ k, σ C ≤ k → k ≤ 4 → k < f C k := by
          intro k hk
          induction k,hk using Nat.le_induction with
          | base => exact fun _ => mov
          | succ n hn ih =>
            intro hn'
            have li := (act_mono F m C hn').trans_eq low
            exact (Nat.succ_le_of_lt (ih (by omega))).trans_lt (t _ _ (Nat.lt_succ_self n) (by omega))
        exact (g 4 e le_rfl).ne low.symm
      exact fixes_below_signature F m C _ (u.trans_le fixed)
    have crit (V : Nat) (iv : ∀ i, i < 5 → f V i = f C i) (dv : D ≤ f V 5) : σ V = 5 := by
      rcases lt_trichotomy (σ V) 5 with e|e|e
      · exact False.elim ((signature_lt_act F m V (by omega)).ne ((iv _ e).trans (fixes _ e)).symm)
      · exact e
      have lt := (eightBelow X hm).trans (crossLeft X).1
      have eq := fixes_below_signature F m V _ e
      omega
    by_cases c : f C 5 ≤ r
    · obtain ⟨V,iv,dv,hv⟩ := lowNormal X hm hh (le_refl 5) c
      exact ⟨V,crit V iv dv,dv,(act_mono F m V (act_mono F m 1 (by decide : 4 ≤ 5))).trans hv,
        fun _ => ⟨covers c,hv⟩⟩
    have iv : ∀ i, i < 5 → f Z i = f C i := fun i hi =>
      agree X _ ((act_mono F m C (show i ≤ 4 by omega)).trans_lt X.cut)
    have dz : D ≤ f Z 5 := by
      rw [act_composition]
      exact X.jump.trans (act_mono F m G (le_of_not_ge c))
    exact ⟨Z,crit Z iv dz,dz,(crossLeft X).2.1.le,fun cc => False.elim (c cc)⟩
  obtain ⟨U,su,du,ku⟩ := raisedFive X hm hh lo hit small
  have price := (ku.trans (crossLeft X).2.1).le
  exact ⟨U,su,du.le,(act_mono F m U (crossLeft X).1.le).trans price,
    fun c => ⟨covers c,(act_mono F m U (covers c)).trans price⟩⟩
#print axioms fifth

end WideReserve
end Q5Bounds.FiniteTable.JWindow
