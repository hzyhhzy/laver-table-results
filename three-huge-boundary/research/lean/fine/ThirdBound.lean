import Rich.Locate
import ThirdExact

/-!
# Two interval endpoints and one proof-length obstruction

The external hypothesis is H4 in the normal fine measure presentation.
The measured proof system has the single H3 axiom, in a fixed pure
membership Hilbert calculus. The q(i) below are ordinary exact first
crossings, not sizes of tables.
-/
noncomputable section
set_option autoImplicit false
namespace Q5Bounds.ThirdBarrier
open Q5 Q5.Lower FiniteTable Q5Bounds.Membership
universe u

def pivotWord (m : Nat) : Nat :=
  let T := tables m
  T.mul 7 (T.mul 7 (T.mul 7 (T.mul 7 4)))

theorem pivotWord_read (m : Nat) : signature m (pivotWord m) = Third.pivot tables m := by
  unfold pivotWord
  dsimp only
  rw [signature_mul, signature_mul, signature_mul]
  rfl

theorem pivotWord_test (d m : Nat) (h : d ≤ m) :
    d ≤ Third.pivot tables m ↔ pivotWord d = 0 := by
  rw [← pivotWord_read, le_signature _ _ _ h]
  have p := (tables m).projection (tables d) (Nat.pow_dvd_pow 2 h)
  have step (x y z : Nat) :
      (tables d).mul x ((tables m).mul y z) = (tables d).mul x ((tables d).mul y z) := by
    rw [← (tables d).mul_mod_right x ((tables m).mul y z),p]
  unfold pivotWord
  dsimp only
  rw [p,step,step,step]


theorem pivot_first {m : Nat} (live : Third.pivot tables m < m) :
    IsLeast {i | pivotWord i ≠ 0} (Third.pivot tables m + 1) := by
  refine ⟨fun he => Nat.not_succ_le_self _ ((pivotWord_test _ m live).mpr he), ?_⟩
  intro i hi
  exact Nat.lt_of_not_ge fun v => hi ((pivotWord_test i m (v.trans live.le)).mp v)

/-- Both hierarchy budgets have actual maxima and the same strictly
intermediate least nonzero word is above both. -/
theorem q17_full (h : ThreeHuge.H4.{u}) :
    ∃ a b c d e f,
      IsGreatest (insert 0 (minima (treeAt (Hierarchy.fastEpsilon 120)))) a ∧
      IsGreatest (insert 0 (minima (linesAt (Hierarchy.fastEpsilon 119)))) b ∧
      FirstAt 1 (2^16) c ∧ IsLeast {i | pivotWord i ≠ 0} d ∧
      IsLeast {i | word i ≠ 0} e ∧ FirstAt 1 (2^17) f ∧
      c < d ∧ d < e ∧ e < f ∧ a < e ∧ b < e ∧
      Long Cert.closedWord ∧ Long Cert.seventeen := by
  obtain ⟨m,p,q,r,s,_⟩ := location h
  have lm := r.trans s
  have vm := q.trans lm
  have ct := first_word lm
  have hit : word (Third.cut tables m + 1) ≠ 0 := ct.1
  obtain ⟨a,b,_,_,u,v,l,t⟩ := Membership.from_word extract hit
  exact ⟨a,b,_,_,_,_,u,v,cross_action (p.trans vm),pivot_first vm,ct,cross_action s,
    Nat.succ_lt_succ p,Nat.succ_lt_succ q,Nat.succ_lt_succ r,l,t,
    no_short_word_of_hit hit,no_short_seventeen r s⟩

theorem q17_true_and_long (h : ThreeHuge.H4.{u}) :
    (Membership.statement Cert.seventeen).TrueIn Membership.V.{u} ∧
    Long Cert.seventeen := by
  obtain ⟨m,_,_,r,s,_⟩ := location h
  obtain ⟨_,_,_,n,_,_,_,⟨e,_⟩,_,_,_,_,l⟩ := exact_seventeen r s
  exact ⟨seventeen_in_sets.mpr ⟨n,e.ge⟩,l⟩

/-- An auxiliary uniform upper result. The second crossing index is the
actual least order of the first crossing of 32. -/
theorem q_of_q5 (h : ThreeHuge.H4.{u}) :
    ∃ k n, FirstAt 1 32 k ∧ FirstAt 1 (2^k) n ∧
      ∀ r, 1 ≤ r → r ≤ k → ∃ d, FirstAt 1 (2^r) d := by
  obtain ⟨m,_,_,_,t,u⟩ := location h
  have v := (act_mono tables m 1 (by decide : 4 ≤ 16)).trans_lt t
  refine ⟨_,_,cross_action v,cross_action u,?_⟩
  rintro (_|r) lo hi
  · omega
  exact ⟨_,cross_action ((act_mono tables m 1 (Nat.le_of_succ_le_succ hi)).trans_lt u)⟩

#print axioms q17_full
#print axioms q17_true_and_long
#print axioms q_of_q5

end Q5Bounds.ThirdBarrier
