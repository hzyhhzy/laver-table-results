import F1PA.ProtectPush
/-! Transport of a positive-rank test. Changing just the last
coordinate uses its own monotonicity, independently of the row. -/
namespace F1PA.Protect
open LTF.A.Model
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {M W X Y : Type} [Ops M]
variable {k n m g d h t : M} {x y z u : W}


open F1PA.Reading F1PA.Reading.Rays

structure Ranked (R : Rays M) (a : M) where
  holds : R.Tuple → (M → M) → Prop
  move : ∀ q p U, lt (R.row q (U (S a))) R.cap → holds p U →
    holds (R.localMap q p) (R.row q ∘ U)
  increase : ∀ p U V, (∀ i, le i a → U i = V i) → le (U (S a)) (V (S a)) →
    lt (V (S a)) R.cap → holds p U → holds p V

namespace Ranked
variable {R : Rays M} {U V : M → M} {H a : M} (J : Ranked R a)
variable [IsPA M]
theorem at_prefix {p : R.Tuple} (k : le (S a) H)
    (h : J.holds p U) (l : ∀ i, le i H → U i = V i) (r : lt (V (S a)) R.cap) :
    J.holds p V := by
  refine J.increase _ _ _ (fun i w => l _ (le_trans (le_of_lt (lt_succ.mpr w)) k)) ?_ r h
  rw [l _ k]
  exact le_refl _

theorem across {p : R.Tuple} (e : R.Edge H U V) (s : R.Slots (U (num 0)) p)
    (r : lt a H) (h : J.holds p U) :
    J.holds (R.stretch p (V (num 0))) V := by
  obtain ⟨q,f,k,m⟩ := e.lift _ r
  have b := e.inside (succ_le_of_lt r)
  have g := lt_of_lt_of_le (e.before (succ_le_of_lt r)) (e.rising _ _ (zero_le _) (le_of_lt r))
  have v := lt_of_lt_of_le (R.strict_row q _ _ g (lt_of_le_of_lt m b)) m
  have u := k _ (zero_le _)
  have w : lt (R.row q (U (num 0))) R.cap := by rw [u]; exact e.inside (zero_le _)
  have d := J.move q _ _ (lt_trans v b) h
  rw [s.fixed q f w,u] at d
  exact J.increase _ _ _ k (le_of_lt v) b d

end Ranked
end
end F1PA.Protect
