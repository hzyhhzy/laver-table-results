import F1PA.RayTrajectory
import F1PA.RayDistance
/-! The untruncated value is definable from the first non-saturated table. -/
namespace F1PA.Machine.Ray
open LTF.A.Model
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6800
variable {M : Type} [Ops M] [IsPA M]
variable {a b i j k h m n t u v r z : M} {U W X Y : M → M}

variable (H : sat (Internal.empty (M:=M)) Tot)

open F1PA.Reading (dp_change)
open F1PA.Internal (dt_tag4)

def value (i x : M) := Classical.choose (valuation_all H i x)

theorem value_spec (i x : M) : Valuation i x (value H i x) :=
  Classical.choose_spec (valuation_all H i x)

theorem value_above (i x : M) : le x (value H i x) :=
  le_of_not_lt (fun g => lt_irrefl _ (((value_spec H i x).hits (query_top i x)).mpr g))

theorem value_iff {x : M} : value H i x = t ↔
    ∃ c, Query i x (S t) c ∧ height c = t := by
  constructor
  · rintro rfl
    have q := K_query i (le_of_lt (lt_succ.mpr (value_above H i x)))
    exact ⟨_,q,exact_query (value_spec H i x) q (lt_succ_self _)⟩
  rintro ⟨c,q,rfl⟩
  exact (value_spec H i x).unique ⟨_,_,lt_succ_self _,q,level q.bound.1⟩

theorem value_def : Definable₃ (fun i x t => value H i x = t) := by
  unfold Definable₃
  apply dp_change (P:=fun e => ∃ c, Query (e 0) (e 1) (S (e 2)) c ∧ height c = e 2) _
    (fun _ => (value_iff H).symm)
  apply dp_ex
  exact dp_and (app₁ prov_def (dt_tag4 2 (dt_var 1) (dt_var 2)
    (dt_add (dt_var 3) (dt_const _)) (dt_var 0))) ((var 0).height.eq (var 3))

theorem lower_or_zero (a : M) : ∃ b, a = S b ∨ a = num 0 ∧ b = num 0 := by
  rcases zero_or_succ a with e | ⟨b,e⟩
  · exact ⟨_,.inr ⟨e,rfl⟩⟩
  exact ⟨_,.inl e⟩

def dec (a : M) := Classical.choose (lower_or_zero a)

theorem dec_iff : dec a = b ↔ a = S b ∨ a = num 0 ∧ b = num 0 := by
  have g : a = S (dec a) ∨ a = num 0 ∧ dec a = num 0 := Classical.choose_spec (lower_or_zero a)
  constructor
  · rintro rfl; exact g
  intro j
  rcases g with h | ⟨h,e⟩ <;> rcases j with k | ⟨k,w⟩
  · exact succ_inj (h.symm.trans k)
  · exact (lt_irrefl _ ((h.symm.trans k) ▸ zero_lt_succ (dec a) : lt (num 0) (num 0 : M))).elim
  · exact (lt_irrefl _ ((k.symm.trans h) ▸ zero_lt_succ b : lt (num 0) (num 0 : M))).elim
  exact e.trans w.symm

def next (i b : M) := dec (value H i b)

theorem next_def : Definable₃ (fun i x t => next H i x = t) := by
  unfold Definable₃
  apply dp_change (P:=fun e => value H (e 0) (e 1) = S (e 2) ∨
    value H (e 0) (e 1) = num 0 ∧ e 2 = num 0) _ (fun _ => dec_iff.symm)
  exact dp_or (app₃ (value_def H) (dt_var 0) (dt_var 1) (dt_add (dt_var 2) (dt_const _)))
    (dp_and (app₃ (value_def H) (dt_var 0) (dt_var 1) (dt_const _)) (dp_eq (dt_var 2) (dt_const _)))
end
end F1PA.Machine.Ray
