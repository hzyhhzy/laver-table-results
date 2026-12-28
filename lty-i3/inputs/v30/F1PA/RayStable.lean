import F1PA.RayCritical
/-! Totality suffices to choose arbitrarily long critical sequences within
one dyadic table of the model, including for nonstandard lengths. -/
namespace F1PA.Machine.Ray
open LTF.A.Model hiding slot
open LTF.A.Model.Sequence
open F1PA.Internal (dt_tag2 dt_tag4)
open F1PA.Reading (dt_tag3)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000
variable {M : Type} [Ops M] {a b c d e f g h i j k l m o p q s t u v w x y z : M} {n : Nat}

open F1PA.Reading (dp_change)
variable [IsPA M]

theorem Graph.powRow {A B : Env M n → M} (g : Graph A) (f : Graph B) :
    Graph (fun e => Ray.K (A e) (B e)) := by
  apply Graph.op (R:=Ray.K) g f
  intro k x y v a t b
  apply dp_change (P:=fun e => Power (size (x e)) (y e) (v e))
    (app₁ prov_def (dt_tag3 1 (dt_size a) t b))
  intro e
  exact ⟨fun h => (power _ _).unique h,fun h => h ▸ power _ _⟩

theorem pow_red (z i : M) : Red (size z) (K (S z) i) (K z i) := by
  have u := power (S z) i
  rw [show size (S z) = add (size z) (size z) from two_pow_succ _] at u
  exact power_reduce (two_pow_pos _) (last _) u (power z i)

theorem high (l : le z t) (p : lt (height (K z i)) z) :
    height (K t i) = height (K z i) := by
  obtain ⟨w,rfl⟩ := add_repr l
  let P := fun w => height (K (add z w) i) = height (K z i)
  have dp : Definable P := (Graph.powRow ((con z).add (var 0)) (con i)).height.eq (con _)
  apply induction_on w dp
  · unfold P; rw [add_zero]
  intro j ih; unfold P at ih ⊢
  rw [add_succ,red_low (pow_red _ _) (by rw [ih]; exact lt_of_lt_of_le p (le_add_right _ _)),ih]

theorem valuation_all (H : sat (Internal.empty (M:=M)) Tot) (i b : M) :
    ∃ t, Valuation i b t := by
  rcases zero_le b with p|p
  · exact valuation_total H i b p
  subst b
  obtain ⟨w,v⟩ := valuation_total H i (num 1) zero_lt_one
  have q := (first_iff_valuation.mpr v).value
  obtain ⟨x,r,l⟩ := lower_hit q (pow_lt_pow_two (lt_succ_self _)) (zero_le (num 1))
  obtain ⟨t,k,a,n⟩ := binary r.bound.1 l
  exact ⟨_,_,_,k,r,a,n⟩

theorem exact_query (v : Valuation i b t) (q : Query i b z c) (l : lt t z) :
    height c = t := by
  have e := (small q.bound).mpr ((v.hits q).mpr l)
  exact Valuation.unique ⟨_,_,e,q,level q.bound.1⟩ v

theorem stabilized (v : Valuation i b t) (l : lt t z) :
    act z (K z i) b = t := by
  have h := le_of_not_lt (fun p => lt_irrefl _ ((v.hits (query_top i b)).mpr p))
  exact exact_query v (K_query i (le_trans h (le_of_lt l))) l

theorem raises (H : sat (Internal.empty (M:=M)) Tot)
    (p : lt (height (K z i)) z) :
    ∃ t, lt (height (K t (S i))) t := by
  obtain ⟨u,v⟩ := valuation_all H (num 0) (height (K z i))
  let t := S (add z u)
  have l : le z t := le_of_lt (lt_succ.mpr (le_add_right _ _))
  have r : lt u t := lt_succ.mpr (le_add_left _ _)
  refine ⟨t,?_⟩
  rw [KS,← K0 t,crit_app (vk t _) (vk t _),high l p,stabilized v r]
  exact r

/-- A separate internal induction is essential here. Iteration in Lean's
natural numbers alone would only cover standard indices. -/
theorem room (H : sat (Internal.empty (M:=M)) Tot) (i : M) :
    ∃ z, lt (height (K z i)) z := by
  let P := fun i : M => ∃ z, lt (height (K z i)) z
  have dp : Definable P := by
    unfold Definable P
    apply dp_ex
    exact (Graph.powRow (var 0) (var 1)).height.lt (var 0)
  apply induction_on i dp
  · refine ⟨num 1,?_⟩
    rw [K0,← pow_zero (num 2 : M),show pow (num 2 : M) (num 0) = size (num 0) from rfl,
      height_size]
    exact two_pow_pos _
  rintro i ⟨_,p⟩
  exact raises H p

variable (H : sat (Internal.empty (M:=M)) Tot)
def critical (i : M) := height (K (Classical.choose (room H i)) i)

theorem critical_eq (p : lt (height (K z i)) z) :
    critical H i = height (K z i) := by
  let w := Classical.choose (room H i)
  have q : lt (height (K w i)) w := Classical.choose_spec (room H i)
  exact (high (le_add_right w z) q).symm.trans (high (le_add_left w z) p)

theorem cover (l : lt (critical H i) z) : height (K z i) = critical H i := by
  let w := Classical.choose (room H i)
  have q : lt (height (K w i)) w := Classical.choose_spec (room H i)
  rcases bound (vk z i) with p|p
  · exact (critical_eq H p).symm
  let P := fun x => le z (height (K (add z x) i))
  have dp : Definable P := (con z).le (Graph.powRow ((con z).add (var 0)) (con i)).height
  have m : P w := by
    apply induction_on w dp
    · unfold P; rw [add_zero,p]; exact le_refl _
    intro x ih; unfold P at ih ⊢
    rw [add_succ]; exact le_trans ih (red_le (pow_red _ _))
  unfold P at m
  rw [high (le_add_left z w) q] at m
  exact (not_lt_of_le m l).elim

end
end F1PA.Machine.Ray

