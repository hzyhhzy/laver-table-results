import YarnI3.Reserve
import F1PA.RayGlobal
import LTF.HUGE.Natural

/-!
The actual LTY₁ transition maps from the dyadic tables of F1Segments v30.
We use only unbounded first-row periods here. Totality of F₁ is derived
later from well-foundedness, so no termination assumption enters the order.
-/
namespace YarnI3.Dyadic
open F1PA F1PA.Machine F1PA.Machine.Ray LTF.HUGE.Finite
open LTF.A.Model (sat)
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

theorem pa_le {x y : Nat} : LTF.A.Model.le x y ↔ x ≤ y :=
  ⟨fun h => h.elim Nat.le_of_lt Nat.le_of_eq, fun h => (Nat.eq_or_lt_of_le h).symm⟩

/-- In the representatives 1,...,2^z, the value 2^z stands for zero. -/
def Periods : Prop :=
  ∀ b : Nat, ∃ z : Nat, b ≤ z ∧ star (2^z) 1 (2^b) < 2^z

def Total : Prop := sat (Internal.empty (M := Nat)) F1PA.Tot

theorem k_zero (z : Nat) : K z 0 = 1 := K0 z

theorem periods_of_total (H : Total) : Periods := by
  intro b
  obtain ⟨u,v⟩ := valuation_all H 0 b
  have bu : b ≤ u := Nat.le_of_not_lt fun h => Nat.lt_irrefl (size b)
    ((v.hits (query_top 0 b)).mpr h)
  let z := u+1
  have p := K_query (0 : Nat) (pa_le.mpr (show b ≤ z by omega))
  have hit := (v.hits p).mpr (show u < z by omega)
  rw [k_zero] at hit
  exact ⟨z,by omega,hit⟩

theorem of_unsaturated {z b i : Nat} (bz : b ≤ z) (h : act z (K z i) b < z) :
    ∃ u, Valuation i b u :=
  let q := K_query i (pa_le.mpr bz)
  ⟨_,_,_,h,q,level q.bound.1⟩

theorem valuation_ge {i b u : Nat} (h : Valuation i b u) : b ≤ u :=
  Nat.le_of_not_lt fun p => Nat.lt_irrefl _ ((h.hits (query_top i b)).mpr p)

theorem valuation_zero (H : Periods) (b : Nat) : ∃ u, Valuation (0 : Nat) b u := by
  obtain ⟨z,l,k⟩ := H b
  have h : star (size z) (K z 0) (size b) < size z := by
    rw [k_zero]; exact k
  exact of_unsaturated l ((small (K_query 0 (pa_le.mpr l)).bound).mpr h)

/-- The next right power is 1 ⋆ K, not K ⋆ 1. The application identity
bounds its value at b by the first row applied to the old value. -/
theorem values_exist (H : Periods) (i b : Nat) : ∃ u, Valuation i b u := by
  induction i with
  | zero => exact valuation_zero H b
  | succ i ih =>
    obtain ⟨a,va⟩ := ih
    obtain ⟨c,vc⟩ := valuation_zero H a
    let z := c+1
    have ac := valuation_ge vc
    have ba := valuation_ge va
    have bz : b ≤ z := by omega
    apply of_unsaturated bz
    have e := full_transport (vk z 0) (vk z i) b
    rw [← KS' z i,stabilized va (show a < z by omega),
      stabilized vc (show c < z by omega)] at e
    have l := full_mono (vk z (i+1)) (expansive (vk z 0) (pa_le.mpr bz))
    exact Nat.lt_of_le_of_lt (pa_le.mp l) (by rw [e]; exact Nat.lt_succ_self _)
where
  KS' (z i : Nat) : K z (i+1) = star (size z) (K z 0) (K z i) := by
    rw [k_zero]; exact KS z i

variable (H : Periods)

def row (i b : Nat) := Classical.choose (values_exist H i b)
theorem spec (i b : Nat) : Valuation i b (row H i b) :=
  Classical.choose_spec (values_exist H i b)

theorem row_ge (i b : Nat) : b ≤ row H i b := valuation_ge (spec H i b)

theorem row_read {i b z} (l : row H i b < z) :
    act z (K z i) b = row H i b := stabilized (spec H i b) l

theorem first_hit (i b : Nat) : First i b (row H i b + 1) :=
  first_iff_valuation.mpr (spec H i b)

theorem row_unique {i b u : Nat} (k : Valuation i b u) : row H i b = u :=
  (spec H i b).unique k

theorem row_strict (i : Nat) {x y} (l : x < y) : row H i x < row H i y := by
  let z := max (row H i x) (row H i y) + 1
  have yz : y ≤ z := by have := row_ge H i y; omega
  have hx := row_read H (i := i) (b := x) (z := z) (by omega)
  have hy := row_read H (i := i) (b := y) (z := z) (by omega)
  have k : act z (K z i) y < z := by rw [hy]; omega
  have e : act z (K z i) x < act z (K z i) y := strict (vk z i) l (pa_le.mpr yz) k
  rwa [hx,hy] at e

def yarn : Tower := ⟨row H,row_strict H⟩

theorem total_of_wf (wf : WellFounded (yarn H).lt) : Total := by
  have runs (p : Coord) : Stops p.1 p.2 := by
    induction p using ((yarn H).jumps_wf wf).induction with
    | h p ih =>
      obtain ⟨i,b⟩ := p
      change Stops i b
      by_cases h : b = 0
      · subst b; exact Stops.make (.inl rfl)
      have pos : 0 < b := by omega
      have q := row_ge H i b
      obtain ⟨y,e⟩ := Nat.exists_eq_succ_of_ne_zero (show row H i b ≠ 0 by omega)
      have g : Valuation i b y.succ := e ▸ spec H i b
      apply (valuation_step pos g).mpr
      apply ih (i+1,y)
      exact ⟨Nat.lt_succ_self _,((yarn H).push_one i b).trans e⟩
  exact total.mpr fun b => runs (0,b)

theorem row_eq_v30 (t : Total) (i b : Nat) : row H i b = value t i b :=
  row_unique H (value_spec t i b)

end
end YarnI3.Dyadic
