import YarnI3.TracePeriod

/-! A standard width gives enough room to read the required first-row queries, already at the initial generator. A derivation of LT inside one fixed trace theory is not needed here. -/
namespace YarnI3
open F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.B LTF.B.Fm
open LaverReflection (N T Z)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 9800
variable {X Y U : Type} {r : X → X → Prop} {s : Y → Y → Prop} {t : U → U → Prop}

namespace Traces
open LTF.A.Model (Ops IsPA num S lt le pow mul add le_refl lt_succ_self zero_le
  zero_lt_succ lt_trans lt_of_lt_of_le lt_of_le_of_lt le_trans le_of_lt lt_irrefl
  le_of_not_lt not_lt_of_le succ_le_of_lt pow_le_pow_two pow_lt_pow_two two_pow_pos
  lt_succ lt_trichotomy num_lt add_succ add_zero zero_add succ_add)
open F1PA.Machine (size Valid Look Power Multiple First Query Valuation)
open F1PA.Machine.Ray (K height act vk vpow)
open scoped F1PA.Sets.World LTF.HUGE.Finite
attribute [local instance] World.pa
variable {M I : Type} [Ops M] [IsPA M] {Γ : Scope I X} {θ η V W w g f x y z h : X}
  {A : F1PA.Sets.Presentation r w M} {i j a b c d n m l : M}

namespace Chart
variable {G : Surface r θ V} (C : Chart A G g)

open F1PA.Machine.Ray (K_mono shift_K crit_app move monotone K_query level)

theorem letter_floor (z : M) (m : Nat) (l : lt (height (K z (num m))) z) :
    le (num m) (height (K z (num m))) := by
  induction m with
  | zero => exact zero_le _
  | succ m ih =>
    rw [LTF.A.Model.numeral] at l ⊢
    have k := lt_of_le_of_lt (K_mono z (le_of_lt (lt_succ_self (num m)))) l
    have h := move (vk z _) k
    rw [← crit_app (vk z _) (vk z _),shift_K z (le_refl _)] at h
    exact succ_le_of_lt (lt_of_le_of_lt (ih k) h)

theorem floor (m : Nat) (h : C.letter (num m) ≠ G.D.one) : lt (num m) C.n :=
  let l := (C.letter_live _).mp h
  lt_of_le_of_lt (letter_floor C.n m l) l

theorem query {i b : M} (k : le b C.n) (l : lt (act C.n (K C.n i) b) C.n) :
    First i b (S (act C.n (K C.n i) b)) := by
  have q := K_query i k
  exact F1PA.Machine.first_iff_valuation.mpr ⟨_,_,l,q,level q.bound.1⟩

theorem first_search (m : Nat) (h : C.letter (num (m+1)) ≠ G.D.one) :
    ∃ t : M, First (num 0) (num m) (S t) := by
  have k := (C.letter_live _).mp h
  rw [LTF.A.Model.numeral] at k
  have l := lt_of_le_of_lt (K_mono C.n (le_of_lt (lt_succ_self (num m)))) k
  have u := letter_floor C.n m l
  have v := monotone (vk C.n (num 0)) u (le_of_lt l)
  rw [← crit_app (vk C.n _) (vk C.n _),shift_K C.n (zero_le _)] at v
  exact ⟨_,C.query (le_of_lt (lt_of_le_of_lt u l)) (lt_of_le_of_lt v k)⟩

theorem transported (L : Chart A G f) (i : M)
    (h : G.D.op (L.letter i) f = g) (p : lt b C.n) :
    ∃ t, First i b (S t) ∧ lt t L.n ∧ C.point b = L.point t := by
  have e := C.translate L (x:=L.letter i) (L.L.valid _) h (size b)
  have d := (C.live_iff _).mpr p
  have small : lt b L.n := (L.live_iff _).mp (fun q => d (by
    rw [← e,q]; exact G.D.absorb (L.L.valid _)))
  have q := F1PA.Machine.Ray.lookup (vk L.n i) (vpow (le_of_lt small))
  have val := e.symm.trans (L.table q)
  have r := q.bounds.2.resolve_right (fun u => d (val.trans (by rw [u,L.fst.2.1])))
  have t := (F1PA.Machine.Ray.small q.bounds).mpr r
  refine ⟨_,L.query (le_of_lt small) t,t,?_⟩
  exact (congrArg (G.geo.point A.U) val).trans (L.classify q.bounds)

end Chart

end Traces

end
end YarnI3
