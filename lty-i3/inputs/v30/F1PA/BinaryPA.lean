import F1PA.HighDiagonal

/-! Closed sentences for the binary period, the diagonal calculation,
unbounded first-row periods and exact first-hit indices. All use the
original register convention of the F₁ checker. -/
namespace F1PA.Machine
open LTF.A.Model hiding slot
open LTF.A.Model.Sequence
open F1PA.Internal (dt_tag2 dt_tag4)
open F1PA.Reading (dt_tag3)
noncomputable section
set_option maxHeartbeats 1300000
variable {M : Type} [Ops M] {d i b a c y t z j u v w f q l : M} {n : Nat}
variable {m n' r s p o k : M}


open LaverReflection (F T each someF both eqn less arr no plus N inc power times tag slot tape)
open Laver.Arith (PA Form)

def twoPow (i : T) := power (N 2) i
def entry (z a b c : T) := has (tag 0 [twoPow z,a,b,c])
def returns (z a b : T) := entry z a b (twoPow z)
def leastAt (z a i : T) := both (returns z a (twoPow i))
  (each fun t => arr (less t (twoPow i)) (no (returns z a t)))
def periods : Form 0 := (each fun z => each fun a => arr (less (N 0) a)
  (arr (less a (inc (twoPow z))) (someF fun i => both (less i (inc z)) (leastAt z a i)))) 0
def firstUnbounded : Form 0 := (each fun b => someF fun z => someF fun i =>
  both (less b i) (both (less i (inc z)) (leastAt z (N 1) i))) 0
def squareLaw : Form 0 := (each fun b =>
  entry (inc (inc b)) (twoPow b) (twoPow b) (twoPow (inc b))) 0
def multipleOf (t c : T) := someF fun q => eqn c (times (twoPow t) q)
def exactIndex (i b t : T) := someF fun n => someF fun c => both (less t n)
  (both (test i b n c) (both (multipleOf t c) (no (multipleOf (inc t) c))))
def valueTest : Form 0 := (each fun i => each fun b => each fun t =>
  LaverReflection.iffF (firstAt i b (inc t)) (exactIndex i b t)) 0
def indices : Form 0 := (each fun i => each fun b => arr (less (N 0) b)
  (someF fun t => exactIndex i b t)) 0

local macro "binary_read" : tactic =>
  `(tactic| simp (disch := decide) only [e_each,e_some,e_imp,e_iff,e_and,e_lt,e_eq,e_not,
    leastAt,returns,entry,twoPow,exactIndex,multipleOf,firstAt,test,e_has,v_tag,List.map,
    v_power,v_top,v_old,v_num,v_inc,v_plus,v_times])

theorem periods_pa : PA periods := by
  apply completeness
  intro A _ _
  change E (Internal.empty (M:=A)) (each fun z => each fun a => arr (less (N 0) a)
    (arr (less a (inc (twoPow z))) (someF fun i => both (less i (inc z)) (leastAt z a i))))
  binary_read
  intro z a pa l
  obtain ⟨t,tz,g⟩ := period (z:=z) ⟨pa,lt_succ.mp l⟩
  exact ⟨t,lt_succ.mpr tz,g⟩

theorem unbounded_periods_pa : PA (Tot.imp firstUnbounded) := by
  apply completeness
  intro A _ _ total
  change E (Internal.empty (M:=A)) (each fun b => someF fun z => someF fun i =>
    both (less b i) (both (less i (inc z)) (leastAt z (N 1) i)))
  binary_read
  intro b
  obtain ⟨z,c,_,q,l⟩ := unbounded total (S b) (zero_lt_succ _)
  obtain ⟨i,iz,r⟩ := period q.left
  have bi : lt b i := by
    rcases lt_trichotomy b i with t|t|t
    · exact t
    · subst i
      exact (no_early_return q l (le_of_lt (less_double _)) r.1).elim
    exact (no_early_return q l (pow_le_pow_two (le_of_lt (lt_trans t (lt_succ_self _)))) r.1).elim
  exact ⟨z,i,bi,lt_succ.mpr iz,r⟩

theorem square_pa : PA squareLaw := by
  apply completeness
  intro A _ _
  change E (Internal.empty (M:=A)) (each fun b =>
    entry (inc (inc b)) (twoPow b) (twoPow b) (twoPow (inc b)))
  binary_read
  exact diagonal

theorem value_test_pa : PA valueTest := by
  apply completeness
  intro A _ _
  change E (Internal.empty (M:=A)) (each fun i => each fun b => each fun t =>
    LaverReflection.iffF (firstAt i b (inc t)) (exactIndex i b t))
  binary_read
  intro i b t
  constructor
  · intro s
    exact first_iff_valuation.mp (show First i b (S t) from
      ⟨⟨lt_succ.mp s.1.1,fun _ l e => s.1.2 _ (lt_succ.mpr l) e⟩,s.2⟩)
  intro h
  have f := first_iff_valuation.mpr (show Valuation i b t from h)
  exact ⟨⟨lt_succ.mpr f.1.1,fun _ l e => f.1.2 _ (lt_succ.mp l) e⟩,f.2⟩

theorem indices_pa : PA (Tot.imp indices) := by
  apply completeness
  intro A _ _ H
  change E (Internal.empty (M:=A)) (each fun i => each fun b => arr (less (N 0) b)
    (someF fun t => exactIndex i b t))
  binary_read
  exact valuation_total H

end
end F1PA.Machine

