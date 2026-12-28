import F1PA.NameLink

/-! A single occurrence of the numeral suffices. The block means
"some common bound works for every input below m". -/
namespace F1PA.Span
open LTF.A.Model
open Laver.Arith (Term Form Sub)
open F1PA.Internal (empty push values)
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
variable {M : Type} [Ops M] {n h : Nat}

def inner : Matrix 3 :=
  Positive.program.bound (fun _ => .var 0 : Sub 1 3) (.var 1)
def interval : Matrix 2 := .every (.var 1) inner
def code := Matrix.quote1 interval

theorem inside (m t b : M) : sat (push (values m t) b) inner.form ↔
    Internal.bounded Positive.program (push empty b) t := by
  rw [inner,Internal.bounded_iff]
  have eq : (fun _ : Fin 1 => val (push (values m t) b) (.var 0)) = push empty b := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact Fin.elim0 j
  rw [eq]; rfl

theorem whole (m : M) : sat (push empty m) (.ex interval.form) ↔
    ∃ t, ∀ b, lt b m → Internal.bounded Positive.program (push empty b) t := by
  rw [sat_ex]
  apply exists_congr; intro t
  rw [interval,Matrix.form,Internal.every_iff]
  exact forall_congr' fun b => imp_congr_right fun _ => inside m t b

variable [IsPA M]

theorem halt_of_bound (b t : M) (hb : Internal.bounded Positive.program (push empty b) t) :
    sat (push empty b) Halt := by
  exact sound forget_bound (push empty b) ((sat_ex ..).mpr ⟨t,(Internal.bounded_fixed ..).mpr hb⟩)

open LTF.A.Model.Cutoff

theorem common (m : M) (p : ∀ b, lt b m → sat (push empty b) Halt) :
    ∃ t, ∀ b, lt b m → Internal.bounded Positive.program (push empty b) t := by
  let P := fun b t => lt b m → Internal.bounded Positive.program (push empty b) t
  have d : Definable₂ P :=
    dp_imp (dp_lt (dt_var 0) (dt_const m)) (Internal.family_def Positive.program empty)
  obtain ⟨a,g⟩ := collect m P d (by
    intro b
    by_cases h : lt b m
    · have v := p b h
      rw [← Positive.program_exact] at v
      exact (Internal.enough _ _ v).map (fun _ u _ => u)
    · exact ⟨num 0,fun _ _ l => False.elim (h l)⟩)
  exact ⟨S a,fun b l => g _ (lt_succ_self a) b l l⟩

theorem interval_iff (m : M) : sat (push empty m) (.ex interval.form) ↔
    ∀ b, lt b m → sat (push empty b) Halt := by
  rw [whole]
  exact ⟨fun ⟨t,p⟩ b h => halt_of_bound b t (p b h),common m⟩

theorem read (x : M) (h : sat (values (val empty code) (Internal.named (S x))) Eval) :
    sat (push empty x) Halt :=
  (interval_iff _).mp (Internal.decode_block interval (S x) h) x (lt_succ_self _)

def okTerm (h : Nat) : Term n → Bool
  | .var j => decide (j.val < h)
  | .num _ => true
  | .add l r | .mul l r | .pow l r => okTerm h l && okTerm h r

def ok : {n : Nat} → Nat → Matrix n → Bool
  | _,h,.eq t u | _,h,.lt t u => okTerm h t && okTerm h u
  | _,h,.both p q | _,h,.either p q => ok h p && ok h q
  | _,h,.some t p | _,h,.every t p => okTerm h t && ok (h+1) p

theorem inner_ok : ok 2 inner = true := by rfl

end
end F1PA.Span
