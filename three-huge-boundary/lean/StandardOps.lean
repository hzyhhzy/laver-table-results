import StandardNumbers

/-! # Finite iterations used for addition and multiplication -/
set_option autoImplicit false
noncomputable section
namespace Q5Bounds.StandardReading
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (two three Holds Form)
open private LaverWA0.VonNeumannArithmetic.steps LaverWA0.VonNeumannArithmetic.iterate
  LaverWA0.VonNeumannArithmetic.arithmetic LaverWA0.VonNeumannArithmetic.times
  from Q5Bounds.Theory.VonNeumannArithmetic

universe u
variable {n : Nat}

def Steps (P : Form 3) (g x y : ZFSet.{u}) : Prop :=
  ∀ i, i ∈ y → ∃ a j b, Entry mem g i a ∧ j = insert i i ∧
    Holds mem P (three x a b) ∧ Entry mem g j b

def Run (B : Form 2) (P : Form 3) (x y z : ZFSet.{u}) : Prop :=
  ∃ g i a, i = ∅ ∧ Holds mem B (two x a) ∧ Entry mem g i a ∧
    Entry mem g y z ∧ Functional g ∧ Steps P g x y

private theorem functional_iff (i : Fin n) (s : Fin n → ZFSet.{u}) :
    Holds mem (functional i) s ↔ Functional (s i) := by
  simp only [functional,eval_all,eval_imp,eval_entry,eval_eq]
  rfl

private theorem steps_iff (P : Form 3) (g x y : Fin n) (s : Fin n → ZFSet.{u}) :
    Holds mem (LaverWA0.VonNeumannArithmetic.steps P g x y) s ↔ Steps P (s g) (s x) (s y) := by
  simp only [LaverWA0.VonNeumannArithmetic.steps,eval_all,eval_imp,eval_mem,eval_ex,
    eval_and,eval_entry,successor_iff,SetArithmetic.holds_rename,SetArithmetic.three_map]
  rfl

private theorem run_iff (B : Form 2) (P : Form 3) (x y z : Fin n) (s : Fin n → ZFSet.{u}) :
    Holds mem (LaverWA0.VonNeumannArithmetic.iterate B P x y z) s ↔
    Run B P (s x) (s y) (s z) := by
  simp only [LaverWA0.VonNeumannArithmetic.iterate,eval_ex,eval_and,eval_empty,isEmpty,
    eval_entry,functional_iff,steps_iff,SetArithmetic.holds_rename,SetArithmetic.two_map]
  rfl

theorem run_value {B : Form 2} {P : Form 3} {x y : Nat} {z : ZFSet.{u}} (f : Nat → Nat)
    (start : ∀ a, Holds mem.{u} B (two (num x) a) ↔ a = num (f 0))
    (next : ∀ i a, Holds mem.{u} P (three (num x) (num (f i)) a) ↔ a = num (f (i+1))) :
    Run B P (num x) (num y) z ↔ z = num (f y) := by
  constructor
  · rintro ⟨g,e,a,rfl,h,beginAt,endAt,fn,run⟩
    have trace (i : Nat) (le : i ≤ y) : Entry mem g (num i) (num (f i)) := by
      induction i with
      | zero =>
        rw [(start a).mp h] at beginAt
        exact beginAt
      | succ i ih =>
        obtain ⟨b,j,c,get,rfl,t,put⟩ := run (num i) (mem_num.mpr le)
        have eq := fn _ _ _ get (ih (by omega))
        subst b
        rw [(next i c).mp t] at put
        exact put
    exact fn _ _ _ endAt (trace y le_rfl)
  · rintro rfl
    let seq := fun i => num.{u} (f i)
    refine ⟨sequence seq,num 0,seq 0,rfl,(start _).mpr rfl,
      at_sequence (f:=seq) (i:=0), at_sequence (f:=seq) (i:=y),seq_functional seq,?_⟩
    intro i hi
    obtain ⟨j,hj,rfl⟩ := in_num.mp hi
    exact ⟨seq j,num (j+1),seq (j+1),at_sequence (f:=seq),rfl,(next j _).mpr rfl,
      at_sequence (f:=seq)⟩

private theorem arithmetic_value (B : Form 2) (P : Form 3) (x y z : Fin n)
    (s : Fin n → ZFSet.{u}) {a b : Nat} (hx : s x = num a) (hy : s y = num b)
    (f : Nat → Nat)
    (start : ∀ c, Holds mem.{u} B (two (num a) c) ↔ c = num (f 0))
    (next : ∀ i c, Holds mem.{u} P (three (num a) (num (f i)) c) ↔ c = num (f (i+1))) :
    Holds mem (LaverWA0.VonNeumannArithmetic.arithmetic B P x y z) s ↔ s z = num (f b) := by
  rw [LaverWA0.VonNeumannArithmetic.arithmetic,eval_and,eval_and,eval_and,number_iff,
    number_iff,number_iff, run_iff,hx,hy,run_value f start next]
  exact ⟨fun h => h.2.2.2,fun he => ⟨⟨_,rfl⟩,⟨_,rfl⟩,⟨_,he⟩,he⟩⟩

theorem plus_iff (x y z : Fin n) (s : Fin n → ZFSet.{u})
    {a b : Nat} (hx : s x = num a) (hy : s y = num b) :
    Holds mem (plus x y z) s ↔ s z = num (a+b) := by
  unfold plus
  refine arithmetic_value _ _ _ _ _ s hx hy (fun i => a+i) ?_ ?_
  · intro c
    rw [eval_eq]
    exact eq_comm
  · intro i c
    rw [successor_iff]
    rfl

theorem times_iff (x y z : Fin n) (s : Fin n → ZFSet.{u})
    {a b : Nat} (hx : s x = num a) (hy : s y = num b) :
    Holds mem (LaverWA0.VonNeumannArithmetic.times x y z) s ↔ s z = num (a*b) := by
  unfold LaverWA0.VonNeumannArithmetic.times
  refine arithmetic_value _ _ _ _ _ s hx hy (fun i => a*i) ?_ ?_
  · intro c
    rw [eval_empty,isEmpty]
    rfl
  · intro i c
    exact plus_iff (a:=a*i) (b:=a) 1 0 2 (three (num a) (num (a*i)) c) rfl rfl

#print axioms plus_iff
#print axioms times_iff
end Q5Bounds.StandardReading
end
