import F1PA.Logic

/-! Standard-model validation of the actual calculus. This is a metatheorem:
the development never turns truth in Nat into a PA derivation. -/
namespace F1PA.StdN
open Laver.Arith LaverReflection
noncomputable section
abbrev Env (n : Nat) := Fin n → Nat
variable {n m : Nat}
def push (ρ : Env n) (a : Nat) : Env (n+1) := Fin.cases a ρ
def pop (ρ : Env (n+1)) : Env n := fun i => ρ i.succ
theorem push_pop (ρ : Env (n+1)) : push (pop ρ) (ρ 0) = ρ := by
  funext i; cases i using Fin.cases <;> rfl

def val (ρ : Env n) : Term n → Nat
  | .var i => ρ i
  | .num k => k
  | .add x y => val ρ x + val ρ y
  | .mul x y => val ρ x * val ρ y
  | .pow x y => val ρ x ^ val ρ y

def sat : {n : Nat} → Env n → Form n → Prop
  | _,ρ,.eq a b => val ρ a = val ρ b
  | _,ρ,.lt a b => val ρ a < val ρ b
  | _,ρ,.neg p => ¬ sat ρ p
  | _,ρ,.imp p q => sat ρ p → sat ρ q
  | _,ρ,.all p => ∀ x, sat (push ρ x) p

theorem sat_and (ρ : Env n) (p q : Form n) :
    sat ρ (p.and q) ↔ sat ρ p ∧ sat ρ q := by simp [Form.and,sat,Classical.not_imp]
theorem sat_iff (ρ : Env n) (p q : Form n) :
    sat ρ (p.iff q) ↔ (sat ρ p ↔ sat ρ q) := by
  rw [Form.iff,sat_and,sat,sat]; exact iff_def.symm
theorem sat_ex (ρ : Env n) (p : Form (n+1)) :
    sat ρ (.ex p) ↔ ∃ x, sat (push ρ x) p := by simp [Form.ex,sat]
theorem sat_or (ρ : Env n) (p q : F) :
    sat ρ (eitherF p q n) ↔ sat ρ (p n) ∨ sat ρ (q n) := by
  simp [eitherF,arr,no,sat]
  <;> exact Classical.or_iff_not_imp_left.symm

theorem val_lift (ρ : Env (n+1)) (t : Term n) : val ρ t.lift = val (pop ρ) t := by
  induction t <;> simp_all [val,Term.lift,pop]
theorem val_sub (ρ : Env m) (s : Sub n m) (t : Term n) :
    val ρ (t.sub s) = val (fun i => val ρ (s i)) t := by
  induction t <;> simp_all [val,Term.sub]

theorem sat_sub (ρ : Env m) (s : Sub n m) (p : Form n) :
    sat ρ (p.sub s) ↔ sat (fun i => val ρ (s i)) p := by
  induction p generalizing m with
  | eq | lt => simp [Form.sub,sat,val_sub]
  | neg _ h => simp only [Form.sub,sat,h]
  | imp _ _ a b => simp only [Form.sub,sat,a,b]
  | all p ih =>
    simp only [Form.sub,sat,ih]
    apply forall_congr'
    intro x
    have e : (fun i => val (push ρ x) (s.up i)) = push (fun i => val ρ (s i)) x := by
      funext i; cases i using Fin.cases with
      | zero => rfl
      | succ i => exact val_lift (push ρ x) (s i)
    rw [e]

theorem sat_inst (ρ : Env n) (t : Term n) (p : Form (n+1)) :
    sat ρ (p.inst t) ↔ sat (push ρ (val ρ t)) p := by
  have e : (fun i => val ρ (Sub.plug t i)) = push ρ (val ρ t) := by
    funext i; cases i using Fin.cases <;> rfl
  rw [Form.inst,sat_sub,e]

theorem sat_lift (ρ : Env (n+1)) (p : Form n) : sat ρ p.lift ↔ sat (pop ρ) p :=
  sat_sub ρ _ p

theorem arithmetic {p : Form n} (h : Peano p) (ρ : Env n) : sat ρ p := by
  cases h with
  | numeral | nz | inj | add0 | addS | mul0 | mulS | pow0 | powS =>
    simp [sat,val,Laver.Arith.next,Nat.pow_succ,Nat.mul_succ,Nat.add_assoc]
  | ldef x y =>
    rw [sat_iff,sat_ex]
    change val ρ x < val ρ y ↔ ∃ z, val (push ρ z) y.lift =
      val (push ρ z) x.lift + (z+1)
    simp only [val_lift,show ∀ z, pop (push ρ z) = ρ from fun _ => rfl]
    constructor
    · intro l; exact ⟨val ρ y - (val ρ x+1),by omega⟩
    · rintro ⟨z,h⟩; omega
  | induction p =>
    rw [sat,sat_inst,sat,sat,sat]
    intro base step x
    induction x with
    | zero => exact base
    | succ x ih =>
      have hx : sat (push ρ x) (p.sub (succSub n)) := step x ih
      have e : (fun i => val (push ρ x) (succSub n i)) = push ρ (x+1) := by
        funext i; cases i using Fin.cases <;> rfl
      rwa [sat_sub,e] at hx

def allSat (ρ : Env n) (Γ : Context n) := ∀ p ∈ Γ, sat ρ p
theorem all_cons {Γ : Context n} {p : Form n} {ρ : Env n}
    (h : allSat ρ Γ) (a : sat ρ p) : allSat ρ (p::Γ) := by
  intro q b; rcases List.mem_cons.mp b with rfl|e
  · exact a
  · exact h q e

theorem all_lift {Γ : Context n} {ρ : Env (n+1)} : allSat ρ (raiseCtx Γ) ↔ allSat (pop ρ) Γ := by
  simp [allSat,raiseCtx,sat_lift]

theorem sound {Γ : Context n} {p : Form n} (h : Proof Γ p) (ρ : Env n) (v : allSat ρ Γ) :
    sat ρ p := by
  induction h with
  | hyp w => exact v _ w
  | base h => exact arithmetic h _
  | weak _ w ih => exact ih _ fun x u => v _ (w x u)
  | intro _ ih => rw [sat]; exact fun a => ih _ (all_cons v a)
  | mp _ _ l r => exact (l ρ v) (r ρ v)
  | pair _ _ l r => exact (sat_and ..).mpr ⟨l ρ v,r ρ v⟩
  | fst _ ih => exact ((sat_and ..).mp (ih ρ v)).1
  | snd _ ih => exact ((sat_and ..).mp (ih ρ v)).2
  | reductio _ _ l r =>
    apply Classical.byContradiction
    intro g
    exact (r ρ (all_cons v g)) (l ρ (all_cons v g))
  | negI _ _ l r =>
    rw [sat]; intro g; exact (r ρ (all_cons v g)) (l ρ (all_cons v g))
  | gen _ ih => rw [sat]; exact fun x => ih _ (all_lift.mpr v)
  | spec _ t ih => exact (sat_inst ..).mpr (ih ρ v (val ρ t))
  | fresh _ ih =>
    have t := ih (pop ρ) (all_lift.mp v) (ρ 0)
    rwa [push_pop] at t
  | exI t _ ih => exact (sat_ex ..).mpr ⟨val ρ t,(sat_inst ..).mp (ih ρ v)⟩
  | exE _ _ l r =>
    obtain ⟨x,hx⟩ := (sat_ex ..).mp (l ρ v)
    exact (sat_lift ..).mp (r (push ρ x) (all_cons (all_lift.mpr v) hx))
  | refl => rfl
  | replace p _ _ l r =>
    have e := l ρ v
    rw [sat] at e
    rw [sat_inst,← e]
    exact (sat_inst ..).mp (r ρ v)

def empty : Env 0 := Fin.elim0
theorem sound_PA {p : Form 0} (h : PA p) : sat empty p :=
  sound h _ (by simp [allSat])
end
end F1PA.StdN
