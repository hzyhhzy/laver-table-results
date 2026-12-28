import F1PA.FromObservations
import F1Segments.Rows
/-! Definability of nested row expressions with internal PA parameters.
Only a substitution of positions is required to bind auxiliary results. -/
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
abbrev Env (M : Type) (n : Nat) := Fin n → M

structure Graph (F : Env M n → M) : Prop where
  run : ∀ {k : Nat} (σ : Fin n → Fin k) {u : Env M k → M},
  DT u → DP (fun a => F (a ∘ σ) = u a)

variable {F G : Env M n → M}

theorem var (i : Fin n) : Graph (M:=M) (fun a => a i) :=
  ⟨fun σ _ u => dp_eq (dt_var (σ i)) u⟩

theorem con (c : M) : Graph (n:=n) (fun _ => c) :=
  ⟨fun _ _ u => dp_eq (dt_const _) u⟩

theorem Graph.link {P : M → M → Prop} (f : Graph F) (g : Graph G)
    (h : ∀ k : Nat, ∀ x y : Env M k → M, DT x → DT y → DP (fun a => P (x a) (y a))) :
    DP (fun e => P (F e) (G e)) := by
  apply dp_change (P:=fun e => ∃ x y, F e = x ∧ G e = y ∧ P x y)
  · apply dp_ex; apply dp_ex
    exact dp_and (f.run (fun j => j.succ.succ) (dt_var 1))
      (dp_and (g.run (fun j => j.succ.succ) (dt_var 0)) (h _ _ _ (dt_var 1) (dt_var 0)))
  intro e; simp

theorem Graph.eq (f : Graph F) (g : Graph G) : DP (fun e => F e = G e) :=
  f.link (P:=Eq) g (fun _ _ _ => dp_eq)
theorem Graph.lt (f : Graph F) (g : Graph G) : DP (fun e => lt (F e) (G e)) :=
  f.link (P:=LTF.A.Model.lt) g (fun _ _ _ => dp_lt)
theorem Graph.le (f : Graph F) (g : Graph G) : DP (fun e => le (F e) (G e)) :=
  f.link (P:=LTF.A.Model.le) g (fun _ _ _ => dp_le)

theorem Graph.op {R : M → M → M} (f : Graph F) (g : Graph G)
    (h : ∀ k : Nat, ∀ x y z : Env M k → M, DT x → DT y → DT z →
       DP (fun a => R (x a) (y a) = z a)) : Graph (fun e => R (F e) (G e)) := by
  constructor
  intro k σ u t
  have m : Graph (fun e : Env M k => F (e ∘ σ)) :=
    ⟨fun τ _ t => f.run (τ ∘ σ) t⟩
  have l : Graph (fun e : Env M k => G (e ∘ σ)) :=
    ⟨fun τ _ t => g.run (τ ∘ σ) t⟩
  apply dp_change (P:=fun e => ∃ x y, F (e ∘ σ) = x ∧ G (e ∘ σ) = y ∧ R x y = u e)
  · apply dp_ex; apply dp_ex
    have r : DT (fun e : Env M (k+2) => u (fun j => e j.succ.succ)) := by
      obtain ⟨l,g⟩ := t
      refine ⟨l,fun ρ q => ?_⟩
      obtain ⟨v,d⟩ := g ρ q
      refine ⟨v.lift.lift,fun e => ?_⟩
      rw [join,val_lift,join,val_lift]; exact d _
    exact dp_and (m.run (fun j => j.succ.succ) (dt_var 1)) (dp_and (l.run (fun j => j.succ.succ)
      (dt_var 0)) (h _ _ _ _ (dt_var 1) (dt_var 0) r))
  intro e; simp

variable [IsPA M]
theorem down {P : M → Prop} (defP : Definable P)
    (step : ∀ x, Valid d x → (∀ y, Valid d y → lt x y → P y) → P x)
    (a' : Valid d a) : P a := by
  let Q := fun t => ∀ x, Valid d x → add x t = d → P x
  have u : Definable Q := by
    unfold Definable Q
    apply dp_all
    apply dp_imp (dp_valid (dt_const _) (dt_var 0))
    exact dp_imp (dp_eq (dt_add (dt_var 0) (dt_var 1)) (dt_const _)) (app₁ defP (dt_var 0))
  obtain ⟨t,e⟩ := add_repr a'.2
  suffices Q t from this _ a' e
  apply strong_induction_on t u
  intro j ih x h e
  apply step x h
  intro y k p
  obtain ⟨i,l⟩ := add_repr k.2
  apply ih i _ y k l
  apply Classical.byContradiction
  intro no
  have bad := lt_of_lt_of_le (add_lt_add_right p j) (add_le_add_left (le_of_not_lt no) y)
  rw [e,l] at bad
  exact lt_irrefl _ bad

theorem up {P : M → Prop} (defP : Definable P)
    (first : P (num 1)) (step : ∀ x, Valid d x → lt x d → P x → P (S x))
    (a' : Valid d a) : P a := by
  let Q := fun t => Valid d t → P t
  have u : Definable Q := dp_imp (dp_valid (dt_const _) (dt_var 0)) defP
  suffices Q a from this a'
  apply induction_on a u
  · exact fun e => (lt_irrefl _ e.1).elim
  intro i ih v
  rcases zero_le i with h|h
  · have k := lt_of_lt_of_le (lt_succ_self _) v.2
    exact step _ ⟨h,le_of_lt k⟩ k (ih ⟨h,le_of_lt k⟩)
  subst i
  rwa [← numeral 0]

end
end F1PA.Machine.Ray

