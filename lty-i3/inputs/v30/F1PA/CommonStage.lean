import F1PA.FairHistory
/-! A single stage suffices for any internally bounded definable family.
In particular, lists of premises need not have standard length. -/
namespace F1PA.Reading
open LTF.A.Model
open LTF.A.Model.Sequence
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
variable {M : Type} [Ops M]
variable {a b c d e f g h i j k l n m x y z q t u : M}

namespace Process
variable [IsPA M] (P : Process M)
theorem common (n : M) {Q : M → Prop} (D : Definable Q)
    (s : ∀ a, lt a n → Q a → P.Selected a) :
    ∃ i c, P.Stage i c ∧ ∀ a, lt a n → Q a → P.has c a := by
  let R := fun n => ∃ i c, P.Stage i c ∧ ∀ a, lt a n → Q a → P.has c a
  have g : Definable R := by
    unfold Definable R
    apply dp_ex; apply dp_ex
    apply dp_and (app₂ P.stage_def (dt_var 1) (dt_var 0))
    apply dp_all
    exact dp_imp (dp_lt (dt_var 0) (dt_var 3)) (dp_imp (app₁ D (dt_var 0))
      (app₂ P.hasDef (dt_var 1) (dt_var 0)))
  let B := fun n => (∀ a, lt a n → Q a → P.Selected a) → R n
  have b : Definable B := by
    unfold Definable B
    apply dp_imp _ (app₁ g (dt_var 0))
    apply dp_all
    exact dp_imp (dp_lt (dt_var 0) (dt_var 1)) (dp_imp (app₁ D (dt_var 0))
      (app₁ P.selected_def (dt_var 0)))
  suffices B n from this s
  apply induction_on n b
  · exact fun _ => ⟨_,_,P.initial_stage,fun a h => (not_lt_zero _ h).elim⟩
  intro t ih v
  obtain ⟨i,c,k,z⟩ := ih (fun a h => v a (lt_trans h (lt_succ_self t)))
  by_cases p : Q t
  · obtain ⟨j,d,r,m⟩ := v t (lt_succ_self _) p
    obtain ⟨l,e,x,y,w⟩ := P.joins k r
    refine ⟨_,_,x,?_⟩
    intro a h q
    rcases lt_succ.mp h with f|rfl
    · exact y _ (z _ f q)
    exact w _ m
  refine ⟨_,_,k,?_⟩
  intro a h q
  rcases lt_succ.mp h with f|rfl
  · exact z _ f q
  exact (p q).elim

theorem realize {Q : M → Prop} (D : Definable Q) (b : ∃ n, ∀ a, Q a → lt a n)
    (s : ∀ a, Q a → P.Selected a) :
    ∃ c, P.viable c ∧ ∀ a, Q a → P.has c a := by
  obtain ⟨n,u⟩ := b
  obtain ⟨_,c,t,h⟩ := P.common n D (fun a _ => s a)
  exact ⟨c,P.viable_at t,fun a q => h _ (u _ q) q⟩

variable {P} {X : Type}
structure Command (P : Process M) (cmd : M) (args : X → M → Prop) where
  request : M
  bounded : ∀ x, ∃ n, ∀ a, args x a → lt a n
  definable_args : ∀ x, Definable (args x)
  reached : ∃ i c, P.Stage i c ∧ P.ready request c
  answer : ∀ c, P.done request c → P.has c cmd ∨ ∃ x, ∀ a, args x a → P.has c a
  conflict : ∀ c, P.viable c → P.has c cmd → ∀ x, (∀ a, args x a → P.has c a) → False

theorem Command.law {args : X → M → Prop} (h : Command P q args) :
    P.Selected q ↔ ¬ ∃ x, ∀ a, args x a → P.Selected a := by
  constructor
  · rintro ⟨i,c,t,v⟩ ⟨x,w⟩
    obtain ⟨n,u⟩ := h.bounded x
    obtain ⟨j,d,s,m⟩ := P.common n (h.definable_args x) (fun a _ => w a)
    obtain ⟨_,_,k,p,f⟩ := P.joins t s
    exact h.conflict _ (P.viable_at k) (p _ v) x (fun a b => f _ (m _ (u _ b) b))
  intro none
  obtain ⟨i,c,a,k⟩ := h.reached
  obtain ⟨d,s,r⟩ := P.fair a k
  rcases h.answer _ r with v|⟨x,w⟩
  · exact ⟨_,_,s,v⟩
  exact (none ⟨x,fun a b => ⟨_,_,s,w a b⟩⟩).elim

end Process
end
end F1PA.Reading
