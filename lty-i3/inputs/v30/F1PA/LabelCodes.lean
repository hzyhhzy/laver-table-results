import F1PA.LabelSchemes
/-! Arithmetic definability of label formulas, in particular W and Sim,
is derived from the three atomic tests, with repetitions among names
permitted. -/
namespace F1PA.Labels
open F1PA.Reading
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500
variable {X Y M : Type} {x y z a b c d u v s t p q w : X}
open LTF.A.Model
open Board
variable [Ops M] {B : Board X}

structure Enum (B : Board X) (M : Type) [Ops M] where
  atName : M → X
  onto : ∀ x, ∃ a, atName a = x
  id : Definable₂ (fun a b => atName a = atName b)
  mem : Definable₂ (fun a b => B.child (atName a) (atName b))
  tri : Definable₂ (fun c z => ∃ x y, c = pair x y ∧ B.read (atName x) (atName y) (atName z))

namespace Enum
variable (E : Enum B M) {n : Nat}

theorem argument {f : Vars X n → X} (p : Arg f) :
    ∃ g : Vars M n → M, DT g ∧ ∀ e, E.atName (g e) = f (E.atName ∘ e) := by
  cases p with
  | pos i => exact ⟨_,dt_var i,fun _ => rfl⟩
  | lit x =>
    obtain ⟨a,h⟩ := E.onto x
    exact ⟨_,dt_const a,fun _ => h⟩

variable [IsPA M]
theorem relation {g h k : Vars M n → M} (a : DT g) (b : DT h) (c : DT k) :
    DP (fun e => B.read (E.atName (g e)) (E.atName (h e)) (E.atName (k e))) := by
  apply dp_change (app₂ E.tri (dt_pair a b) c)
  intro e
  constructor
  · rintro ⟨x,y,l,t⟩
    obtain ⟨rfl,rfl⟩ := pair_inj l
    exact t
  exact fun t => ⟨_,_,rfl,t⟩

theorem pull {P : Vars X n → Prop} (p : B.Expr P) :
    DP (fun e : Vars M n => P (E.atName ∘ e)) := by
  induction p with
  | id a b =>
    obtain ⟨_,h,u⟩ := E.argument a
    obtain ⟨_,k,v⟩ := E.argument b
    apply dp_change (app₂ E.id h k)
    intro e
    rw [u,v]
  | mem a b =>
    obtain ⟨_,h,u⟩ := E.argument a
    obtain ⟨_,k,v⟩ := E.argument b
    apply dp_change (app₂ E.mem h k)
    intro e
    rw [u,v]
  | tri a b c =>
    obtain ⟨_,h,u⟩ := E.argument a
    obtain ⟨_,k,v⟩ := E.argument b
    obtain ⟨_,l,w⟩ := E.argument c
    apply dp_change (E.relation h k l)
    intro e
    rw [u,v,w]
  | neg _ d => exact dp_not d
  | both _ _ d h => exact dp_and d h
  | either _ _ d h => exact dp_or d h
  | arr _ _ d h => exact dp_imp d h
  | iff _ _ d h => exact dp_iff d h
  | @ex n P _ d =>
    have w : DP (fun e : Vars M n => ∃ a, P (E.atName ∘ e) (E.atName a)) := dp_ex d
    apply dp_change w
    intro e
    constructor
    · exact fun ⟨a,h⟩ => ⟨_,h⟩
    rintro ⟨x,h⟩
    obtain ⟨a,rfl⟩ := E.onto x
    exact ⟨a,h⟩
  | @all n P _ d =>
    have w : DP (fun e : Vars M n => ∀ a, P (E.atName ∘ e) (E.atName a)) := dp_all d
    apply dp_change w
    intro e
    constructor
    · intro h x
      obtain ⟨a,rfl⟩ := E.onto x
      exact h a
    exact fun h _ => h _

theorem well_def : Definable (fun a => B.W (E.atName a)) := E.pull B.w_formula
theorem sim_def : Definable₂ (fun a b => B.Sim (E.atName a) (E.atName b)) := E.pull B.sim_formula
theorem member_def : Definable₂ (fun a b => B.Member (E.atName a) (E.atName b)) :=
  E.pull (show B.binary B.Member by unfold Board.binary Member Sim Bisim Matches rel; row_formula)

end Enum

end
end F1PA.Labels

