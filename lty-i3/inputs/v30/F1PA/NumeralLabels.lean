import F1PA.LabelCodes
/-! The numeral chain as labels. Arithmetic induction is used only on
the names of the successive numerals. Other bottom labels can exist. -/
namespace F1PA.Labels
open F1PA.Reading
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500
variable {X Y M : Type} {x y z a b c d u v s t p q w : X}
open LTF.A.Model
open Board
variable [Ops M] {B : Board X}

structure Digits (E : Enum B M) where
  index : M → M
  graph : Definable₂ (fun i a => a = index i)
  zero : ∀ u, ¬B.child u (E.atName (index (num 0)))
  step : ∀ i u, B.child u (E.atName (index (S i))) ↔
    B.child u (E.atName (index i)) ∨ u = E.atName (index i)

namespace Digits
variable {E : Enum B M} (D : Digits E) [IsPA M]
omit [IsPA M] in
theorem zero_w : B.W (E.atName (D.index (num 0))) :=
  good fun u h => (D.zero u h).elim

theorem well (H : B.Rich) (n : M) : B.W (E.atName (D.index n)) := by
  have d : Definable (fun i => ∃ a, a = D.index i ∧ B.W (E.atName a)) := by
    apply dp_ex
    exact dp_and (app₂ (R:=fun i a => a = D.index i) D.graph (dt_var 1) (dt_var 0)) (app₁ (R:=fun a => B.W (E.atName a)) E.well_def (dt_var 0))
  suffices ∃ a, a = D.index n ∧ B.W (E.atName a) by simpa using this
  apply induction_on n d
  · exact ⟨_,rfl,D.zero_w⟩
  rintro i ⟨a,rfl,g⟩
  refine ⟨_,rfl,good ?_⟩
  intro u t
  rcases (D.step i u).mp t with k|rfl
  · exact H.hereditary g k
  exact g

open Classical in
def safe (a : M) := if B.W (E.atName a) then a else D.index (num 0)
def decode (a : M) := E.atName (D.safe a)

omit [IsPA M] in
theorem fixed {a : M} (g : B.W (E.atName a)) : D.safe a = a := by
  simp [safe,g]
theorem digit (H : B.Rich) (i : M) : D.decode (D.index i) = E.atName (D.index i) := by
  rw [decode,D.fixed (D.well H i)]
omit [IsPA M] in
theorem good_code (a : M) : B.W (D.decode a) := by
  unfold decode safe
  split
  · assumption
  exact D.zero_w
omit [IsPA M] in
theorem onto {x : X} (h : B.W x) : ∃ a, D.decode a = x := by
  obtain ⟨a,rfl⟩ := E.onto x
  exact ⟨a,by rw [decode,D.fixed h]⟩

theorem safe_def : Definable₂ (fun a b => b = D.safe a) := by
  have p : Definable₂ (fun a b =>
      (B.W (E.atName a) ∧ b = a) ∨ (¬ B.W (E.atName a) ∧ b = D.index (num 0))) := by
    have h := app₁ (R:=fun a => B.W (E.atName a)) E.well_def (dt_var (n:=2) 0)
    apply dp_or (dp_and h (dp_eq (dt_var 1) (dt_var 0)))
    exact dp_and (dp_not h) (dp_eq (dt_var 1) (dt_const _))
  apply dp_change p
  intro e
  by_cases h : B.W (E.atName (e 0)) <;> simp [safe,h]

theorem same_def : Definable₂ (fun a b => B.Sim (D.decode a) (D.decode b)) := by
  have p : Definable₂ (fun a b => ∃ u, u = D.safe a ∧ ∃ v, v = D.safe b ∧
      B.Sim (E.atName u) (E.atName v)) := by
    apply dp_ex
    apply dp_and (app₂ (R:=fun a b => b = D.safe a) D.safe_def (dt_var 1) (dt_var 0))
    apply dp_ex
    exact dp_and (app₂ (R:=fun a b => b = D.safe a) D.safe_def (dt_var 3) (dt_var 0))
      (app₂ (R:=fun a b => B.Sim (E.atName a) (E.atName b)) E.sim_def (dt_var 1) (dt_var 0))
  apply dp_change p
  intro e
  simp [decode]

theorem name_def : Definable₂ (fun i a => B.Sim (D.decode a) (D.decode (D.index i))) := by
  have p : Definable₂ (fun i a => ∃ x, x = D.index i ∧ B.Sim (D.decode a) (D.decode x)) := by
    apply dp_ex
    exact dp_and (app₂ (R:=fun i a => a = D.index i) D.graph (dt_var 1) (dt_var 0)) (app₂ (R:=fun a b => B.Sim (D.decode a) (D.decode b)) D.same_def (dt_var 2) (dt_var 0))
  apply dp_change p
  intro e
  simp

end Digits

end
end F1PA.Labels

