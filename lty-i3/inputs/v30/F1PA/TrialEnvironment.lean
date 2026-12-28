import F1PA.TrialFilter
/-! Quantification in the interpreted arithmetic ranges over all
internal numbers. Their values may depend on the trial. -/
namespace F1PA.Reading.Transport
open LTF.A.Model F1PA.Reading.Matrix
open LTF.A.Model.Sequence (Prov tag)
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 6300
variable {M : Type} [Ops M] [IsPA M]
variable {a b c d e f g h i j k l m n p q r s t u v w x y z : M}
variable {D : Diagram M} {A : Agenda M} {T : Trials M} {H : A.Feasible T}


structure Chart (D : Diagram M) where
  entry : D.entry = Store.read
  write : D.write = Store.write
  numName : M → Prop
  accepted : ∀ x, D.Numeric x → numName x
  numbers : Definable numName
  equalities : Definable₂ D.same.r
  val : M → M → M
  arithmetic : Definable₄ (fun w x v _ => val w x = v)

namespace Chart
variable (C : Chart D)

def Named (h a : M) := ∀ i, lt i h → C.numName (Store.read a i)
def assignments (w a i x : M) := C.val w (Store.read a i) = x
def Slot (w h a s : M) := Loaded h s ∧ Reads (C.assignments w a) h s

theorem named_push (g : C.Named h a) (u : C.numName x) (eqb : Initial h a b) :
    C.Named (S h) (Store.write b h x) := by
  intro i l
  rcases lt_succ.mp l with t|rfl
  · rw [eqb.set h x (le_refl _) i t]; exact g _ t
  rw [Store.top]
  exact u

theorem slot_push (p : C.Slot w h a s) (x : M) (g : Initial h a b) :
    C.Slot w (S h) (Store.write b h x) (pair (C.val w x) s) := by
  refine ⟨p.1.push _,Reads.push ?_ ?_⟩
  · intro i j e
    obtain ⟨v,k,t⟩ := p.2 i j e
    refine ⟨v,?_,t⟩
    unfold assignments
    rw [g.set h x (le_refl _) i (lt_iff_add.mpr ⟨j,e⟩)]
    exact k
  unfold assignments
  rw [Store.top]

theorem assignments_def : Definable₄ C.assignments := by
  have k : Definable₄ (fun w a i x => ∃ u, Store.get a i u ∧ C.val w u = x) := by
    unfold Definable₄
    apply dp_ex
    apply dp_and
    · unfold Store.get Store.one bit
      matrix_def
    exact app₄ (R:=fun w x v _ => C.val w x = v) C.arithmetic
      (dt_var 1) (dt_var 0) (dt_var 4) (dt_const (num 0))
  simp only [Store.lookup,exists_eq_left'] at k
  exact k

theorem assigned (w a : M) : Definable₂ (C.assignments w a) :=
  app₄ C.assignments_def (dt_const w) (dt_const a) (dt_var 0) (dt_var 1)

theorem slot_exists (w h a : M) : ∃ s, C.Slot w h a s := by
  obtain ⟨_,s,f,r⟩ := fill (num 0) h (C.assigned w a) (fun _ _ => ⟨_,rfl⟩)
  refine ⟨s,?_,r⟩
  intro i l
  obtain ⟨v,_,p⟩ := f.2.2.1 i l
  exact ⟨_,p⟩

theorem named_def : Definable₂ C.Named := by
  have e : Definable₂ (fun h a => ∀ i, lt i h → ∃ x, Store.get a i x ∧ C.numName x) := by
    have t := C.numbers
    unfold Store.get Store.one bit
    definable
  simp only [Store.lookup,exists_eq_left'] at e
  exact e

theorem slot_def : Definable₄ C.Slot := by
  unfold Definable₄ Slot Reads
  apply dp_and
  · unfold Loaded Gets Drops DropClosed
    matrix_def
  apply dp_all; apply dp_all; apply dp_imp
  · matrix_def
  apply dp_ex
  apply dp_and (app₄ C.assignments_def (dt_var 3) (dt_var 5) (dt_var 2) (dt_var 0))
  unfold Gets Drops DropClosed
  matrix_def

def Out (h t z f : M) (H : A.Feasible T) :=
  Total h t ∧ ∀ a, C.Named h a → ∃ x, C.numName x ∧
    (∀ b, Initial h a b → (D.test f b ↔ D.same.r (Store.read b z) x)) ∧
    Persists H (fun w => ∀ s, C.Slot w h a s → Term t s (C.val w x))

def Correct (h p f : M) (H : A.Feasible T) :=
  Defined h p ∧ ∀ a, C.Named h a →
    Persists H (fun w => ∀ s, C.Slot w h a s → (Holds p s ↔ D.test f a))

end Chart

end
end F1PA.Reading.Transport

