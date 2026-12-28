import YarnI3.Arithmetic

/-! Full first-order arithmetic transfer. The witness function is
chosen in the metatheory for the negation of the quantified formula.
Its values have names by the finite growth construction. -/
namespace YarnI3
open YarnI3.Dyadic LTF.A.Model LTF.HUGE.Finite
open Laver.Arith (Term Form)
noncomputable section
set_option maxHeartbeats 2400000
variable {H : Periods} {P : Domain H} {n : Nat}

theorem Ultra.finite {I : Type} (u : Ultra I) {q : I → Fin n → Prop}
    (g : ∀ j, u.yes (fun a => q a j)) : u.yes (fun a => ∀ j, q a j) := by
  induction n with
  | zero => exact u.always fun _ j => j.elim0
  | succ n ih =>
    have t := ih (q := fun a j => q a j.succ) (fun j => g j.succ)
    apply u.mono (u.and (g 0) t)
    intro a k i
    cases i using Fin.cases
    · exact k.1
    · exact k.2 _

theorem Ultra.iff_imp {I : Type} (u : Ultra I) {p q : I → Prop} :
    u.yes (fun a => p a → q a) ↔ (u.yes p → u.yes q) := by
  refine ⟨fun g h => u.mono (u.and g h) fun _ t => t.1 t.2,?_⟩
  intro h
  by_cases g : u.yes p
  · exact u.mono (h g) fun _ t _ => t
  exact u.mono (u.neg _ g) fun _ t v => (t v).elim

namespace Arithmetic
variable {A : Arithmetic P}

def Env (A : Arithmetic P) (v : Fin n → A.X) (e : Sample P → Fin n → Nat) :=
  ∀ j, A.Real (v j) (fun a => e a j)

variable {v : Fin n → A.X} {e : Sample P → Fin n → Nat}

theorem Env.extend (h : A.Env v e) {x : A.X} {f} (k : A.Real x f) :
    A.Env (ext x v) (fun a => ext (f a) (e a)) := by
  intro i
  cases i using Fin.cases
  · exact k
  · exact h _

theorem Env.closed (h : A.Env v e) (F : (Fin n → Nat) → Nat) :
    ∃ y, A.Real y (fun a => F (e a)) := by
  obtain ⟨y,g⟩ := A.closed F v
  have t := A.u.finite (q := fun a j => A.atN (v j) a = e a j) h
  exact ⟨y,g.along (A.u.mono t fun _ r => congrArg F (funext r))⟩

theorem Env.skolem (h : A.Env v e) (B : (Fin n → Nat) → Nat → Prop)
    (g : A.u.yes (fun a => ∃ z, B (e a) z)) :
    ∃ y, A.u.yes (fun a => B (e a) (A.atN y a)) := by
  classical
  let f := fun w => if b : ∃ z, B w z then Classical.choose b else 0
  obtain ⟨y,t⟩ := h.closed f
  refine ⟨y,A.u.mono (A.u.and t g) ?_⟩
  intro a p
  rw [p.1.trans (show f (e a) = Classical.choose p.2 from dite_eq_left p.2)]
  exact Classical.choose_spec p.2

theorem Env.term (h : A.Env v e) (t : Term n) :
    A.Real (val v t) (fun a => val (e a) t) := by
  induction t with
  | var i => exact h i
  | num i => exact A.numeral i
  | add _ _ ih jh => exact ih.add jh
  | mul _ _ ih jh => exact ih.mul jh
  | pow _ _ ih jh => exact ih.pow jh

theorem Env.transfer (h : A.Env v e) (p : Form n) :
    sat v p ↔ A.u.yes (fun a => sat (e a) p) := by
  induction p with
  | eq s t => exact (h.term s).eq (h.term t)
  | lt s t => exact (h.term s).lt (h.term t)
  | neg p ih =>
    change (¬ sat v p) ↔ A.u.yes (fun a => ¬ sat (e a) p)
    rw [A.u.iff_neg,ih h]
  | imp p q ih jh =>
    change (sat v p → sat v q) ↔ A.u.yes (fun a => sat (e a) p → sat (e a) q)
    rw [A.u.iff_imp,ih h,jh h]
  | all p ih =>
    constructor
    · intro all
      apply Classical.byContradiction
      intro no
      have bad : A.u.yes (fun a => ∃ z, ¬ sat (ext z (e a)) p) :=
        A.u.mono (A.u.neg _ no) fun _ g => Classical.not_forall.mp g
      obtain ⟨y,k⟩ := h.skolem (fun w z => ¬ sat (ext z w) p) bad
      exact A.u.iff_neg.mp k ((ih (h.extend (A.refl y))).mp (all y))
    intro g y
    exact (ih (h.extend (A.refl y))).mpr (A.u.mono g fun a t => t (A.atN y a))

instance pa (A : Arithmetic P) : IsPA A.X where
  ax := by
    intro n p hp v
    have h : A.Env v (fun a j => A.atN (v j) a) := fun _ => A.refl _
    exact (h.transfer p).mpr (A.u.always fun _ => IsPA.ax hp _)

end Arithmetic
end
end YarnI3
