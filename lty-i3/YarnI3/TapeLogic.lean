import YarnI3.PlainParse

/-! Derive elementary Hilbert rules using only tapes accepted by the unmodified ZF verifier. -/
namespace YarnI3
open F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.B LTF.B.Fm
open LaverReflection (N T Z)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 9800
variable {X Y U : Type} {r : X → X → Prop} {s : Y → Y → Prop} {t : U → U → Prop}

namespace Hilbert
open LTF.B.ZFHelpers
open scoped LTF.HUGE.Finite
variable {a b c d : Fm} {x y i j : Nat}

def Der (a : Fm) : Prop := ∃ p, check .zf p a = true

theorem ax (o : Origin) (h : o.read .zf = some a) : Der a :=
  ⟨_,single_correct h⟩

theorem zax (z : ZAx) : Der z.form := ax (.zf z) rfl

theorem Der.mp (f : Der (.imp a b)) (p : Der a) : Der b := by
  obtain ⟨_,h⟩ := f
  obtain ⟨_,t⟩ := p
  exact ⟨_,applyMP_correct h t⟩

theorem Der.gen (p : Der a) (i : Nat) : Der (.all i a) := by
  obtain ⟨_,h⟩ := p
  exact ⟨_,applyGen_correct i h⟩

theorem K (a b : Fm) : Der (.imp a (.imp b a)) := ax (.k a b) rfl
theorem S (a b c : Fm) : Der (.imp (.imp a (.imp b c)) (.imp (.imp a b) (.imp a c))) :=
  ax (.s a b c) rfl
theorem contrap (a b : Fm) : Der (.imp (.imp (.neg b) (.neg a)) (.imp a b)) :=
  ax (.contra a b) rfl
theorem self (a : Fm) : Der (.imp a a) :=
  ((S a (.imp a a) a).mp (K a (.imp a a))).mp (K a a)

inductive Hyp (Γ : List Fm) : Fm → Prop where
  | base {a : Fm} : Der a → Hyp Γ a
  | hyp {a : Fm} : a ∈ Γ → Hyp Γ a
  | mp {a b : Fm} : Hyp Γ (.imp a b) → Hyp Γ a → Hyp Γ b

variable {Γ : List Fm}

theorem Hyp.done (f : Hyp [] a) : Der a := by
  generalize h : ([] : List Fm) = Γ at f
  induction f with
  | base e => exact e
  | hyp e => subst Γ; simp at e
  | mp _ _ f p => exact f.mp p

theorem Hyp.discharge (f : Hyp (a :: Γ) b) : Hyp Γ (.imp a b) := by
  generalize h : a :: Γ = Δ at f
  induction f with
  | base e => exact .base ((K _ _).mp e)
  | hyp e =>
    subst Δ
    rcases List.mem_cons.mp e with rfl|g
    · exact .base (self _)
    exact (.base (K _ _) : Hyp Γ _).mp (.hyp g)
  | mp _ _ f p => exact .mp (.mp (.base (S _ _ _)) f) p

def falsum := neg (imp (eq 0 0) (eq 0 0))

theorem Hyp.contra (p : Hyp Γ a) (n : Hyp Γ (.neg a)) : Hyp Γ b :=
  .mp (.mp (.base (contrap _ _)) (.mp (.base (K _ _)) n)) p

theorem raa (p : Hyp (.neg a :: Γ) falsum) : Hyp Γ a :=
  .mp (.mp (.base (contrap _ _)) p.discharge) (.base (self _))

theorem Hyp.lift (p : Hyp Γ a) (b : Fm) : Hyp (b :: Γ) a := by
  induction p with
  | base e => exact .base e
  | hyp e => exact .hyp (List.mem_cons_of_mem _ e)
  | mp _ _ f q => exact .mp f q

theorem dne (p : Hyp Γ (.neg (.neg a))) : Hyp Γ a :=
  raa (Hyp.contra (.hyp List.mem_cons_self) (p.lift _))

theorem deny (p : Hyp (a :: Γ) falsum) : Hyp Γ (.neg a) :=
  raa ((p.discharge.lift _).mp (dne (.hyp List.mem_cons_self)))

end Hilbert

end
end YarnI3
