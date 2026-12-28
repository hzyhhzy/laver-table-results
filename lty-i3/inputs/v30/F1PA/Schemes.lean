import F1PA.Statement

/-! The uniform Hilbert derivation needed to replace a numeral axiom.
Formulas in this module are the actual builders of the arithmetic terms
coding ZF formulas. This layer precedes the arithmetization of proof tapes. -/
namespace F1PA.Scheme
open LaverReflection
noncomputable section

local prefix:80 "∼" => negS
local infixr:40 " ⇒ " => impS

/-- X contains the shared theorems and any additional scheme.
The last two logical axioms use only substitution of x by itself and the
absence of free x in ∀x p. Tape certificates for the side conditions are
a separate arithmetic task. -/
inductive Hilbert (X : T → Prop) : T → Prop
  | given {p} : X p → Hilbert X p
  | K (p q) : Hilbert X (p ⇒ q ⇒ p)
  | S (p q r) : Hilbert X ((p ⇒ q ⇒ r) ⇒ (p ⇒ q) ⇒ (p ⇒ r))
  | C (p q) : Hilbert X ((∼q ⇒ ∼p) ⇒ (p ⇒ q))
  | self (x p) : Hilbert X (allS x p ⇒ p)
  | pull (x p q) : Hilbert X (allS x (allS x p ⇒ q) ⇒ (allS x p ⇒ allS x q))
  | mp {p q} : Hilbert X (p ⇒ q) → Hilbert X p → Hilbert X q
  | gen (x) {p} : Hilbert X p → Hilbert X (allS x p)

/-- Only propositional deduction is performed under local hypotheses. -/
inductive Der (X : T → Prop) (Γ : List T) : T → Prop
  | hyp {p} : p ∈ Γ → Der X Γ p
  | known {p} : Hilbert X p → Der X Γ p
  | mp {p q} : Der X Γ (p ⇒ q) → Der X Γ p → Der X Γ q

variable {X Y : T → Prop} {Γ : List T} {p q r : T}

namespace Der

theorem close (h : Der X [] p) : Hilbert X p := by
  induction h with
  | hyp h => exact False.elim (List.not_mem_nil h)
  | known h => exact h
  | mp _ _ a b => exact .mp a b

theorem top (p : T) (Γ : List T) : Der X (p::Γ) p := .hyp (.head _)
theorem add (h : Der X Γ p) (q : T) : Der X (q::Γ) p := by
  induction h with
  | hyp h => exact .hyp (.tail _ h)
  | known h => exact .known h
  | mp _ _ a b => exact .mp a b

theorem constant (h : Der X Γ p) (q : T) : Der X Γ (q ⇒ p) :=
  .mp (.known (.K p q)) h

theorem identity (p : T) : Der X Γ (p ⇒ p) :=
  .mp (.mp (.known (.S p (p ⇒ p) p)) (.known (.K p (p ⇒ p)))) (.known (.K p p))

theorem deduce (h : Der X (p::Γ) q) : Der X Γ (p ⇒ q) := by
  induction h with
  | hyp e =>
    rcases List.mem_cons.mp e with rfl | g
    · exact identity _
    · exact constant (.hyp g) _
  | known k => exact constant (.known k) _
  | mp _ _ a b => exact .mp (.mp (.known (.S _ _ _)) a) b

theorem chain (h : Der X Γ (p ⇒ q)) (g : Der X Γ (q ⇒ r)) : Der X Γ (p ⇒ r) :=
  deduce (.mp (g.add _) (.mp (h.add _) (top _ _)))

theorem weakenLeft (h : Der X Γ (p ⇒ q)) (a : T) :
    Der X Γ ((a ⇒ p) ⇒ (a ⇒ q)) :=
  .mp (.known (.S a p q)) (constant h a)

theorem explode (h : Der X Γ p) (g : Der X Γ (∼p)) (q : T) : Der X Γ q :=
  .mp (.mp (.known (.C p q)) (constant g (∼q))) h

theorem dn (p : T) : Der X Γ (∼∼p ⇒ p) := by
  apply deduce
  have h : Der X (∼∼p :: Γ) (∼∼p) := top _ _
  have t : Der X (∼p :: ∼∼p :: Γ) (∼p) := top _ _
  exact .mp (.mp (.known (.C _ _)) (deduce (explode t (h.add _) _))) h

theorem dnIntro (p : T) : Der X Γ (p ⇒ ∼∼p) :=
  .mp (.known (.C _ _)) (dn _)

theorem contra (h : Der X Γ (p ⇒ q)) : Der X Γ (∼q ⇒ ∼p) :=
  .mp (.known (.C _ _)) (chain (dn p) (chain h (dnIntro q)))

end Der

theorem contrapose (h : Hilbert X (p ⇒ q)) : Hilbert X (∼q ⇒ ∼p) :=
  Der.close (Der.contra (.known h))

theorem under_conjunction (h : Hilbert X (p ⇒ q)) (a : T) :
    Hilbert X (andS a p ⇒ andS a q) :=
  Der.close (Der.contra (Der.weakenLeft (Der.contra (.known h)) a))

theorem under_all (h : Hilbert X (p ⇒ q)) (x : T) :
    Hilbert X (allS x p ⇒ allS x q) :=
  .mp (.pull x p q) (.gen x (Der.close (Der.chain (.known (.self x p)) (.known h))))

theorem under_ex (h : Hilbert X (p ⇒ q)) (x : T) : Hilbert X (exS x p ⇒ exS x q) :=
  contrapose (under_all (contrapose h) x)

def sentence (k : Kind) (a : T) := exS (N 0) (andS a (extra k (N 0) (N 1)))
def uniform := allS (N 0) (extra .cone (N 0) (N 1) ⇒ extra .seg (N 0) (N 1))

/-- Exactly the replacement implication for each numeral test a. -/
theorem specialize (h : Hilbert X uniform) (a : T) :
    Hilbert X (sentence .cone a ⇒ sentence .seg a) :=
  under_ex (under_conjunction (.mp (.self (N 0) _) h) a) (N 0)

theorem translate (f : ∀ p, X p → Hilbert Y p) (h : Hilbert X p) : Hilbert Y p := by
  induction h with
  | given h => exact f _ h
  | K => exact .K _ _
  | S => exact .S _ _ _
  | C => exact .C _ _
  | self => exact .self _ _
  | pull => exact .pull _ _ _
  | mp _ _ a b => exact .mp a b
  | gen _ _ g => exact .gen _ g

def withScheme (X : T → Prop) (test : T → Prop) (k : Kind) (p : T) :=
  X p ∨ ∃ a, test a ∧ p = sentence k a

theorem replaceAll {test : T → Prop} (u : Hilbert X uniform)
    (h : Hilbert (withScheme X test .seg) p) : Hilbert (withScheme X test .cone) p := by
  have up : Hilbert (withScheme X test .cone) uniform :=
    translate (fun _ e => .given (.inl e)) u
  apply translate _ h
  rintro q (e|⟨a,t,rfl⟩)
  · exact .given (.inl e)
  · exact .mp (specialize up a) (.given (.inr ⟨a,t,rfl⟩))

end
end F1PA.Scheme
