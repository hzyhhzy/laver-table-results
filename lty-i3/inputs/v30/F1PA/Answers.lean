import F1PA.Addresses
/-! §13. Satisfaction of a command follows from the shape of the
announced answers and a conflict on a single sufficiently large trial. -/
namespace F1PA.Reading
open LTF.A.Model
open LTF.A.Model.Sequence
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
variable {M : Type} [Ops M]
variable {a b c d e f g h i j k l n m x y z q t u : M}

namespace Agenda
variable {A : Agenda M} {T : Trials M} [IsPA M]
variable (H : A.Feasible T) {X : Type}
abbrev chosen := (A.process T H).Selected

structure Query (cmd : M) (prem : X → M → Prop) where
  code : M
  bounded : ∀ x, ∃ n, ∀ a, prem x a → lt a n
  arithmetic : ∀ x, Definable (prem x)
  ready : ∃ i c, (A.process T H).Stage i c ∧ A.active code c
  answer : ∀ d, A.offer code d → bit d cmd ∨ ∃ x, ∀ a, prem x a → bit d a
  exclude : ∀ x, ∃ n, ∀ w, T.large w n → T.satisfies w cmd →
    (∀ a, prem x a → T.satisfies w a) → False

variable {H} {prem : X → M → Prop}

def Query.command (Q : Query H q prem) : Process.Command (A.process T H) q prem where
  request := Q.code
  bounded := Q.bounded
  definable_args := Q.arithmetic
  reached := Q.ready
  answer := by
    rintro c ⟨d,h,t⟩
    rcases Q.answer _ h with v|⟨x,p⟩
    · exact .inl (t _ v)
    exact .inr ⟨x,fun a s => t _ (p _ s)⟩
  conflict := by
    intro c o v x p
    obtain ⟨n,k⟩ := Q.exclude x
    obtain ⟨w,l,s⟩ := (show T.viable c from o) n
    exact k _ l (s _ v) (fun a r => s _ (p _ r))

theorem Query.iff (Q : Query H q prem) :
    chosen H q ↔ ¬∃ x, ∀ a, prem x a → chosen H a := Q.command.law

def Refusal (H : A.Feasible T) (k a : M) :=
  Query H k (fun (_ : Unit) z => z = a)

theorem Refusal.law (r : Refusal H k a) : chosen H k ↔ ¬chosen H a := by
  rw [r.iff]
  exact not_congr ⟨fun ⟨_,h⟩ => h _ rfl,fun h => ⟨(),by rintro _ rfl; exact h⟩⟩

def Both (H : A.Feasible T) (q a b : M) :=
  Query H q (fun (_ : Unit) z => z = a ∨ z = b)

theorem Both.law (r : Both H q a b) : chosen H q ↔ ¬(chosen H a ∧ chosen H b) := by
  rw [r.iff]
  apply not_congr
  constructor
  · rintro ⟨_,h⟩
    exact ⟨h _ (.inl rfl),h _ (.inr rfl)⟩
  exact fun h => ⟨(),by rintro _ (rfl|rfl); exact h.1; exact h.2⟩

def Bind (H : A.Feasible T) (q : M) (f : M → M) := Query H q (fun x z => z = f x)

theorem Bind.law {f : M → M} (r : Bind H q f) :
    chosen H q ↔ ¬∃ x, chosen H (f x) := by
  rw [r.iff]
  exact not_congr (exists_congr fun _ => ⟨fun h => h _ rfl,fun h => by rintro _ rfl; exact h⟩)

/-- A conflict need only be witnessed after some finite cost, which can
depend on the parameters. -/
def Clash (T : Trials M) (a b : M) :=
  ∃ n, ∀ w, T.large w n → T.satisfies w a → T.satisfies w b → False

theorem Clash.impossible (s : Clash T a b) (p : chosen H a) (q : chosen H b) : False := by
  obtain ⟨n,r⟩ := s
  obtain ⟨_,t,u,v⟩ := together₂ H p q n
  exact r _ t u v

theorem complement (p : Refusal H i a) (r : Refusal H j b)
    (yes : Clash T a b) (no : Clash T i j) : chosen H b ↔ ¬chosen H a := by
  refine ⟨fun h k => yes.impossible k h,fun h => ?_⟩
  exact Classical.byContradiction fun g => no.impossible (p.law.mpr h) (r.law.mpr g)

/-- The two reversals of (5) for the positive and negative conjunction.
Here pos, neg are the respective signs of the conjunction, kx and ky
reject the negative signs of its arguments. -/
theorem conj_signs {pos neg nx ny kx ky : M}
    (u : chosen H nx ↔ ¬chosen H x) (v : chosen H ny ↔ ¬chosen H y)
    (r : Both H q x y) (s : Refusal H pos q)
    (i : Refusal H kx nx) (j : Refusal H ky ny) (t : Both H neg kx ky) :
    (chosen H pos ↔ chosen H x ∧ chosen H y) ∧ (chosen H neg ↔ ¬chosen H pos) := by
  rw [s.law,r.law,t.law,i.law,j.law,u,v]
  simp

theorem ex_signs {pos neg : M} {f g k : M → M}
    (u : ∀ x, chosen H (g x) ↔ ¬chosen H (f x))
    (r : Bind H q f) (s : Refusal H pos q)
    (i : ∀ x, Refusal H (k x) (g x)) (t : Bind H neg k) :
    (chosen H pos ↔ ∃ x, chosen H (f x)) ∧ (chosen H neg ↔ ¬chosen H pos) := by
  have e : ∀ x, chosen H (k x) ↔ chosen H (f x) := by
    intro x
    rw [(i x).law,u,Classical.not_not]
  rw [s.law,r.law,t.law,exists_congr e]
  simp

end Agenda

end
end F1PA.Reading

