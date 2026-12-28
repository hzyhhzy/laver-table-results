import F1PA.ZFFormation

/-! Hilbert proof operations whose outputs are genuine arithmetic tapes.
Formulas are paired with actual well-formedness certificates, not atoms
of a free algebra. -/
namespace F1PA.ZF
open LTF.A.Model
open LTF.B.FromTape.Source
noncomputable section
variable {M : Type} [Ops M] [IsPA M] {k : Kind}

structure Formula (M : Type) [Ops M] (k : Kind) where
  code : M
  wf : Formed k code

namespace Formula
def neg (p : Formula M k) : Formula M k := ⟨negS p.code,p.wf.neg⟩
def imp (p q : Formula M k) : Formula M k := ⟨impS p.code q.code,p.wf.imp q.wf⟩
def all (x : M) (p : Formula M k) : Formula M k := ⟨allS x p.code,p.wf.all x⟩
local prefix:80 "∼" => Formula.neg
local infixr:40 " ⇒ " => Formula.imp
def conj (p q : Formula M k) := ∼(p ⇒ ∼q)
def ex (x : M) (p : Formula M k) := ∼(all x (∼p))

def Pr (p : Formula M k) := TheoremOf k p.code
variable {p q r : Formula M k}

theorem logic (p : Formula M k) (d : Logical (refs (Sequence.Prov (step k))) p.code) :
    Pr p := proof_in ⟨p.wf,.inl d⟩

theorem K (p q : Formula M k) : Pr (p ⇒ q ⇒ p) :=
  logic _ (.inl ⟨_,_,rfl⟩)

theorem dist (p q r : Formula M k) : Pr ((p ⇒ q ⇒ r) ⇒ (p ⇒ q) ⇒ (p ⇒ r)) :=
  logic _ (.inr (.inl ⟨_,_,_,rfl⟩))

theorem classic (p q : Formula M k) : Pr ((∼q ⇒ ∼p) ⇒ (p ⇒ q)) :=
  logic _ (.inr (.inr (.inl ⟨_,_,rfl⟩)))

theorem univ (p : Formula M k) (x : M) : Pr (all x p ⇒ p) :=
  logic _ (.inr (.inr (.inr (.inr (.inr
    ⟨p.code,x,x,p.code,p.wf.self x,.inl rfl⟩)))))

theorem pull (p q : Formula M k) (x : M) :
    Pr (all x (all x p ⇒ q) ⇒ (all x p ⇒ all x q)) :=
  logic _ (.inr (.inr (.inr (.inl ⟨x,_,_,bound _ x p.code,rfl⟩))))

theorem MP (a : Pr (p ⇒ q)) (b : Pr p) : Pr q :=
  proof_in ⟨q.wf,.inr (.inr (.inr (.inl ⟨p.code,b,a⟩)))⟩

theorem generalize (x : M) (d : Pr p) : Pr (all x p) :=
  proof_in ⟨(all x p).wf,.inr (.inr (.inr (.inr ⟨x,p.code,d,rfl⟩)))⟩

inductive Local (Γ : List (Formula M k)) : Formula M k → Prop
  | hyp {p : Formula M k} : p ∈ Γ → Local Γ p
  | known {p : Formula M k} : Pr p → Local Γ p
  | mp {p q : Formula M k} : Local Γ (p ⇒ q) → Local Γ p → Local Γ q

namespace Local
variable {Γ : List (Formula M k)}

theorem close (d : Local [] p) : Pr p := by
  induction d with
  | hyp h => exact (List.not_mem_nil h).elim
  | known a => exact a
  | mp _ _ a b => exact MP a b

theorem add (d : Local Γ p) (q : Formula M k) : Local (q::Γ) p := by
  induction d with
  | hyp h => exact .hyp (.tail _ h)
  | known h => exact .known h
  | mp _ _ a b => exact .mp a b

theorem const (d : Local Γ p) (q : Formula M k) : Local Γ (q ⇒ p) :=
  .mp (.known (K p q)) d

theorem ident (p : Formula M k) : Local Γ (p ⇒ p) :=
  .mp (.mp (.known (dist p (p ⇒ p) p)) (.known (K p (p ⇒ p)))) (.known (K p p))

theorem discharge (d : Local (p::Γ) q) : Local Γ (p ⇒ q) := by
  induction d with
  | hyp e =>
    rcases List.mem_cons.mp e with rfl|w
    · exact ident _
    · exact const (.hyp w) _
  | known x => exact const (.known x) _
  | mp _ _ a b => exact .mp (.mp (.known (dist _ _ _)) a) b

theorem chain (d : Local Γ (p ⇒ q)) (e : Local Γ (q ⇒ r)) : Local Γ (p ⇒ r) :=
  discharge (.mp (e.add _) (.mp (d.add _) (.hyp (.head _))))

theorem explode (d : Local Γ p) (e : Local Γ (∼p)) (q : Formula M k) : Local Γ q :=
  .mp (.mp (.known (classic p q)) (const e (∼q))) d

theorem dn (p : Formula M k) : Local Γ (∼∼p ⇒ p) := by
  apply discharge
  have d : Local (∼∼p :: Γ) (∼∼p) := .hyp (.head _)
  have e : Local (∼p :: ∼∼p :: Γ) (∼p) := .hyp (.head _)
  exact .mp (.mp (.known (classic _ _)) (discharge (explode e (d.add _) _))) d

theorem dni (p : Formula M k) : Local Γ (p ⇒ ∼∼p) :=
  .mp (.known (classic _ _)) (dn _)

theorem contra (d : Local Γ (p ⇒ q)) : Local Γ (∼q ⇒ ∼p) :=
  .mp (.known (classic _ _)) (chain (dn p) (chain d (dni q)))

end Local

theorem contra (d : Pr (p ⇒ q)) : Pr (∼q ⇒ ∼p) :=
  Local.close (Local.contra (.known d))

theorem under_conj (d : Pr (p ⇒ q)) (a : Formula M k) : Pr (conj a p ⇒ conj a q) :=
  contra (MP (dist a (∼q) (∼p)) (MP (K _ a) (contra d)))

theorem under_all (d : Pr (p ⇒ q)) (x : M) : Pr (all x p ⇒ all x q) :=
  MP (pull p q x) (generalize x (Local.close (Local.chain (.known (univ p x)) (.known d))))

theorem under_ex (d : Pr (p ⇒ q)) (x : M) : Pr (ex x p ⇒ ex x q) :=
  contra (under_all (contra d) x)

end Formula

/-- This is a single open ZF formula with a free set name 0. Its
universal closure is interderivable using generalization and self-substitution. -/
def uniform : M := impS (body .cone) (body .seg)

theorem specialize {a : M} (proof : TheoremOf .cone (uniform (M:=M)))
    (wf : Formed .cone a) :
    TheoremOf .cone (impS (sentence .cone a) (sentence .seg a)) := by
  obtain ⟨c,s⟩ := of_imp (typed proof)
  let p : Formula M .cone := ⟨body .cone,c⟩
  let q : Formula M .cone := ⟨body .seg,s⟩
  let t : Formula M .cone := ⟨a,wf⟩
  exact Formula.under_ex (Formula.under_conj (p:=p) (q:=q) proof t) (num 0)

end
end F1PA.ZF
