import CertMembershipCost
import CertMembershipTheory
import CertShared

/-! # Hilbert proofs and line proofs in the pure membership language -/
set_option autoImplicit false
namespace Q5Bounds.Membership
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open LaverWA0 Q5.Lower

abbrev Proof (p : Matrix) := HilbertDerivation Theory3 [] (statement p)

theorem tree {p : Matrix} (d : Proof p) :
    ∃ r : Request ZFCthreeHuge p, proofSize r = cost d := by
  have a := preserve include_axiom d
  rw [statement_lift] at a
  exact a

structure Line where
  ctx : SortContext memSig
  formula : OpenFormula memSig ctx

def Line.cost (x : Line) := x.ctx.length + sizeF x.formula + 1

inductive Step (T : Theory memSig) (seen : List Line) : Line → Nat → Prop
  | logic {F p} (a : HilbertBaseAxiom memSig (free:=F) p) :
      Step T seen ⟨F,p⟩ (sizeAx a)
  | theory {F : SortContext memSig} {p : Sentence memSig} (a : T p) :
      Step T seen ⟨F,Formula.fromSentence p⟩ 0
  | mp {F : SortContext memSig} {p q : OpenFormula memSig F} :
      ⟨F,p⟩ ∈ seen → ⟨F,.imp p q⟩ ∈ seen → Step T seen ⟨F,q⟩ 0
  | generalize {F s} {p : OpenFormula memSig (s :: F)} :
      ⟨s :: F,p⟩ ∈ seen → Step T seen ⟨F,p.forallFreeTop s⟩ 0
  | strengthen {F s} {p : OpenFormula memSig F} :
      ⟨s :: F,p.weakenFree s⟩ ∈ seen → Step T seen ⟨F,p⟩ 0
  | subst {F G : SortContext memSig} (r : VariableSubstitution memSig F [] G)
      {p : OpenFormula memSig F} :
      ⟨F,p⟩ ∈ seen → Step T seen ⟨G,p.substituteFree r⟩ (sizeS r)

inductive Valid (T : Theory memSig) : List Line → Nat → Prop
  | nil : Valid T [] 0
  | add {xs n x a} :
      Valid T xs n → Step T xs x a → Valid T (x :: xs) (n + (x.cost + a))

def Written (p : Matrix) (k : Nat) :=
  ∃ xs, Valid Theory3 xs k ∧ ⟨[],statement p⟩ ∈ xs

def line (x : Line) : Shared.Line := ⟨x.ctx,lift x.formula⟩

variable {xs : List Line} {x : Line} {k : Nat}

private theorem mem_map {F : SortContext memSig} {p : OpenFormula memSig F}
    (h : (⟨F,p⟩ : Line) ∈ xs) : (⟨F,lift p⟩ : Shared.Line) ∈ xs.map line :=
  List.mem_map.mpr ⟨_,h,rfl⟩

theorem step (h : Step Theory3 xs x k) :
    Shared.Step ZFCthreeHuge (xs.map line) (line x) k := by
  cases h with
  | logic a =>
    obtain ⟨b,eq⟩ := logical a
    rw [←eq]
    exact .logic b
  | theory a =>
    simp only [line,closed]
    exact .theory (include_axiom _ a)
  | mp p q => exact .mp (mem_map p) (mem_map q)
  | generalize p =>
    simp only [line]
    rw [all_top]
    exact .generalize (mem_map p)
  | strengthen p =>
    have h := mem_map p
    rw [wk] at h
    exact .strengthen h
  | subst θ p =>
    simp only [line]
    rw [free_sub,←sameS]
    exact .subst (subst θ) (mem_map p)

theorem valid (h : Valid Theory3 xs k) : Shared.Valid ZFCthreeHuge (xs.map line) k := by
  induction h with
  | nil => exact .nil
  | @add _ _ x _ _ h ih =>
    have q : (line x).cost = x.cost := by simp only [line,Shared.Line.cost,Line.cost,sameF]
    rw [List.map_cons,←q]
    exact .add ih (step h)

theorem written {p : Matrix} (h : Written p k) : Shared.Proved ZFCthreeHuge p k := by
  obtain ⟨xs,v,i⟩ := h
  have z := mem_map i
  rw [statement_lift] at z
  exact ⟨_,valid v,z⟩

#print axioms tree
#print axioms written
end Q5Bounds.Membership
