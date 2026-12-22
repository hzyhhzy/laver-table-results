import CertMembership

/-! # A cost-preserving translation for the pure Hilbert calculus -/
set_option autoImplicit false
namespace Q5Bounds.Membership
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open LaverWA0 WholenessProof Q5.Lower
variable {B F G : SortContext memSig}

def sizeT : {s : memSig.SortSymbol} → Term memSig B F s → Nat
  | _, .bvar v | _, .fvar v => v.index + 2
  | _, .app f _ => nomatch f

def sizeA : {s : List memSig.SortSymbol} → Arguments memSig B F s → Nat
  | _, .nil => 0
  | _, .cons t a => sizeT t + sizeA a

def sizeF : {B F : SortContext memSig} → Formula memSig B F → Nat
  | _, _, .truth | _, _, .falsum => 1
  | _, _, .rel _ a => sizeA a + 1
  | _, _, .equal t u => sizeT t + sizeT u + 1
  | _, _, .neg p | _, _, .forallE _ p | _, _, .existsE _ p => sizeF p + 1
  | _, _, .conj p q | _, _, .disj p q | _, _, .imp p q | _, _, .iff p q =>
    sizeF p + sizeF q + 1

def sizeS {G : SortContext memSig} :
    {F : SortContext memSig} → VariableSubstitution memSig F [] G → Nat
  | [], _ => 0
  | _ :: _, θ => sizeT (θ .here) + 1 + sizeS (fun v => θ (.there v))

def sizeAx {p : OpenFormula memSig F} : HilbertBaseAxiom memSig p → Nat
  | .forall_specialization _ _ t | .exists_introduction _ _ t => sizeT t
  | .equality_substitution _ _ _ body => sizeF body
  | _ => 0

def cost {T : Theory memSig} {F : SortContext memSig} {p : OpenFormula memSig F}
    (d : HilbertDerivation T F p) : Nat :=
  F.length + sizeF p + 1 +
    match d with
    | .logical_axiom a => sizeAx a
    | .theory_axiom _ => 0
    | .modus_ponens a b => cost a + cost b
    | .forall_generalization a | .free_strengthening a => cost a
    | .free_substitution θ a => sizeS θ + cost a

theorem sameT {s : memSig.SortSymbol} (t : Term memSig B F s) : termSize (tm t) = sizeT t := by
  match t with
  | .bvar _ => rfl
  | .fvar _ => rfl
  | .app u _ => nomatch u

theorem sameA {S : List memSig.SortSymbol} (a : Arguments memSig B F S) :
    argsSize (args a) = sizeA a := by
  induction S with
  | nil => cases a; rfl
  | cons _ _ ih => cases a; simp only [argsSize,args,sizeA,sameT,ih]

theorem sameF (p : Formula memSig B F) : formulaSize (lift p) = sizeF p := by
  induction p <;> simp only [lift,formulaSize,sizeF,sameA,sameT, *]

theorem sameS (θ : VariableSubstitution memSig F [] G) :
    substitutionSize (subst θ) = sizeS θ := by
  induction F with
  | nil => rfl
  | cons _ _ ih =>
    rw [substitutionSize,sizeS]
    exact congrArg₂ Nat.add (congrArg (· + 1) (sameT _)) (ih (fun v => θ (.there v)))

theorem logical {p : OpenFormula memSig F} (a : HilbertBaseAxiom memSig p) :
    ∃ b : HilbertBaseAxiom lang (lift p), annotationSize b = sizeAx a := by
  cases a with
  | implication_distribution p q r =>
    exact ⟨.implication_distribution (lift p) (lift q) (lift r),rfl⟩
  | self_implication p =>
    exact ⟨.self_implication (lift p),rfl⟩
  | weakening p q =>
    exact ⟨.weakening (lift p) (lift q),rfl⟩
  | contradiction p q =>
    exact ⟨.contradiction (lift p) (lift q),rfl⟩
  | classical p =>
    exact ⟨.classical (lift p),rfl⟩
  | explosion p q =>
    exact ⟨.explosion (lift p) (lift q),rfl⟩
  | case_analysis p q =>
    exact ⟨.case_analysis (lift p) (lift q),rfl⟩
  | truth_intro =>
    exact ⟨.truth_intro,rfl⟩
  | falsum_elimination p =>
    exact ⟨.falsum_elimination (lift p),rfl⟩
  | negation_intro p =>
    exact ⟨.negation_intro (lift p),rfl⟩
  | negation_elimination p =>
    exact ⟨.negation_elimination (lift p),rfl⟩
  | conjunction_intro p q =>
    exact ⟨.conjunction_intro (lift p) (lift q),rfl⟩
  | conjunction_elim_left p q =>
    exact ⟨.conjunction_elim_left (lift p) (lift q),rfl⟩
  | conjunction_elim_right p q =>
    exact ⟨.conjunction_elim_right (lift p) (lift q),rfl⟩
  | disjunction_intro_left p q =>
    exact ⟨.disjunction_intro_left (lift p) (lift q),rfl⟩
  | disjunction_intro_right p q =>
    exact ⟨.disjunction_intro_right (lift p) (lift q),rfl⟩
  | disjunction_elimination p q r =>
    exact ⟨.disjunction_elimination (lift p) (lift q) (lift r),rfl⟩
  | biconditional_intro p q =>
    exact ⟨.biconditional_intro (lift p) (lift q),rfl⟩
  | biconditional_elim_left p q =>
    exact ⟨.biconditional_elim_left (lift p) (lift q),rfl⟩
  | biconditional_elim_right p q =>
    exact ⟨.biconditional_elim_right (lift p) (lift q),rfl⟩
  | forall_specialization s p t =>
    simp only [lift]
    rw [top t p]
    exact ⟨.forall_specialization (σ:=lang) s (lift p) (tm t),sameT t⟩
  | forall_distribution s p q =>
    simp only [lift]
    rw [all_top (.imp p q),all_top p,all_top q]
    exact ⟨.forall_distribution (σ:=lang) s (lift p) (lift q),rfl⟩
  | vacuous_forall s p =>
    simp only [lift]
    rw [all_top (p.weakenFree s),wk p s]
    exact ⟨.vacuous_forall (σ:=lang) s (lift p),rfl⟩
  | exists_introduction s p t =>
    simp only [lift]
    rw [top t p]
    exact ⟨.exists_introduction (σ:=lang) s (lift p) (tm t),sameT t⟩
  | exists_elimination s p q =>
    simp only [lift]
    rw [all_top (.imp p (q.weakenFree s)),ex_top p,lift,wk q s]
    exact ⟨.exists_elimination (σ:=lang) s (lift p) (lift q),rfl⟩
  | equality_substitution s l r p =>
    simp only [lift]
    rw [top l p,top r p]
    exact ⟨.equality_substitution (σ:=lang) s (tm l) (tm r) (lift p),sameF p⟩
  | equality_reflexivity t => exact ⟨.equality_reflexivity (tm t),rfl⟩

theorem preserve {S : Theory memSig} {T : Theory lang}
    (inc : ∀ p, S p → T (lift p))
    {p : OpenFormula memSig F} (d : HilbertDerivation S F p) :
    ∃ r : HilbertDerivation T F (lift p), proofSize r = cost d := by
  induction d with
  | logical_axiom a =>
    obtain ⟨b,h⟩ := logical a
    refine ⟨.logical_axiom b,?_⟩
    rw [cost,proofSize,sameF,h]
  | theory_axiom a =>
    rw [closed]
    refine ⟨.theory_axiom (inc _ a),?_⟩
    rw [cost,proofSize,←closed,sameF]
  | modus_ponens _ _ ip iq =>
    obtain ⟨u,h⟩ := ip
    rw [lift] at iq
    obtain ⟨v,e⟩ := iq
    refine ⟨.modus_ponens u v,?_⟩
    rw [cost,proofSize,sameF,h,e]
  | forall_generalization _ ih =>
    obtain ⟨u,h⟩ := ih
    rw [all_top]
    refine ⟨.forall_generalization u,?_⟩
    rw [cost,proofSize,←all_top,sameF,h]
  | free_strengthening _ ih =>
    rw [wk] at ih
    obtain ⟨u,h⟩ := ih
    refine ⟨.free_strengthening u,?_⟩
    rw [cost,proofSize,sameF,h]
  | free_substitution θ _ ih =>
    obtain ⟨u,h⟩ := ih
    rw [free_sub]
    refine ⟨.free_substitution (subst θ) u,?_⟩
    rw [cost,proofSize,←free_sub,sameF,sameS,h]

#print axioms preserve
end Q5Bounds.Membership
