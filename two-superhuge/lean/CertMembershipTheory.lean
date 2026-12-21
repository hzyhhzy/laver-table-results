import CertMembership

/-! # ZFC and unboundedly many cofinal 2-huge cardinals in the function-free language

The pure formulas below follow Q5Bounds.Theory.WholenessProof,
with the function symbol removed from the signature.
-/
set_option autoImplicit false
namespace Q5Bounds.Membership
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open LaverWA0 Q5.Lower

abbrev Expr (B : SortContext memSig) := FirstOrder.Term memSig B [] ()
abbrev Form (B : SortContext memSig) := Formula memSig B []
private def newest {B} : Expr (()::B) := .bvar .here
private def weaken {B} (t : Expr B) : Expr (()::B) := t.weakenBound ()
private def mem {B} (x y : Expr B) : Form B := .rel () (.cons x (.cons y .nil))

private def onTuple {n B} (φ : HF.Formula n) (s : Fin n → Expr B) : Form B :=
  match φ with
  | .bot => .falsum
  | .eq i j => .equal (s i) (s j)
  | .mem i j => mem (s i) (s j)
  | .imp p q => .imp (onTuple p s) (onTuple q s)
  | .all p => .forallE () (onTuple p (Fin.cases newest (weaken ∘ s)))

def sentence (φ : HF.Formula 0) : Sentence memSig := onTuple φ Fin.elim0

open private LaverWA0.WholenessProof.ctx LaverWA0.WholenessProof.slot from Q5Bounds.Theory.WholenessProof

-- Only the list of unit sorts and the variables are shared.
abbrev ctx : Nat → SortContext memSig := LaverWA0.WholenessProof.ctx
private abbrev slot : (n : Nat) → Fin n → Variable (ctx n) () := LaverWA0.WholenessProof.slot
private abbrev params (n : Nat) (k : Fin n) : Expr (ctx n) := .bvar (slot n k)
def close : (n : Nat) → Form (ctx n) → Sentence memSig
  | 0, p => p
  | n+1, p => close n (.forallE () p)

/-- Full pure Separation and Collection; the candidate x, and then the
witness y in Collection, occupy the newest formula slots. -/
def separation {n} (φ : HF.Formula (n+1)) : Sentence memSig :=
  let a := weaken (weaken newest)
  let b := weaken newest
  let ρ := weaken ∘ weaken ∘ weaken ∘ params n
  close n (.forallE () (.existsE () (.forallE () (.iff (mem newest b)
    (.conj (mem newest a) (onTuple φ (Fin.cases newest ρ)))))))

def collection {n} (φ : HF.Formula (n+2)) : Sentence memSig :=
  let total := Formula.forallE () (.imp (mem newest (weaken newest))
    (.existsE () (onTuple φ (Fin.cases newest (Fin.cases (weaken newest) (weaken ∘ weaken ∘ weaken ∘ params n))))))
  let collected := Formula.existsE () (.forallE () (.imp (mem newest (weaken (weaken newest)))
    (.existsE () (.conj (mem newest (weaken (weaken newest))) (onTuple φ (Fin.cases newest
      (Fin.cases (weaken newest) (weaken ∘ weaken ∘ weaken ∘ weaken ∘ params n))))))))
  close n (.forallE () (.imp total collected))


/-- All nonlogical axioms, in the signature with no function symbols. -/
inductive Theory2 : Theory memSig where
  | core (a : PureZFCore.Axiom) : Theory2 (sentence (PureZFCore.sentence a))
  | sep {n} (p : HF.Formula (n+1)) : Theory2 (separation p)
  | collect {n} (p : HF.Formula (n+2)) : Theory2 (collection p)
  | choice : Theory2 (sentence LaverWA0.WholenessProof.choiceFormula)
  | cardinal : Theory2 (sentence Two.unbounded)

def statement (p : Matrix) : Sentence memSig :=
  sentence (SetArithmetic.sentence ArithmeticPath.canonical
    (.existsE Item1IntrinsicQuantified.N p))

open private LaverWA0.WholenessProof.onTuple LaverWA0.WholenessProof.close
  LaverWA0.WholenessProof.wk LaverWA0.WholenessProof.top LaverWA0.WholenessProof.params
  LaverWA0.WholenessProof.mem from Q5Bounds.Theory.WholenessProof

abbrev Old (B : SortContext memSig) := Term LaverWA0.WholenessProof.lang B [] ()

private theorem tuple {n} (p : HF.Formula n) {B : SortContext memSig}
    (x : Fin n → Expr B) (y : Fin n → Old B) (h : ∀ i, tm (x i) = y i) :
    lift (onTuple p x) = LaverWA0.WholenessProof.onTuple p y := by
  induction p generalizing B with
  | bot => rfl
  | eq i j => simp only [onTuple,LaverWA0.WholenessProof.onTuple,lift,h]
  | mem i j => simp only [onTuple,LaverWA0.WholenessProof.onTuple,mem,LaverWA0.WholenessProof.mem,lift,args,h]
  | imp _ _ i j =>
    simp only [onTuple,LaverWA0.WholenessProof.onTuple,lift,i x y h,j x y h]
  | all _ ih =>
    rw [onTuple,LaverWA0.WholenessProof.onTuple,lift]
    congr 1
    apply ih
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      simp only [Fin.cases_succ,Function.comp_apply,weaken,LaverWA0.WholenessProof.wk,tm_wk,h]

theorem sentence_lift (p : HF.Formula 0) :
    lift (sentence p) = LaverWA0.WholenessProof.pureSentence p :=
  tuple p _ _ (fun i => Fin.elim0 i)

theorem statement_lift (p : Matrix) :
    lift (statement p) = RawEndpoint.translation (.existsE Item1IntrinsicQuantified.N p) :=
  sentence_lift _

private theorem close_lift (n : Nat) (p : Form (ctx n)) :
    lift (close n p) = LaverWA0.WholenessProof.close n (lift p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [close,LaverWA0.WholenessProof.close,ih]
    rfl

theorem sep_lift {n} (p : HF.Formula (n+1)) :
    lift (separation p) = LaverWA0.WholenessProof.separation p := by
  unfold separation LaverWA0.WholenessProof.separation
  rw [close_lift]
  simp only [lift]
  congr 6
  apply tuple
  intro i
  cases i using Fin.cases <;> rfl

theorem collect_lift {n} (p : HF.Formula (n+2)) :
    lift (collection p) = LaverWA0.WholenessProof.collection p := by
  unfold collection LaverWA0.WholenessProof.collection
  rw [close_lift]
  simp only [lift]
  congr 3
  · congr 3
    apply tuple
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => cases i using Fin.cases <;> rfl
  · congr 5
    apply tuple
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => cases i using Fin.cases <;> rfl

theorem include_axiom (s) (a : Theory2 s) : ZFCsuperTwo (lift s) := by
  cases a with
  | core k =>
    rw [sentence_lift]
    exact Or.inl (Or.inl (.core k))
  | sep p =>
    rw [sep_lift]
    exact Or.inl (Or.inl (.sep p))
  | collect p =>
    rw [collect_lift]
    exact Or.inl (Or.inl (.collect p))
  | choice => exact Or.inl (Or.inr (sentence_lift _))
  | cardinal => exact Or.inr (sentence_lift _)

/-- The axiom set in the working language is exactly the image. -/
theorem theory_image (s : Sentence LaverWA0.WholenessProof.lang) :
    ZFCsuperTwo s ↔ ∃ t, Theory2 t ∧ lift t = s := by
  constructor
  · rintro ((z|rfl)|rfl)
    · cases z with
      | core k => exact ⟨_,.core k,sentence_lift _⟩
      | sep p => exact ⟨_,.sep p,sep_lift p⟩
      | collect p => exact ⟨_,.collect p,collect_lift p⟩
    · exact ⟨_,.choice,sentence_lift _⟩
    · exact ⟨_,.cardinal,sentence_lift _⟩
  · rintro ⟨t,h,rfl⟩
    exact include_axiom _ h

#print axioms theory_image
#print axioms statement_lift
end Q5Bounds.Membership
