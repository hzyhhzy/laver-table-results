import Hub.CodeCheckSuccessor
import Hub.CodeAddSeedBase
import Hub.CodeUnionAgreement
import Hub.CodeUnionQuotient
import Hub.CodeSetExtractInput
import Hub.CodeComposeCut
import Hub.CodeRecognizePacket
import Hub.CodeNumericCheck
import Q5Bounds.Q5.Lower.Frontend.CodeTermArithmetic

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSearchProject
section


/-! # Projecting a term graph from an existential body

The same short deduction works before and after forcing. Even if the
second subterm has a very long graph, its numerical type is unnecessary
when projecting the first one. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open MatrixEval (Arg)
open CodeInduction
open GraphKit (depth depth_rename depth_and depth_ex)
open SetArithmetic (Slots rename two three)
open Q5Bounds.Theory
open private LaverWA0.SetArithmetic.Slots.up from Q5Bounds.Theory.Arithmetic
open private Line.rename_comp Line.rename_and Line.rename_ex from Hub.ClassCost
variable {n m r : Nat} {Γ : List (HF.Formula n)} {w : Force.Site n}
    {B : SortContext sig} {a b : HF.Formula r}

open Force hiding B
open private Line.rename_number from Hub.ClassCost
attribute [local irreducible] Force.tr
namespace Project

abbrev rank : Nat := 4*(T+32)
abbrev Reads (a b : HF.Formula r) : Prop := Deriv [a] b rank 72

private theorem room (h : depth a ≤ T) : price a + 64 ≤ rank := by
  unfold price rank
  omega

theorem left (h : depth (andF a b) ≤ T) : Reads (andF a b) a := by
  have u : Deriv [andF a b] (andF a b) rank 0 :=
    (Deriv.hyp List.mem_cons_self).enlarge (Nat.zero_le _) le_rfl
  exact (u.left (by have := room h; omega)).enlarge le_rfl (by decide)

theorem right {c : HF.Formula r} (h : depth (andF a (andF b c)) ≤ T) :
    Reads (andF a (andF b c)) b := by
  let t := andF a (andF b c)
  have u : Deriv [t] t rank 0 := (Deriv.hyp List.mem_cons_self).enlarge (Nat.zero_le _) le_rfl
  have h' : depth (andF b c) ≤ T := by rw [depth_and] at h; omega
  have v := u.right (by have := room h; omega)
  exact (v.left (by have := room h'; omega)).enlarge le_rfl (by decide)

theorem outer {q : HF.Formula (r+1)}
    (h : depth (ex (andF (rename Fin.succ a) q)) ≤ T) :
    Reads (ex (andF (rename Fin.succ a) q)) a := by
  let u := andF (rename Fin.succ a) q
  have l : depth u ≤ T := by rw [depth_ex] at h; unfold u; omega
  have z : depth a ≤ T := by unfold u at l; rw [depth_and,depth_rename] at l; omega
  have a₀ : Deriv [ex u] (ex u) rank 0 :=
    (Deriv.hyp List.mem_cons_self).enlarge (Nat.zero_le _) le_rfl
  have a₁ : Deriv (u :: [ex u].map (rename Fin.succ)) u rank 0 :=
    (Deriv.hyp List.mem_cons_self).enlarge (Nat.zero_le _) le_rfl
  exact Deriv.exE (q:=a) a₀ (a₁.left (by have := room l; unfold u at *; omega)) (room h) (room z)

variable {p : Fin n} {σ : Fin r → Fin n}

theorem ground (u : Reads a b) (t : Pf Γ (rename σ a) T) :
    Pf Γ (rename σ b) (T+75) := by
  have body : Deriv (rename σ a :: Γ) (rename σ b) rank 72 := by
    apply (u.subst σ).weaken
    intro v hv
    simp only [List.map_cons,List.map_nil,List.mem_singleton] at hv
    subst v
    exact List.mem_cons_self
  have v := body.enlarge (show rank ≤ K by decide) le_rfl
  exact pad (v.inlineProof t) (by omega)

theorem forced (L : Laws Γ w) (u : Reads a b) (h : depth a ≤ T)
    (v : Pf Γ (Force.valid w p) T) (l : ∀ i, Pf Γ (named w (σ i)) T)
    (t : Pf Γ (tr w p σ a) T) : Pf Γ (tr w p σ b) (83*T) := by
  have small : ∀ x ∈ [a], depth x ≤ T+32 := by
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    omega
  have facts : ∀ x ∈ [a], Pf Γ (tr w p σ x) (82*T) := by
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact pad t (by decide)
  exact pad (forceFromBound (cap:=T+32) (base:=82*T) (by decide) (by decide)
    (persistBound (by decide) (by decide)) (dneBound (by decide) (by decide))
    u le_rfl small L v l facts le_rfl) (by decide)

end Project
end Q5Bounds.Frontend.SetProof.Search.Reflection
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSearchProject

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSearchTyped
section


/-! # Numerical values of the three hidden witnesses in term comparisons

It is enough to show that a single term graph has a numerical output
in each interpretation. The projection is cut in after acquiring a
witness, so typing a long term can use the graph as a hypothesis. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open MatrixEval (Arg)
open CodeInduction
open GraphKit (depth depth_rename depth_and depth_ex)
open SetArithmetic (Slots rename two three)
open Q5Bounds.Theory
open private LaverWA0.SetArithmetic.Slots.up from Q5Bounds.Theory.Arithmetic
open private Line.rename_comp Line.rename_and Line.rename_ex from Hub.ClassCost
variable {n m r : Nat} {Γ : List (HF.Formula n)} {w : Force.Site n}
    {B : SortContext sig} {a b : HF.Formula r}

open Force hiding B
attribute [local irreducible] Force.tr

/-- The additional slot can be any set or any live name. Only the
    other slots need to be interpreted by numbers and their checks. -/
def TypedValue (Γ : List (HF.Formula n)) (w : Site n) (u : HF.Formula (r+1)) : Prop :=
  depth u ≤ T →
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
  ∀ {σ τ : Fin r → Fin m}, Args Δ (w.map f) σ τ →
  (∀ x, Pf Δ (rename (Fin.cases x σ) u) T → Pf Δ (number x) (120*T)) ∧
  (∀ p x, Pf Δ (Force.valid (w.map f) p) T → Pf Δ (named (w.map f) x) T →
    Pf Δ (tr (w.map f) p (Fin.cases x τ) u) T →
    Pf Δ (tr (w.map f) p (Fin.cases x τ) (number 0)) (120*T))

def TypedTerms (Γ : List (HF.Formula n)) (w : Site n) : Prop :=
  ∀ {B : SortContext sig} {r : Nat} (s : Slots B [] r) (a : Arg B),
    TypedValue Γ w (valueAt s.up 0 a)

private theorem finish {P Q : HF.Formula n} {d : Nat} (p : Pf Γ P d)
    (h : d ≤ 120*T) (x : depth P ≤ 2^248) (y : depth Q ≤ 2^248)
    (q : Pf (P :: Γ) Q (120*T)) : Pf Γ Q (2^251) :=
  pad (ap (introPf q x y) p) (by unfold T at *; omega)

theorem TypedValue.project {u v : HF.Formula (r+1)} (L : Laws Γ w)
    (h : TypedValue Γ w u) (z : depth v ≤ T → depth u ≤ T ∧ Project.Reads v u) :
    Out Γ w v := by
  intro small m Δ f i σ τ j
  obtain ⟨hu,proof⟩ := z small
  constructor
  · intro x t
    let p := rename (Fin.cases x σ) u
    have e := addContext Δ p
    have body := (h hu (comp i e) (j.map e)).1 x (get List.mem_cons_self)
    exact finish (Project.ground proof t) (by decide)
      (lowRename _ hu) (of_decide_eq_true rfl) body
  · intro p x vp live t
    let q := tr (w.map f) p (Fin.cases x τ) u
    have e := addContext Δ q
    have body := (h hu (comp i e) (j.map e)).2 p x (carryValid e vp)
      (carry e live) (get List.mem_cons_self)
    have names : ∀ l, Pf Δ (named (w.map f) (Fin.cases x τ l)) T := Fin.cases live j.live
    exact finish (Project.forced (L.map i) proof small vp names t) (by decide)
      (lowTr _ _ _ hu) (lowTr _ _ _ (of_decide_eq_true rfl)) body

theorem TypedTerms.outputs (L : Laws Γ w) (t : TypedTerms Γ w) : Outputs Γ w where
  left s a Q := (t s a).project L fun h =>
    ⟨by rw [depth_and] at h; omega, Project.left h⟩
  right s a P Q := (t s a).project L fun h =>
    ⟨by rw [depth_and,depth_and] at h; omega, Project.right h⟩
  outer s a Q := by
    rw [earlierValue]
    exact (t s a).project L fun h =>
      ⟨by rw [depth_ex,depth_and,depth_rename] at h; omega, Project.outer h⟩

theorem TypedTerms.equations (t : TypedTerms Γ w) (site : SiteRules Γ w)
    (ord : Force.Preorder Γ w) (tests : SymbolTests Γ w) : Equations Γ w :=
  equationsOfSymbols site ord (t.outputs site.laws) tests

end Q5Bounds.Frontend.SetProof.Search.Reflection
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSearchTyped

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSetupFacts
section












/-! # Set constructions and inductions paid for at the verifier input -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0
variable {Ω : List (HF.Formula 1)}

def checkTheory (Ω : List (HF.Formula 1)) :=
  withNumbers (Decide.CheckUnique.augment (withCheckSeparation Ω))

theorem Background.checks (h : Background Ω) : Background (checkTheory Ω) :=
  (Decide.CheckUnique.insert h.withCheckSeparation).withNumbers

def orderTheory (Ω : List (HF.Formula 1)) :=
  Order.Compose.augment (closedAtInput Order.Compose.intersection ::
    withFilter (closedAtInput Decide.Numericity.ax :: checkTheory Ω))

theorem Background.order (h : Background Ω) : Background (orderTheory Ω) :=
  Order.Compose.augmentBackground (RawMeet.addIntersection (Decide.Numericity.insert h.checks).withFilter)

def setupTheory (Ω : List (HF.Formula 1)) := verifierTheory (orderTheory Ω)

theorem Background.setup (h : Background Ω) : Background (setupTheory Ω) := h.order.verifier

theorem orderKept {p : HF.Formula 1} (h : p ∈ orderTheory Ω) : p ∈ setupTheory Ω :=
  inputKept (.tail _ (.tail _ (.tail _ (.tail _ h))))

theorem orderInputs (Ω : List (HF.Formula 1)) : Order.Compose.Inputs (setupTheory Ω) :=
  ⟨inputEquality _, orderKept (.tail _ (.tail _ List.mem_cons_self)),
    orderKept (.tail _ List.mem_cons_self), orderKept List.mem_cons_self⟩

theorem unionAtInput (Ω : List (HF.Formula 1)) :
    closedAtInput (PureZFCore.sentence .union) ∈ setupTheory Ω :=
  orderKept (.tail _ (.tail _ (.tail _ (filterUnion _))))

theorem inductionKept {p : HF.Formula 1} (h : p ∈ closedAtInput Decide.Numericity.ax :: checkTheory Ω) :
    p ∈ setupTheory Ω :=
  orderKept (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ h)))))

theorem setupKept {p : HF.Formula 1} (h : p ∈ Ω) : p ∈ setupTheory Ω :=
  inductionKept (.tail _ (numbersKept (.tail _ (.tail _ (checkSeparationKept h)))))

open Atoms.Equation in
theorem graphInputs (i : Instances Ω) :
    GraphInputs (setupTheory Ω) :=
  ⟨⟨setupKept i.inner,setupKept i.middle,setupKept i.outer⟩,unionAtInput Ω,
    orderKept (.tail _ (.tail _ (.tail _ (filterInput _))))⟩

theorem setupOrder (Ω : List (HF.Formula 1)) : Order.StepComposition (setupTheory Ω) :=
  Order.Compose.derive (orderInputs Ω)

/-- The decision procedure can use this site before its own proof is installed. -/
theorem setupSite (i : Atoms.Equation.Instances Ω) :
    SiteInfo (setupTheory Ω) :=
  (graphInputs i).site (setupOrder Ω) (Foundation.Chain.allInputs _)
    (inputKept (.tail _ (.tail _ (.tail _ List.mem_cons_self))))

open CodeInduction
open Force (Pf progressSite)

open Decide Decide.Numericity

private theorem setupClosed (Ω : List (HF.Formula 1)) :
    Atoms.Equation.Closed (atSite (setupTheory Ω)) (setupTheory Ω) :=
  fun _ h => .tail _ (Order.Compose.source (k:=11) h)

open Atoms.Equation Decide.NumberCases in
private theorem setupSeparate (Ω : List (HF.Formula 1)) :
    Separate (atSite (setupTheory Ω)) := by
  have hs : closedAtInput NumberSetup.separation ∈ setupTheory Ω :=
    inductionKept (.tail _ (numberSeparation _))
  intro m Δ f i X s
  exact fiveAt (p:=VonNeumannArithmetic.ex (cutSet (1 : Fin 6) 2 0))
    ((setupClosed Ω).map i) hs (by decide +kernel) X s s s s

theorem setupSeparation (Ω : List (HF.Formula 1)) :
    CheckSeparation.Inputs (setupTheory Ω) :=
  (checkSeparationInputs Ω).lift fun h =>
    inductionKept (.tail _ (numbersKept (.tail _ (.tail _ h))))

theorem setupExt (Ω : List (HF.Formula 1)) :
    closedAtInput (PureZFCore.sentence .extensionality) ∈ setupTheory Ω :=
  inductionKept (.tail _ (numbersKept (.tail _ List.mem_cons_self)))

theorem setupUnique (Ω : List (HF.Formula 1)) :
    CheckUnique.Small (atSite (setupTheory Ω)) :=
  CheckUnique.deriveAt (orderInputs Ω).equality (setupExt Ω)
    (inductionKept (.tail _ (numbersKept List.mem_cons_self)))

theorem setupGround (Ω : List (HF.Formula 1)) :
    GroundNaturals (atSite (setupTheory Ω)) := by
  have seed : closedAtInput NumberSetup.seed ∈ setupTheory Ω :=
    inductionKept (.tail _ (numberSeed _))
  exact ⟨((orderInputs Ω).equality.atBase 11).push _,
    .tail _ (Order.Compose.source (k:=11) (setupExt Ω)),
    Force.get (.tail _ (Order.Compose.source (k:=11) seed))⟩

private theorem setupLaws (Ω : List (HF.Formula 1)) :
    Family.Laws (atSite (setupTheory Ω)) := by
  let T := setupTheory Ω
  have g := setupGround Ω
  have h : CheckUnique.Step (atSite T) := by
    intro m Δ f i a y z old u v
    exact CheckUnique.advance (g.eq.map i) (Force.get (g.map i).ext) old u v
  have law : closedAtInput CheckUnique.ax ∈ T :=
    inductionKept (.tail _ (numbersKept List.mem_cons_self))
  have c := setupClosed Ω
  exact ⟨g,setupSeparate Ω,c _ (inputPairing _),c _ (unionAtInput Ω),
    CheckUnique.run h (c _ law)⟩

/-- The name of the number set and its entire checking graph are constructed
    in the given order site. No external enumeration of the numbers is used. -/
theorem setupFamily (Ω : List (HF.Formula 1)) :
    Pf (Atoms.context (setupTheory Ω)) family Force.T := by
  have i : Force.extend Atoms.old (atSite (setupTheory Ω)) (Atoms.context (setupTheory Ω)) :=
    fun _ b => List.mem_map_of_mem b
  apply FamilySite.build (orderInputs Ω)
  intro m Δ f j W κ L t M data
  have l := Force.comp i j
  exact Family.choose f ((setupLaws Ω).map l) data (setupSeparation Ω) ((setupClosed Ω).map l)

/-- A single family deduction supplies the four check laws as well as
    both clauses of the decision procedure. -/
theorem setupChecks (i : Atoms.Equation.Instances Ω)
    (F : Pf (Atoms.context (setupTheory Ω)) family Force.T) :
    CheckRules (atSite (setupTheory Ω)) progressSite := by
  have g := setupGround Ω
  have pair : Order.pairLaw 12 ∈ atSite (setupTheory Ω) :=
    .tail _ (Order.Compose.source (k:=11) (inputPairing _))
  have z := NumberCases.obtainZero g.seed
  have u : CheckUnique.Small (atSite (setupTheory Ω)) := setupUnique Ω
  exact ⟨g.eq,(setupSite i).data,liveOfFamily F (orderInputs Ω) pair z u,totalOfFamily F,
    Decide.realise _ g.eq pair z u,CheckUnique.Small.unique u⟩

theorem setupNumbers (r : CheckRules (atSite (setupTheory Ω)) progressSite) :
    Facts (atSite (setupTheory Ω)) progressSite :=
  ⟨r.data,NameClosure.atSite (orderInputs Ω),r.cases
    (fromGround r.eq (setupSeparate Ω) (setupGround Ω).seed),
    .tail _ (Order.Compose.source (k:=11) (inductionKept List.mem_cons_self))⟩

theorem setupDecision (a : SiteInfo (setupTheory Ω))
    (F : Pf (Atoms.context (setupTheory Ω)) family Force.T)
    (r : CheckRules (atSite (setupTheory Ω)) progressSite) :
    Force.DecisionInput (setupTheory Ω) := by
  let T := setupTheory Ω
  have i : Force.extend Atoms.old (atSite T) (Atoms.context T) :=
    fun _ b => List.mem_map_of_mem b
  have j : Force.extend (Prepared.shiftSlots 16 2) (Atoms.context T) (scope T) :=
    fun _ b => .tail _ (List.mem_map_of_mem b)
  obtain ⟨n,h⟩ := familyFields T
  have s : FamilyRules (scope T) site 0 1 :=
    ⟨((setupGround Ω).map i).map j,(r.map i).map j,n,h⟩
  exact Decide.decisionInput a (Force.pad F (by decide))
    (Decide.decoder (inputEquality _) s.checks.live) s.zero s.step

/-- The witnesses and inner deductions for the chosen site. The numerical
    input is supplied separately by ground induction on the check names. -/
structure SitePlan (Ω : List (HF.Formula 1)) where
  Δ : List (HF.Formula 1)
  G : HF.Formula 1
  R : HF.Formula 6
  stages : Prepared.Stages Δ G
  small : GraphKit.depth R ≤ 2^252
  choose : Pf (Line.acceptable :: Ω) (Prepared.chosen R) (2^253-2048)
  depth : ∀ u ∈ Δ, GraphKit.depth u ≤ 2^246
  facts : ∀ u ∈ Δ, Pf (Prepared.localAt Ω R)
    (Force.tr Prepared.location 0 Prepared.checkSlots u) Force.floorHeight

theorem SitePlan.build (p : SitePlan Ω) (negative : Search.reflectF MatrixEval.reject ∈ Ω)
    (numbers : Decide.Numericity.Facts (atSite Ω) progressSite) : SiteConstruction Ω :=
  ⟨p.Δ,p.G,p.R,p.stages,p.small,p.choose,p.depth,negative,numbers.atInput p.small,p.facts⟩

/-- Ground deductions left after constructing the order and
    the equality graph. The decision argument
    takes place after the checked family of all ground numbers is opened. -/
structure SetupProofs (Ω : List (HF.Formula 1)) (Ξ : List (HF.Formula 5)) : Prop where
  initial : Nonempty (SitePlan (setupTheory Ω))
  row : Row.Shared Ξ
  depth : ∀ u ∈ Ξ, GraphKit.depth u ≤ 2^246
  facts : ∀ u ∈ Ξ, Pf (common ++ raised (setupTheory Ω))
    (Force.tr progressSite 0 Force.progressSlots u) (2^253)
  equations : Search.Reflection.Equations (atSite (setupTheory Ω)) progressSite

/-- To construct the last field of SetupProofs it suffices to type a
    term's output in both interpretations and compare the five symbols.
    The decision and coverage proofs come from the common site. -/
theorem setupEquations
    (typed : Search.Reflection.TypedTerms (atSite (setupTheory (withCollection Ω))) progressSite)
    (symbols : Search.Reflection.SymbolTests (atSite (setupTheory (withCollection Ω))) progressSite) :
    Search.Reflection.Equations (atSite (setupTheory (withCollection Ω))) progressSite := by
  have a := setupSite (collectionInputs Ω)
  have F := setupFamily (withCollection Ω)
  have checks := setupChecks (collectionInputs Ω) F
  have numbers := setupNumbers checks
  intro B r s x y
  exact typed.equations ⟨a.data.order,a.data.congruence,
    Force.DecisionInput.expand (setupDecision a F checks),
    numbers.coverage checks.total checks.live⟩ a.order symbols s x y

theorem SetupProofs.three {Ξ : List (HF.Formula 5)} (s : SetupProofs (withCollection Ω) Ξ) :
    Three (setupTheory (withCollection Ω)) := by
  have a := setupSite (collectionInputs Ω)
  have g : InductionInputs (setupTheory (withCollection Ω)) := Foundation.Chain.allInputs _
  obtain ⟨p⟩ := s.initial
  have F := setupFamily (withCollection Ω)
  have checks := setupChecks (collectionInputs Ω) F
  have numbers := setupNumbers checks
  have tests : Search.Reflection.Inputs (setupTheory (withCollection Ω)) :=
    ⟨a,setupDecision a F checks,numbers.coverage checks.total checks.live,s.equations⟩
  have seed := tests.initial p.stages p.small p.choose p.depth (numbers.atInput p.small) p.facts
  exact ⟨a.setup seed g.verifier,
    a.progress (Row.ofShared s.row) s.depth s.facts, tests.output⟩

end Q5Bounds.Frontend.SetProof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSetupFacts

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDecoderArithmeticBaseInput
section



/-! # Recovering the empty numeral within the parser's own list of axioms

The input theory already provides an inductive set. Open it, use the
first clause to obtain an empty member, and discard the set and the
membership proof. With equality, extensionality and pairing in scope
the smaller arithmetic calculus now gives the empty numeral directly.
The ground setup is one instance of this argument. An inner decoder
using a different list of axioms needs these laws in that list and
their translations in its forcing site.

## Paper plan for the remaining reflexive path

For a number r let c(r) be the address J(0,J(r,J(0,0))). Choose an
upper bound l strictly above c(r), then a positive common multiple M
of all i+1 for i<l. The latter exists by internal induction on l,
starting with one and multiplying the previous witness by l+1.
The witness for d is the modulus 1+M(c(r)+1) times one. This gives
both root markings with the same quotient one.

Suppose i is marked. Put b=c(i)+1 and a=c(r)+1. Its quotient q satisfies
(1+Mb)q=1+Ma. Since 1 ≤ b and q is positive, q ≤ a ≤ l ≤ M. Here l
divides M and l is positive. Write q=1+h to get h+M(bq)=Ma with h<M.
If bq<a the equation implies h≥M. If bq>a the product already exceeds
Ma. Hence h=0 and b=a, so two pair cancellations give i=r. In the
compiled tail this equality and the negative equality assumption give
the compiled test 0<0. Open its two witnesses and use emptiness of
the second to contradict the membership in the test. This suffices
for the requested existential successor by contradiction.

This outline still needs priced internal proofs of the elementary
order and arithmetic laws, totality and cancellation of numerical
pairs, common multiples and this divisor argument. No external
enumeration of the numbers in a possibly nonstandard input is used.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open Source.Forcing.Arithmetic.Test.Definable (Term Formula lift up)
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_prod Line.rename_pair Line.rename_comp
  Line.rename_number from Hub.ClassCost

variable {n m k d e : Nat} {Γ : List (HF.Formula n)}
    {ρ : Fin m → Fin n} {x y z : Fin n} {s t : Term m}
    {p q : HF.Formula n}

open private LaverWA0.VonNeumannArithmetic.inductiveSet from Q5Bounds.Theory.VonNeumannArithmetic
open AddSeed (Pf get)

private theorem fromSeed (x : Pf Γ (ex (LaverWA0.VonNeumannArithmetic.inductiveSet 0)) 0) :
    Pf Γ (ex (empty 0)) 132 := by
  let u := LaverWA0.VonNeumannArithmetic.inductiveSet (0 : Fin (n+1))
  let Δ := u :: Γ.map (rename Fin.succ)
  let v := andF (empty (0 : Fin (n+2))) (.mem 0 1)
  have i : Pf Δ u 0 := get List.mem_cons_self
  have h : Pf Δ (ex v) 24 := i.left (of_decide_eq_true rfl)
  have a : Pf (v :: Δ.map (rename Fin.succ)) v 0 := get List.mem_cons_self
  have t := (a.left (of_decide_eq_true rfl)).exFresh (of_decide_eq_true rfl)
  have b : Pf Δ (ex (empty 0)) 84 :=
    h.exE t (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact x.exE b (of_decide_eq_true rfl) (of_decide_eq_true rfl)

variable {Λ : List (HF.Formula 1)}

theorem originOfLaws (a : Order.Equality Λ)
    (ext : closedAtInput (PureZFCore.sentence .extensionality) ∈ Λ)
    (pair : closedAtInput (PureZFCore.sentence .pairing) ∈ Λ)
    (seed : closedAtInput NumberSetup.seed ∈ Λ) :
    Closed (Prepared.inputs Λ) origin := by
  have E : AddSeed.Env Λ := ⟨⟨a.refl,a.symm,a.trans,a.mem⟩,ext,pair⟩
  let p := ex (empty (0 : Fin 2))
  have e : Pf Λ p 132 := fromSeed (get seed)
  have h : Pf (p :: Λ) (closedAtInput origin) 244 :=
    originProof (E.push p) (get List.mem_cons_self)
  have t := h.inlineProof e
  exact (t.weaken (Θ:=Prepared.inputs Λ) (fun _ hi => .tail _ (.tail _ hi))).enlarge
    (by decide) (by decide)

theorem originInSetup (Ω : List (HF.Formula 1)) :
    Closed (Prepared.inputs (setupTheory Ω)) origin :=
  originOfLaws (inputEquality _) (setupExt Ω) (inputPairing _)
    (inductionKept (.tail _ (numberSeed _)))

theorem parseFromLaws (a : Order.Equality Λ)
    (ext : closedAtInput (PureZFCore.sentence .extensionality) ∈ Λ)
    (pair : closedAtInput (PureZFCore.sentence .pairing) ∈ Λ)
    (seed : closedAtInput NumberSetup.seed ∈ Λ)
    (h : Closed (Prepared.inputs Λ) unpair)
    (l : Closed (Prepared.inputs Λ) reflexive) :
    D (Prepared.inputs Λ) (Prepared.telescope 1 3 Prepared.parsed) Prepared.stageCost :=
  parse h l (originOfLaws a ext pair seed)

end Q5Bounds.Frontend.SetProof.DecoderArithmetic
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDecoderArithmeticBaseInput

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeTermNative
section


/-! # Numerical equality substitutions in the set graph -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GroundMatrix.Terms.Addition
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing.Realize.Critical
open RawAccessibleNames (guard)
open RawEventualHeredity (nameEquality)
open RawMemberRepresentative (quotientMember)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open Root (Num zero succ plus times)
open MatrixEval (Arg)
open SetArithmetic (Slots two three)
open RawEventualStage (numeralLaw)
open GraphKit (depth depth_ex depth_and depth_rename)
open VonNeumannArithmetic (ex andF)
open Translation
open private Numeric.shift from Hub.CodeChild
open Line.Ground (old)
open Link.Accept.Rep (erank qrank)
open Q5Bounds.Frontend.Proof hiding budget
open private LaverWA0.SetArithmetic.Slots.up from Q5Bounds.Theory.Arithmetic
open private Line.Ground.readAll from Hub.CodeForcedFinish
open private Line.Gen.wk Line.Gen.wkTerm Line.Gen.wkGuard from Hub.CodeForcedFinish
variable {F : Ctx} {Γ : Assumptions F} {d e n : Nat} {B : SortContext sig}
variable {k : Nat} {x y u v : Raw F}

open private Q5Bounds.Frontend.SetProof.GroundMatrix.Terms.substGraph
  from Hub.CodeTermOutput
open private Reflection.erase from Hub.CodeGroundReflection
open private Root.Eqn Root.sym Root.addZero Root.addSucc
  from Hub.CodeSetBlock
open private Root.hasPred Root.predecessor from Hub.CodeSetBlock

theorem sumMap {J : Ctx} (r t c : Num F) (τ : Actual F J) :
    inst (sum r t c) τ = sum (r.substituteMapped VariableSubstitution.boundId τ)
      (t.substituteMapped VariableSubstitution.boundId τ)
      (c.substituteMapped VariableSubstitution.boundId τ) :=
  Q5Bounds.Frontend.SetProof.GroundMatrix.Terms.substGraph .add r t c τ

private theorem replaceAt (P : Form (.num::F)) (small : formulaRank P ≤ 900)
    {a b : Num F} (h : Deduction Γ (.equal a b) k e) (g : D Γ (P.instantiateFreeTop a) d)
    (k₀ : k ≤ cap) :
    D Γ (P.instantiateFreeTop b) (max d (e+1)+1) := by
  obtain ⟨q,qr,qh⟩ := h
  obtain ⟨t,tr,th⟩ := g
  refine ⟨q.eqSubst P t,?_,?_⟩
  · rw [rank_eqSubst]
    have lo : 4096 ≤ cap := by decide
    omega
  · rw [height_eqSubst]; omega

theorem output {r t c z : Num F} (h : Deduction Γ (.equal c z) k e) (g : D Γ (sum r t c) d)
    (k₀ : k ≤ cap) : D Γ (sum r t z) (max d (e+1)+1) := by
  let p := sum (r.weakenFree Kind.num) (t.weakenFree Kind.num) (number .here)
  have atArg (x : Num F) : p.instantiateFreeTop x = sum r t x := by
    change inst p (VariableSubstitution.instantiateFreeTop x) = _
    unfold p
    rw [sumMap,Reflection.erase,Reflection.erase]
    rfl
  rw [← atArg c] at g
  rw [← atArg z]
  exact replaceAt p (graphRank .add ..) h g k₀

theorem input {r t c z : Num F} (h : Deduction Γ (.equal t z) k e) (g : D Γ (sum r t c) d)
    (k₀ : k ≤ cap) : D Γ (sum r z c) (max d (e+1)+1) := by
  let p := sum (r.weakenFree Kind.num) (number .here) (c.weakenFree Kind.num)
  have atArg (x : Num F) : p.instantiateFreeTop x = sum r x c := by
    change inst p (VariableSubstitution.instantiateFreeTop x) = _
    unfold p
    rw [sumMap,Reflection.erase,Reflection.erase]
    rfl
  rw [← atArg t] at g
  rw [← atArg z]
  exact replaceAt p (graphRank .add ..) h g k₀

theorem sumLift (r t c : Num F) :
    (sum r t c).weakenFree Kind.num =
      sum (r.weakenFree Kind.num) (t.weakenFree Kind.num) (c.weakenFree Kind.num) := by
  rw [Line.Gen.wk,sumMap]
  have wk (u : Num F) : u.substituteMapped VariableSubstitution.boundId
      (VariableSubstitution.of_renaming (VariableRenaming.weaken Kind.num)) =
      u.weakenFree Kind.num :=
    Term.substituteMapped_of_renaming (sourceFree := F) (targetFree := .num :: F)
      (VariableRenaming.weaken Kind.num) u
  rw [wk,wk,wk]

abbrev One : Ctx := .num :: base
abbrev Two : Ctx := .num :: One
abbrev Three : Ctx := .num :: Two
abbrev first : Num Two := number (.there .here)
abbrev second : Num Two := number .here
abbrev param : Num Three := number (.there (.there .here))
abbrev pivot : Num Three := number (.there .here)
abbrev last : Num Three := number .here
abbrev init := guard (name (F:=One) .here) :: liftHyps .num start
abbrev predAt := sum first second (plus first second)
abbrev scope := Numeric.hypotheses init predAt
abbrev atZero := Formula.equal second zero :: scope
abbrev before := Root.hasPred .here :: scope
abbrev atNext := Formula.equal pivot (succ last) :: liftHyps .num before

theorem low : 100000 ≤ cap := by decide

theorem smaller : D atNext (numLess last pivot) 10 := by
  have e : Root.Eqn atNext pivot (succ last) 0 := (Deduction.hyp .here).enlarge (by decide) le_rfl
  let p := (numLess (number (F:=.num :: Three) (.there .here)) top).abstractFreeTop
  have m : Deduction atNext (p.instantiateTop (succ last)) 8 8 := Root.ltSucc last
  apply ((Root.sym e).eqSubstBound p m).enlarge <;> decide +kernel

theorem kept : Numeric.keep .num predAt = sum param last (plus param last) := by
  unfold Numeric.keep
  rw [show predAt.renameFree (VariableRenaming.lift (VariableRenaming.weaken Kind.num)) =
      inst predAt (VariableSubstitution.of_renaming (VariableRenaming.lift
        (VariableRenaming.weaken Kind.num))) from (Formula.substituteMapped_of_renaming _ _).symm,
      sumMap]
  rfl

theorem fresh {P : Form (.num::F)} (u : D Γ (P.forallFreeTop Kind.num) d)
    (r : formulaRank P ≤ 90000) :
    D (liftHyps .num Γ) P (d+2) := by
  obtain ⟨q,qr,qh⟩ := u
  refine ⟨Proof.allEHere (p:=P) (q.lift .num),?_,?_⟩
  · erw [rank_allEHere,rank_lift]
    have z := low
    omega
  · erw [height_allEHere,height_lift]
    omega

theorem openedPrior {Δ : Assumptions Two} {P : Form Two}
    (rank : formulaRank P ≤ 900) (t : Ref Δ (Numeric.previous P)) :
    D (liftHyps .num Δ) ((numLess last pivot).imp (Numeric.keep .num P)) 2 := by
  have y : D Δ (Numeric.previous P) 0 := Line.CheckChild.assume t
  unfold Numeric.previous at y
  apply fresh y
  change max 0 (formulaRank (Numeric.keep .num P) + 1) + 1 ≤ 90000
  rw [Numeric.keep_rank]
  omega

theorem beforePrior : D (liftHyps .num before) ((numLess last pivot).imp (Numeric.keep .num predAt)) 2 :=
  openedPrior (graphRank .add first second (nu (plus first second))) (.there .here)

theorem prior : D atNext (sum param last (plus param last)) 11 := by
  have u : D atNext (Numeric.keep .num predAt) 11 :=
    ((beforePrior.weaken _).mp smaller).enlarge (max_le le_rfl le_rfl) le_rfl
  exact Eq.mp (congrArg (fun a => D atNext a 11) kept) u

end Q5Bounds.Frontend.SetProof.GroundMatrix.Terms.Addition
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeTermNative

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeTermCases
section


/-! # PA equations and the two guarded numerical induction cases for addition -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GroundMatrix.Terms.Addition
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing.Realize.Critical
open RawAccessibleNames (guard)
open RawEventualHeredity (nameEquality)
open RawMemberRepresentative (quotientMember)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open Root (Num zero succ plus times)
open MatrixEval (Arg)
open SetArithmetic (Slots two three)
open RawEventualStage (numeralLaw)
open GraphKit (depth depth_ex depth_and depth_rename)
open VonNeumannArithmetic (ex andF)
open Translation
open private Numeric.shift from Hub.CodeChild
open Line.Ground (old)
open Link.Accept.Rep (erank qrank)
open Q5Bounds.Frontend.Proof hiding budget
open private LaverWA0.SetArithmetic.Slots.up from Q5Bounds.Theory.Arithmetic
open private Line.Ground.readAll from Hub.CodeForcedFinish
open private Line.Gen.wk Line.Gen.wkTerm Line.Gen.wkGuard from Hub.CodeForcedFinish
variable {F : Ctx} {Γ : Assumptions F} {d e n : Nat} {B : SortContext sig}
variable {k : Nat} {x y u v : Raw F}

open private Root.Eqn Root.sym Root.liftRight Root.addZero Root.addSucc
  from Hub.CodeSetBlock
open private Q5Bounds.Frontend.SetProof.GroundMatrix.Terms.mapStep
  from Hub.CodeGroundUniversal
open Line.CheckChild (assume)

private theorem naturalFirst : D init (Positive.natural (name .here)) 67025 := by
  let p : Form One := (guard (name .here)).imp (Positive.natural (name .here))
  have e : formulaRank (Positive.natural (name (F:=One) .here)) ≤ 16384 :=
    (Line.read_rank _ _).trans (by decide +kernel)
  have u : D start (p.forallFreeTop Kind.num) 67021 :=
    Guards.naturalAtStart.enlarge (by decide) le_rfl
  have rp : formulaRank p ≤ 90000 := by simp only [p,formulaRank,rank_guard]; omega
  have t := fresh u rp
  exact ((t.weaken _).mp (.hyp .here)).enlarge (by simp) le_rfl

theorem initialGraph (law : Fact start seedF cap) :
    D atZero (sum first zero first) (cap+38) := by
  have s : Fact atZero seedF (cap+32) :=
    ((((liftFact ((liftFact law).weaken _)).weaken _).weaken _).weaken _).enlarge le_rfl (by omega)
  have n : Ref atZero (numeralLaw Two) := .there (.there (.there
    (Numeric.shift .num (.there (Numeric.shift .num Link.Accept.law)))))
  have p := naturalFirst.lift .num
  unfold Positive.natural at p
  rw [shiftRead] at p
  have l := low
  have m : atZero.length ≤ 100 := by decide +kernel
  exact getSeed s first (assume (.there (.there (.there .here))))
    ((zeroGuard n).enlarge (by omega) (by omega))
    ((((p.weaken _).weaken _).weaken _).enlarge le_rfl (by omega))
    ((Link.Accept.emptyNumeral n m).enlarge (by omega) (by omega))

theorem zeroCase (law : Fact start seedF cap) : D atZero predAt (cap+41) := by
  have e : Root.Eqn atZero second zero 0 := (Deduction.hyp .here).enlarge (by decide) le_rfl
  have s := output (Root.sym (Root.addZero first)) (initialGraph law) (by decide)
  have u := input (Root.sym e) s (by decide)
  have f := Root.sym (Root.liftRight first e)
  exact (output f u (by decide)).enlarge le_rfl (by omega)

def nextLaw : Ref atNext (numeralLaw Three) :=
  .there (Numeric.shift .num (.there (.there (.there
    (Numeric.shift .num (.there (Numeric.shift .num Link.Accept.law)))))))

private theorem stepGraph (r : Num Three) :
    D atNext (successor (nu r) (nu (succ r))) (cap+32) := by
  have a := Link.Accept.successorNumeral .here (Numeric.shift .num nextLaw) (by decide +kernel)
  have t : D atNext (stepLaw Three) 8193 := by
    apply a.allI.enlarge _ le_rfl
    have b := Line.read_rank S.succ (two (name (F:=.num::Three) .here) (nu (succ (number .here))))
    have c := succDepth
    have d := low
    change max 8192 (formulaRank (Line.read S.succ (two (name (F:=.num::Three) .here)
      (nu (succ (number .here)))))+2) ≤ cap
    omega
  unfold stepLaw at t
  rw [← show inst (successor (name (F:=.num::Three) .here) (nu (succ (number .here))))
      (VariableSubstitution.instantiateFreeTop r) = successor (nu r) (nu (succ r)) from
    Q5Bounds.Frontend.SetProof.GroundMatrix.Terms.mapStep (VariableSubstitution.instantiateFreeTop r)]
  apply (t.allE r).enlarge
  · have b := Line.read_rank S.succ (two (name (F:=.num::Three) .here) (nu (succ (number .here))))
    have c := succDepth
    have d := low
    unfold successor
    omega
  · have d := low; omega

theorem advancedGraph (law : Fact start advanceF cap) :
    D atNext (sum param (succ last) (succ (plus param last))) (cap+45) := by
  have u : Fact scope advanceF (cap+5) :=
    ((liftFact ((liftFact law).weaken _)).weaken _).weaken _
  have f : Fact atNext advanceF (cap+32) :=
    ((liftFact (u.weaken _)).weaken _).enlarge le_rfl (by omega)
  have l := low
  have m : atNext.length ≤ 100 := by decide +kernel
  have a : Good atNext (nu param) 0 := assume (.there (.there (.there (.there .here))))
  have b : Good atNext (nu pivot) 0 := assume (.there (.there (.there .here)))
  have c : Good atNext (nu last) 400 := by
    apply (((Guards.down nextLaw last pivot).mp b).mp smaller).enlarge <;> omega
  have d : Good atNext (nu (plus param last)) 1000 := by
    apply (((Guards.add nextLaw param last).mp a).mp c).enlarge <;> omega
  exact getAdvance f param last (plus param last)
    (a.enlarge le_rfl (by omega)) (c.enlarge le_rfl (by omega))
    (d.enlarge le_rfl (by omega))
    (((Guards.successor nextLaw last).mp c).enlarge (by omega) (by omega))
    (((Guards.successor nextLaw (plus param last)).mp d).enlarge (by omega) (by omega))
    (stepGraph _) (stepGraph _) (prior.enlarge le_rfl (by omega))

theorem nextCase (law : Fact start advanceF cap) :
    D atNext (predAt.weakenFree Kind.num) (cap+48) := by
  have e : Root.Eqn atNext pivot (succ last) 0 := (Deduction.hyp .here).enlarge (by decide) le_rfl
  have s := output (Root.sym (Root.addSucc param last)) (advancedGraph law) (by decide)
  have u := input (Root.sym e) s (by decide)
  have f := Root.sym (Root.liftRight param e)
  rw [predAt,sumLift]
  exact (output f u (by decide)).enlarge le_rfl (by omega)

end Q5Bounds.Frontend.SetProof.GroundMatrix.Terms.Addition
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeTermCases

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeTermAdd
section


/-! # Universal addition law from seed, advancement and uniqueness of set iteration -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GroundMatrix.Terms.Addition
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing.Realize.Critical
open RawAccessibleNames (guard)
open RawEventualHeredity (nameEquality)
open RawMemberRepresentative (quotientMember)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open Root (Num zero succ plus times)
open MatrixEval (Arg)
open SetArithmetic (Slots two three)
open RawEventualStage (numeralLaw)
open GraphKit (depth depth_ex depth_and depth_rename)
open VonNeumannArithmetic (ex andF)
open Translation
open private Numeric.shift from Hub.CodeChild
open Line.Ground (old)
open Link.Accept.Rep (erank qrank)
open Q5Bounds.Frontend.Proof hiding budget
open private LaverWA0.SetArithmetic.Slots.up from Q5Bounds.Theory.Arithmetic
open private Line.Ground.readAll from Hub.CodeForcedFinish
open private Line.Gen.wk Line.Gen.wkTerm Line.Gen.wkGuard from Hub.CodeForcedFinish
variable {F : Ctx} {Γ : Assumptions F} {d e n : Nat} {B : SortContext sig}
variable {k : Nat} {x y u v : Raw F}

open private Root.hasPred Root.predecessor from Hub.CodeSetBlock
open private Root.Eqn Root.sym from Hub.CodeSetBlock
open Line.CheckChild (assume)

abbrev rankLimit := 2^244
abbrev heightLimit := 2^248

private theorem choose {p q P : Form F} (r : formulaRank P ≤ 900)
    (j : formulaRank p = 0) (k : formulaRank q = 0)
    (x : Deduction Γ (p.disj q) 16 1)
    (y : D (p::Γ) P (cap+41)) (z : D (q::Γ) P (cap+52)) :
    Deduction Γ P rankLimit rankLimit := by
  obtain ⟨a,ar,ah⟩ := x
  obtain ⟨b,br,bh⟩ := y
  obtain ⟨c,cr,ch⟩ := z
  have lo : cap+10000 ≤ rankLimit := by decide
  refine ⟨a.orE b c,?_,?_⟩
  · simp only [Proof.orE,Proof.rank,formulaRank]; omega
  · simp only [Proof.orE,Proof.height]; omega

theorem split (h : Laws) : Deduction scope predAt rankLimit rankLimit := by
  let c := Formula.equal pivot (succ last)
  have r : formulaRank predAt ≤ 900 := graphRank .add ..
  have a : Deduction before predAt cap (cap+52) := by
    apply (Deduction.exE (b:=c) (q:=predAt) (Deduction.hyp .here) (nextCase h.advance)).enlarge
    · have l := low
      have rc : formulaRank c = 0 := rfl
      omega
    · omega
  exact choose r rfl rfl (Root.predecessor (Γ:=scope) .here) (zeroCase h.seed) a

abbrev doubleScope := guard (name (F:=Two) .here) :: liftHyps .num init
abbrev tripleScope := guard (name (F:=Three) .here) :: liftHyps .num doubleScope
abbrev result := plus param pivot
abbrev canonical := sum param pivot result
abbrev candidate := sum param pivot last
abbrev eqn : Form Three := .equal last result

private theorem byIndex {Δ : Assumptions One} {P : Form Two} (r : formulaRank P ≤ 900)
    (w : Ref Δ (numeralLaw One)) (len : Δ.length ≤ 100)
    (s : Deduction (Numeric.hypotheses Δ P) P rankLimit rankLimit) :
    Deduction (guard (name .here) :: liftHyps .num Δ) P heightLimit heightLimit := by
  have l : 10000 ≤ rankLimit := by decide
  have a := Numeric.allIndices (P:=P) (by omega) w s
  let p : Form Two := (guard (name .here)).imp P
  have b : Deduction (liftHyps .num Δ) p (heightLimit-3) (heightLimit-3) := by
    obtain ⟨u,ur,uh⟩ := a
    refine ⟨Proof.allEHere (p:=p) (u.lift .num),?_,?_⟩
    · erw [rank_allEHere,rank_lift]
      apply max_le (ur.trans (by decide +kernel))
      have lo : 10000 ≤ heightLimit := by decide
      simp only [p,formulaRank,rank_guard]; omega
    · erw [height_allEHere,height_lift]
      have m : rankLimit+2*One.length+100+164+2 ≤ heightLimit-3 := by decide +kernel
      omega
  apply ((b.weaken _).mp (Deduction.hyp .here)).enlarge <;> decide

private theorem atIndex (h : Laws) :
    Deduction doubleScope predAt heightLimit heightLimit :=
  byIndex (graphRank .add first second (nu (plus first second)))
    (.there (Numeric.shift .num Link.Accept.law)) (by decide +kernel) (split h)

theorem canonicalGraph (h : Laws) :
    Deduction tripleScope canonical heightLimit (heightLimit+2) := by
  have t := (atIndex h).lift .num
  rw [predAt,sumLift] at t
  exact t.weaken _

private def lastLaw : Ref tripleScope (numeralLaw Three) :=
  .there (Numeric.shift .num (.there (Numeric.shift .num (.there (Numeric.shift .num Link.Accept.law)))))

private theorem functional (h : Laws) :
    D (candidate::canonical::tripleScope) (nameEquality (nu last) (nu result)) (cap+42) := by
  have a : Fact init uniqueF (cap+2) := (liftFact h.unique).weaken _
  have b : Fact doubleScope uniqueF (cap+4) := (liftFact a).weaken _
  have c : Fact tripleScope uniqueF (cap+6) := (liftFact b).weaken _
  have f := Guards.add lastLaw param pivot
  have g : Good tripleScope (nu result) 1000 := by
    have lo := low
    have m : tripleScope.length ≤ 100 := by decide +kernel
    apply ((f.mp (.hyp (.there (.there .here)))).mp (.hyp (.there .here))).enlarge <;> omega
  have l := low
  have u : Fact (candidate::canonical::tripleScope) uniqueF (cap+32) :=
    ((c.weaken _).weaken _).enlarge le_rfl (by omega)
  apply getUnique u param pivot last result
  · exact assume (.there (.there (.there (.there .here))))
  · exact assume (.there (.there (.there .here)))
  · exact assume (.there (.there .here))
  · exact ((g.weaken _).weaken _).enlarge le_rfl (by omega)
  · exact assume .here
  · exact assume (.there .here)

private theorem reflected (h : Laws) :
    D (candidate::canonical::tripleScope) eqn (cap+43) := by
  have q := ((Reflection.carry .num ((Reflection.carry .num
    ((Reflection.carry .num Reflection.atStart).weaken (guard (name .here)))).weaken
    (guard (name .here)))).weaken (guard (name .here)))
  have z := Reflection.applyAt ((q.weaken canonical).weaken candidate) (by decide) last result
  have l := low
  have m : tripleScope.length ≤ 100 := by decide +kernel
  have b : Good tripleScope (nu result) 1000 := by
    have f := Guards.add lastLaw param pivot
    apply ((f.mp (.hyp (.there (.there .here)))).mp (.hyp (.there .here))).enlarge <;> omega
  apply (((z.mp (.hyp (.there (.there .here)))).mp ((b.weaken _).weaken _)).mp
    (functional h)).enlarge <;> omega

private theorem reverse :
    D (eqn::canonical::tripleScope) candidate 5 := by
  have e : Root.Eqn (eqn::canonical::tripleScope) last result 0 :=
    (Deduction.hyp .here).enlarge (by decide) le_rfl
  have p : D (eqn::canonical::tripleScope) canonical 0 := assume (.there .here)
  exact (output (Root.sym e) p (by decide)).enlarge le_rfl (by decide)

abbrev both := (candidate.imp eqn).conj (eqn.imp candidate)

private theorem assemble {A B C : Form F} (ra : formulaRank A ≤ 900)
    (rb : formulaRank B ≤ 900) (rc : formulaRank C = 0)
    (proofA : Deduction Γ A heightLimit (heightLimit+2))
    (l : D (B::A::Γ) C (cap+43)) (r : D (C::A::Γ) B 5) :
    Deduction Γ ((B.imp C).conj (C.imp B)) heightLimit (heightLimit+8) := by
  have lo : cap+10000 ≤ heightLimit := by decide
  apply (proofA.cut (l.intro.andI r.intro)).enlarge
  · simp only [formulaRank]; omega
  · omega

private theorem price {A B : Form F} (a : formulaRank A ≤ 900) (b : formulaRank B = 0) :
    formulaRank ((A.imp B).conj (B.imp A)) ≤ 1024 := by
  simp only [formulaRank]; omega

theorem atTriple (h : Laws) :
    Deduction tripleScope both heightLimit (heightLimit+8) := by
  have a : formulaRank candidate ≤ 900 := graphRank .add ..
  have b : formulaRank canonical ≤ 900 := graphRank .add ..
  have c : formulaRank eqn = 0 := rfl
  exact assemble b a c (canonicalGraph h) (reflected h) reverse

private theorem closeAll {P : Form Three} (r : formulaRank P ≤ 1024)
    (body : Deduction tripleScope P heightLimit (heightLimit+8)) :
    Deduction start ((((guard (nu param)).imp ((guard (nu pivot)).imp
      ((guard (nu last)).imp P))).forallFreeTop Kind.num).forallFreeTop Kind.num
        |>.forallFreeTop Kind.num) budget budget := by
  have l : heightLimit+10000 ≤ budget := by decide
  apply body.intro.intro.intro.allI.allI.allI.enlarge
  · simp only [formulaRank,rank_guard,formulaRank_all,formulaRank_weaken]
    omega
  · omega

theorem closed (h : Laws) : Closed .add := by
  have r : formulaRank candidate ≤ 900 := graphRank .add ..
  have c : formulaRank eqn = 0 := rfl
  have p : formulaRank both ≤ 1024 := price r c
  exact closeAll p (atTriple h)

end Q5Bounds.Frontend.SetProof.GroundMatrix.Terms.Addition
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeTermAdd
