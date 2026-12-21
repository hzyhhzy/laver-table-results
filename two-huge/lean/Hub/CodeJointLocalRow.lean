import Hub.CodeJointProjectedRank
import Q5Bounds.Q5.Lower.Frontend.CodeLineDepth
import Hub.CodePathSeparate
import Hub.CodeJointMember
import Q5Bounds.Q5.Lower.Frontend.ForcingHeadSite
import Hub.ForcingHierarchyGuard
import Hub.ForcingJointLift
import Hub.CodeAddSeedMul
import Hub.CodeDecoderUnpairCut

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointLocalRow
section



/-! # The same arithmetic laws at the prepared input and the proof row -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open GraphKit (depth_rename depth_ex)
open GraphKit (depth)
open SetArithmetic (rename)

open private Prepared.point Prepared.fiveFields from Hub.CodeEquationForward
open private Prepared.bearingSize from Hub.CodeForceCongruence
open private Force.trRename from Hub.CodeSiteTagRank
open DecoderArithmetic
open Row.Input (known exchangeSeparations)
variable {Ω : List (HF.Formula 1)} {R : HF.Formula 6}

theorem Filter.Ready.knownAt (r : Filter.Ready Ω) (sm : depth R ≤ 2^252) :
    ∀ q ∈ known, Pf (Prepared.localAt (Operation.theory (Filter.context Ω)) R)
      (tr Prepared.location 0 Fin.elim0 q) (72*T) := by
  let Λ := Operation.theory (Filter.context Ω)
  have i := Select.localExtension Λ R
  have v := (Prepared.fiveFields (Γ:=Prepared.localAt Λ R)
    (Prepared.bearingSize sm) (.tail _ List.mem_cons_self)).2.2.1
  have c := (setupNumbers (checks (Filter.context Ω))).map i
  have laws := ForcedUnique.equalities c.data c.closed v (h:=72*T) (by decide)
  intro q j
  simp only [known,List.mem_cons,List.not_mem_nil,or_false] at j
  rcases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact laws.refl
  · exact laws.symm
  · exact laws.trans
  · exact laws.mem
  · exact laws.ext
  · exact r.fixed.pair i v
  · exact r.fixed.cycle i v
  · exact r.fixed.patch i v

theorem Filter.Ready.separateAt (r : Filter.Ready Ω) (sm : depth R ≤ 2^252) :
    ∀ q ∈ exchangeSeparations, Pf (Prepared.localAt (Operation.theory (Filter.context Ω)) R)
      (tr Prepared.location 0 Fin.elim0 q) (60*T) := by
  let Λ := Operation.theory (Filter.context Ω)
  have v := (Prepared.fiveFields (Γ:=Prepared.localAt Λ R)
    (Prepared.bearingSize sm) (.tail _ List.mem_cons_self)).2.2.1
  intro q k
  rw [Filter.lists] at k
  obtain ⟨u,j,rfl⟩ := List.mem_map.mp k
  have t : u ∈ Filter.tests := by
    simp only [Filter.tests,List.cons_append,List.nil_append,List.mem_cons] at j ⊢
    tauto
  exact r.atSite t (Select.localExtension Λ R) (p:=0) v

private theorem splitExchange {p : HF.Formula 0} (a : p ∈ Row.Rejection.exchangeLaws) :
    p ∈ known ∨ p ∈ exchangeSeparations := by
  simp only [Row.Rejection.exchangeLaws,Row.Input.sentences,known,exchangeSeparations,
    Row.Input.separations,List.mem_cons,List.not_mem_nil,or_false] at a ⊢
  tauto

theorem Filter.Ready.exchangeAt (r : Filter.Ready Ω) (sm : depth R ≤ 2^252)
    {p : HF.Formula 0} (a : p ∈ Row.Rejection.exchangeLaws) :
    Pf (Prepared.localAt (Operation.theory (Filter.context Ω)) R)
      (tr Prepared.location 0 Prepared.checkSlots (closedAtInput p)) (72*T) := by
  rw [closedAtInput,Force.trRename,show Prepared.checkSlots ∘ Fin.elim0 = Fin.elim0
    from funext fun i => i.elim0]
  rcases splitExchange a with h | h
  · exact r.knownAt sm p h
  exact pad (r.separateAt sm p h) (by decide)

def Mono.inputs := Mono.laws.map closedAtInput

theorem Orders.arithmeticAt (o : Orders (Joint.augment Ω))
    (h : closedAtInput (Filter.law Mono.test) ∈ Ω)
    (sm : depth R ≤ 2^252) :
    ∀ u ∈ Mono.inputs, Pf (Prepared.localAt (Joint.theoryAt Ω) R)
      (tr Prepared.location 0 Prepared.checkSlots u) (72*T) := by
  intro u i
  obtain ⟨p,b,rfl⟩ := List.mem_map.mp i
  rcases List.mem_cons.mp b with rfl | b
  · exact pad (o.separateLocal (Monotone.small.trans (by decide)) (.tail _ (.tail _ h)) sm) (by decide)
  rcases List.mem_cons.mp b with rfl | b
  · exact pad (o.separateLocal (Commutative.small.trans (by decide)) List.mem_cons_self sm) (by decide)
  rcases List.mem_cons.mp b with rfl | b
  · exact pad (o.separateLocal (Difference.small.trans (by decide)) (.tail _ List.mem_cons_self) sm) (by decide)
  exact (Filter.Bounded.ready (Orders.bounded o)).exchangeAt sm b

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointLocalRow

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointRowTests
section


/-! # Exposing the arithmetic report separately from the row dispatch

An unrecognized tag has to supply a specific arithmetic report.
The rest of the enclosing search is supplied by the row compiler. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection
open LaverWA0

open Source.Forcing.Arithmetic.Test (numeralF)
open Children (D bindSlots)
open Recognize (whereAt overflow budget site twoChildren oneChild move)

abbrev rowOf (Ψ : List (HF.Formula 0)) := Ψ.map (Order.closed 5)

theorem reportUnder {Ψ} (a : TagReport Ψ) :
    D (whereAt (rowOf Ψ)) overflow budget :=
  reject (fun _ i => List.mem_map_of_mem i) a

theorem oldTable : rowOf arithmeticLaws = DecoderArithmetic.Commutative.rowTheory 5 := rfl

theorem fromReport (a : TagReport arithmeticLaws) :
    D (whereAt (DecoderArithmetic.Commutative.rowTheory 5)) overflow budget := by
  rw [← oldTable]
  exact reportUnder a

abbrev table := whereAt (DecoderArithmetic.Commutative.rowTheory 5)

abbrev tableOf (Ψ : List (HF.Formula 0)) := whereAt (rowOf Ψ)

structure TestsFor (Ψ : List (HF.Formula 0)) : Prop where
  report : TagReport Ψ
  mp : D (.eq 5 3 :: tableOf Ψ) (twoChildren site 10 9 7) budget
  generalize : D (.eq 5 2 :: tableOf Ψ) (oneChild site 10 9 8 7) budget
  weaken : D (.eq 5 1 :: tableOf Ψ) (oneChild site 10 9 8 7) budget
  substitute : D (.eq 5 0 :: tableOf Ψ) (oneChild site 10 9 8 7) budget
  prop : ∀ i : Nat, i < 20 → D (numeralF 5 i :: tableOf Ψ)
    (move (Propositional.test Propositional.Layout.canonical i)) budget
  quant : ∀ i : Nat, i < 7 → D (numeralF 5 (20+i) :: tableOf Ψ)
    (move (bindSlots 8 (Quantified.matrix i))) budget

theorem TestsFor.remaining {Ψ} (t : TestsFor Ψ) : Input.Remaining (rowOf Ψ) :=
  ⟨reportUnder t.report,t.mp,t.generalize,t.weaken,t.substitute,t.prop,t.quant⟩

abbrev Tests := TestsFor arithmeticLaws

theorem Tests.row (t : Tests) : Input.Remaining (DecoderArithmetic.Commutative.rowTheory 5) := by
  rw [← oldTable]
  exact t.remaining

end Q5Bounds.Frontend.SetProof.Row.Rejection
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointRowTests

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDecoderLookup
section


/-! # Temporary decoder lookup and the two retained tables

For a stack s and code i, store every result x of lookup as the triple
(i,s,x) in L. The term step still tests uniqueness among the live
outputs. The extra free slot for L is lifted along with U and s even
inside the default branch. Restricting this step to numerical codes
will be the job of the table read and history arguments. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderLookup
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_and depth_ex depth_rename)
open SetArithmetic (rename two three)

open Source.Forcing Source.Forcing.Arithmetic.Test
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open private Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.atoms
  from Hub.ClassCost
open private Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.Terms.nextF
  from Hub.ClassCost
variable {n : Nat}

def iffF (p q : HF.Formula n) := andF (.imp p q) (.imp q p)

def onlyF (L U s i x : Fin n) :=
  andF (.mem x U) (andF (tripleF L i s x) (.all (.imp (.mem 0 U.succ)
    (.imp (tripleF L.succ i.succ s.succ 0) (.eq 0 x.succ)))))

def child : HF.Formula 2 :=
  Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.Terms.nextF 0 1

def stepF (L U s g i x : Fin n) :=
  andF (.mem x U) (orF (ex (andF (rename (two i.succ 0) child) (entry g.succ 0 x.succ)))
    (andF (.imp (ex (rename (two i.succ 0) child)) .bot) (orF (onlyF L U s i x)
      (andF (empty x) (.imp (ex (onlyF L.succ U.succ s.succ i.succ 0)) .bot)))))

def matchesF (L U s g i : Fin n) : HF.Formula n :=
  .all (iffF (entry g.succ i.succ 0) (stepF L.succ U.succ s.succ g.succ i.succ 0))

def histF (L U s g i : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 i.succ) (matchesF L.succ U.succ s.succ g.succ 0))

def readF (L U s i x : Fin n) :=
  ex (andF (histF L.succ U.succ s.succ 0 i.succ)
    (stepF L.succ U.succ s.succ 0 i.succ x.succ))

/-- In the scope of i, s, x, v, use v = (s,x) and the tested object = (i,v). -/
def tripleTest (p : HF.Formula 9) : HF.Formula 5 :=
  ex (ex (ex (ex (andF (VonNeumannArithmetic.ordered 3 0 4)
    (andF (VonNeumannArithmetic.ordered 2 1 0) p)))))

def lookupTest := tripleTest (rename (three 2 3 1) Terms.lookup)

/-- Free slots after the tested object are U and L. -/
def termTest := tripleTest (readF 6 5 2 3 1)

def atomTest : HF.Formula 3 :=
  Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.atoms

/-- The first disjunct records the root at the nonnumerical key U. -/
def record (i s U T r : Fin n) :=
  orF (andF (.eq i U) (.eq s r))
    (andF (VonNeumannArithmetic.number i) (andF (.mem s U) (rename (three s i T) atomTest)))

/-- Free slots after the tested object are U, T and r. -/
def diagramTest : HF.Formula 5 :=
  ex (ex (andF (VonNeumannArithmetic.ordered 1 0 2) (record 1 0 3 4 5)))

theorem entryDepth (a b c : Fin n) : depth (entry a b c) = 24 := rfl
theorem orderedDepth (a b c : Fin n) :
    depth (VonNeumannArithmetic.ordered a b c) = 19 := rfl
theorem numberDepth (i : Fin n) : depth (VonNeumannArithmetic.number i) = 19 := rfl
theorem onlyDepth (L U s i x : Fin n) : depth (onlyF L U s i x) = 39 := rfl
theorem childDepth : depth child = 165 := by decide +kernel
theorem atomDepth : depth atomTest = 193 := by decide +kernel
theorem lookupDepth : depth Terms.lookup = 188 := by decide +kernel

theorem iffDepth (p q : HF.Formula n) :
    depth (iffF p q) = max (depth p) (depth q) + 4 := by
  simp only [iffF,depth_and,depth]
  omega

theorem orDepth (p q : HF.Formula n) :
    depth (orF p q) = max (depth p + 1) (depth q) + 1 := by
  change depth (.imp (.imp p .bot) q) = _
  simp only [depth,Nat.max_zero]

end Q5Bounds.Frontend.SetProof.DecoderLookup
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDecoderLookup

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDecoderLookupDepth
section


/-! # Depth of the decoder's table predicates -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderLookup
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_and depth_ex depth_rename)
open SetArithmetic (rename two three)

open Source.Forcing Source.Forcing.Arithmetic.Test
variable {n : Nat}

attribute [local irreducible] onlyF child atomTest Terms.lookup

theorem stepDepth (L U s g i x : Fin n) : depth (stepF L U s g i x) = 175 := by
  have e : depth (empty x) = 2 := rfl
  simp only [stepF,depth_and,orDepth,depth_ex,depth_rename,childDepth,entryDepth,
    onlyDepth,e,depth]
  rfl

attribute [local irreducible] stepF

theorem matchesDepth (L U s g i : Fin n) : depth (matchesF L U s g i) = 180 := by
  simp only [matchesF,depth,iffDepth,entryDepth,stepDepth]
  rfl

attribute [local irreducible] matchesF

theorem histDepth (L U s g i : Fin n) : depth (histF L U s g i) = 182 := by
  simp only [histF,depth,matchesDepth]
  rfl

attribute [local irreducible] histF

theorem readDepth (L U s i x : Fin n) : depth (readF L U s i x) = 187 := by
  simp only [readF,depth_ex,depth_and,histDepth,stepDepth]
  rfl

attribute [local irreducible] readF

theorem tripleDepth (p : HF.Formula 9) (s : 19 ≤ depth p) :
    depth (tripleTest p) = depth p + 18 := by
  simp only [tripleTest,depth_ex,depth_and,orderedDepth]
  omega

theorem lookupTestDepth : depth lookupTest = 206 := by
  have h : depth (rename (three 2 3 1 : Fin 3 → Fin 9) Terms.lookup) = 188 :=
    (depth_rename ..).trans lookupDepth
  exact (tripleDepth _ (show 19 ≤ _ from le_trans (by decide : 19 ≤ 188) h.ge)).trans
    (congrArg (· + 18) h)

theorem termTestDepth : depth termTest = 205 := by
  have h := readDepth (6 : Fin 9) 5 2 3 1
  exact (tripleDepth _ (show 19 ≤ _ from le_trans (by decide : 19 ≤ 187) h.ge)).trans
    (congrArg (· + 18) h)

theorem recordDepth (i s U T r : Fin n) : depth (record i s U T r) = 200 := by
  simp only [record,orDepth,depth_and,depth_rename,atomDepth,numberDepth,depth]
  rfl

attribute [local irreducible] record

theorem diagramTestDepth : depth diagramTest = 209 := by
  simp only [diagramTest,depth_ex,depth_and,orderedDepth,recordDepth]
  rfl

end Q5Bounds.Frontend.SetProof.DecoderLookup
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDecoderLookupDepth

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDecoderLookupTests
section



/-! # The eleven five-slot Separation tests for the decoder

Slot zero is the object selected by Separation. For a prefix test this
is a numerical cut. A graph argument is always a free parameter and may
lie outside the universe on which the decoder operates. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderLookup
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_and depth_ex depth_rename)
open SetArithmetic (rename two three)

open Source.Forcing
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (decoder)

def numTest : HF.Formula 5 :=
  andF (number 0) (andF (.imp (.mem 0 0) .bot)
    (andF (.all (.imp (.mem 0 1) (.all (.imp (.mem 0 1) (.mem 0 2)))))
      (.all (.imp (.mem 0 1) (number 0)))))

def growth : HF.Formula 5 :=
  andF (.all (.all (.all (.all (.imp (.mem 3 2) (.imp (plus 4 3 1)
      (.imp (plus 4 2 0) (.mem 1 0))))))))
    (.all (.all (.all (.imp (.mem 2 3) (.imp (prodF 2 2 1)
      (.imp (prodF 3 3 0) (.mem 1 0)))))))

def before (P : HF.Formula 6) : HF.Formula 5 := .all (.imp (.mem 0 1) P)

/-- Graphs g and f, followed by the common cut i. -/
def agreementTest := before (.imp (.mem 0 4)
  (.all (iffF (entry 3 1 0) (entry 4 1 0))))

def graph (P : HF.Formula 7) : HF.Formula 5 :=
  ex (ex (andF (VonNeumannArithmetic.ordered 1 0 2) (andF (number 1) P)))

/-- Parameters U, s, L. -/
def termGraph := graph (readF 5 3 4 1 0)

/-- Parameters U, D. -/
def formulaGraph := graph (rename (Decoder.four 3 4 1 0) Line.satF)

/-- Parameters U, s, L, g. -/
def termEq := before (matchesF 4 2 3 5 0)

/-- Parameters U, D, g. The test is the actual history of the decoder. -/
def formulaEq : HF.Formula 5 :=
  (decoder.recursion (fun _ _ : Unit => False)).historyF 1 2 3 0

/-- Prefix of the statement that the term graph g has exactly one output. -/
def total := before (ex (.all (iffF (entry 4 2 0) (.eq 0 1))))

def buildTests := [numTest, lookupTest, termTest, diagramTest]

def tests := buildTests ++ [growth, agreementTest, termGraph, formulaGraph, termEq, formulaEq, total]

theorem graphDepth (P : HF.Formula 7) (s : 19 ≤ depth P) :
    depth (graph P) = depth P + 12 := by
  simp only [graph,depth_ex,depth_and,orderedDepth,numberDepth]
  omega

theorem termGraphDepth : depth termGraph = 199 := by
  have h := readDepth (5 : Fin 7) 3 4 1 0
  exact (graphDepth _ (le_trans (by decide : 19 ≤ 187) h.ge)).trans
    (congrArg (· + 12) h)

theorem formulaGraphDepth : depth formulaGraph = 201 := by
  have t : depth Line.satF = 189 := by
    simp only [Line.satF,SyntaxStep.satF,SyntaxStep.historyF,Decoder.recursion,
      depth_and,depth_ex,depth]
    decide +kernel
  have h := (depth_rename (Decoder.four (3 : Fin 7) 4 1 0) Line.satF).trans t
  exact (graphDepth _ (le_trans (by decide : 19 ≤ 189) h.ge)).trans
    (congrArg (· + 12) h)

theorem formulaEqDepth : depth formulaEq = 184 := by decide +kernel

theorem termEqDepth : depth termEq = 182 := by
  simp only [termEq,before,depth,matchesDepth]
  rfl

theorem small {P : HF.Formula 5} (k : P ∈ tests) : depth P ≤ 209 := by
  simp only [tests,buildTests,List.cons_append,List.nil_append,List.mem_cons,
    List.not_mem_nil,or_false] at k
  rcases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact le_trans (by decide +kernel : depth numTest ≤ 32) (by decide)
  · exact lookupTestDepth.le.trans (by decide)
  · exact termTestDepth.le.trans (by decide)
  · exact diagramTestDepth.le
  · exact le_trans (by decide +kernel : depth growth ≤ 150) (by decide)
  · exact le_trans (by decide +kernel : depth agreementTest ≤ 32) (by decide)
  · exact termGraphDepth.le.trans (by decide)
  · exact formulaGraphDepth.le.trans (by decide)
  · exact termEqDepth.le.trans (by decide)
  · exact formulaEqDepth.le.trans (by decide)
  · exact le_trans (by decide +kernel : depth total ≤ 34) (by decide)

def laws := tests.map RawSeparate.sepF

theorem lawDepth (P : HF.Formula 5) : depth (RawSeparate.sepF P) = depth P + 16 := by
  change depth (.all (.all (.all (.all (.all (PathSeparate.schema P)))))) = _
  simp only [depth,PathSeparate.schemaDepth]

theorem lawsSmall {u : HF.Formula 0} (k : u ∈ laws) : depth u ≤ 225 := by
  obtain ⟨P,i,rfl⟩ := List.mem_map.mp k
  rw [lawDepth]
  exact Nat.add_le_add_right (small i) 16

end Q5Bounds.Frontend.SetProof.DecoderLookup
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDecoderLookupTests

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDecoderLookupFilter
section



/-! # Decoder Separation at the chosen input site

The list added to the ambient background consists of the ground
filter instances. The internal background consists of the original
five-variable Separation instances. Each forced instance is obtained
by specializing the uniform offer to the condition in the bearing. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderLookup
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_and depth_ex depth_rename)
open SetArithmetic (rename two three)

open Force
open Search.Reflection.Operation Search.Reflection.Operation.Forward
variable {Ω : List (HF.Formula 1)} {P : HF.Formula 5} {R : HF.Formula 6}

def inputs := laws.map closedAtInput

theorem inputsSmall {u : HF.Formula 1} (i : u ∈ inputs) : depth u ≤ 225 := by
  obtain ⟨p,k,rfl⟩ := List.mem_map.mp i
  exact (depth_rename ..).le.trans (lawsSmall k)

theorem direct (b : Background Ω) : Background (inputs ++ Ω) := by
  intro u i
  rcases List.mem_append.mp i with h | h
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    obtain ⟨p,k,rfl⟩ := List.mem_map.mp hp
    have d := PathSeparate.sepAtSetup p (by decide) ((small k).trans (by decide))
    exact b.consClosed d (by decide) (by decide) _ List.mem_cons_self
  · exact b u h

theorem filterDepth (i : P ∈ tests) : depth (Joint.Filter.body P) ≤ 943 :=
  (Joint.Filter.testDepth P _ _ _ _).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (small i)) 107)

def augment (Ω : List (HF.Formula 1)) := Joint.Mono.Extra.install tests Ω

theorem background (b : Background Ω) : Background (augment Ω) :=
  Joint.Mono.Extra.background (fun _ k => (small k).trans (by decide)) b

def Supplied (Ω : List (HF.Formula 1)) : Prop :=
  ∀ P ∈ tests, closedAtInput (Joint.Filter.law P) ∈ Ω

theorem supplied (Ω : List (HF.Formula 1)) : Supplied (augment Ω) :=
  fun _ h => List.mem_append_left _
    (List.mem_map_of_mem (f:=fun P => closedAtInput (Joint.Filter.law P)) h)

theorem Supplied.mono {Λ : List (HF.Formula 1)} (h : Supplied Ω)
    (i : ∀ u ∈ Ω, u ∈ Λ) : Supplied Λ := fun P k => i _ (h P k)

/-- Specialize at the condition and slots of SitePlan.facts. -/
theorem facts (r : Joint.Orders Ω) (h : Supplied Ω) (sm : depth R ≤ 2^252) :
    ∀ u ∈ inputs, Pf (Prepared.localAt (theory (Joint.full Ω)) R)
      (tr Prepared.location 0 Prepared.checkSlots u) floorHeight := by
  intro u hu
  rw [inputs,laws,List.map_map] at hu
  exact (r.localFacts (fun _ k => (small k).trans (by decide)) h sm u hu).2

end Q5Bounds.Frontend.SetProof.DecoderLookup
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDecoderLookupFilter

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointLookup
section




/-! # The prepared site with the eleven decoder tests already supplied -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open GraphKit (depth_rename depth_ex)
open GraphKit (depth)
open SetArithmetic (rename)

variable {Ω : List (HF.Formula 1)}

def inserted (Ω : List (HF.Formula 1)) := Mono.augment (DecoderLookup.augment Ω)

abbrev baseList (Ω : List (HF.Formula 1)) := Symmetry.Image.context (inserted Ω)

abbrev target (Ω : List (HF.Formula 1)) := Joint.theoryAt (baseList Ω)

theorem supplied (Ω : List (HF.Formula 1)) :
    DecoderLookup.Supplied (Joint.augment (baseList Ω)) := by
  intro p hp
  exact .tail _ (.tail _ (.tail _ (.tail _ (DecoderLookup.supplied Ω p hp))))

theorem arithmeticDepth (u : HF.Formula 1) (i : u ∈ Mono.inputs) : depth u ≤ 2^246 := by
  obtain ⟨p,j,rfl⟩ := List.mem_map.mp i
  rcases List.mem_cons.mp j with rfl | j
  · have e := Mono.Extra.depthSeparation Mono.test
    rw [Order.closed,depth_rename] at e
    change depth (closedAtInput (RawSeparate.sepF Mono.test)) ≤ _
    rw [closedAtInput,depth_rename,e]
    have h : depth Mono.test ≤ 210 := DecoderArithmetic.Monotone.small
    omega
  exact DecoderArithmetic.Commutative.rowDepth 1 _ (List.mem_map_of_mem
    (f:=Order.closed 1) j : Order.closed 1 p ∈ Row.Rejection.arithmeticLaws.map (Order.closed 1))

structure Plan (Ω : List (HF.Formula 1)) where
  Δ : List (HF.Formula 1)
  G : HF.Formula 1
  R : HF.Formula 6
  stages : Prepared.Stages (DecoderLookup.inputs ++ Mono.inputs ++ Δ) G
  small : depth R ≤ 2^252
  choose : Pf (Line.acceptable :: target Ω) (Prepared.chosen R) (2^253-2048)
  sizes : ∀ u ∈ Δ, depth u ≤ 2^246
  facts : ∀ u ∈ Δ, Pf (Prepared.localAt (target Ω) R)
    (tr Prepared.location 0 Prepared.checkSlots u) Force.floorHeight

theorem Plan.complete (p : Plan Ω) (o : Orders (Joint.augment (baseList Ω))) :
    Nonempty (SitePlan (target Ω)) := by
  refine ⟨⟨DecoderLookup.inputs ++ Mono.inputs ++ p.Δ,p.G,p.R,p.stages,p.small,p.choose,?_,?_⟩⟩
  · intro u h
    rcases List.mem_append.mp h with i | i
    · rcases List.mem_append.mp i with h | h
      · exact (DecoderLookup.inputsSmall h).trans (by decide)
      exact arithmeticDepth u h
    exact p.sizes u i
  · intro u h
    rcases List.mem_append.mp h with i | i
    · rcases List.mem_append.mp i with h | h
      · exact DecoderLookup.facts o (supplied Ω) p.small u h
      exact pad (o.arithmeticAt (.tail _ List.mem_cons_self) p.small u h) (by decide)
    exact p.facts u i

theorem arithmetic (a : Row.Rejection.TestsFor Mono.laws) :
    Row.Input.Remaining Mono.rowTheory := by
  have e : Row.Rejection.rowOf Mono.laws = Mono.rowTheory :=
    congrArg (List.cons (Order.closed 5 DecoderArithmetic.Monotone.separation))
      Row.Rejection.oldTable
  rw [← e]
  exact a.remaining

theorem prepared (i : Nonempty (Plan Ω)) (o : Orders (Joint.augment (baseList Ω)))
    (t : Row.Rejection.TestsFor Mono.laws) :
    SetupProofs (withCollection (base (full (Joint.augment (baseList Ω))))) Mono.rowTheory := by
  obtain ⟨p⟩ := i
  exact Mono.assembleImageRow (p.complete o) o (arithmetic t)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointLookup

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointFreeze
section




/-! # A single selected name at every condition

The first two binders are ordinary set quantifiers. The name is chosen
before the condition, with no dependence on the later forced argument.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Select
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open GraphKit (depth depth_and depth_ex depth_rename)
open SetArithmetic (rename)
open private Line.rename_ex Line.rename_and from Hub.ClassCost
open private Line.Ground.depth_bound from Hub.ClassCost
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {h q : Fin n} {τ : Fin 5 → Fin n} {f : Fin n → Fin m} {P : HF.Formula 5}
attribute [local irreducible] Force.tr

/-- The condition is slot zero. The forcing matrix sees x, h, the source
and the four parameters, in that order. -/
def frozen (w : Site n) (h : Fin n) (τ : Fin 5 → Fin n) (P : HF.Formula 5) :=
  andF (named w h) (.all ((Force.valid (w.map Fin.succ) 0).imp
    (tr (w.map Fin.succ) 0 (Fin.succ ∘ Fin.cases h τ) (.all (iffAt P)))))

def selection (w : Site n) (τ : Fin 5 → Fin n) (P : HF.Formula 5) :=
  ex (frozen (w.map Fin.succ) 0 (Fin.succ ∘ τ) P)

theorem frozenMap (f : Fin n → Fin m) :
    rename f (frozen w h τ P) = frozen (w.map f) (f h) (f ∘ τ) P := by
  have e : f ∘ Fin.cases h τ = Fin.cases (f h) (f ∘ τ) :=
    funext (Fin.cases rfl fun _ => rfl)
  rw [frozen,Line.rename_and,rename,rename,tr,Line.Ground.renameTranslate]
  rw [show (Fin.cases 0 (Fin.succ ∘ f)) ∘ (Fin.succ ∘ Fin.cases h τ) =
    Fin.succ ∘ (f ∘ Fin.cases h τ) from rfl,e]
  rw [frozen,tr]
  rfl

theorem selectionMap (f : Fin n → Fin m) :
    rename f (selection w τ P) = selection (w.map f) (f ∘ τ) P := by
  rw [selection,Line.rename_ex,frozenMap]
  rfl

theorem frozenDepth (s : depth P ≤ 9000) : depth (frozen w h τ P) ≤ 36180 := by
  have b := smallIff s
  have u : depth (tr (w.map Fin.succ) 0 (Fin.succ ∘ Fin.cases h τ) (.all (iffAt P))) ≤
      86 + 4 * depth (.all (iffAt P)) := by rw [tr]; exact Line.Ground.depth_bound ..
  simp only [frozen,depth_and,depth,named,Force.valid] at u ⊢
  omega

theorem selectionDepth (s : depth P ≤ 9000) : depth (selection w τ P) ≤ 36200 := by
  rw [selection,depth_ex]
  have u := frozenDepth (w:=w.map Fin.succ) (h:=0) (τ:=Fin.succ ∘ τ) s
  omega

private theorem makeFrozen (A : Foundation.Data Γ w) (C : NameClosure Γ w)
    (s : depth P ≤ 9000) (l : ∀ i, Pf Γ (named w (τ i)) 512)
    (a : Filtered Γ w (τ 0) h (tail τ) P) (live : Pf Γ (named w h) 512) :
    Pf Γ (frozen w h τ P) (47*T+36) := by
  have r := frozenDepth (w:=w) (h:=h) (τ:=τ) s
  have r' : price (frozen w h τ P) ≤ K := by unfold price K; omega
  unfold frozen
  apply (live.andI (e:=47*T+12) ?_ r').enlarge le_rfl (by decide)
  let U := Force.valid (w.map Fin.succ) 0
  let Λ := U :: Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ Λ := fun _ hu => .tail _ (List.mem_map_of_mem hu)
  have v : Pf Λ (Force.valid (w.map Fin.succ) 0) 512 := get List.mem_cons_self
  have z : Pf Λ (tr (w.map Fin.succ) 0 (Fin.succ ∘ Fin.cases h τ) (.all (iffAt P))) (47*T+6) := by
    have b := smallIff s
    apply forallI (by simp only [depth,B]; omega)
    intro m Δ g j x lx
    have k := comp i j
    refine exactAt _ (A.map k) (C.map k) s (carryValid j v) (a.map k) ?_
    exact Fin.cases lx (Fin.cases (Foundation.carryName j (Foundation.carryName i live))
      (fun t => Foundation.carryName j (Foundation.carryName i (l t))))
  apply z.impI.allI.enlarge _ le_rfl
  simp only [price,frozen,depth_and,depth,U,Force.valid,K] at r ⊢
  omega

private theorem exhibit (s : depth P ≤ 9000) (a : Pf Γ (frozen w h τ P) d) :
    Pf Γ (selection w τ P) (d+12) := by
  have u := selectionDepth (w:=w) (τ:=τ) s
  apply Deriv.exI h _ (show price (selection w τ P) ≤ K by unfold price K; omega)
  rw [frozenMap]
  exact a

/-- Ground Separation with one witness that works for every condition.
The five original names are already fixed in the extended context. -/
theorem Offers.freeze (o : Offers Γ w P) (A : Foundation.Data Γ w) (C : NameClosure Γ w)
    (s : depth P ≤ 9000) (i : Force.extend f Γ Δ) (τ : Fin 5 → Fin m)
    (l : ∀ j, Pf Δ (named (w.map f) (τ j)) 512) :
    Pf Δ (selection (w.map f) τ P) (55*T+10) := by
  let E := selection (w.map f) τ P
  have u : depth E ≤ 36200 := selectionDepth s
  have j := addContext Δ (N E)
  have bad : Pf (N E :: Δ) .bot (55*T) := by
    apply o (comp i j) τ (fun t => Foundation.carryName j (l t))
    intro k Θ g b h live a
    have hno : Pf Θ ((rename g E).imp .bot) 0 :=
      carry b (get List.mem_cons_self : Pf (N E :: Δ) (N E) 0)
    unfold E at hno
    rw [selectionMap] at hno
    let z := named ((w.map f).map g) h
    have c := addContext Θ z
    have e := comp (comp i j) (comp b c)
    have found := makeFrozen (τ:=g ∘ τ) (A.map e) (C.map e) s
      (fun t => Foundation.carryName (comp j (comp b c)) (l t))
      (a.map c) (get List.mem_cons_self)
    have clash := (Order.extra z hno).mp (exhibit s found)
    apply (live.cut clash).enlarge _ (by decide)
    simp only [price,depth,named,K]
    omega
  apply bad.impI.classical.enlarge _ le_rfl
  change max (max K (price (N (N E)))) (price E) ≤ K
  simp only [price,depth,K]
  omega

/-- Reopen the same witness at any valid condition in any extension. -/
theorem frozenAtLarge (s : depth P ≤ 9000) (a : Pf Γ (frozen w h τ P) 0)
    (i : Force.extend f Γ Δ) {q : Fin m} (v : Pf Δ (Force.valid (w.map f) q) d) :
    Pf Δ (tr (w.map f) q (Fin.cases (f h) (f ∘ τ)) (.all (iffAt P))) (max 24 d+3) := by
  have b := carry i a
  rw [frozenMap] at b
  have u := frozenDepth (w:=w.map f) (h:=f h) (τ:=f ∘ τ) s
  have r : price (frozen (w.map f) (f h) (f ∘ τ) P) ≤ K := by unfold price K; omega
  have y := (b.right r).allE q
  rw [rename,tr,Line.Ground.renameTranslate] at y
  rw [tr]
  apply (y.mp v).enlarge
  · simp only [frozen,tr,price,depth_and,depth,K] at u ⊢
    omega
  · omega

/-- The numerical checks use the smaller predicate depth bound. -/
theorem frozenAt (s : depth P ≤ 900) (a : Pf Γ (frozen w h τ P) 0)
    (i : Force.extend f Γ Δ) {q : Fin m} (v : Pf Δ (Force.valid (w.map f) q) d) :
    Pf Δ (tr (w.map f) q (Fin.cases (f h) (f ∘ τ)) (.all (iffAt P))) (max 24 d+3) :=
  frozenAtLarge (s.trans (by decide)) a i v

/-- Open a ground slot for the selected set. Its name and law can be reused
in the continuation, whose result mentions only the old slots. -/
theorem Offers.withFrozen (o : Offers Γ w P) (A : Foundation.Data Γ w)
    (C : NameClosure Γ w) (s : depth P ≤ 9000) (i : Force.extend f Γ Δ)
    (τ : Fin 5 → Fin m) (l : ∀ j, Pf Δ (named (w.map f) (τ j)) 512)
    {u : HF.Formula m} (room : price u + 64 ≤ K)
    (next : ∀ {k : Nat} {Θ : List (HF.Formula k)} {g : Fin m → Fin k},
      Force.extend g Δ Θ → ∀ h, Pf Θ (named ((w.map f).map g) h) 512 →
      Pf Θ (frozen ((w.map f).map g) h (g ∘ τ) P) 0 →
      Pf Θ (rename g u) d) :
    Pf Δ u (max (55*T+10) d+48) := by
  have z := selectionDepth (w:=w.map f) (τ:=τ) s
  have rank : price (selection (w.map f) τ P) + 64 ≤ K := by unfold price K; omega
  apply (o.freeze A C s i τ l).exE _ rank room
  let a := frozen ((w.map f).map Fin.succ) 0 (Fin.succ ∘ τ) P
  let Λ := a :: Δ.map (rename Fin.succ)
  have j : Force.extend Fin.succ Δ Λ := fun _ hx => .tail _ (List.mem_map_of_mem hx)
  have h : Pf Λ a 0 := get List.mem_cons_self
  have r : price a ≤ K := by
    change price (ex a) + 64 ≤ K at rank
    simp only [price,depth_ex] at rank ⊢
    omega
  exact next j 0 (pad (h.left r) (by decide)) h

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Select

namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint
open Q5Bounds.Q5.Lower
open LaverWA0
open Force Decide
open GraphKit (depth)
open SetArithmetic (rename)
open private CodeInduction.Line.rename_comp from Hub.ClassCost
open private Prepared.point from Hub.CodeEquationForward
variable {m d : Nat} {Δ : List (HF.Formula m)} {P : HF.Formula 5}
    {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin m}

def Select.headMap : Fin 12 → Fin 19 := Prepared.Bearing.shift ∘ Prepared.point

theorem Select.headExtension (Λ : List (HF.Formula 1)) :
    Force.extend Select.headMap (SetProof.atSite Λ) (Prepared.Bearing.HeadSite.expanded Λ) := by
  exact Force.comp (Select.localExtension Λ _) (Prepared.Bearing.HeadSite.localExtension Λ)

/-- The five names may have been chosen after opening the pinned graph.
The same site is retained through the fresh witness slot. -/
theorem Orders.withFrozenAtHead (r : Orders Ω) (s : depth P ≤ 210)
    (law : closedAtInput (Filter.law P) ∈ Ω)
    (i : Force.extend α (Prepared.Bearing.HeadSite.expanded (theory (full Ω))) Δ)
    (τ : Fin 5 → Fin m) (l : ∀ j, Pf Δ (named ⟨α 14,α 15,α 16⟩ (τ j)) 512)
    {u : HF.Formula m} (room : price u + 64 ≤ K)
    (next : ∀ {k : Nat} {Θ : List (HF.Formula k)} {g : Fin m → Fin k},
      Force.extend g Δ Θ → ∀ h, Pf Θ (named ⟨g (α 14),g (α 15),g (α 16)⟩ h) 512 →
      Pf Θ (Select.frozen ⟨g (α 14),g (α 15),g (α 16)⟩ h (g ∘ τ) P) 0 →
      Pf Θ (rename g u) d) :
    Pf Δ u (max (55*T+10) d+48) :=
  Select.Offers.withFrozen (Γ:=site (full Ω)) (w:=progressSite) (P:=P)
    (r.extraOffers (s.trans (by decide)) law) (checks (full Ω)).data (setupNumbers (checks (full Ω))).closed
    (s.trans (by decide)) (Force.comp (Select.headExtension (theory (full Ω))) i) τ l room next

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointFreeze

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeGroundSite
section





/-! # Ground rules at the reflection sites

The image law is already installed by the lookup construction. Extend
a family by that rule at the site without paying for a second copy.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GroundRules
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Search.Reflection.Operation Search.Reflection.Operation.Forward
open Joint
open Force (Pf)
open SetArithmetic (rename three)

variable {n d : Nat} {Γ : List (HF.Formula n)} {X : HF.Formula n}
  {rs : List Rule} {Ω : List (HF.Formula 1)}

def image : Rule := Rule.separate Symmetry.Image.body (by decide) Symmetry.Image.bodyDepth

theorem lookupAt (i : ∀ r ∈ rs, closedAtInput r.sentence ∈ Ω) :
    Ready (atSite (Lookup.target Ω)) (image :: rs) := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl | j
  · exact Symmetry.Image.retained _
  · have a : closedAtInput r.sentence ∈ Joint.augment (Lookup.baseList Ω) :=
      .tail _ (.tail _ (.tail _ (.tail _ (List.mem_append_right _ (i r j)))))
    exact extraAt (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
      (List.mem_append_right _ (.tail _ a)))))))

theorem lookup (rs : List Rule) (Ω : List (HF.Formula 1)) :
    Ready (atSite (Lookup.target (install rs Ω))) (image :: rs) :=
  lookupAt (fun _ hr => installed hr Ω)

theorem atCondition (rs : List Rule) (Ω : List (HF.Formula 1)) (R : HF.Formula 6) :
    Ready (Prepared.localAt (Lookup.target (install rs Ω)) R) (image :: rs) :=
  (lookup rs Ω).map (Select.localExtension _ R)

theorem atHead (rs : List Rule) (Ω : List (HF.Formula 1)) :
    Ready (Prepared.Bearing.HeadSite.expanded (Lookup.target (install rs Ω))) (image :: rs) :=
  (lookup rs Ω).map (Select.headExtension _)

open Order.Compose.Joint.Ordinals (outer inner claimDepth)
open Line.Ground (inductionF)

def left : Rule := Rule.induct outer (by decide) ((claimDepth 0).trans (by decide))
def right : Rule := Rule.induct inner (by decide) (by decide)

/-- The existing ordinal comparison input is a two-rule registration. -/
theorem comparison (Ω : List (HF.Formula 1)) :
    install [left,right] Ω = Order.Compose.Joint.Ordinals.insert Ω := rfl

theorem comparisonAtHead (Ω : List (HF.Formula 1)) :
    Ready (Prepared.Bearing.HeadSite.expanded
      (Lookup.target (Order.Compose.Joint.Ordinals.insert Ω))) [image,left,right] :=
  atHead [left,right] Ω

/-- The three openings cost 8, 0 and 2 respectively. The graph and
comparison arguments can be chosen after extending the 19-slot site. -/
theorem Ready.withImageComparison (h : Ready Γ [image,left,right])
    (B g F H x : Fin n) (a : Pf
      (ex (Symmetry.Image.describe B.succ g.succ F.succ H.succ 0) ::
       rename Fin.elim0 (inductionF outer) ::
       rename (Fin.cases x Fin.elim0) (inductionF inner) :: Γ) X d) :
    Pf Γ X (8+d) := by
  rw [← Symmetry.Image.schemaAt] at a
  let i : Use [image,left,right] n := ⟨image,.head _,Fin.cases B (three g F H)⟩
  let j : Use [image,left,right] n := ⟨left,.tail _ (.head _),Fin.elim0⟩
  let l : Use [image,left,right] n := ⟨right,.tail _ (.tail _ (.head _)),Fin.cases x Fin.elim0⟩
  apply h.dischargeAt [i,j,l] _ a
  intro u hu
  rcases List.mem_cons.mp hu with rfl | hu
  · exact le_rfl
  rcases List.mem_cons.mp hu with rfl | hu
  · exact Nat.zero_le _
  obtain rfl := List.mem_singleton.mp hu
  exact (by decide : 2*1 ≤ 8)

end Q5Bounds.Frontend.SetProof.GroundRules
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeGroundSite

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointRegistration
section


/-! # Supplying extra Separation rules to the final proof row

Ground registrations are available to the site and graph arguments.
Each additional five-slot test of the decoder also needs the forcing
proof of its Separation instance. The lookup inputs stay in place.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup
open Q5Bounds.Q5.Lower
open LaverWA0
open GraphKit (depth)
open CodeInduction

variable {ps : List (HF.Formula 5)} {Ω : List (HF.Formula 1)}

def rows (ps : List (HF.Formula 5)) := ps.map RawSeparate.sepF ++ Mono.laws

theorem openedRows (ps : List (HF.Formula 5)) :
    Row.Rejection.rowOf (rows ps) = Mono.Extra.row (ps ++ [Mono.test]) := by
  rw [Row.Rejection.rowOf,rows,Mono.Extra.row,List.map_append,List.map_append,
    List.map_map,List.append_assoc]
  rfl

theorem retainTests (ps : List (HF.Formula 5)) (Ω : List (HF.Formula 1)) :
    ∀ p ∈ ps ++ [Mono.test], closedAtInput (Filter.law p) ∈ baseList (Mono.Extra.install ps Ω) := by
  intro p hp
  rcases List.mem_append.mp hp with i | i
  · exact .tail _ (.tail _ (List.mem_append_right _ (Mono.Extra.contains ps Ω _ i)))
  · obtain rfl := List.mem_singleton.mp i
    exact .tail _ List.mem_cons_self

theorem withTests (s : ∀ p ∈ ps, depth p ≤ 210)
    (i : Nonempty (Plan (Mono.Extra.install ps Ω)))
    (o : Orders (Joint.augment (baseList (Mono.Extra.install ps Ω))))
    (tests : Row.Rejection.TestsFor (rows ps)) :
    SetupProofs (withCollection (base (full (Joint.augment
      (baseList (Mono.Extra.install ps Ω)))))) (Mono.Extra.row (ps ++ [Mono.test])) := by
  obtain ⟨p⟩ := i
  have t := tests.remaining
  rw [openedRows] at t
  refine Mono.Extra.assemble ?_ (retainTests ps Ω) (p.complete o) o t
  intro u hu
  rcases List.mem_append.mp hu with j | j
  · exact s _ j
  · obtain rfl := List.mem_singleton.mp j
    exact DecoderArithmetic.Monotone.small

/-- Both types of registration in one input. -/
def register (rs : List GroundRules.Rule) (ps : List (HF.Formula 5)) (Ω : List (HF.Formula 1)) :=
  Mono.Extra.install ps (GroundRules.install rs Ω)

theorem registered (rs : List GroundRules.Rule) (s : ∀ p ∈ ps, depth p ≤ 210)
    (b : Background Ω) : Background (register rs ps Ω) :=
  Mono.Extra.background (fun p i => (s p i).trans (by decide)) (GroundRules.background rs b)

theorem available (rs : List GroundRules.Rule) (ps : List (HF.Formula 5)) (Ω : List (HF.Formula 1)) :
    GroundRules.Ready (atSite (target (register rs ps Ω))) (GroundRules.image :: rs) :=
  GroundRules.lookupAt (fun _ i => List.mem_append_right _ (GroundRules.installed i Ω))

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointRegistration

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRegisteredMP
section


/-! # A registered induction test for the modus ponens row

The predicate keeps distributivity, guarded associativity and history
agreement together. This module pays for the test, leaving the
progress argument to the proof row.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderLookup
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename)
open Source.Forcing.Arithmetic (prodF)

def mpDist : HF.Formula 1 :=
  let body : HF.Formula 7 :=
    .imp (plus 5 4 3) (.imp (prodF 5 6 2)
      (.imp (prodF 4 6 1) (.imp (prodF 3 6 0) (plus 2 1 0))))
  .all (.all (.all (.all (.all (.all body)))))

def mpAssoc : HF.Formula 1 :=
  let body : HF.Formula 6 :=
    .imp (prodF 4 3 2) (.imp (prodF 3 5 1)
      (.imp (prodF 2 5 0) (prodF 4 1 0)))
  .all (.imp (rename (fun _ => 0) mpDist)
    (.all (.all (.all (.all body)))))

def mpTest : HF.Formula 5 :=
  andF (andF (rename (fun _ => 0) mpAssoc) (rename (fun _ => 0) mpDist))
    (andF (number 0) agreementTest)

open GraphKit (depth depth_and depth_rename)
open Search.Reflection.Operation.Forward.Joint

theorem mpDepth : depth mpTest = 145 := by
  have a : depth mpAssoc = 141 := by decide
  have b : depth mpDist = 139 := by decide
  have c : depth agreementTest = 32 := by decide
  simp only [mpTest,depth_and,depth_rename,a,b,c,numberDepth]
  decide

theorem mpSmall : ∀ u ∈ [mpTest], depth u ≤ 210 := by
  intro u hu
  obtain rfl := List.mem_singleton.mp hu
  exact mpDepth.le.trans (by decide)

theorem mpClosed : depth (RawSeparate.sepF mpTest) = 161 := by
  rw [lawDepth,mpDepth]

theorem mpFilter : depth (Filter.body mpTest) ≤ 687 := by
  unfold Filter.body
  apply (Filter.testDepth ..).trans
  rw [mpDepth]

theorem mpRows :
    Lookup.rows [mpTest] = RawSeparate.sepF mpTest :: Mono.laws := rfl

end Q5Bounds.Frontend.SetProof.DecoderLookup
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRegisteredMP

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeStrongBase
section




/-! # Numerical induction for the decoder

Specialise a single five-slot Separation law to the numerical part of
a region. Unlike induction from an arbitrary inductive seed, every
witness encountered in both premises carries its number guard.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Strong
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_comp
  from Hub.ClassCost
open AddAdvance (induct)
open Iteration (starts closed existsNext zeroMem stepMem)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q : HF.Formula n}
    {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    {y i j X B : Fin n} {P : HF.Formula 5} {σ : Fin 4 → Fin n}

abbrev K := 4 * 2^246
abbrev Pf (Γ : List (HF.Formula n)) (a : HF.Formula n) (d : Nat) := Deriv Γ a K d

theorem get (h : p ∈ Γ) : Pf Γ p d :=
  (Deriv.hyp h).enlarge (Nat.zero_le _) (Nat.zero_le _)

theorem pad (a : Pf Γ p d) (h : d ≤ e) : Pf Γ p e := a.enlarge le_rfl h

theorem ap (f : Pf Γ (.imp p q) d) (a : Pf Γ p e) : Pf Γ q (max d e + 1) :=
  (f.mp a).enlarge (max_le le_rfl le_rfl) le_rfl

theorem extra (a : HF.Formula n) (b : Pf Γ p d) : Pf (a :: Γ) p d :=
  b.weaken fun _ h => .tail _ h

theorem raise (a : HF.Formula (n+1)) (b : Pf Γ p d) :
    Pf (a :: Γ.map (rename Fin.succ)) (rename Fin.succ p) d :=
  extra _ (b.subst Fin.succ)

def test (P : HF.Formula 5) (σ : Fin 4 → Fin n) (i : Fin n) :=
  rename (Fin.cases i σ) P

def part (P : HF.Formula 5) (X : Fin n) (σ : Fin 4 → Fin n) (i : Fin n) :=
  andF (.mem i X) (test P σ i)

def row (P : HF.Formula 5) (X B : Fin n) (σ : Fin 4 → Fin n) (i : Fin n) :=
  andF ((HF.Formula.mem i B).imp (part P X σ i)) ((part P X σ i).imp (.mem i B))

def law (P : HF.Formula 5) (X B : Fin n) (σ : Fin 4 → Fin n) : HF.Formula n :=
  .all (row P X.succ B.succ (Fin.succ ∘ σ) 0)

def subset (P : HF.Formula 5) (X : Fin n) (σ : Fin 4 → Fin n) :=
  ex (law P X.succ 0 (Fin.succ ∘ σ))

theorem renameTest (f : Fin n → Fin m) (P : HF.Formula 5) (σ : Fin 4 → Fin n) (i : Fin n) :
    rename f (test P σ i) = test P (f ∘ σ) (f i) := by
  rw [test,Line.rename_comp,test]
  exact congrArg (fun g => rename g P) (funext (Fin.cases rfl fun _ => rfl))

theorem renameRow (f : Fin n → Fin m) (P : HF.Formula 5) (X B : Fin n)
    (σ : Fin 4 → Fin n) (i : Fin n) :
    rename f (row P X B σ i) = row P (f X) (f B) (f ∘ σ) (f i) := by
  simp only [row,part,Line.rename_and,rename,renameTest]

theorem renameLaw (f : Fin n → Fin m) (P : HF.Formula 5) (X B : Fin n)
    (σ : Fin 4 → Fin n) :
    rename f (law P X B σ) = law P (f X) (f B) (f ∘ σ) := by
  rw [law,rename,renameRow]
  rfl

theorem carry (i : Force.extend f Γ Δ) (h : Pf Γ p d) : Pf Δ (rename f p) d := by
  apply (h.subst f).weaken
  intro u hu
  obtain ⟨v,a,rfl⟩ := List.mem_map.mp hu
  exact i v a

theorem bind (Γ : List (HF.Formula n)) (t : HF.Formula (n+1)) :
    Force.extend Fin.succ Γ (t :: Γ.map (rename Fin.succ)) :=
  fun _ h => .tail _ (List.mem_map_of_mem h)

theorem room (h : depth p ≤ 4000) : price p + 64 ≤ K := by
  unfold price K
  omega

theorem fit (h : depth p ≤ 4000) : price p ≤ K :=
  (Nat.le_add_right ..).trans (room h)

theorem partSize (h : depth P ≤ 1000) (X : Fin n) (σ : Fin 4 → Fin n) (i : Fin n) : depth (part P X σ i) ≤ 1010 := by
  rw [part,depth_and,depth,test,depth_rename]
  omega

theorem rowSize (h : depth P ≤ 1000) (X B : Fin n) (σ : Fin 4 → Fin n) (i : Fin n) : depth (row P X B σ i) ≤ 1020 := by
  have t := partSize h X σ i
  simp only [row,depth_and,depth]
  omega

theorem subsetSize (h : depth P ≤ 1000) (X : Fin n) (σ : Fin 4 → Fin n) : depth (subset P X σ) ≤ 1030 := by
  have t := rowSize h X.succ.succ (0 : Fin (n+1)).succ (Fin.succ ∘ Fin.succ ∘ σ) 0
  rw [subset,depth_ex,law,depth]
  omega

theorem sepShape (P : HF.Formula 5) :
    RawSeparate.sepF P = Atoms.Equation.closeFive (subset P 0 Fin.succ) := rfl

theorem separate (a : Order.closed n (RawSeparate.sepF P) ∈ Γ) (h : depth P ≤ 1000)
    (X : Fin n) (σ : Fin 4 → Fin n) : Pf Γ (subset P X σ) 10 := by
  rw [sepShape] at a
  have t := Iteration.applyFive (p:=subset P 0 Fin.succ) (k:=K) a
    ((Nat.add_le_add_left (by decide : 20 ≤ 64) _).trans
      (room ((subsetSize h _ _).trans (by decide)))) (Fin.cases X σ)
  rw [subset,Line.rename_ex,renameLaw] at t
  exact t

/-- The two conjuncts supplied by the omega witness of a region. -/
def numbers (X : Fin n) : HF.Formula n :=
  .all (Superhuge.both (.mem 0 X.succ) (number 0))

structure Domain (Γ : List (HF.Formula n)) (X : Fin n) : Prop where
  domain : Pf Γ (induct X) 0
  guards : Pf Γ (numbers X) 0

theorem Domain.next (a : Domain Γ X) (p : HF.Formula (n+1)) :
    Domain (p :: Γ.map (rename Fin.succ)) X.succ :=
  ⟨raise p a.domain,raise p a.guards⟩

theorem Domain.guard (a : Domain Γ X) (h : Pf Γ (.mem i X) d) (small : d ≤ 511) :
    Pf Γ (number i) 512 := by
  have w : Pf Γ (Superhuge.both (.mem i X) (number i)) 2 :=
    (a.guards.allE i).enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (ap (w.left (of_decide_eq_true rfl)) h) (by omega)

structure Cases (Γ : List (HF.Formula n)) (P : HF.Formula 5) (σ : Fin 4 → Fin n) (d : Nat) : Prop where
  small : depth P ≤ 1000
  zero : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ {i : Fin m}, Pf Δ (empty i) 24 → Pf Δ (number i) 512 → Pf Δ (test P (f ∘ σ) i) d
  step : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ {i j : Fin m}, Pf Δ (successor i j) 24 → Pf Δ (number i) 512 → Pf Δ (number j) 512 →
      Pf Δ (test P (f ∘ σ) i) 51 → Pf Δ (test P (f ∘ σ) j) d

theorem Cases.map (a : Cases Γ P σ d) (u : Force.extend f Γ Δ) : Cases Δ P (f ∘ σ) d :=
  ⟨a.small,fun v => a.zero (Force.comp u v),fun v => a.step (Force.comp u v)⟩

private structure Cut (Γ : List (HF.Formula n)) (P : HF.Formula 5)
    (X B : Fin n) (σ : Fin 4 → Fin n) (d : Nat) : Prop where
  evidence : Pf Γ (law P X B σ) 0
  outer : Domain Γ X
  cases : Cases Γ P σ d

private theorem Cut.next (a : Cut Γ P X B σ d) (p : HF.Formula (n+1)) :
    Cut (p :: Γ.map (rename Fin.succ)) P X.succ B.succ (Fin.succ ∘ σ) d := by
  have t := raise p a.evidence
  rw [renameLaw] at t
  exact ⟨t,a.outer.next p,a.cases.map (bind _ _)⟩

private theorem Cut.split (a : Cut Γ P X B σ d) (i : Fin n) :
    Pf Γ ((HF.Formula.mem i B).imp (part P X σ i)) 26 ∧
    Pf Γ ((part P X σ i).imp (.mem i B)) 26 := by
  have b := rowSize a.cases.small X.succ B.succ (Fin.succ ∘ σ) 0
  have t := (a.evidence.allE i).enlarge
    (max_le le_rfl (fit (by rw [depth]; omega))) le_rfl
  rw [renameRow] at t
  have r := fit ((rowSize a.cases.small X B σ i).trans (by decide))
  exact ⟨t.left r,t.right r⟩

private theorem Cut.read (a : Cut Γ P X B σ d) (m : Pf Γ (.mem i B) 0) :
    Pf Γ (test P σ i) 51 :=
  (ap (a.split i).1 m).right (fit ((partSize a.cases.small X σ i).trans (by decide)))

private theorem Cut.write (a : Cut Γ P X B σ d) (b : Pf Γ (.mem i X) 24)
    (t : Pf Γ (test P σ i) d) : Pf Γ (.mem i B) (d+51) :=
  pad (ap (a.split i).2 (b.andI t (fit ((partSize a.cases.small X σ i).trans (by decide))))) (by omega)

private theorem Cut.startsAt (a : Cut Γ P X B σ d) (t : Pf Γ (zeroMem X i) 0) :
    Pf Γ (starts B) (d+87) := by
  have e := t.left (of_decide_eq_true rfl)
  have s := a.cases.zero (Force.sameContext Γ) e
    (a.outer.guard (t.right (of_decide_eq_true rfl)) (by decide))
  have hit := a.write (t.right (of_decide_eq_true rfl)) s
  exact pad (Deriv.exI (p:=zeroMem B.succ 0) i
    (e.andI hit (of_decide_eq_true rfl)) (of_decide_eq_true rfl)) (by omega)

private theorem Cut.movesAt (a : Cut Γ P X B σ d) (m : Pf Γ (.mem i B) 0)
    (t : Pf Γ (stepMem X i j) 0) : Pf Γ (existsNext B i) (d+87) := by
  have e := t.left (of_decide_eq_true rfl)
  have s := a.cases.step (Force.sameContext Γ) e
    (a.outer.guard ((ap (a.split i).1 m).left
      (fit ((partSize a.cases.small X σ i).trans (by decide)))) (by decide))
    (a.outer.guard (t.right (of_decide_eq_true rfl)) (by decide)) (a.read m)
  have hit := a.write (t.right (of_decide_eq_true rfl)) s
  exact pad (Deriv.exI (p:=stepMem B.succ i.succ 0) j
    (e.andI hit (of_decide_eq_true rfl)) (of_decide_eq_true rfl)) (by omega)

private theorem Cut.start (a : Cut Γ P X B σ d) : Pf Γ (starts B) (d+135) := by
  let p := zeroMem X.succ 0
  have h := (a.next p).startsAt (i:=0) (get List.mem_cons_self)
  have t : Pf Γ (starts X) 24 := a.outer.domain.left (of_decide_eq_true rfl)
  exact pad (Deriv.exE (p:=p) (q:=starts B) t h
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by omega)

private theorem Cut.move (a : Cut Γ P X B σ d) (m : Pf Γ (.mem i B) 0) :
    Pf Γ (existsNext B i) (d+135) := by
  have f : Pf Γ (closed X) 24 := a.outer.domain.right (of_decide_eq_true rfl)
  have g : Pf Γ ((HF.Formula.mem i X).imp (existsNext X i)) 26 :=
    (f.allE i).enlarge (of_decide_eq_true rfl) le_rfl
  have u := ap g ((ap (a.split i).1 m).left (fit ((partSize a.cases.small X σ i).trans (by decide))))
  let p := stepMem X.succ i.succ 0
  have h := (a.next p).movesAt (i:=i.succ) (j:=0) (raise p m) (get List.mem_cons_self)
  exact pad (Deriv.exE (p:=p) (q:=existsNext B i) u h
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by omega)

private theorem Cut.finish (a : Cut Γ P X B σ d) (t : Pf Γ (number y) 512) :
    Pf Γ (test P σ y) (d+600) := by
  have b := (a.next (.mem 0 B.succ)).move (i:=0) (get List.mem_cons_self)
  have f : Pf Γ (closed B) (d+141) := b.impI.allI.enlarge (of_decide_eq_true rfl) le_rfl
  have m : Pf Γ (induct B) (d+165) := pad (a.start.andI f (of_decide_eq_true rfl)) (by omega)
  have g : Pf Γ ((induct B).imp (.mem y B)) 514 :=
    (t.allE B).enlarge (of_decide_eq_true rfl) le_rfl
  have z := ap (a.split y).1 (ap g m)
  exact pad (z.right (fit ((partSize a.cases.small X σ y).trans (by decide)))) (by omega)

theorem Cases.induct (a : Cases Γ P σ d) (w : Domain Γ X)
    (s : Order.closed n (RawSeparate.sepF P) ∈ Γ) (t : Pf Γ (number y) 512) :
    Pf Γ (test P σ y) (d+648) := by
  let q := law P X.succ 0 (Fin.succ ∘ σ)
  let Ξ := q :: Γ.map (rename Fin.succ)
  have v := separate s a.small X σ
  have c : Cut Ξ P X.succ 0 (Fin.succ ∘ σ) d :=
    ⟨get List.mem_cons_self,w.next q,a.map (bind Γ q)⟩
  have g : Pf Ξ (rename Fin.succ (test P σ y)) (d+600) := by
    rw [renameTest]
    exact c.finish (y:=y.succ) (raise q t)
  have sm := a.small
  exact pad (Deriv.exE (p:=q) (q:=test P σ y) v g
    (room ((subsetSize sm X σ).trans (by decide)))
    (room (by rw [test,depth_rename]; omega))) (by omega)

end Q5Bounds.Frontend.SetProof.Strong
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeStrongBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeStrongInduction
section


/-! # Strong numerical induction using one paid prefix test

An arbitrary progressive proof may use the old prefix and the guard
for its actual index. Its parameters need no numerical guards. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Strong
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open private Line.rename_comp from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q : HF.Formula n}
    {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    {y i j X b : Fin n} {P : HF.Formula 5} {σ : Fin 4 → Fin n}

/-- Bind the index of the test below a new cut. The body skips the
cut variable, preserving the four parameter slots. -/
def before (P : HF.Formula 5) :=
  DecoderLookup.before (rename (Fin.cases 0 (fun j : Fin 4 => j.succ.succ)) P)

theorem beforeDepth (P : HF.Formula 5) : depth (before P) = depth P + 2 := by
  simp only [before,DecoderLookup.before,depth,depth_rename,Nat.zero_max]

theorem beforeAt (P : HF.Formula 5) (σ : Fin 4 → Fin n) (i : Fin n) :
    test (before P) σ i =
      .all (.imp (.mem 0 i.succ) (test P (Fin.succ ∘ σ) 0)) := by
  unfold test before DecoderLookup.before
  rw [rename,rename,rename,Line.rename_comp]
  congr 3
  exact funext (Fin.cases rfl fun _ => rfl)

private theorem vacuous (h : depth P ≤ 1000) (a : Pf Γ (empty i) 24) :
    Pf Γ (test (before P) σ i) (d+15000) := by
  rw [beforeAt]
  let u := test P (Fin.succ ∘ σ) 0
  let Δ := HF.Formula.mem 0 i.succ :: Γ.map (rename Fin.succ)
  have v : Pf (Γ.map (rename Fin.succ)) (.imp (.mem 0 i.succ) .bot) 26 :=
    a.fresh.enlarge (of_decide_eq_true rfl) le_rfl
  have bad : Pf Δ .bot 27 := ap (extra _ v) (get (d:=0) List.mem_cons_self)
  apply (extra (u.imp .bot) bad).impI.classical.impI.allI.enlarge
  · simp only [u,price,depth,test,depth_rename,K]
    omega
  · omega

/-- Only the leading index slot changes. -/
private theorem changeIndex (env : Order.EqEnv Γ) (h : depth P ≤ 1000)
    (e : Pf Γ (.eq b i) 0) (a : Pf Γ (test P σ i) d) :
    Pf Γ (test P σ b) (d+12100) := by
  have s : Order.AtRank.Agree K Γ (Fin.cases i σ) (Fin.cases b σ) 10 := by
    intro j
    cases j using Fin.cases with
    | zero =>
      exact ⟨pad (Order.AtRank.symm (by decide) env e) (by decide),pad e (by decide)⟩
    | succ j =>
      have r := pad (e:=10) (Order.AtRank.refl (k:=K) (by decide) env (σ j)) (by decide)
      exact ⟨r,r⟩
  have k := Order.AtRank.congr env P (by unfold K; omega) _ _ s (by decide)
  exact pad (ap k a) (by omega)

/-- Given the old prefix and the new point, extend to the successor. -/
private theorem advance (env : Order.EqEnv Γ) (h : depth P ≤ 1000)
    (s : Pf Γ (successor i j) 24) (old : Pf Γ (test (before P) σ i) 51)
    (u : Pf Γ (test P σ i) d) :
    Pf Γ (test (before P) σ j) (d+15000) := by
  rw [beforeAt] at old ⊢
  let t := test P (Fin.succ ∘ σ) 0
  let m := HF.Formula.mem 0 j.succ
  let Δ := m :: Γ.map (rename Fin.succ)
  let Θ := t.imp .bot :: Δ
  have old' : Pf (Γ.map (rename Fin.succ)) (.imp (.mem 0 i.succ) t) 53 :=
    old.fresh.enlarge (max_le le_rfl (fit (by simp only [depth,test,depth_rename]; omega))) le_rfl
  have l : Pf Θ (t.imp .bot) 0 := get List.mem_cons_self
  have neg : Pf Θ (.imp (.mem 0 i.succ) .bot) 57 :=
    (ap (extra _ l) (ap (extra _ (extra _ (extra _ old')))
      (get (d:=0) List.mem_cons_self))).impI.enlarge (of_decide_eq_true rfl) le_rfl
  have sides : Pf (Γ.map (rename Fin.succ)) (Superhuge.both m
      (orF (.mem 0 i.succ) (.eq 0 i.succ))) 26 :=
    s.fresh.enlarge (of_decide_eq_true rfl) le_rfl
  have disj := ap (extra m (sides.left (of_decide_eq_true rfl))) (get (d:=0) List.mem_cons_self)
  have eq : Pf Θ (.eq 0 i.succ) 58 := ap (extra _ disj) neg
  let v := HF.Formula.eq 0 i.succ
  have mat := raise m u
  rw [renameTest] at mat
  have result : Pf (v :: Θ) t (d+12100) :=
    changeIndex (((env.next m).push _).push v) h (get List.mem_cons_self)
      (extra _ (extra _ mat))
  have bad := eq.cut (ap (extra v l) result)
  apply bad.impI.classical.impI.allI.enlarge
  · simp only [price,depth,m,t,test,depth_rename,K]
    omega
  · omega

/-- Progress is uniform in all renamed and extended contexts. -/
def Progressive (Γ : List (HF.Formula n)) (P : HF.Formula 5) (σ : Fin 4 → Fin n)
    (d : Nat) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ {i : Fin m}, Pf Δ (number i) 512 → Pf Δ (test (before P) (f ∘ σ) i) 51 →
      Pf Δ (test P (f ∘ σ) i) d

theorem Progressive.cases (a : Progressive Γ P σ d) (env : Order.EqEnv Γ)
    (h : depth (before P) ≤ 1000) : Cases Γ (before P) σ (d+15000) := by
  have sm : depth P ≤ 1000 := by rw [beforeDepth] at h; omega
  refine ⟨h, ?_, ?_⟩
  · intro m Δ f ext i z _
    exact vacuous sm z
  · intro m Δ f ext i j s ni _ ih
    exact advance (env.map ext) sm s ih (a ext ni ih)

theorem Progressive.induct (a : Progressive Γ P σ d) (env : Order.EqEnv Γ)
    (w : Domain Γ X) (h : depth (before P) ≤ 1000)
    (s : Order.closed n (RawSeparate.sepF (before P)) ∈ Γ) (t : Pf Γ (number y) 512) :
    Pf Γ (test P σ y) (d+16384) := by
  have pre := (a.cases env h).induct w s t
  have fin := a (Force.addContext Γ (test (before P) σ y)) (extra _ t)
    (get List.mem_cons_self)
  apply (pre.cut fin).enlarge
  · rw [beforeDepth] at h
    simp only [price,depth,test,depth_rename,beforeDepth,K]
    omega
  · omega

end Q5Bounds.Frontend.SetProof.Strong
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeStrongInduction

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeStrongAgreement
section



/-! # Applying strong induction under the actual decoder assumptions

Obtain both number guards from the region and the prefix instance
from the prepaid list. No additional Separation formula is required. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Strong
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open private Line.omegaF from Hub.ClassCost
open private Line.rename_ex Line.rename_and Line.rename_comp from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p : HF.Formula n}
    {Δ : List (HF.Formula m)} {f : Fin n → Fin m} {θ : Fin 1 → Fin n}
    {y U : Fin n} {P : HF.Formula 5} {σ : Fin 4 → Fin n}

private theorem narrow (q : HF.Formula n) (i : Pf Γ (andF p q) d)
    (b : depth (andF p q) ≤ 800) : Pf Γ q (d+24) ∧ depth q ≤ 800 := by
  refine ⟨i.right (fit (by omega)), ?_⟩
  rw [GraphKit.depth_and] at b
  omega

private theorem omegaPart (r : Pf Γ (rename (fun _ => U) Line.regionF) e) :
    Pf Γ (rename (fun _ => U) Line.omegaF) (e+72) := by
  have b : depth (rename (fun _ => U) Line.regionF) ≤ 800 :=
    (depth_rename ..).le.trans Line.region_depth
  rw [Line.regionF,Line.rename_and,Line.rename_and,Line.rename_and] at r b
  obtain ⟨q,u⟩ := narrow _ r b
  obtain ⟨z,v⟩ := narrow _ q u
  exact (narrow _ z v).1

def omegaBody (X V : Fin n) :=
  andF (.mem X V) (andF (AddAdvance.induct X) (numbers X))

private theorem usePair {v i g : HF.Formula (n+1)}
    (smh : depth (andF v (andF i g)) ≤ 120) (sm : depth p ≤ 1000)
    (t : Pf (g :: i :: andF v (andF i g) :: Γ.map (rename Fin.succ)) (rename Fin.succ p) d) :
    Pf (andF v (andF i g) :: Γ.map (rename Fin.succ)) (rename Fin.succ p) (max d 48+6) := by
  let h := andF v (andF i g)
  let Θ := h :: Γ.map (rename Fin.succ)
  have q : Pf Θ h 0 := get List.mem_cons_self
  have both : Pf Θ (andF i g) 24 := q.right (fit (by omega))
  have gh : price (andF i g) ≤ K := fit (by rw [GraphKit.depth_and] at smh; omega)
  have a := both.left gh
  have b := both.right gh
  apply (a.cut ((extra i b).cut t)).enlarge
  · simp only [GraphKit.depth_and] at smh
    simp only [price,depth,depth_rename,K]
    omega
  · omega

/-- Extract the actual omega witness and cut its two facts into the
induction as height-zero hypotheses. -/
theorem withDomain (r : Pf Γ (rename (fun _ => U) Line.regionF) e)
    (sm : depth p ≤ 1000)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ {X : Fin m}, Domain Δ X → Pf Δ (rename f p) d) :
    Pf Γ p (max d e + 200) := by
  let h := omegaBody (0 : Fin (n+1)) U.succ
  have w : Pf Γ (ex h) (e+72) := by
    have w := omegaPart r
    rw [Line.omegaF,Line.rename_ex,Line.rename_and,Line.rename_and] at w
    exact w
  have smh : depth h ≤ 120 := of_decide_eq_true rfl
  have f := usePair (Γ:=Γ) (p:=p) (d:=d) (v:=.mem 0 U.succ) (i:=AddAdvance.induct 0) (g:=numbers 0) smh sm
    (body (fun _ k => .tail _ (.tail _ (bind Γ h _ k))) (X:=0)
      ⟨get (.tail _ List.mem_cons_self),get List.mem_cons_self⟩)
  exact pad (w.exE (q:=p) f (room (by rw [GraphKit.depth_ex]; omega)) (room (by omega))) (by omega)

/-- Read a paid test in the current slots. The extension from a single
parameter is the actual one used to place the decoder input list. -/
theorem paid (a : Force.extend θ DecoderLookup.inputs Γ)
    (i : P ∈ DecoderLookup.tests) : Order.closed n (RawSeparate.sepF P) ∈ Γ := by
  have m : RawSeparate.sepF P ∈ DecoderLookup.laws := List.mem_map_of_mem i
  have h := a (closedAtInput (RawSeparate.sepF P)) (List.mem_map_of_mem m)
  rw [closedAtInput,Line.rename_comp,show θ ∘ Fin.elim0 = Fin.elim0 from
    funext fun j => j.elim0] at h
  exact h

theorem Progressive.fromRegion (a : Progressive Γ P σ d) (env : Order.EqEnv Γ)
    (r : Pf Γ (rename (fun _ => U) Line.regionF) e)
    (inputs : Force.extend θ DecoderLookup.inputs Γ)
    (i : before P ∈ DecoderLookup.tests) (t : Pf Γ (number y) 512) :
    Pf Γ (test P σ y) (max (d+16384) e + 200) := by
  have h : depth (before P) ≤ 1000 := (DecoderLookup.small i).trans (by decide)
  apply withDomain r (by rw [test,depth_rename]; rw [beforeDepth] at h; omega)
  intro m Δ f ext X w
  have a' : Progressive Δ P (f ∘ σ) d := fun j => a (Force.comp ext j)
  rw [renameTest]
  exact a'.induct (env.map ext) w h (paid (Force.comp inputs ext) i) (carry ext t)

/-- The two graphs and their common cut. The last slot is unused. -/
def agrees : HF.Formula 5 :=
  .imp (.mem 0 3) (.all (DecoderLookup.iffF (entry 2 1 0) (entry 3 1 0)))

theorem agreementShape : before agrees = DecoderLookup.agreementTest := rfl

theorem agreementAt (σ : Fin 4 → Fin n) (y : Fin n) :
    test agrees σ y = .imp (.mem y (σ 2))
      (.all (DecoderLookup.iffF (entry (σ 0).succ y.succ 0) (entry (σ 1).succ y.succ 0))) := rfl

theorem agreementPaid : before agrees ∈ DecoderLookup.tests := by
  rw [agreementShape]
  exact List.mem_append_right _ (.tail _ List.mem_cons_self)

/-- The agreement induction required when comparing two retained
history graphs. Only the local comparison premise remains. -/
theorem agreement (a : Progressive Γ agrees σ d) (env : Order.EqEnv Γ)
    (r : Pf Γ (rename (fun _ => U) Line.regionF) e)
    (inputs : Force.extend θ DecoderLookup.inputs Γ) (t : Pf Γ (number y) 512) :
    Pf Γ (.imp (.mem y (σ 2))
      (.all (DecoderLookup.iffF (entry (σ 0).succ y.succ 0) (entry (σ 1).succ y.succ 0))))
      (max (d+16384) e + 200) :=
  a.fromRegion env r inputs agreementPaid t

end Q5Bounds.Frontend.SetProof.Strong
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeStrongAgreement

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowMPNode
section



/-! # The numerical witnesses and the implication used by the MP row -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Strong (Pf K ap get extra pad carry raise room fit bind)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {p q r : HF.Formula n} {U D g h a b c i j x s : Fin n}

open Search.Reflection.Operation.Forward.Joint.Lookup (rows)
open Children (up bindSlots answer)
open Recognize (inside child site twoChildren budget)
open private join from Hub.CodeLogicRowEquality

abbrev laws := rows [DecoderLookup.mpTest]
abbrev branch := HF.Formula.eq 5 3 :: Rejection.tableOf laws
abbrev shifted : Fin 6 → Fin 21 := up 4 ∘ site

def readImp (D c b a : Fin n) := rename (Decoder.four D c b a) decoder.imp

/-- Four witnesses l, r, B, C. The last test uses just the numerical parser. -/
def parsed : HF.Formula 21 :=
  andF (child shifted 11 3 1) (andF (child shifted 11 2 0)
    (andF (number 14) (readImp (shifted 3) 0 1 14)))

abbrev opened := inside branch 4 parsed

def Needed := Pf branch (bindSlots 4 parsed) (2^245)

def arrow (U D c b a s : Fin n) :=
  let read := fun i => rename (Decoder.four U D i s) Line.satF
  (read c).imp ((read b).imp (read a))

def Logical := Pf opened (arrow (shifted 2) (shifted 3) 0 1 14 13) (2^245)

theorem readDepth (D c b a : Fin n) : depth (readImp D c b a) ≤ 300 := by
  rw [readImp,depth_rename]
  decide +kernel

theorem parsedDepth : depth parsed ≤ 950 := by
  have u := Recognize.childDepth shifted 11 3 1
  have v := Recognize.childDepth shifted 11 2 0
  have t := readDepth (shifted 3) 0 1 14
  simp only [parsed,depth_and,DecoderLookup.numberDepth]
  omega

private theorem release (k : Nat) {x y : HF.Formula (n+k)}
    (a : Pf Γ (bindSlots k x) d)
    (inSize : depth x + 3*k ≤ 2000) (outSize : depth y + 3*k ≤ 2000)
    (b : Pf (inside Γ k x) y e) :
    Pf Γ (bindSlots k y) (max d e+60*k+3) := by
  induction k generalizing e with
  | zero =>
    rw [inside] at b
    rw [bindSlots] at a ⊢
    exact pad (ap (Recognize.close (by omega) (by omega) b) a) (by omega)
  | succ k ih =>
    rw [inside] at b
    have h := (Recognize.topField Γ k (ex x)).exE (q:=ex y)
      (b.exFresh (fit (by rw [depth_ex]; omega)))
      (room (by rw [depth_ex]; omega)) (room (by rw [depth_ex]; omega))
    exact pad (ih (x:=ex x) (y:=ex y) a (by rw [depth_ex]; omega)
      (by rw [depth_ex]; omega) h) (by omega)

theorem atNode :
    Pf opened (number 1) 512 ∧ Pf opened (number 0) 512 ∧
    Pf opened (number 14) 512 ∧ Pf opened (readImp (shifted 3) 0 1 14) 96 := by
  have t := Recognize.topField branch 4 parsed
  have z := parsedDepth
  unfold parsed at t z
  obtain ⟨l,u,i⟩ := Quantified.separate t z
  obtain ⟨r,w,j⟩ := Quantified.separate u i
  obtain ⟨a,h,_⟩ := Quantified.separate w j
  have guard {y v : Fin 21} {d : Nat} (c : Pf opened (child shifted 11 y v) d) :
      Pf opened (number v) (d+72) := by
    have sm := Recognize.childDepth shifted 11 y v
    unfold Recognize.child at c sm
    obtain ⟨_,c,sm⟩ := Quantified.separate c (sm.trans (by decide))
    obtain ⟨_,c,sm⟩ := Quantified.separate c sm
    exact (Quantified.separate c sm).1
  exact ⟨pad (guard l) (by decide),pad (guard r) (by decide),
    pad a (by decide),pad h (by decide)⟩

/-- The exact second field of Rejection.TestsFor for the registered row. -/
theorem fromLogical (p : Needed) (m : Logical) :
    Children.D (.eq 5 3 :: Rejection.tableOf laws) (twoChildren site 10 9 7) budget := by
  let q := Recognize.mpFacts shifted 14 13 11 3 2 1 0
  have sm : depth q ≤ 950 := (Recognize.mpAt shifted 14 13 12 11 3 2 1 0).input
  have t := Recognize.topField branch 4 parsed
  have z := parsedDepth
  unfold parsed at t z
  obtain ⟨l,u,i⟩ := Quantified.separate t z
  have r := (Quantified.separate u i).1
  have c : Pf opened q (2^245+48) := join (pad l (by decide)) (pad r (by decide)) m sm
  exact pad (release 4 (x:=parsed) (y:=q) p (by have := parsedDepth; omega)
    (by omega) c) (by decide)

end Q5Bounds.Frontend.SetProof.Row.MP
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowMPNode

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowMPHistory
section


/-! # Opening the actual satisfaction formula and restricting its histories -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Strong (Pf K ap get extra pad carry raise room fit bind)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {p q r : HF.Formula n} {U D g h a b c i j x s : Fin n}

open DecoderLookup (iffF iffDepth entryDepth)
open Q5Bounds.Choice.SetForcing

def fixedStep : HF.Formula 5 :=
  (decoder.recursion (fun _ _ : Unit => False)).formula 0 1 2 3 4

def step (U D g i x : Fin n) := rename (Atomic.five U D g i x) fixedStep

def point (U D g i : Fin n) : HF.Formula n :=
  .all (iffF (entry g.succ i.succ 0) (step U.succ D.succ g.succ i.succ 0))

def hist (U D g i : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 i.succ) (point U.succ D.succ g.succ 0))

def sat (U D i x : Fin n) :=
  ex (andF (hist U.succ D.succ 0 i.succ) (step U.succ D.succ 0 i.succ x.succ))

theorem stepMap (f : Fin n → Fin m) (U D g i x : Fin n) :
    rename f (step U D g i x) = step (f U) (f D) (f g) (f i) (f x) := by
  rw [step,Line.rename_comp,Atomic.mapFive]
  rfl

theorem pointMap (f : Fin n → Fin m) (U D g i : Fin n) :
    rename f (point U D g i) = point (f U) (f D) (f g) (f i) := by
  simp only [point,iffF,Line.rename_and,rename,Order.renameEntry,stepMap]
  rfl

theorem histMap (f : Fin n → Fin m) (U D g i : Fin n) :
    rename f (hist U D g i) = hist (f U) (f D) (f g) (f i) := by
  rw [hist,rename,rename,rename,pointMap]
  rfl

theorem satMap (f : Fin n → Fin m) (U D i x : Fin n) :
    rename f (sat U D i x) = sat (f U) (f D) (f i) (f x) := by
  rw [sat,Line.rename_ex,Line.rename_and,histMap,stepMap]
  rfl

open private Decoder.test from Hub.ClassCost
open private Line.rename_or from Hub.ClassCost

theorem stepEq (U D g i x : Fin n) : step U D g i x = Decoder.test decoder U D g i x := by
  change rename (Atomic.five U D g i x) (Decoder.test decoder 0 1 2 3 4) = _
  simp only [Decoder.test,Line.rename_and,Line.rename_ex,Line.rename_or,rename,Order.renameEntry,
    Order.renameOrdered,Line.rename_comp,SetArithmetic.two_map,SetArithmetic.three_map,Decoder.four_map]
  rfl

private theorem canonical : Line.satF = sat 0 1 2 3 := by
  simp only [sat,hist,point,stepEq]
  rfl

theorem satAt (U D i x : Fin n) : rename (Decoder.four U D i x) Line.satF = sat U D i x := by
  rw [canonical,satMap]
  rfl

theorem stepDepth (U D g i x : Fin n) : depth (step U D g i x) = 177 := by
  rw [step,depth_rename]
  decide +kernel

theorem pointDepth (U D g i : Fin n) : depth (point U D g i) = 182 := by
  rw [point,depth,iffDepth,stepDepth,entryDepth]
  decide

theorem histDepth (U D g i : Fin n) : depth (hist U D g i) = 184 := by
  rw [hist,depth,depth,pointDepth,depth]
  decide

theorem satDepth (U D i x : Fin n) : depth (sat U D i x) = 189 := by
  rw [sat,depth_ex,depth_and,histDepth,stepDepth]
  decide

theorem atPoint (v : Pf Γ (hist U D g i) d) (l : Pf Γ (.mem j i) e) :
    Pf Γ (point U D g j) (max (d+2) e + 1) := by
  have z : price (hist U D g i) ≤ K := fit ((histDepth ..).le.trans (by decide))
  have t := (v.allE j).enlarge (max_le le_rfl z) le_rfl
  rw [rename,rename,pointMap] at t
  exact ap t l

theorem atEntry (v : Pf Γ (point U D g i) d) (x : Fin n) :
    Pf Γ (iffF (entry g i x) (step U D g i x)) (d+2) := by
  have t := (v.allE x).enlarge (max_le le_rfl
    (fit ((pointDepth U D g i).le.trans (by decide)))) le_rfl
  simp only [iffF,Line.rename_and,rename,Order.renameEntry,stepMap] at t
  exact t

theorem read (v : Pf Γ (point U D g i) d) (l : Pf Γ (entry g i x) e) :
    Pf Γ (step U D g i x) (max (d+26) e + 1) := by
  have t := atEntry v x
  have z : price (iffF (entry g i x) (step U D g i x)) ≤ K :=
    fit (by rw [iffDepth,entryDepth,stepDepth]; decide)
  exact ap (t.left z) l

theorem write (v : Pf Γ (point U D g i) d) (l : Pf Γ (step U D g i x) e) :
    Pf Γ (entry g i x) (max (d+26) e + 1) := by
  have t := atEntry v x
  have z : price (iffF (entry g i x) (step U D g i x)) ≤ K :=
    fit (by rw [iffDepth,entryDepth,stepDepth]; decide)
  exact ap (t.right z) l

theorem emit (v : Pf Γ (hist U D g i) d) (l : Pf Γ (step U D g i x) e) :
    Pf Γ (sat U D i x) (max d e+36) := by
  apply Deriv.exI g _ (fit ((satDepth ..).le.trans (by decide)))
  rw [Line.rename_and,histMap,stepMap]
  exact v.andI l (fit (by rw [depth_and,histDepth,stepDepth]; decide))

theorem obtainStep (t : Pf Γ (sat U D i x) d) (sm : depth q ≤ 1000)
    (run : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ {g : Fin m}, Pf Δ (hist (f U) (f D) g (f i)) 24 →
        Pf Δ (step (f U) (f D) g (f i) (f x)) 24 → Pf Δ (rename f q) e) :
    Pf Γ q (max d e+48) := by
  let w := andF (hist U.succ D.succ 0 i.succ) (step U.succ D.succ 0 i.succ x.succ)
  have p : Pf (w :: Γ.map (rename Fin.succ)) w 0 := get List.mem_cons_self
  have r : price w ≤ K := fit (by unfold w; rw [depth_and,histDepth,stepDepth]; decide)
  exact t.exE (run (bind Γ w) (p.left r) (p.right r))
    (room ((satDepth ..).le.trans (by decide))) (room (by omega))

end Q5Bounds.Frontend.SetProof.Row.MP
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowMPHistory
