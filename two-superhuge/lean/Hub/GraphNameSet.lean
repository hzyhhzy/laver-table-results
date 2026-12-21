import Q5Bounds.Choice.RankNames
import Hub.GraphCertificate
import Q5Bounds.Choice.InternalForcing
import Q5Bounds.Q5.Lower.Superhuge
import Hub.LogicCost
import Q5Bounds.Theory.Arithmetic
import Hub.GenericZFDC
import Hub.GenericZFDCFailure
import Two.Pair
import Hub.GraphHierarchyZF
import Q5Bounds.Q5.Lower.Setup

-- BEGIN Q5Bounds.Q5.Lower.GraphNameSet
section



/-! # A uniform name carrier in the pure membership language

Use the same singleton tags as the full iteration. A single ground
set closed under children certifies the hereditary condition. -/
noncomputable section
namespace Q5Bounds.Q5.Lower.GraphKit.NameTests
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename two)
open private Q5Bounds.Choice.SetForcing.RankNames.hereditary
  from Q5Bounds.Choice.RankNames

def eligible : HF.Formula 2 :=
  andF (Orders.inLevelF 0 1)
    (ex (andF (rename (two 0 2) (Orders.setF Orders.carrierF))
      (Q5Bounds.Choice.SetForcing.RankNames.hereditary 1 0)))

def nameSet := Orders.setF eligible

theorem eligible_depth : depth eligible ≤ 450 := by
  have ca : depth Orders.carrierF ≤ 420 :=
    (Orders.dep_relation (1 : Fin 2) 0 0).trans (show 380 ≤ 420 by decide)
  have decl := Orders.dep_set Orders.carrierF ca
  have tagged : depth (Q5Bounds.Choice.SetForcing.RankNames.hereditary 1 0 : HF.Formula 3)
      ≤ 200 := by decide +kernel
  have rank := Orders.dep_in (0 : Fin 2) 1
  simp only [eligible,depth_and,depth_ex,depth_rename]
  omega

private theorem set_depth (φ : HF.Formula 2) (h : depth φ ≤ 450) :
    depth (Orders.setF φ) ≤ 460 := by
  simp only [Orders.setF,depth,depth_and,depth_rename]
  omega

theorem names_depth : depth nameSet ≤ 460 := set_depth _ eligible_depth

end Q5Bounds.Q5.Lower.GraphKit.NameTests
end
-- END Q5Bounds.Q5.Lower.GraphNameSet

-- BEGIN Q5Bounds.Q5.Lower.GraphTable
section



/-! # Sets coding the atomic forcing relations

A table is a set of triples ((p,x),y). Restrict the arguments to
conditions in C and names in N. Only the defining sentence of a table
has to be moved by the finite graph.
-/
namespace Q5Bounds.Q5.Lower.GraphKit.Table
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename)
open Q5Bounds.Choice.SetForcing.Atomic (five)

variable {n : Nat}

def hasF (t p x y : Fin n) : HF.Formula n :=
  ex (andF (ordered p.succ x.succ 0) (entry t.succ 0 y.succ))

def specF (φ : HF.Formula 5) : HF.Formula 4 :=
  -- Start with t, C, D, N. Introduce p, x, y.
  .all (.imp (.mem 0 2) (.all (.imp (.mem 0 5) (.all (.imp (.mem 0 6)
    (Superhuge.both (hasF 3 2 1 0) (rename (five 2 1 0 4 5) φ)))))))

private def testF (φ : HF.Formula 5) : HF.Formula 3 :=
  -- first slots are w,C,D. Seek p,x,y,u with u=(p,x), w=(u,y).
  ex (ex (ex (ex (andF (ordered 3 2 0)
    (andF (ordered 0 1 4) (rename (five 3 2 1 5 6) φ))))))

end Q5Bounds.Q5.Lower.GraphKit.Table
end
-- END Q5Bounds.Q5.Lower.GraphTable

-- BEGIN Q5Bounds.Q5.Lower.UniformOrderFit
section

namespace Q5Bounds.Q5.Lower.GraphKit.Orders
open LaverWA0 VonNeumannArithmetic

private theorem bounds (A B : HF.Formula 2) (C D : HF.Formula 3)
    (a : depth A ≤ 420) (b : depth B ≤ 420) (c : depth C ≤ 430) (d : depth D ≤ 430) :
    ∀ t ∈ [Clause.reflect (setF A), Clause.move (setF A), Clause.reflect (setF B),
      Clause.move (setF B), Clause.move C, Clause.move D],
      t.complexity ≤ 430 ∧ t.arity ≤ 3 := by
  simp only [List.forall_mem_cons,Clause.complexity,Clause.arity]
  exact ⟨⟨dep_set A a,by decide⟩,⟨dep_set A a,by decide⟩,⟨dep_set B b,by decide⟩,
    ⟨dep_set B b,by decide⟩,⟨c,by decide⟩,⟨d,by decide⟩,fun _ e => nomatch e⟩

theorem clause_bounds : ∀ t ∈ clauses, t.complexity ≤ 430 ∧ t.arity ≤ 3 := by
  have en : depth (entry 0 1 2 : HF.Formula 3) ≤ 430 := by decide +kernel
  exact bounds carrierF edgeF (cutF 0 1 2) (entry 0 1 2)
    ((dep_relation (1 : Fin 2) 0 0).trans (show 380 ≤ 420 by decide)) dep_edge
    ((dep_cut (0 : Fin 3) 1 2).trans (show 70 ≤ 430 by decide)) en

theorem fit {L : Nat} (enough : 430 ≤ L) : Fixed.Fits clauses L :=
  ⟨by rw [clauses_length]; omega,fun c h => ⟨(clause_bounds c h).1.trans enough,
    (clause_bounds c h).2.trans (by omega)⟩⟩

end Q5Bounds.Q5.Lower.GraphKit.Orders
end
-- END Q5Bounds.Q5.Lower.UniformOrderFit

-- BEGIN Q5Bounds.Q5.Lower.NameClauses
section



/-! # A finite list for internal codes and assignments

The satisfaction code, the assignment and even its length are objects
of the ground structure. No quantifier over external formulas occurs
in the transfer of the two signed forcing tests. -/
namespace Q5Bounds.Q5.Lower.GraphKit
open LaverWA0

structure NameTests where
  carrier : HF.Formula 2
  sequences : HF.Formula 2
  domain : HF.Formula 2
  check : HF.Formula 3
  positive : HF.Formula 4
  negative : HF.Formula 4

namespace NameTests
variable (S : NameTests)

def additional : List Clause :=
  [.reflect S.carrier,.move S.carrier,.reflect S.sequences,.move S.sequences,
   .move (.mem 0 1 : HF.Formula 2),.move S.domain,.move S.check,.move S.positive,.move S.negative]

def clauses := Orders.clauses ++ S.additional

def peak := max (max (depth S.carrier) (depth S.sequences))
  (max (max (depth S.domain) (depth S.check)) (max (depth S.positive) (depth S.negative)))

theorem count : S.clauses.length = 15 := rfl

theorem cost : ∀ c ∈ S.clauses, c.complexity ≤ max 430 S.peak ∧ c.arity ≤ 4 := by
  intro c h
  rcases List.mem_append.mp h with h | h
  · have hc := Orders.clause_bounds c h
    exact ⟨hc.1.trans (Nat.le_max_left _ _),hc.2.trans (by decide)⟩
  simp only [additional,List.mem_cons,List.not_mem_nil] at h
  unfold peak
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h
  all_goals try contradiction
  all_goals simp only [Clause.arity,Clause.complexity,depth]
  all_goals omega

theorem fit {L : Nat} (room : 430 ≤ L) (h : S.peak ≤ L) : Fixed.Fits S.clauses L :=
  ⟨by rw [S.count]; omega, fun c e =>
    ⟨(S.cost c e).1.trans (max_le room h),(S.cost c e).2.trans (by omega)⟩⟩

end NameTests
end Q5Bounds.Q5.Lower.GraphKit
end
-- END Q5Bounds.Q5.Lower.NameClauses

-- BEGIN Q5Bounds.Q5.Lower.NameSigns
section


/-! # The four slots of a signed forcing test -/

namespace Q5Bounds.Q5.Lower.GraphKit.NameTests
open LaverWA0.SetArithmetic (three)

variable {V : Type}

def four (a b c d : V) : Fin 4 → V := Fin.cases a (three b c d)

end Q5Bounds.Q5.Lower.GraphKit.NameTests
end
-- END Q5Bounds.Q5.Lower.NameSigns

-- BEGIN Q5Bounds.Q5.Lower.Frontend.RealizeTests
section







/-! # A finite family of tests for forcing transfer

To transfer any formula over a bounded set of names we use the eight
operations on relations. Nesting tags in the first argument lets one
four-place test carry all eight. Tags use the empty set and the critical
ordinal, whose images are empty and nonempty respectively.
-/
noncomputable section
namespace Q5Bounds.Frontend.Source.Forcing.Realize
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Q5.Lower GraphKit
open Q5Bounds.DoughertyJech.Embeddings.Relations
open SetArithmetic (two three rename)
variable {V : Type}

abbrev Test4 := HF.Formula 4

def branch (A B : Test4) : Test4 :=
  ex (ex (andF (ordered 1 0 2)
    (orF (andF (empty 1) (rename (NameTests.four 0 3 4 5) A))
         (andF (.imp (empty 1) .bot) (rename (NameTests.four 0 3 4 5) B)))))

def op (i : Basic) : Test4 := resultF i 0 1 2 3

def operations := branch
  (branch (branch (op .bot) (op .imp)) (branch (op .eq) (op .mem)))
  (branch (branch (op .all) (op .first)) (branch (op .lift) (op .const)))

def checkTest : Test4 := rename (three 0 1 2) Checks.formula

def tables := branch (branch (Table.specF atomic.equal) (Table.specF atomic.member))
  (branch (closedF 0) checkTest)

/-- The witness S contains every subset of a sufficiently high level.
Pair closure permits iterated tagging even for subsets of the level. -/
def bound : HF.Formula 2 :=
  andF (closedF 0) <| ex <| andF (.mem 2 0) <|
    andF (rename (fun _ => 0) Orders.regular) <|
    ex (andF (rename (two 0 1) levelFormula) (.all (.imp (subF 1 0) (.mem 0 3))))

def tests : NameTests :=
  ⟨NameTests.nameSet, bound, subF 0 1, ordered 0 1 2, operations, tables⟩

theorem four_map {n : Nat} (ρ : Fin n → V) (a b c d : Fin n) :
    ρ ∘ NameTests.four a b c d = NameTests.four (ρ a) (ρ b) (ρ c) (ρ d) :=
  funext (Fin.cases rfl fun i => congrFun (SetArithmetic.three_map ρ b c d) i)

end Q5Bounds.Frontend.Source.Forcing.Realize
end
-- END Q5Bounds.Q5.Lower.Frontend.RealizeTests

-- BEGIN Q5Bounds.Q5.Lower.GraphSentence
section




namespace Q5Bounds.Q5.Lower.GraphKit
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename two)

namespace Premise

def atIndex {n : Nat} (P : HF.Formula 1) (i : Fin n) : HF.Formula n := rename (fun _ => i) P
def aboveOmega : HF.Formula 1 := ex (andF (.mem 0 1) (.all (andF (.imp (.mem 0 1) (number 0)) (.imp (number 0) (.mem 0 1)))))
def downward : HF.Formula 1 := .all (.all (.imp (entry 2 1 0) (.all (.imp (.mem 0 2) (ex (entry 4 1 0))))))
def stages (P : HF.Formula 1) : HF.Formula 8 :=
  andF (atIndex P 1) <| andF (atIndex P 2) <| andF (atIndex P 3) <|
    andF (atIndex P 4) <| andF (atIndex P 5) (atIndex P 6)
def chain : HF.Formula 8 :=
  andF (.mem 1 2) <| andF (.mem 2 3) <| andF (.mem 3 4) <|
    andF (.mem 4 5) (.mem 5 6)
/-- Extra stages needed by the two earlier master conditions. The
three fresh slots are the image Y, its preimage z, and the first image
λ of κ. The old slots, shifted by 3, retain E,κ,u,τ,a,v,b,L.
No relation between Y and u is needed. -/
noncomputable def bridgeBody : HF.Formula 11 :=
  let P := Q5Bounds.Frontend.Source.Forcing.Realize.dcStage
  andF (andF (atIndex P 2) (andF (atIndex P 1) (atIndex P 0))) <|
    andF (andF (.mem 4 1) (andF (.mem 1 2) (andF (.mem 2 0)
      (andF (.mem 0 6) (.mem 2 5))))) <|
        andF (entry 3 4 2) (andF (entry 3 2 6) (entry 3 1 0))

noncomputable def bridge : HF.Formula 8 := ex (ex (ex bridgeBody))

noncomputable def arrows : HF.Formula 8 :=
  andF (andF (twoStep 0 1 3) bridge) (andF (entry 0 2 5) (entry 0 4 6))
def fixed : HF.Formula 8 :=
  andF (rename (two 7 1) levelFormula) (.all (.imp (.mem 0 8) (entry 1 0 0)))
noncomputable def data (P laws : HF.Formula 1) : HF.Formula 8 :=
  andF (stages P) <| andF chain <| andF arrows <| andF fixed <|
    andF (atIndex aboveOmega 1) <| andF (functional 0) <|
    andF (atIndex downward 0) (atIndex laws 0)
noncomputable def sentence (P laws : HF.Formula 1) : HF.Formula 0 :=
  ex (ex (ex (ex (ex (ex (ex (ex (data P laws))))))))

end Premise
end Q5Bounds.Q5.Lower.GraphKit
end
-- END Q5Bounds.Q5.Lower.GraphSentence

-- BEGIN Q5Bounds.Q5.Lower.Frontend.GenericZFDCStage
section




/-! # Requests and closed graph premise -/
noncomputable section
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Critical
open LaverWA0
open Q5Bounds.Q5.Lower.GraphKit

def requests : List Test := requirements ++ Clause.tests tests.clauses

def graph : HF.Formula 0 := Premise.sentence dcStage (Clause.laws tests.clauses)

end Q5Bounds.Frontend.Source.Forcing.Realize.Critical
end
-- END Q5Bounds.Q5.Lower.Frontend.GenericZFDCStage

-- BEGIN Q5Bounds.Q5.Lower.Frontend.RealizeCost
section


/-! # Cost of the tagged forcing tests -/
noncomputable section
namespace Q5Bounds.Frontend.Source.Forcing.Realize
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Q5.Lower GraphKit
open Q5Bounds.DoughertyJech.Embeddings.Relations

private theorem branch_depth {P Q : Test4} {n : Nat}
    (room : 40 ≤ n) (left : depth P ≤ n) (right : depth Q ≤ n) :
    depth (branch P Q) ≤ n + 14 := by
  have a : depth (ordered 1 0 2 : HF.Formula 6) ≤ 40 := by decide +kernel
  have b : depth (empty 1 : HF.Formula 6) ≤ 40 := by decide +kernel
  have dis (φ ψ : HF.Formula 6) : depth (orF φ ψ) = max (depth φ + 1) (depth ψ) + 1 := by
    change max (max (depth φ) 0 + 1) (depth ψ) + 1 = _
    rw [Nat.max_zero]
  simp only [branch,depth_ex,depth_and,depth_rename,dis,depth,Nat.max_zero]
  have u := max_le ((b.trans room).trans (Nat.le_succ n)) (Nat.succ_le_succ left)
  have v := max_le (Nat.succ_le_succ (b.trans room)) (Nat.succ_le_succ right)
  omega

private theorem op_depth (i : Basic) : depth (op i) ≤ 50 := by
  cases i <;> decide +kernel

private theorem operations_depth : depth operations ≤ 470 := by
  have u (i j) := branch_depth (by decide) (op_depth i) (op_depth j)
  have v (i j k l) := branch_depth (by decide) (u i j) (u k l)
  exact (branch_depth (by decide) (v .bot .imp .eq .mem) (v .all .first .lift .const)).trans
    (by decide)

private theorem spec_depth (φ : HF.Formula 5) :
    depth (Table.specF φ) = max 30 (depth φ) + 10 := by
  have code : depth (Table.hasF 3 2 1 0 : HF.Formula 7) = 30 := by decide +kernel
  simp only [Table.specF,Superhuge.both,depth,depth_and,depth_rename,code,Nat.zero_max]
  omega

private theorem tables_depth : depth tables ≤ 470 := by
  have a : depth (closedF 0 : Test4) ≤ 430 := by decide +kernel
  have b : depth checkTest ≤ 430 := by rw [checkTest,depth_rename]; exact Checks.small
  have c : depth (Table.specF atomic.equal) ≤ 430 := by rw [spec_depth]; decide +kernel
  have d : depth (Table.specF atomic.member) ≤ 430 := by rw [spec_depth]; decide +kernel
  exact (branch_depth (by decide) (branch_depth (by decide) c d)
    (branch_depth (by decide) a b)).trans (by decide)

private theorem bound_depth : depth bound ≤ 470 := by
  simp only [bound,depth_ex,depth_and,depth_rename,depth]
  decide +kernel

theorem peak : tests.peak ≤ 470 := by
  have d : depth (subF 0 1 : HF.Formula 2) ≤ 470 := by decide
  have c : depth (ordered 0 1 2 : HF.Formula 3) ≤ 470 := by decide +kernel
  exact max_le (max_le (NameTests.names_depth.trans (by decide)) bound_depth)
    (max_le (max_le d c) (max_le operations_depth tables_depth))

theorem fits : Fixed.Fits tests.clauses 470 := tests.fit (by decide) peak

end Q5Bounds.Frontend.Source.Forcing.Realize
end
-- END Q5Bounds.Q5.Lower.Frontend.RealizeCost

-- BEGIN Q5Bounds.Q5.Lower.Frontend.GenericZFDCInstall
section





/-! # Installing the finite list of critical forcing tests

The bound is for the entire setup. It is uniform in the proof length
and separate from the cost of deriving the guarded conclusion.
-/
noncomputable section
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Critical
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice (solution seqFormula dcFormula)
open Q5Bounds.Q5.Lower GraphKit
open SetArithmetic (three)
open private Q5Bounds.Frontend.Source.Forcing.Realize.Critical.lim
  from Q5Bounds.Q5.Lower.Frontend.GenericZFDCDepth

private theorem appendCost {ts us : List Test} {n k l}
    (a : size ts ≤ n) (b : size us ≤ k) (len : ts.length = l) :
    size (ts ++ us) ≤ max n k + 6*l := by
  rw [← len]
  exact (size_append ts us).trans (Nat.add_le_add_right (max_le_max a b) _)

private theorem consCost {t : Test} {ts : List Test} {n k}
    (a : t.size ≤ n) (b : size ts ≤ k) : size (t :: ts) ≤ max n k + 6 :=
  Nat.add_le_add_right (max_le_max a b) _

private theorem ambientCost {n} {P : HF.Formula n} {b} (h : depth P ≤ b) :
    (ambientTest P).size ≤ 8*b + 12*n + 50 :=
  (ambientTest_bound P).trans
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _) _)

private theorem innerCost : size (Orders.regularTests ++ stageTests) ≤ 5050 := by
  have tail (ts us : List Test) : size us ≤ size (ts ++ us) := by
    induction ts with
    | nil => rw [List.nil_append]
    | cons t ts ih =>
      rw [List.cons_append,size]
      exact (ih.trans (le_max_right _ _)).trans (Nat.le_add_right _ _)
  apply (tail (gapTests Orders.both) _).trans
  rw [← List.append_assoc]
  exact Orders.gap_cost

private theorem boundDepth (P : HF.Formula 1) (h : depth P ≤ 550) :
    depth (boundedStage P) ≤ 559 := by
  simp only [boundedStage,stageAbove,depth,depth_and,depth_rename,depth_ex]
  omega

private theorem gapsCost : size dcGapTests ≤ 5074 := by
  have p : ∀ (P : HF.Formula 1), depth P ≤ 580 → size (gapTests P) ≤ 4804 := by
    intro P h
    exact (gapTests_size P).trans (by omega)
  exact (appendCost (p _ stageDepth)
    (consCost (ambientCost (boundDepth _ goodHeadDepth)) innerCost)
      (show (gapTests dcStage).length = 3 from rfl)).trans (by decide)

theorem liftCost : size liftTests ≤ 5156 := by
  have p : ∀ (P : HF.Formula 2), depth P ≤ 620 → size (witnessTests P) ≤ 5132 := by
    intro P h
    exact (witness_cost P).trans (by omega)
  have witness := appendCost (p _ containerDepth) gapsCost
    (show (witnessTests container).length = 3 from rfl)
  exact (consCost (ambientCost Q5Bounds.Frontend.Source.Forcing.Realize.Critical.lim)
    witness).trans (by decide)

theorem ordersCost : size Orders.tests ≤ 5086 := by
  have bound := Clause.size_tests Orders.clause_bounds
  rw [Orders.clauses_length] at bound
  rw [Orders.tests_eq]
  exact (appendCost bound Orders.gap_cost
    (show (Clause.tests Orders.clauses).length = 6 from rfl)).trans (by decide)

theorem reqCost : size requirements ≤ 5420 := by
  have a := appendCost moveCost ordersCost (show moveTests.length = 6 from rfl)
  exact (appendCost a liftCost
    (show (moveTests ++ Orders.tests).length = 44 from rfl)).trans (by decide)

theorem count : (standard requests).length = 105 := rfl

theorem setupCost : size (standard requests) ≤ 5960 := by
  have bound : ∀ c ∈ tests.clauses, c.complexity ≤ 470 ∧ c.arity ≤ 4 :=
    fun c hc => ⟨(fits.clauses c hc).1,(tests.cost c hc).2⟩
  have clauses := Clause.size_tests bound
  rw [tests.count] at clauses
  have cost := appendCost reqCost clauses (show requirements.length = 81 from rfl)
  have le : ∀ t : List Test, size t ≤ 5906 → size (standard t) ≤ 5960 := by
    intro t h
    exact (standard_bound t).trans (by omega)
  exact le _ (cost.trans (by decide))

theorem install (L : Nat) : FiniteTest.Install (Fixed.setup requests) L := by
  apply GraphKit.install
  have room := Fixed.margin L
  exact (Nat.add_le_add_right setupCost 27).trans (by omega)

end Q5Bounds.Frontend.Source.Forcing.Realize.Critical
end
-- END Q5Bounds.Q5.Lower.Frontend.GenericZFDCInstall

-- BEGIN Q5Bounds.Q5.Lower.UniformBound
section


/-! # One guarded reflection proof for all proof lengths

The proof and the graph tests are independent of the proof code and
the length allowance. The table pays for the proof at invocation. -/

namespace Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive

namespace Fixed
open GuardedInput (Relation statement holds)
open Replay (localLimit)
open WholenessProof (lang)

variable {a : Sentence language} {R : Relation} {T : Theory lang} {L : Nat}

/-- No required behavior at malformed codes. -/
def Reads (T : Theory lang) (R : Relation) : Prop :=
  Arithmetic R ∧ ∀ {p : Matrix}, RawEndpoint.Bounded p → ∀ D : Request T p,
    ∀ n, holds R n (ProofCode.input D) → witnessed p n

def assertion (a : Sentence language) (R : Relation) : Sentence language :=
  FiniteTest.numeralLaw.imp (a.imp (statement R))

abbrev Proof (a : Sentence language) (R : Relation) :=
  HilbertDerivation RawKernel.Core [] (assertion a R)

/-- The guarded proof fixes the rank of the entire answer relation. -/
theorem width (D : Proof a R) (small : RawKernel.cost D ≤ localLimit L - 6) :
    formulaRank (statement R) + 12 ≤ capCost L := by
  have r : formulaRank (assertion a R) ≤ localLimit L - 6 := (RawKernel.rank_le D).trans small
  simp only [assertion,formulaRank] at r
  have low := Replay.localRoom L
  have grow : localLimit L + 12 ≤ capCost L := by
    change localLimit L + 12 ≤ 2 ^ (2 ^ localLimit L)
    have y : 2 ^ localLimit L < 2 ^ (2 ^ localLimit L) := Nat.lt_two_pow_self
    have z : localLimit L - 1 < 2 ^ (localLimit L - 1) := Nat.lt_two_pow_self
    have w : 2 ^ localLimit L = 2 ^ (localLimit L - 1) * 2 :=
      (congrArg (fun n : Nat => 2 ^ n) (Nat.sub_add_cancel (by omega : 1 ≤ localLimit L)).symm).trans
        (Nat.pow_succ ..)
    omega
  omega

theorem bound (h : ∃ m, 32 ≤ period m 1) (len : L ≤ symbolLimit)
    (test : Reads T R) (ready : FiniteTest.Install a L)
    (D : Proof a R) (small : RawKernel.cost D ≤ localLimit L - 6) :
    WitnessBound T (q5 h) L :=
  FiniteTest.boundFor h len (FiniteTest.install_reply ready D small) test.1
    (width D small) (fun hp E _ => test.2 hp E)

end Fixed
end Q5Bounds.Q5.Lower
end
-- END Q5Bounds.Q5.Lower.UniformBound

-- BEGIN Q5Bounds.Q5.Lower.Frontend.GenericZFDCReflection
section



/-! # The raw proof furnished by uniform reflection -/
noncomputable section
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Critical
open Q5Bounds.Q5.Lower
open LaverWA0.NumericalEndpoint (translate)

abbrev Script (R : Fixed.Check) := Fixed.Proof (Fixed.setup requests) (translate R)

end Q5Bounds.Frontend.Source.Forcing.Realize.Critical
end
-- END Q5Bounds.Q5.Lower.Frontend.GenericZFDCReflection
