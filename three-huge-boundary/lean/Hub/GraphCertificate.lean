import Q5Bounds.Embeddings.Certificate
import Hub.GraphHierarchyZF
import Hub.GraphRank
import Q5Bounds.Q5.Lower.GraphSize
import Q5Bounds.Choice.StageRecursion
import Q5Bounds.Choice.TermTest
import Hub.GenericZFDC
import Hub.LogicCost

-- BEGIN Q5Bounds.Q5.Lower.GraphCertificate
section




namespace Q5Bounds.Q5.Lower.GraphKit
open LaverWA0
open SetArithmetic (three)
open Q5Bounds.DoughertyJech.Embeddings
open Relations (Basic subF resultF)

def subTest : Test := ambientTest (subF 0 1 : HF.Formula 2)
def opTest (op : Basic) : Test := ambientTest (resultF op 0 1 2 3 : HF.Formula 4)

def certificateMoves : List Test :=
  subTest :: [.bot,.imp,.eq,.mem,.all,.first,.lift,.const].map opTest

def certificateTests : List Test := certificateMoves ++ fixedHierarchyTests

private theorem operationDepth (op : Basic) : depth (Relations.formula op) ≤ 42 := by
  cases op <;> decide +kernel

private theorem resultDepth (op : Basic) : depth (resultF op 0 1 2 3 : HF.Formula 4) ≤ 50 := by
  let φ : HF.Formula 5 :=
    SetArithmetic.rename (Fin.cases 0 (three 1 2 3)) (Relations.formula op)
  let q := VonNeumannArithmetic.andF (.mem 0 1) φ
  have d : depth φ ≤ 42 := (depth_rename _ _).le.trans (operationDepth op)
  have dq : depth q ≤ 45 := by
    unfold q
    rw [depth_and, depth]
    omega
  change depth (.all (VonNeumannArithmetic.andF (.imp (.mem 0 4) q) (.imp q (.mem 0 4)))) ≤ _
  rw [depth, depth_and, depth, depth, depth, depth]
  omega

private theorem operations_size (ops : List Basic) :
    size (ops.map opTest ++ fixedHierarchyTests) ≤ 498 + 6 * ops.length := by
  induction ops with
  | nil =>
    rw [List.map_nil,List.nil_append]
    exact fixedHierarchyTests_size.trans (by decide)
  | cons op rest ih =>
    rw [List.map_cons,List.cons_append,List.length_cons,size]
    have operation : (opTest op).size ≤ 498 := by
      have d := resultDepth op
      apply (ambientTest_bound (resultF op 0 1 2 3 : HF.Formula 4)).trans
      omega
    omega

/-- Nine moves extend the eight fixed hierarchy tests. -/
theorem certificateTests_size : size certificateTests ≤ 552 := by
  have sub : subTest.size ≤ 498 := (ambientTest_bound (subF 0 1 : HF.Formula 2)).trans
    (by decide +kernel)
  rw [certificateTests,certificateMoves,List.cons_append,size]
  refine Nat.add_le_add_right (show _ ≤ 546 from ?_) 6
  exact max_le (sub.trans (by decide)) (operations_size _)

end Q5Bounds.Q5.Lower.GraphKit
end
-- END Q5Bounds.Q5.Lower.GraphCertificate

-- BEGIN Q5Bounds.Q5.Lower.GraphGaps
section


namespace Q5Bounds.Q5.Lower.GraphKit
open LaverWA0
open SetArithmetic (rename two)
open VonNeumannArithmetic (ex andF)

def stageAbove (P : HF.Formula 1) : HF.Formula 2 :=
  andF (.mem 1 0) (rename (fun _ => 0) P)

def boundedStage (P : HF.Formula 1) : HF.Formula 2 :=
  ex (andF (.mem 0 2) (rename (two 0 1) (stageAbove P)))

def gapTests (P : HF.Formula 1) : List Test :=
  [ambientTest P, failureTest (.imp (stageAbove P) .bot), ambientTest (boundedStage P)]

theorem gapTests_append (P : HF.Formula 1) (ts : List Test) :
    size (gapTests P ++ ts) ≤ max (8 * depth P + 164) (size ts + 18) := by
  have first := ambientTest_bound P
  have second := failureTest_bound (.imp (stageAbove P) .bot)
  have third := ambientTest_bound (boundedStage P)
  have a : depth (stageAbove P) = depth P + 3 := by
    change max 0 (max (depth (rename (m := 2) (fun _ => 0) P)) 0 + 1) + 1 + 1 = _
    rw [depth_rename]; omega
  have b : depth (boundedStage P) = depth P + 9 := by
    let Q := rename (two (0 : Fin 3) 1) (stageAbove P)
    have q : depth Q = depth P + 3 := (depth_rename ..).trans a
    change max (max (max (max 0 (max (depth Q) 0 + 1) + 1) 0 + 1) 0 + 1 + 1) 0 + 1 = _
    omega
  rw [depth,a,depth] at second
  rw [b] at third
  rw [gapTests,List.cons_append,List.cons_append,List.cons_append,List.nil_append,size,size,size]
  omega

theorem gapTests_size (P : HF.Formula 1) :
    size (gapTests P) ≤ 8 * depth P + 164 := by
  have h := gapTests_append P []
  rw [List.append_nil,show size [] = 24 by rfl] at h
  omega

end Q5Bounds.Q5.Lower.GraphKit
end
-- END Q5Bounds.Q5.Lower.GraphGaps

-- BEGIN Q5Bounds.Q5.Lower.GraphStages
section





namespace Q5Bounds.Q5.Lower.GraphKit
open LaverWA0

def stageTests := gapTests stage ++ (initialTests ++ certificateTests)

theorem stageTests_size : size stageTests ≤ 5000 := by
  have a : depth stageCase ≤ 500 := by decide +kernel
  have b : depth stage ≤ 510 := by
    have h : depth (Q5Bounds.Theory.ordinalFormula 0 : HF.Formula 1) ≤ 10 := by decide
    have h' : depth (.all (.imp (.mem 0 1) between) : HF.Formula 1) ≤ 10 := by decide
    rw [stage,depth_and,depth_and,show depth (.all stageCase) = depth stageCase + 1 from rfl]
    omega
  have c := initialTests_bound
  have h := size_append initialTests certificateTests
  rw [show initialTests.length = 4 from rfl] at h
  have small := certificateTests_size
  exact (gapTests_append stage _).trans (by omega)

end Q5Bounds.Q5.Lower.GraphKit
end
-- END Q5Bounds.Q5.Lower.GraphStages

-- BEGIN Q5Bounds.Q5.Lower.GraphOrdersRegular
section


noncomputable section
namespace Q5Bounds.Q5.Lower.GraphKit
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (two three rename)
open Q5Bounds.Theory (ordinalFormula)

namespace Orders

def boundF : HF.Formula 3 :=
  ex (andF (.mem 0 3) (.all (.all (.imp (.mem 1 4)
    (.imp (.mem 0 5) (.imp (entry 3 1 0) (.mem 0 2)))))))

def badF : HF.Formula 3 := andF (functional 0) (.imp boundF .bot)
def valueF : HF.Formula 3 := ex (andF (.mem 0 3) (entry 1 2 0))

/-- Use the specified syntax of the hierarchy, so this test is independent
of the particular ambient model and of choices of defining formulas. -/
def regular : HF.Formula 1 :=
  let test : HF.Formula 3 := .all (.imp (functional 0) (rename (three 0 1 3) boundF))
  andF (ordinalFormula 0) <| andF (ex (.mem 0 1)) <|
    andF (.all (.imp (.mem 0 1) (ex (andF (.mem 1 0) (.mem 0 2)))))
      (.all (.imp (.mem 0 1) (ex (andF (rename (two 0 1) levelFormula) test))))

def above : HF.Formula 2 :=
  ex (andF (.mem 1 0) (andF (.mem 0 2) (rename (fun _ => 0) regular)))

def limitStage : HF.Formula 1 :=
  andF regular (.all (.imp (.mem 0 1) above))

def both : HF.Formula 1 := andF stage limitStage

def regularTests : List Test :=
  [failureTest (.imp badF .bot), ambientTest badF, ambientTest valueF,
    ambientTest (entry 0 1 2 : HF.Formula 3), ambientTest above]

def gapsTests := gapTests both ++ regularTests ++ stageTests

end Orders
end Q5Bounds.Q5.Lower.GraphKit
end
end
-- END Q5Bounds.Q5.Lower.GraphOrdersRegular

-- BEGIN Q5Bounds.Q5.Lower.GraphOrdersSyntax
section




/-! # Fixed formulas for the term orders

The recursion used in the order construction is unchanged. We give
its level tests the fixed syntax of the graph hierarchy. This gives
one finite list of transfers for all regular source stages. -/
noncomputable section
namespace Q5Bounds.Q5.Lower.GraphKit.Orders
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (two rename)
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Term
open Q5Bounds.Choice.SetForcing.Certificate

variable {n : Nat}

def inLevelF (x θ : Fin n) : HF.Formula n :=
  ex (andF (rename (two 0 θ.succ) levelFormula) (.mem x.succ 0))

def regularF (σ : Fin n) := rename (fun _ => σ) regular
def coordinateF (σ : Fin n) := rename (fun _ => σ) (andF regular (.imp limitStage .bot))

def rawF : HF.Formula 1 :=
  let typed : HF.Formula 6 := andF (rowF 4 3 2 1 0) (andF (coordinateF 3)
    (andF (.mem 2 3) (andF (inLevelF 1 3) (inLevelF 0 3))))
  let rank : HF.Formula 4 := .imp (.mem 0 3) (.imp (inLevelF 0 2) (inLevelF 0 1))
  let index : HF.Formula 6 := .imp (hasF 5 4 2 1 0) (.mem 2 3)
  andF (.all (.imp (.mem 0 1) (ex (ex (ex (ex typed)))))) (andF
    (.all (.imp (regularF 0) (ex (andF (.mem 0 1) (.all rank)))))
    (.all (.imp (coordinateF 0) (ex (andF (.mem 0 1) (.all (.all (.all index))))))))

def cutF (p σ d : Fin n) : HF.Formula n :=
  let a : HF.Formula (n+1) := .mem 0 d.succ
  let b := andF (.mem 0 p.succ) (inLevelF 0 σ.succ)
  .all (andF (.imp a b) (.imp b a))

def stepF (g σ p q : Fin n) : HF.Formula n :=
  let old := ex (andF (cutF p.succ.succ.succ (Fin.succ (Fin.succ 0)) 0)
    (tripleF g.succ.succ.succ (Fin.succ (Fin.succ 0)) (Fin.succ 0) 0))
  andF (inLevelF p σ) <| andF (inLevelF q σ) <| andF (rename (fun _ => p) rawF)
    (.all (.imp (.mem 0 σ.succ) (.imp (coordinateF 0) (.all
      (.imp old (consistentF g.succ.succ p.succ.succ q.succ.succ 1 0))))))

def relationF (σ p q : Fin n) := StageTest.template stepF σ p q

def edgeF : HF.Formula 2 :=
  ex (ex (andF (ordered 1 0 2) (andF (relationF 3 1 0) (relationF 3 0 0))))

def carrierF : HF.Formula 2 := relationF 1 0 0

def setF (φ : HF.Formula 2) : HF.Formula 2 :=
  let q := rename (two (0 : Fin 3) 2) φ
  .all (andF (.imp (.mem 0 1) q) (.imp q (.mem 0 1)))

def tests := functionTests (setF carrierF) ++ functionTests (setF edgeF) ++
  [ambientTest (cutF 0 1 2 : HF.Formula 3), ambientTest (entry 0 1 2 : HF.Formula 3)] ++ gapsTests

end Q5Bounds.Q5.Lower.GraphKit.Orders
end
-- END Q5Bounds.Q5.Lower.GraphOrdersSyntax

-- BEGIN Q5Bounds.Q5.Lower.Frontend.GenericZFDCFormula
section




/-! # The ground formulas for a good head and cofinally many good heads -/
noncomputable section
namespace Q5Bounds.Frontend.Source.Forcing.Realize
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename two three)
open Q5Bounds.Q5.Lower.GraphKit

def dcOrder : HF.Formula 3 :=
  .all (.imp (.mem 0 3) (.imp (Orders.coordinateF 0)
    (ex (andF (rename (three 0 1 1) Checks.formula)
      (rename (three 2 3 0) allForceDC)))))

def goodHead : HF.Formula 1 :=
  andF Orders.limitStage <| ex <| ex <|
    andF (rename (two 0 2) (Orders.setF Orders.carrierF)) <|
    andF (rename (two 1 2) (Orders.setF Orders.edgeF)) dcOrder

def cofinalHeads : HF.Formula 1 :=
  .all (.imp (.mem 0 1) (ex (andF (.mem 1 0)
    (andF (.mem 0 2) (rename (fun _ => 0) goodHead)))))

end Q5Bounds.Frontend.Source.Forcing.Realize
end
-- END Q5Bounds.Q5.Lower.Frontend.GenericZFDCFormula

-- BEGIN Q5Bounds.Q5.Lower.Frontend.GenericZFDCGaps
section


/-! # The stage formula and its reflection tests -/
noncomputable section
namespace Q5Bounds.Frontend.Source.Forcing.Realize
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Q5.Lower.GraphKit

def dcStage : HF.Formula 1 := andF Orders.both (andF goodHead cofinalHeads)

def dcGapTests : List Test := gapTests dcStage ++
  ambientTest (boundedStage goodHead) :: (Orders.regularTests ++ stageTests)

end Q5Bounds.Frontend.Source.Forcing.Realize
end
-- END Q5Bounds.Q5.Lower.Frontend.GenericZFDCGaps

-- BEGIN Q5Bounds.Q5.Lower.GraphOrdersSize
section


/-! # Size of the fixed stage-order tests -/
namespace Q5Bounds.Q5.Lower.GraphKit.Orders
open LaverWA0 VonNeumannArithmetic

private theorem cons {t : Test} {ts : List Test} {n : Nat}
    (h : t.size ≤ n) (k : size ts ≤ n) : size (t::ts) ≤ n + 6 :=
  Nat.add_le_add_right (max_le h k) _

private theorem regular_cost : size regularTests ≤ 2000 := by
  have a := failureTest_bound (.imp badF .bot)
  have b := ambientTest_bound badF
  have c := ambientTest_bound valueF
  have d := ambientTest_bound (entry 0 1 2 : HF.Formula 3)
  have e := ambientTest_bound above
  have f : depth badF ≤ 150 := by decide +kernel
  have i : depth valueF ≤ 150 := by decide +kernel
  have j : depth (entry 0 1 2 : HF.Formula 3) ≤ 150 := by decide +kernel
  have k : depth above ≤ 150 := by
    simp only [above,depth_ex,depth_and,depth_rename,depth]
    decide +kernel
  rw [depth,depth] at a
  exact cons (a.trans (by omega)) (cons (b.trans (by omega)) (cons (c.trans (by omega))
    (cons (d.trans (by omega)) (cons (e.trans (by omega)) (show size [] ≤ 1970 by decide)))))

theorem gap_cost : size gapsTests ≤ 5050 := by
  have d : depth both ≤ 530 := by
    have a : depth stage ≤ 510 := by
      have x : depth stageCase ≤ 500 := by decide +kernel
      have y : depth (Q5Bounds.Theory.ordinalFormula 0 : HF.Formula 1) ≤ 10 := by decide
      have z : depth (.all (.imp (.mem 0 1) between) : HF.Formula 1) ≤ 10 := by decide
      rw [stage,depth_and,depth_and,show depth (.all stageCase) = depth stageCase + 1 from rfl]
      omega
    have b : depth limitStage ≤ 200 := by
      simp only [limitStage,above,depth,depth_and,depth_ex,depth_rename]
      decide +kernel
    rw [both,depth_and]
    omega
  have h := gapTests_size both
  have r := regular_cost
  have t := stageTests_size
  have k := size_append (gapTests both) regularTests
  have l := size_append (gapTests both ++ regularTests) stageTests
  rw [show (gapTests both).length = 3 by rfl] at k
  rw [show (gapTests both ++ regularTests).length = 8 by rfl] at l
  unfold gapsTests
  omega

end Q5Bounds.Q5.Lower.GraphKit.Orders
end
-- END Q5Bounds.Q5.Lower.GraphOrdersSize

-- BEGIN Q5Bounds.Q5.Lower.GraphOrderClauses
section




/-! # The six order tests as clauses on a single stored graph -/
namespace Q5Bounds.Q5.Lower.GraphKit.Orders
open LaverWA0 VonNeumannArithmetic

/-- Reflect and transfer each of the two order components. Transfer the
restriction operation and the predicate for an entry of the order. -/
def clauses : List Clause :=
  [.reflect (setF carrierF), .move (setF carrierF),
   .reflect (setF edgeF), .move (setF edgeF),
   .move (cutF 0 1 2 : HF.Formula 3), .move (entry 0 1 2 : HF.Formula 3)]

theorem clauses_length : clauses.length = 6 := rfl

theorem tests_eq : tests = Clause.tests clauses ++ gapsTests := rfl

theorem tests_mem (t : Test) :
    t ∈ tests ↔ t ∈ gapsTests ++ Clause.tests clauses := by
  rw [tests_eq,List.mem_append,List.mem_append,or_comm]

end Q5Bounds.Q5.Lower.GraphKit.Orders
end
-- END Q5Bounds.Q5.Lower.GraphOrderClauses

-- BEGIN Q5Bounds.Q5.Lower.UniformOrders
section



/-! # The cost of installing both orders and projections -/
namespace Q5Bounds.Q5.Lower.GraphKit.Orders

open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
variable {n : Nat}
theorem dep_raw : depth rawF ≤ 300 := by
  simp only [rawF,coordinateF,regularF,inLevelF,depth,depth_ex,depth_and,depth_rename]
  decide +kernel

theorem dep_cut (p σ d : Fin n) : depth (cutF p σ d) ≤ 70 := by
  simp only [cutF,inLevelF,depth,depth_and,depth_ex,depth_rename]
  decide +kernel

open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest

theorem dep_triple (g p x y : Fin n) : depth (Certificate.tripleF g p x y) ≤ 60 := by
  simp only [Certificate.tripleF,depth_and,depth_ex,entry]
  exact of_decide_eq_true rfl

theorem dep_fire (g p τ r i y : Fin n) :
    depth (Q5Bounds.Choice.SetForcing.Term.fireF g p τ r i y) ≤ 80 := by
  simp only [Q5Bounds.Choice.SetForcing.Term.fireF,depth_and,depth_ex]
  have t := dep_triple g.succ τ.succ r.succ 0
  have h : depth (Term.hasF p.succ τ.succ i.succ y.succ 0) ≤ 60 := of_decide_eq_true rfl
  omega

theorem dep_con (g p q τ r : Fin n) : depth (Term.consistentF g p q τ r) ≤ 160 := by
  simp only [Term.consistentF,depth_and,depth]
  have a := dep_fire g.succ.succ p.succ.succ τ.succ.succ r.succ.succ 1 0
  have b := dep_fire g.succ.succ q.succ.succ τ.succ.succ r.succ.succ 1 0
  have c := dep_fire g.succ.succ.succ p.succ.succ.succ τ.succ.succ.succ r.succ.succ.succ 2 0
  omega

theorem dep_coord (x : Fin n) : depth (coordinateF x) ≤ 200 := by
  simp only [coordinateF,depth_rename,depth_and,depth,limitStage,above]
  decide +kernel

theorem dep_in (x a : Fin n) : depth (inLevelF x a) ≤ 60 := by
  simp only [inLevelF,depth_and,depth_ex,depth_rename,depth]
  decide +kernel

theorem dep_step (g σ p q : Fin n) : depth (stepF g σ p q) ≤ 340 := by
  have co := dep_coord (0 : Fin (n+1))
  have con := dep_con g.succ.succ p.succ.succ q.succ.succ 1 0
  have tr := dep_triple g.succ.succ.succ (Fin.succ (Fin.succ 0)) (Fin.succ 0) 0
  have c := dep_cut (Fin.succ (Fin.succ (Fin.succ p))) (Fin.succ (Fin.succ 0)) 0
  simp only [stepF,depth,depth_ex,depth_and,depth_rename]
  have r := dep_raw
  have a := dep_in p σ
  have b := dep_in q σ
  omega

theorem dep_relation (σ p q : Fin n) : depth (relationF σ p q) ≤ 380 := by
  have s := dep_step (0 : Fin (n+1)) σ.succ p.succ q.succ
  have t := dep_step (Fin.succ (Fin.succ (Fin.succ (0 : Fin (n+1))))) 2 1 0
  have u := dep_triple (Fin.succ (Fin.succ (Fin.succ (0 : Fin (n+1))))) 2 1 0
  simp only [relationF,StageTest.template,StageTest.historyTemplate,depth,depth_ex,depth_and]
  omega

theorem dep_set (φ : HF.Formula 2) (h : depth φ ≤ 420) : depth (setF φ) ≤ 430 := by
  simp only [setF,depth,depth_and,depth_rename]
  omega

theorem dep_edge : depth edgeF ≤ 420 := by
  have ab := dep_relation (3 : Fin 4) 1 0
  have bb := dep_relation (3 : Fin 4) 0 0
  have t : depth (ordered 1 0 2 : HF.Formula 4) ≤ 60 := by decide +kernel
  simp only [edgeF,depth_ex,depth_and]
  omega

end Q5Bounds.Q5.Lower.GraphKit.Orders
end
-- END Q5Bounds.Q5.Lower.UniformOrders
