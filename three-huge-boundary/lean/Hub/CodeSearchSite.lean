import Hub.CodeForcedFinish
import Q5Bounds.Q5.Lower.Frontend.CodeReturnCheckFinish
import Q5Bounds.Theory.VonNeumannArithmetic
import Hub.CodeSafeRow

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSearchSite
section



/-! # Starting the arithmetic search at the returned condition -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.ForcedFinish
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Line.Ground (orderAt)

def linked (extra : Form Env) : Form Env := (orderAt η).conj extra
end Q5Bounds.Frontend.CodeInduction.ForcedFinish
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSearchSite

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSearchBody
section


noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.Line.Ground

open LaverWA0

open VonNeumannArithmetic (ex andF)

def numExists {r : Nat} (b : HF.Formula (r+1)) : HF.Formula r :=
  ex (andF (VonNeumannArithmetic.number 0) b)

end Q5Bounds.Frontend.CodeInduction.Line.Ground
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSearchBody

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSearchMatrix
section



noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.ForcedFinish
open Q5Bounds.Q5.Lower Q5Bounds.Theory
open LaverWA0

open private LaverWA0.SetArithmetic.noSlots from Q5Bounds.Theory.Arithmetic

def matrix : HF.Formula 3 :=
  SetArithmetic.formula ArithmeticPath.canonical LaverWA0.SetArithmetic.noSlots.bind.bind.bind
    (MatrixEval.Limited.compile MatrixEval.Limited.top MatrixEval.registers MatrixEval.check)

private theorem searchShape : Line.searchF MatrixEval.check =
    Line.Ground.numExists (Line.Ground.numExists matrix) := by
  unfold Line.searchF Line.Ground.numExists matrix
  rfl

end Q5Bounds.Frontend.CodeInduction.ForcedFinish
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSearchMatrix

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeLinkData
section


noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link
open Q5Bounds.Q5.Lower Q5Bounds.Theory
open LaverWA0 VonNeumannArithmetic
open GraphKit
open Source.Forcing Source.Forcing.Realize

open SetArithmetic (rename two three)

variable {V : Type}

def lastHeight : HF.Formula 1 :=
  ex (ex (ex (ex (ex (ex (ex (ex (andF (.eq 6 8)
    (rename Fin.castSucc (Premise.data Orders.both (Clause.laws tests.clauses)))))))))))

/-- Carrier, order relation and the set of names at the last height. -/
def orderF : HF.Formula 3 := ex <|
  andF (Premise.atIndex lastHeight 0) <| andF (Premise.atIndex cofinalHeads 0) <|
  andF (rename (two 1 0) (Orders.setF Orders.carrierF)) <|
  andF (rename (two 2 0) (Orders.setF Orders.edgeF))
    (rename (two 3 0) NameTests.nameSet)

/-- The eleven fields in verifier order, followed by the original input.
The membership of the last three names is already in the certificate. -/
def dataF : HF.Formula 12 :=
  andF (rename (three 1 2 3) orderF) <|
  andF (rename (three 4 11 11) Checks.formula) <|
  andF (.mem 4 3) <| andF (.mem 5 3) <| andF (.mem 6 3) (.mem 7 3)

open YesMetaZFC.Logic FirstOrder
open CutoffCompactness ScopeCalculus MoveLive

def args (f : Fin 11 → V) (u : V) : Fin 12 → V := Fin.snoc f u

def data : Form Env := Line.read dataF (args field (name z))

private theorem upper {x y a b : Nat} (p : x ≤ a) (q : y ≤ b) :
    max x (y+1) + 2 ≤ max a b + 3 := by omega

private theorem part {n k : Nat} {P Q : HF.Formula n} (h : depth (andF P Q) ≤ k) :
    depth P ≤ k ∧ depth Q ≤ k := by
  rw [depth_and] at h
  omega

private theorem top_depth : depth cofinalHeads ≤ 580 :=
  (part (part Critical.stageDepth).2).2

private theorem andBound {n a b} {P Q : HF.Formula n}
    (x : depth P ≤ a) (y : depth Q ≤ b) : depth (andF P Q) ≤ max a b + 3 := by
  rw [depth_and];exact upper x y

private theorem exBound {n a} {P : HF.Formula (n+1)} (x : depth P ≤ a) :
    depth (ex P) ≤ a+3 := by
  rw [depth_ex];omega

private theorem indexBound {n a} {P : HF.Formula 1} (x : depth P ≤ a) (i : Fin n) :
    depth (Premise.atIndex P i) ≤ a := by rw [Premise.atIndex,depth_rename];exact x

private theorem bridgeRest : depth (andF (andF (andF (.mem (6 : Fin 13) 3) (.mem 3 4))
    (andF (andF (.mem 4 2) (.mem 2 1))
      (andF (.mem 1 0) (andF (.mem 0 8) (.mem 1 7)))))
    (andF (andF (entry 5 6 4) (andF (entry 5 4 1) (entry 5 1 8)))
      (andF (entry 5 3 2) (entry 5 2 0)))) ≤ 130 := by decide +kernel

private theorem bridgeBodyFit : depth Premise.bridgeBody ≤ 585 := by
  have t := Critical.stageTight
  let u := indexBound (n:=13) t
  exact (andBound (andBound (andBound (u 4) (u 3))
    (andBound (u 2) (andBound (u 1) (u 0)))) bridgeRest).trans (by decide)

private theorem bridgeFit : depth Premise.bridge ≤ 600 :=
  (exBound (exBound (exBound (exBound (exBound bridgeBodyFit))))).trans (by decide)

private theorem arrowsFit : depth Premise.arrows ≤ 610 := by
  have k : depth (threeStep (0 : Fin 8) 1 3) ≤ 70 := by decide +kernel
  have j : depth (andF (entry (0 : Fin 8) 2 5) (entry 0 4 6)) ≤ 70 := by decide +kernel
  exact (andBound (andBound k bridgeFit) j).trans (by decide)

private theorem graph_bound (P Q : HF.Formula 1) (b : depth P ≤ 580) (d : depth Q ≤ 580) :
    depth (Premise.data P Q) ≤ 680 := by
  have a : depth (Premise.stages P) ≤ 610 := by
    simp only [Premise.stages,Premise.atIndex,depth_and,depth_rename]
    exact (upper b (upper b (upper b (upper b (upper b b))))).trans (by decide)
  have c : depth Premise.chain ≤ 420 := by decide +kernel
  have e := arrowsFit
  have f : depth Premise.fixed ≤ 420 := by
    simp only [Premise.fixed,depth_and,depth_rename]
    decide +kernel
  have g : depth Premise.aboveOmega ≤ 420 := by decide +kernel
  have h : depth (functional 0 : HF.Formula 8) ≤ 420 := by decide +kernel
  have i : depth Premise.downward ≤ 420 := by decide +kernel
  simp only [Premise.data,Premise.atIndex,depth_and,depth_rename]
  exact (upper a (upper c (upper e (upper f (upper g (upper h (upper i d))))))).trans (by decide)

private theorem last_bound (P : HF.Formula 8) (h : depth P ≤ 680) :
    depth (ex (ex (ex (ex (ex (ex (ex (ex (andF (.eq 6 8)
      (rename Fin.castSucc P))))))))) : HF.Formula 1) ≤ 710 := by
  simp only [depth_ex,depth_and,depth_rename,depth]
  omega

private theorem height_depth : depth lastHeight ≤ 710 := by
  have d := Clause.depth_laws (cs := tests.clauses) (D := 470) (K := 4)
    (fun c hc => ⟨(fits.clauses c hc).1,(tests.cost c hc).2⟩)
  rw [tests.count] at d
  exact last_bound _ (graph_bound _ _ (part Critical.stageDepth).1 (d.trans (by decide)))

private theorem order_bound (H G : HF.Formula 1) (P Q R : HF.Formula 2)
    (h : depth H ≤ 710) (l : depth G ≤ 580) (a : depth P ≤ 430)
    (b : depth Q ≤ 430) (g : depth R ≤ 460) :
    depth (ex (andF (Premise.atIndex H 0) (andF (Premise.atIndex G 0)
      (andF (rename (two 1 0) P) (andF (rename (two 2 0) Q)
        (rename (two 3 0) R))))) : HF.Formula 3) ≤ 740 := by
  simp only [Premise.atIndex,depth_ex,depth_and,depth_rename]
  omega

private theorem data_bound (P Q : HF.Formula 3) (f : depth P ≤ 740) (k : depth Q ≤ 430) :
    depth (andF (rename (three 1 2 3) P) (andF (rename (three 4 11 11) Q)
      (andF (.mem 4 3) (andF (.mem 5 3) (andF (.mem 6 3) (.mem 7 3))))) : HF.Formula 12) ≤ 760 := by
  simp only [depth_and,depth,depth_rename]
  omega

theorem data_depth : depth dataF ≤ 760 := by
  have a : depth (Orders.setF Orders.carrierF) ≤ 430 :=
    Orders.dep_set _ ((Orders.dep_relation (1 : Fin 2) 0 0).trans (by decide))
  have b : depth (Orders.setF Orders.edgeF) ≤ 430 := Orders.dep_set _ Orders.dep_edge
  exact data_bound orderF _ (order_bound _ _ _ _ _ height_depth top_depth a b
    NameTests.names_depth) Checks.small

theorem data_rank : formulaRank data ≤ 3058 :=
  (Line.read_rank dataF _).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 data_depth) 18)

end Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeLinkData

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeForceLeafOrder
section


/-! # Transitivity of the order on the forcing carrier -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.ForcedFinish.Leaf
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (two Holds)

def transF : HF.Formula 2 :=
  .all (.all (.all (.imp (.mem 0 3) (.imp (.mem 1 3) (.imp (.mem 2 3)
    (.imp (entry 4 0 1) (.imp (entry 4 1 2) (entry 4 0 2))))))))

end Q5Bounds.Frontend.CodeInduction.ForcedFinish.Leaf
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeForceLeafOrder

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeLinkDataAt
section



/-! # Reading the order and input from the eleven verifier fields -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
variable {V : Type} {m : V → V → Prop}

/-- These are the tuples used by the two differently sized forcing tests. -/
def rowFields (f : Fin 11 → V) : Fin 12 → V :=
  Fin.cases (f 0) (Fin.cases (f 1) (Fin.cases (f 2)
    (Fin.cases (f 3) (Fin.cases (f 8) (fun i => f i.succ.succ.succ.succ)))))

def fixedFields (f : Fin 11 → V) : Fin 9 → V := fun j => f ⟨j.val,by omega⟩
end Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeLinkDataAt

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeLinkInputs
section




/-! # The shared order laws in the open induction step

The graph provides one order at the root. The two condition binders
and three name binders leave the carrier and relation unchanged. -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Line (read)
open Line.Ground (assumeAt down orderAt beforeF invariantF premise)
open SetArithmetic (two two_map)

def extra := (read Leaf.transF (two (η 1) (η 2))).conj data
def links := linked extra

private theorem transDepth : GraphKit.depth Leaf.transF ≤ 256 := by
  unfold Leaf.transF
  simp only [GraphKit.depth]
  decide +kernel
end Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeLinkInputs
