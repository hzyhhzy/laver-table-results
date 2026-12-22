import Hub.GraphRank
import Q5Bounds.Theory.VonNeumannArithmetic
import Hub.CodeSearchSite
import Hub.CodeEquationForward
import Hub.CodeForceCongruence
import Hub.CodeOwnerNames

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingPinnedTest
section



/-! # A single ground test for a pinned condition

The five slots hold the two carriers, the target relation, the shift
graph and the proposed condition. The common refinement belongs to
the target carrier, and the shift graph supplies the image condition.
-/
namespace Q5Bounds.Frontend.Source.Forcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic

def pinnedF : HF.Formula 5 :=
  .all (.imp (.mem 0 1) (.all (.imp (.mem 0 3)
    (.imp (entry 4 0 6) (.imp (entry 4 0 1)
      (.all (.imp (entry 6 2 0) (entry 5 1 0))))))))

theorem pinnedDepthExact : GraphKit.depth pinnedF = 32 := by decide

theorem pinnedDepth : GraphKit.depth pinnedF ≤ 128 :=
  pinnedDepthExact.le.trans (by decide)

end Q5Bounds.Frontend.Source.Forcing
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingPinnedTest

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingBearing
section



/-! # Six free slots for a chosen site with both pins -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing Source.Forcing.Realize
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two)
open GraphKit

open private Link.graph_bound Link.upper Link.part from Hub.CodeSearchSite

/-- The graph, six stage indices and the initial level are the same
witnesses used by the graph premise. -/
def anchor : HF.Formula 8 :=
  andF (Premise.data Orders.both (Clause.laws tests.clauses)) <|
    andF (Premise.atIndex goodHead 1) <| andF (Premise.atIndex goodHead 3) <|
      andF (Premise.atIndex cofinalHeads 4) (Premise.atIndex cofinalHeads 6)

/-- Five extra slots hold B's carrier, D's carrier and order,
E's carrier and the condition projected to D. The common graph
is slot 5. The last condition and its carrier and order are 13–15. -/
def pins : HF.Formula 19 :=
  andF (rename (two 0 7) (Orders.setF Orders.carrierF)) <|
  andF (rename (two 1 10) (Orders.setF Orders.carrierF)) <|
  andF (rename (two 2 10) (Orders.setF Orders.edgeF)) <|
  andF (rename (two 3 9) (Orders.setF Orders.carrierF)) <|
  andF (Orders.cutF 13 10 4) <|
  andF (rename (Atomic.five 0 1 2 5 4) pinnedF)
       (rename (Atomic.five 3 14 15 5 13) pinnedF)

/-- The last order and name domain belong to the very height used
in the pin tests. -/
def terminal : HF.Formula 14 :=
  andF (rename (two 9 6) (Orders.setF Orders.carrierF)) <|
  andF (rename (two 10 6) (Orders.setF Orders.edgeF))
       (rename (two 11 6) NameTests.nameSet)

def firstEight : Fin 8 → Fin 14 := fun i => ⟨i.val,by omega⟩

private theorem anchorDepth : depth anchor ≤ 700 := by
  have d := Clause.depth_laws (cs := tests.clauses) (D := 470) (K := 4)
    (fun c hc => ⟨(fits.clauses c hc).1,(tests.cost c hc).2⟩)
  rw [tests.count] at d
  have b : depth Orders.both ≤ 580 := (Link.part Critical.stageDepth).1
  have g : depth goodHead ≤ 580 := (Link.part (Link.part Critical.stageDepth).2).1
  have h : depth cofinalHeads ≤ 580 := (Link.part (Link.part Critical.stageDepth).2).2
  have a := Link.graph_bound Orders.both (Clause.laws tests.clauses)
    b (d.trans (by decide))
  simp only [anchor,Premise.atIndex,depth_and,depth_rename]
  exact (Link.upper a (Link.upper g (Link.upper g (Link.upper h h)))).trans (by decide)

private theorem carrierDepth : depth (Orders.setF Orders.carrierF) ≤ 430 :=
  Orders.dep_set _ ((Orders.dep_relation (1 : Fin 2) 0 0).trans (by decide))

private theorem edgeDepth : depth (Orders.setF Orders.edgeF) ≤ 430 :=
  Orders.dep_set _ Orders.dep_edge

theorem pinsDepth : depth pins ≤ 460 := by
  have a := carrierDepth
  have b := edgeDepth
  have c := Orders.dep_cut (13 : Fin 19) 10 4
  have d := pinnedDepth
  simp only [pins,depth_and,depth_rename]
  omega

theorem terminalDepth : depth terminal ≤ 470 := by
  have a := carrierDepth
  have b := edgeDepth
  have c := NameTests.names_depth
  simp only [terminal,depth_and,depth_rename]
  omega

end Q5Bounds.Frontend.SetProof.Prepared.Bearing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingBearing

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingBearingRead
section


/-! # Closure costs and the slot map for reading both pins -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit

open Force
open private Paid Paid.mk Paid.split pay from Hub.CodeEquationForward

private theorem triplet {n : Nat} {a b c : HF.Formula n} {Γ : List (HF.Formula n)}
    (h : depth (andF a (andF b c)) ≤ 710)
    (i : andF a (andF b c) ∈ Γ) : Pf Γ a T ∧ Pf Γ b T ∧ Pf Γ c T := by
  have k := Paid.mk (get (d := 0) i)
    ((Nat.add_le_add_left (Nat.mul_le_mul_left 4 h) 24).trans (by decide))
  obtain ⟨a,k⟩ := Paid.split k
  obtain ⟨b,c⟩ := Paid.split k
  exact ⟨pay a (by decide),pay b (by decide),pay c (by decide)⟩

private theorem seven {n : Nat} {a b c d e f g : HF.Formula n} {Γ : List (HF.Formula n)}
    (h : depth (andF a (andF b (andF c (andF d (andF e (andF f g)))))) ≤ 460)
    (i : andF a (andF b (andF c (andF d (andF e (andF f g))))) ∈ Γ) :
    Pf Γ a T ∧ Pf Γ b T ∧ Pf Γ c T ∧ Pf Γ d T ∧ Pf Γ e T ∧ Pf Γ f T ∧ Pf Γ g T := by
  have k := Paid.mk (get (d := 0) i)
    ((Nat.add_le_add_left (Nat.mul_le_mul_left 4 h) 24).trans (by decide))
  obtain ⟨a,k⟩ := Paid.split k
  obtain ⟨b,k⟩ := Paid.split k
  obtain ⟨c,k⟩ := Paid.split k
  obtain ⟨d,k⟩ := Paid.split k
  obtain ⟨e,k⟩ := Paid.split k
  obtain ⟨f,g⟩ := Paid.split k
  exact ⟨pay a (by decide),pay b (by decide),pay c (by decide),
    pay d (by decide),pay e (by decide),pay f (by decide),pay g (by decide)⟩

def shift : Fin 6 → Fin 19 := shiftSlots 14 5 ∘ shiftSlots 6 8

private theorem room {n : Nat} {u : HF.Formula n} {k : Nat} (h : depth u ≤ k)
    (hk : k ≤ 740) : price u + 64 ≤ K := by
  unfold price K
  omega

private theorem pinRoom {u : HF.Formula 19} (h : depth u ≤ 460) :
    price (telescope 14 5 u) + 64 ≤ K := by
  rw [price,telescopeDepth]
  unfold K
  omega

private theorem costs (d : Nat) :
    max T (max T (d+5*48)+3+8*48)+3 ≤ max T d+630 := by omega

end Q5Bounds.Frontend.SetProof.Prepared.Bearing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingBearingRead

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingBearingGraph
section






/-! # Recovering the graph fields of the chosen site at bounded cost -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing Source.Forcing.Realize
open Q5Bounds.Choice.SetForcing
open SetArithmetic (Holds rename holds_rename two three)
open GraphKit

open Force
open private Link.graph_bound from Hub.CodeSearchSite

open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
open private Q5Bounds.Frontend.SetProof.Prepared.Part both one from Hub.CodeRowTheory
open Q5Bounds.Frontend.SetProof.Order
open private Given
    Given.mk
    Given.pf
    Given.left
    Given.right
    Given.split
  from Hub.CodeEquationForward

variable {n d : Nat} {Γ : List (HF.Formula n)} {f : Fin 8 → Fin n}

def matrix := Premise.data dcStage (Clause.laws tests.clauses)

private theorem matrixDepth : depth matrix ≤ 680 := by
  have d := Clause.depth_laws (cs := tests.clauses) (D := 470) (K := 4)
    (fun c hc => ⟨(fits.clauses c hc).1,(tests.cost c hc).2⟩)
  rw [tests.count] at d
  exact Link.graph_bound _ _ Critical.stageDepth (d.trans (by decide))

private theorem project {x : Fin 8}
    (h : Given Γ (rename f (Premise.atIndex dcStage x)) d) :
    Pf Γ (rename f (Premise.atIndex Orders.both x)) (d+24) ∧
    Pf Γ (rename f (Premise.atIndex goodHead x)) (d+48) ∧
    Pf Γ (rename f (Premise.atIndex cofinalHeads x)) (d+48) := by
  simp only [Premise.atIndex,Line.rename_comp] at h ⊢
  have k := Given.split h
  have l := Given.split (Given.right k)
  exact ⟨Given.pf (Given.left k),Given.pf (Given.left l),Given.pf (Given.right l)⟩

private theorem cap {m : Nat} {p : HF.Formula m} (g : Fin m → Fin n)
    (h : depth p ≤ 700) : price (rename g p) ≤ K := by
  rw [price,depth_rename]
  unfold K
  omega

/-- The common graph supplies all six order tests, two arithmetic
head tests and two cofinality tests, keeping the same laws. -/
theorem projectGraph (h : Pf Γ (rename f matrix) 0) :
    Pf Γ (rename f anchor) 360 := by
  have a := Given.mk h
    ((depth_rename f matrix).le.trans (matrixDepth.trans (by decide)))
  have b := (Given.left (Given.split a))
  have u := project (Given.left (Given.split b))
  have c := (Given.right (Given.split b))
  have v := project (Given.left (Given.split c))
  have g := (Given.right (Given.split c))
  have w := project (Given.left (Given.split g))
  have i := (Given.right (Given.split g))
  have x := project (Given.left (Given.split i))
  have j := (Given.right (Given.split i))
  have y := project (Given.left (Given.split j))
  have z := project (Given.right (Given.split j))
  have enlarge {p : HF.Formula n} {k : Nat} (x : Pf Γ p k) (lt : k ≤ 192) :=
    one (pad x lt)
  have stages := both (enlarge u.1 (by decide)) (both (enlarge v.1 (by decide))
    (both (enlarge w.1 (by decide)) (both (enlarge x.1 (by decide))
    (both (enlarge y.1 (by decide)) (enlarge z.1 (by decide))))))
  have checks := both (enlarge u.2.1 (by decide)) (both (enlarge w.2.1 (by decide))
    (both (enlarge x.2.2 (by decide)) (enlarge z.2.2 (by decide))))
  have run : Q5Bounds.Frontend.SetProof.Prepared.Part Γ (rename f anchor) 192 168 := by
    rw [anchor,Line.rename_and]
    have stage : Q5Bounds.Frontend.SetProof.Prepared.Part Γ (rename f (Premise.stages Orders.both)) 192 120 := by
      simp only [Premise.stages,Line.rename_and]
      exact stages
    have base : Q5Bounds.Frontend.SetProof.Prepared.Part Γ (rename f (Premise.data Orders.both (Clause.laws tests.clauses))) 192 144 := by
      rw [Premise.data,Line.rename_and]
      exact both stage (enlarge (Given.pf (Given.right (Given.split a))) (by decide))
    rw [Line.rename_and,Line.rename_and,Line.rename_and]
    exact both base checks
  exact run (cap f anchorDepth)

open private fivePrice from Hub.CodeEquationForward
open private bearingSize from Hub.CodeForceCongruence

variable {Ω : List (HF.Formula 1)}

private theorem inContext {u : HF.Formula 8} :
    closedAtInput (ex (ex (ex (ex (ex (ex (ex (ex u)))))))) =
      telescope 1 8 (rename Fin.castSucc u) := by
  simp only [closedAtInput,telescope,Line.rename_ex]
  apply congrArg ex
  apply congrArg ex
  apply congrArg ex
  apply congrArg ex
  apply congrArg ex
  apply congrArg ex
  apply congrArg ex
  apply congrArg ex
  apply congrArg (fun g => rename g u)
  funext i
  repeat' first | rfl | exact Fin.elim0 i | refine Fin.cases ?_ ?_ i <;> clear i <;> try intro i

private theorem graphRoom {u : HF.Formula 8} (sm : depth u ≤ 680) :
    price (telescope 1 8 (rename Fin.castSucc u)) + 64 ≤ K := by
  rw [price,telescopeDepth,depth_rename]
  unfold K
  omega

/-- After the graph is opened, slot 8 is still the original input. -/
def withGraph (Ω : List (HF.Formula 1)) :=
  rename Fin.castSucc anchor :: (Line.acceptable :: Ω).map (rename (shiftSlots 1 8))

private theorem consume {p q : HF.Formula 8} {u : HF.Formula 1}
    (graph : telescope 1 8 (rename Fin.castSucc p) ∈ Ω) (size : depth p ≤ 680)
    (project' : ∀ {Δ : List (HF.Formula 9)}, Pf Δ (rename Fin.castSucc p) 0 →
      Pf Δ (rename Fin.castSucc q) 360)
    (room : price u + 64 ≤ K)
    (body : Pf (rename Fin.castSucc q :: (Line.acceptable :: Ω).map (rename (shiftSlots 1 8)))
      (rename (shiftSlots 1 8) u) (2^253-2800)) :
    Pf (Line.acceptable :: Ω) u (2^253-2048) := by
  have h : Pf (Line.acceptable :: Ω) (telescope 1 8 (rename Fin.castSucc p)) 0 :=
    get (.tail _ graph)
  let Δ := rename Fin.castSucc p :: (Line.acceptable :: Ω).map (rename (shiftSlots 1 8))
  have x : Pf Δ (rename Fin.castSucc q) 360 := project' (get List.mem_cons_self)
  have b : Pf (rename Fin.castSucc q :: Δ)
      (rename (shiftSlots 1 8) u) (2^253-2800) := by
    apply body.weaken
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact List.mem_cons_self
    · exact .tail _ (.tail _ hv)
  exact pad (openBlock (n := 1) (m := 8) (u := rename Fin.castSucc p)
    (v := u) h (b.inlineProof x) (graphRoom size) room) (by decide)

private theorem chosenRoom {w : HF.Formula 6} (sm : depth w ≤ 2^252) :
    price (chosen w) + 64 ≤ K := by
  rw [chosen]
  exact fivePrice (bearingSize sm)

private theorem criticalEq :
    closedAtInput Critical.graph = telescope 1 8 (rename Fin.castSucc matrix) := by
  have eq : Critical.graph = ex (ex (ex (ex (ex (ex (ex (ex matrix))))))) := rfl
  exact (congrArg closedAtInput eq).trans inContext

end Q5Bounds.Frontend.SetProof.Prepared.Bearing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingBearingGraph
