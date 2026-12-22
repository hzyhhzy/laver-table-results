import Hub.ForcingMeasureRegistryMap

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingPinApplyBlock
section


/-! # A four-witness allocation for both mixed conditions and the check name -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing Source.Forcing.Realize
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two three)
open GraphKit
open Force
open private Line.rename_comp Line.rename_and
  from Hub.ClassCost

open Pin (P)
open GraphKit.Orders (cutF)
namespace Five

def middleSlots (i : Fin 10) : Fin 23 :=
  match i.val with
  | 0 => 21
  | 1 => 12
  | 2 => 10
  | 3 => 6
  | 4 => 11
  | 5 => 7
  | 6 => 14
  | 7 => 3
  | 8 => 15
  | _ => 17

def lastSlots (i : Fin 10) : Fin 23 :=
  match i.val with
  | 0 => 12
  | 1 => 8
  | 2 => 6
  | 3 => 4
  | 4 => 7
  | 5 => 5
  | 6 => 14
  | 7 => 2
  | 8 => 16
  | _ => 19

/-- The first four slots hold the check name, the domain of names,
the last mix and the middle mix. Each group of eight laws is shared
by every subsequent extension. -/
def block : HF.Formula 23 :=
  andF (.mem 3 6) <| andF (.mem 2 4) <| andF (cutF 2 19 3) <|
    andF (rename (two 1 20) NameTests.nameSet) <| andF (inputAt 0 22) <|
    andF (.mem 0 1) <| andF (rename middleSlots Saved.laws) (rename lastSlots Saved.laws)

private theorem depthEight {a b c d e f g h : HF.Formula 23}
    (x : depth a ≤ 460) (y : depth b ≤ 460) (z : depth c ≤ 460)
    (w : depth d ≤ 460) (i : depth e ≤ 460) (j : depth f ≤ 460)
    (k : depth g ≤ 460) (l : depth h ≤ 460) :
    depth (andF a (andF b (andF c (andF d (andF e (andF f (andF g h))))))) ≤ 500 := by
  simp only [depth_and]
  omega

theorem blockDepth : depth block ≤ 500 := by
  apply depthEight
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact (Orders.dep_cut ..).trans (by decide)
  · exact (depth_rename (two 1 20) NameTests.nameSet).le.trans NameTests.names_depth
  · exact (depth_rename (three 0 22 22) Checks.formula).le.trans (Checks.small.trans (by decide))
  · exact Nat.zero_le _
  · exact (depth_rename middleSlots Saved.laws).le.trans (Saved.lawsDepth.trans (by decide))
  · exact (depth_rename lastSlots Saved.laws).le.trans (Saved.lawsDepth.trans (by decide))

private theorem cap {p : HF.Formula 23} (a : depth p ≤ 500) :
    price (telescope 19 4 p) + 64 ≤ K := by
  rw [price,telescopeDepth]
  unfold K
  omega

theorem blockPrice : price (telescope 19 4 block) + 64 ≤ K := cap blockDepth
end Five

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingPinApplyBlock

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingBearingPack
section


/-! # Closing the bounded site witnesses after the two pin steps -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.Pin
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing Source.Forcing.Realize
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (cutF dep_cut)
open Force (Pf K get ap pad carry)
open Order.Compose (Hit Goal done)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Hub.ClassCost

variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {A B C D S W e c q p t y : Fin n}

open GraphKit
open Q5Bounds.Frontend.SetProof.Order
open private Given Given.mk Given.pf Given.left Given.right Given.split
  from Hub.CodeEquationForward
open private anchorDepth from Hub.ForcingPinnedTest
open private Prepared.Part Prepared.both Prepared.one from Hub.CodeRowTheory
open private Link.height_depth from Hub.CodeSearchSite
open private Search.orderDepth from Hub.CodeRowTheory
open private bearingSize from Hub.CodeForceCongruence

variable {a : Fin 8 → Fin n} {g : Fin 19 → Fin n}

private theorem wrap {r m h : Nat} {u : HF.Formula (r+m)} {j : Fin (r+m) → Fin n}
    (x : Prepared.Part Γ (rename j u) d h) (l : depth (telescope r m u) ≤ 2^254-64) :
    Pf Γ (rename (j ∘ shiftSlots r m) (telescope r m u)) (d+h+m*12) := by
  rw [telescopeDepth] at l
  have b : price (rename j u) ≤ K := by
    rw [price,depth_rename]
    unfold K
    omega
  refine closeBlock (f:=j) (u:=u) (r:=r) (m:=m) (x b) ?_
  rw [price,telescopeDepth]
  unfold K
  omega

private def lastBody : HF.Formula 9 := andF (.eq 6 8)
  (rename Fin.castSucc (Premise.data Orders.both (Clause.laws tests.clauses)))

private def copyHeight (a : Fin 8 → Fin n) (i : Fin 9) : Fin n :=
  if h : i.val < 8 then a ⟨i.val,h⟩ else a 6

private theorem stages (eq : EqEnv Γ) (h : Pf Γ (rename a anchor) 0) :
    Pf Γ (rename (fun _ => a 6) Link.lastHeight) 144 ∧
    Pf Γ (rename (fun _ => a 6) cofinalHeads) 144 := by
  have i := Given.mk h ((depth_rename a anchor).le.trans (anchorDepth.trans (by decide)))
  have w := Given.right (Given.split i)
  have z := Given.right (Given.split (Given.right (Given.split (Given.right (Given.split w)))))
  rw [Premise.atIndex,Line.rename_comp] at z
  have v : Prepared.Part Γ (rename (copyHeight a) lastBody) 24 24 := by
    rw [lastBody,Line.rename_and,Line.rename_comp]
    have e : copyHeight a ∘ Fin.castSucc = a := by
      funext j
      simp only [Function.comp_apply,copyHeight,Fin.val_castSucc,dif_pos j.isLt]
    rw [e]
    exact Prepared.both (Prepared.one (pad (eq.refl (a 6)) (by decide))) (Prepared.one (Given.pf (Given.left (Given.split i))))
  have top : telescope 1 8 lastBody = Link.lastHeight := rfl
  have depthH : depth (telescope 1 8 lastBody) ≤ 2^254-64 := by
    rw [top]
    exact Link.height_depth.trans (by decide)
  have r := wrap (r:=1) (m:=8) v depthH
  have e : copyHeight a ∘ shiftSlots 1 8 = fun _ => a 6 := by
    funext j
    exact Fin.cases rfl (fun k => k.elim0) j
  rw [e,top] at r
  exact ⟨r,pad (Given.pf z) (by decide)⟩

private def lastOrder : HF.Formula 4 :=
  andF (Premise.atIndex Link.lastHeight 0) <| andF (Premise.atIndex cofinalHeads 0) <|
  andF (rename (two 1 0) (Orders.setF Orders.carrierF)) <|
  andF (rename (two 2 0) (Orders.setF Orders.edgeF))
    (rename (two 3 0) NameTests.nameSet)

def fields (g : Fin 19 → Fin n) : Fin 14 → Fin n := g ∘ shiftSlots 14 5
def args (g : Fin 19 → Fin n) : Fin 6 → Fin n := fields g ∘ shiftSlots 6 8

private theorem site (z : Steps Γ g C S c) (last : Pf Γ (rename (fields g) terminal) P) :
    Pf Γ (rename (args g) (siteAt location)) (P+60) := by
  let j : Fin 4 → Fin n := Fin.cases (g 11) (three (g 14) (g 15) (g 16))
  obtain ⟨h,u⟩ := stages z.ground.equality z.graph
  have m : Prepared.Part Γ (rename j lastOrder) P 48 := by
    simp only [lastOrder,Premise.atIndex,Line.rename_and,Line.rename_comp,SetArithmetic.two_map]
    simp only [terminal,Line.rename_and,Line.rename_comp,SetArithmetic.two_map] at last
    exact Prepared.both (Prepared.one (pad h (by decide))) (Prepared.both (Prepared.one (pad u (by decide))) (Prepared.one last))
  have e : telescope 3 1 lastOrder = Link.orderF := rfl
  have l : depth (telescope 3 1 lastOrder) ≤ 2^254-64 := by
    rw [e]
    exact Search.orderDepth.trans (by decide)
  have v := wrap (r:=3) (m:=1) m l
  have p : j ∘ shiftSlots 3 1 = three (g 14) (g 15) (g 16) := by
    funext i
    rfl
  rw [e,p] at v
  rw [siteAt,Line.rename_comp,SetArithmetic.three_map]
  exact v

open Q5Bounds.Frontend.SetProof.Order.Compose (Ground intersection Q levelsOf)
open private fivePrice from Hub.CodeEquationForward
variable {Ω : List (HF.Formula 1)}

private theorem source {u : HF.Formula 0} (h : closedAtInput u ∈ Ω) :
    closed 9 u ∈ withGraph Ω := by
  have p : rename (shiftSlots 1 8) (closedAtInput u) ∈
      (Line.acceptable :: Ω).map (rename (shiftSlots 1 8)) :=
    List.mem_map_of_mem (.tail _ h)
  rw [closedAtInput,Line.rename_comp,
    show shiftSlots 1 8 ∘ (Fin.elim0 : Fin 0 → Fin 1) = Fin.elim0
      from funext fun i => i.elim0] at p
  exact .tail _ p

/-- The background for the four cut existence proofs is available
from the ordinary order inputs, independently of step composition. -/
theorem ground (eq : Equality Ω) (meet : closedAtInput intersection ∈ Ω)
    (lev : closedAtInput (Foundation.close (Line.Ground.inductionF Q)) ∈ Ω) :
    Ground (withGraph Ω) :=
  ⟨⟨source eq.refl,source eq.symm,source eq.trans,source eq.mem⟩,
   source meet,levelsOf (source lev)⟩

def scope (Ω : List (HF.Formula 1)) {k : Nat} (u : HF.Formula (9+k)) :=
  u :: (withGraph Ω).map (rename (shiftSlots 9 k))

/-- The remaining witnesses may include additional data used to prove
validity or the two conditional trigger inequalities. -/
structure Witnesses (Γ : List (HF.Formula n)) (g : Fin 19 → Fin n) (C S c : Fin n) : Prop
    extends Steps Γ g C S c, Tables Γ g where
  lastSets : Pf Γ (rename (fields g) terminal) P
  check : Pf Γ (inputAt (g 17) (g 18)) P
  live : Pf Γ (.mem (g 17) (g 16)) P

private theorem chosenPrice {w : HF.Formula 6} (sm : depth w ≤ 2^252) :
    price (chosen w) + 64 ≤ K := by
  rw [chosen]
  exact fivePrice (bearingSize sm)

private theorem useAllocation {u : HF.Formula (9+k)} {v : HF.Formula 1} {z : Fin (9+k)}
    (allocation : Pf (withGraph Ω) (telescope 9 k u) d)
    (size : price (telescope 9 k u) + 64 ≤ K)
    (height : max d (P+926+k*48)+3 ≤ 2^253-2800)
    (input : z = shiftSlots 9 k 8)
    (body : Pf (scope Ω u) (rename (fun _ => z) v) (P+926))
    (cap : price v + 64 ≤ K) : Pf (withGraph Ω) (rename (shiftSlots 1 8) v) (2^253-2800) := by
  have goal : Pf (scope Ω u)
      (rename (shiftSlots 9 k) (rename (shiftSlots 1 8) v)) (P+926) := by
    rw [Line.rename_comp]
    have f : shiftSlots 9 k ∘ shiftSlots 1 8 = fun _ => z := by
      rw [input]
      funext j
      exact Fin.cases rfl (fun x => x.elim0) j
    rw [f]
    exact body
  have sm : price (rename (shiftSlots 1 8) v) + 64 ≤ K := by
    rw [price,depth_rename]
    exact cap
  exact pad (openBlock (n:=9) (m:=k) (u:=u)
    (v:=rename (shiftSlots 1 8) v) allocation goal size sm) height

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.Pin
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingBearingPack
