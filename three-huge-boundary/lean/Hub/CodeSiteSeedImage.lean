import Hub.CodeRowLogicSpecialDiv
import Hub.CodeTransposeMoveValueEarlier
import Hub.TermVector
import Hub.ForcingCrossStep

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteSeedImage
section




/-! # Payment of the parser's three arithmetic inputs in the actual graph theory

The modus ponens test already belongs to the verifier registrations.
Only the new common-multiple test needs an extra ground filter law.
It stays in the ambient theory so the verifier row remains unchanged. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup
open Q5Bounds.Q5.Lower
open LaverWA0
open CodeInduction
open Force
open GraphKit (depth)
open Row.Rejection (registrations smallRegistrations)
open Symmetry.Image (selected graphRules)

variable {Ω : List (HF.Formula 1)} {R : HF.Formula 6}

def seedAmbient (Ω : List (HF.Formula 1)) :=
  Mono.Extra.install [Prepared.Parse.test] Ω

theorem seedBackground (h : Background Ω) : Background (seedAmbient Ω) :=
  Mono.Extra.background (by
    intro u hu
    obtain rfl := List.mem_singleton.mp hu
    exact Prepared.Parse.testDepth.trans (by decide)) h

abbrev seedSelected (rs : List GroundRules.Rule) (Ω : List (HF.Formula 1)) :=
  selected rs registrations (seedAmbient Ω)

theorem seedFunded (rs : List GroundRules.Rule) (h : Background Ω) :
    Background (seedSelected rs Ω) :=
  registered (graphRules ++ rs) smallRegistrations (Symmetry.Image.fundAll (seedBackground h))

theorem seedOrders (rs : List GroundRules.Rule) (Ω : List (HF.Formula 1)) :
    Orders (Joint.augment (baseList (seedSelected rs Ω))) :=
  Symmetry.Image.orders (Symmetry.Image.construction
    (Symmetry.Image.direct rs registrations (seedAmbient Ω)))

theorem seedImage (rs : List GroundRules.Rule) (Ω : List (HF.Formula 1))
    (sm : depth R ≤ 2^252) :
    ∀ u ∈ Prepared.Parse.extras, Pf (Prepared.localAt (target (seedSelected rs Ω)) R)
      (tr Prepared.location 0 Prepared.checkSlots u) floorHeight := by
  apply seedFacts (seedOrders rs Ω) _ _ sm
  · exact Mono.Extra.contains registrations _ _
      (List.mem_append_right _ List.mem_cons_self)
  · exact List.mem_append_right _ (List.mem_append_right _
      (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteSeedImage

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseFour
section



/-! # Packaging two fully derived pins, their validity and their shared cut

The two ordinal inductions that move an edge back to the upper order
are the same rules already installed for the symmetry graph. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit
open Force
open private Line.rename_comp Line.rename_and Line.rename_ex Line.rename_number
  from Hub.ClassCost
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Q5Bounds.Theory (ordinalFormula)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin 19 → Fin n} {b x c L N : Fin n}

open Source.Forcing Source.Forcing.Realize
open Q5Bounds.Choice.SetForcing
open Pin (P)
open GraphKit.Orders (cutF)
open Search.Reflection.Operation.Forward.Joint
open private Prepared.Part Prepared.both Prepared.one from Hub.CodeRowTheory
open private Given Given.mk Given.left Given.right Given.pf Given.split
  from Hub.CodeEquationForward
open private renameId from Hub.CodeSetBlock
private theorem registeredClosed (i : Force.extend f (context (setupTheory Ω)) Γ)
    {p : HF.Formula 0} (law : closedAtInput p ∈ setupTheory Ω) :
    Order.closed n p ∈ Γ := by
  have t := original i _ (.tail _ law)
  rw [closedAtInput,Line.rename_comp,show (fun _ : Fin 1 => f 18) ∘ Fin.elim0 =
    Fin.elim0 from funext fun i => i.elim0] at t
  exact t


/-- The two universal pins have already been established before packing.
The two auxiliary levels have no free occurrence in this formula. -/
def Four : HF.Formula 21 :=
  andF (.mem 0 2) <| andF (cutF 0 17 1) <|
    andF (Pin.test 10 4 5 12 1) (Pin.test 6 2 3 12 0)

theorem fourDepth : depth Four ≤ 150 := by
  have r := Orders.dep_cut (0 : Fin 21) 17 1
  simp only [Four,Pin.test,depth_and,depth_rename,depth,pinnedDepthExact]; omega

namespace FourMix
def block : HF.Formula 23 :=
  andF (.mem 3 6) <| andF (.mem 2 4) <| andF (cutF 2 19 3) <|
    andF (rename (two 1 20) NameTests.nameSet) <| andF (inputAt 0 22) <|
    andF (.mem 0 1) <| andF (Pin.test 12 6 7 14 3) (Pin.test 8 4 5 14 2)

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
  · exact (Pin.tiny 12 6 7 14 3).trans (by decide)
  · exact (Pin.tiny 8 4 5 14 2).trans (by decide)

private theorem cap {p : HF.Formula 23} (a : depth p ≤ 500) :
    price (telescope 19 4 p) + 64 ≤ K := by
  rw [price,telescopeDepth]
  unfold K
  omega

theorem blockPrice : price (telescope 19 4 block) + 64 ≤ K := cap blockDepth
theorem remainingOf {Γ : List (HF.Formula 23)} (a : Pf Γ block 0) :
    Remaining Γ (shiftSlots 19 4) 3 2 1 0 := by
  have u := Given.mk a (blockDepth.trans (by decide))
  unfold block at u
  have b := Given.right u
  have c := Given.right b
  have d := Given.right c
  have e := Given.right d
  have g := Given.right e
  have j := Given.right g
  exact ⟨.inr (pad (Given.pf (Given.left j)) (by decide)),
    .inr (pad (Given.pf (Given.right j)) (by decide)),
    pad (Given.pf (Given.left u)) (by decide),pad (Given.pf (Given.left b)) (by decide),
    pad (Given.pf (Given.left c)) (by decide),pad (Given.pf (Given.left d)) (by decide),
    pad (Given.pf (Given.left e)) (by decide),pad (Given.pf (Given.left g)) (by decide)⟩

theorem remaining : Remaining (scope (k:=4) Ω block) (shiftSlots 19 4) 3 2 1 0 :=
  remainingOf (get List.mem_cons_self)

private def addNames (g : Fin 21 → Fin n) (N z : Fin n) : Fin 23 → Fin n :=
  Fin.cases z (Fin.cases N g)

private theorem firstValid {g : Fin 21 → Fin n}
    (i : Force.extend (g ∘ shiftSlots 19 2) (context (setupTheory Ω)) Γ)
    (ok : Pf Γ (.mem (g 0) (g 2)) 24)
    (cut : Pf Γ (cutF (g 0) (g 17) (g 1)) 48) :
    Pf Γ (.mem (g 1) (g 4)) (2^101) := by
  let u := HF.Formula.mem (g 0) (g 2)
  let v := cutF (g 0) (g 17) (g 1)
  have r := (PinBuild.threeCuts ((groundAt Ω).map i) (graphFacts i).1 (tables i)).2.2
  have j : Force.extend id Γ (v :: u :: Γ) := by
    intro p h
    rw [renameId]
    exact .tail _ (.tail _ h)
  have z : Pf (v :: u :: Γ) u 0 := get (.tail _ List.mem_cons_self)
  have w : Pf (v :: u :: Γ) v 0 := get List.mem_cons_self
  have h := (r.map j).point (p:=g 0) (a:=g 1) z w
  exact pad ((h.inlineProof (extra u cut)).inlineProof ok) (by decide)

private theorem fullBlock {g : Fin 21 → Fin n} {z : Fin n}
    (i : Force.extend (g ∘ shiftSlots 19 2) (context (setupTheory Ω)) Γ)
    (a : Pf Γ (rename g Four) 0) (dom : Pf Γ (names N (g 18)) 0)
    (check : Pf Γ (inputAt z (g 20)) 0) (live : Pf Γ (.mem z N) 0) :
    Pf Γ (rename (addNames g N z) block) (2^101+144) := by
  have h := Given.mk a ((depth_rename ..).le.trans (fourDepth.trans (by decide)))
  simp only [Four,Line.rename_and,rename,renCut,Pin.test,Line.rename_comp,Atomic.mapFive] at h
  have x := Given.pf (Given.left h)
  have y := Given.pf (Given.left (Given.right h))
  have t := Given.pf (Given.right (Given.right h))
  have u := firstValid i x y
  have v : Prepared.Part Γ (rename (addNames g N z) block) (2^101) 144 := by
    simp only [block,Line.rename_and,rename,renCut,Line.rename_comp,Pin.test,Atomic.mapFive,
      inputAt,SetArithmetic.two_map,SetArithmetic.three_map]
    exact Prepared.both (Prepared.one u) (Prepared.both (Prepared.one (pad x (by decide))) (Prepared.both (Prepared.one (pad y (by decide)))
      (Prepared.both (Prepared.one (pad dom (by decide))) (Prepared.both (Prepared.one (pad check (by decide)))
      (Prepared.both (Prepared.one (pad live (by decide))) (Prepared.one (pad t (by decide))))))))
  exact v (by rw [price,depth_rename]; have := blockDepth; unfold K; omega)

private theorem cap₂ {p : HF.Formula (19+2)} (hp : depth p ≤ 150) :
    price (telescope 19 2 p) + 64 ≤ K := by
  rw [price,telescopeDepth]; unfold K; omega

private theorem cap₄ {p : HF.Formula (19+4)} (hp : depth p ≤ 500) :
    depth (rename (shiftSlots 19 2) (telescope 19 4 p)) ≤ 1000 := by
  rw [depth_rename,telescopeDepth]; omega

attribute [local irreducible] Four block context setupTheory
theorem allocate {h : Nat} (law : closedAtInput domainLaw ∈ Ω)
    (mix : Pf (context (setupTheory Ω)) (telescope 19 2 Four) h)
    (height : h ≤ 2^253-3304) :
    Pf (context (setupTheory Ω)) (telescope 19 4 block) (2^253-3298) := by
  have dm := cap₂ (p:=Four) fourDepth
  let Γ := context (setupTheory Ω)
  let Δ := Four :: Γ.map (rename (shiftSlots 19 2))
  have i : Force.extend (shiftSlots 19 2) Γ Δ := fun _ h => .tail _ (List.mem_map_of_mem h)
  have goal := cap₄ (p:=block) blockDepth
  refine pad (openBlock (n:=19) (m:=2) (u:=Four) (v:=telescope 19 4 block)
    (e:=max Decide.J (2^101+144+4*12)+102) (pad mix height)
    (withChecked goal law i ?_) dm blockPrice) (by decide)
  intro m Θ g j N z dom chk live
  have h : Pf Θ (rename g Four) 0 := get (j _ List.mem_cons_self)
  have a := fullBlock (g:=g) (Force.comp i j) h dom chk live
  have v := closeBlock (r:=19) (m:=4) (u:=block) (f:=addNames g N z) a
    ((Nat.le_add_right _ 64).trans blockPrice)
  rw [Line.rename_comp]
  have e : addNames g N z ∘ shiftSlots 19 4 = g ∘ shiftSlots 19 2 := by funext j; rfl
  rw [e] at v
  exact v


end FourMix

private theorem ordinalRule {r : GroundRules.Rule} (Ω : List (HF.Formula 1))
    (i : r ∈ Symmetry.Image.graphRules) :
    closedAtInput r.sentence ∈ initial (Lookup.seedSelected [] Ω) := by
  apply keptInitial
  exact List.mem_append_right _ (GroundRules.installed
    (List.mem_append_left [] i)
    (Symmetry.Image.withInduction (Symmetry.Image.extraLaws (Lookup.seedAmbient Ω))))

theorem chooseWithFour {h : Nat}
    (law : closedAtInput domainLaw ∈ Lookup.seedSelected [] Ω)
    (graph : closedAtInput Critical.graph ∈ Lookup.seedSelected [] Ω)
    (pins : Pf (context (Lookup.target (Lookup.seedSelected [] Ω))) (telescope 19 2 Four) h)
    (size : h ≤ 2^253-3307) :
    Pf (Line.acceptable :: Lookup.target (Lookup.seedSelected [] Ω))
      (chosen HeadSite.R) (2^253-2048) :=
  Five.choose (k:=4) (u:=FourMix.block) (d:=3) (q:=2) (N:=1) (z:=0)
    (setupKept (keptInitial graph)) (groundAt (initial (Lookup.seedSelected [] Ω)))
    (FourMix.allocate (keptInitial law) pins (size.trans (by decide))) FourMix.blockPrice
    (by unfold Pin.P; decide) (fun _ _ _ _ => FourMix.remaining)

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseFour
