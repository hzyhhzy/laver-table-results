import Q5Bounds.Q5.Lower.Frontend.ForcingRetainedMix
import Hub.ForcingPinApplyBlock

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingRetainedSetup
section


/-! # Setup after opening all five order tables -/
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

open private discharge from Q5Bounds.Q5.Lower.Frontend.ForcingHeadSitePack
open private chosenRoom from Hub.ForcingPinnedTest
open Pin (P)
open Order.Compose (Ground)
namespace Five
variable {k h : Nat} {Ω Δ : List (HF.Formula 1)} {G : HF.Formula 1}
  {u : HF.Formula (19+k)} {d q N z : Fin (19+k)}

/-- Any auxiliary witnesses for conditions or names can be opened
after all five pairs have been introduced. -/
def scope (Ω : List (HF.Formula 1)) {k : Nat} (u : HF.Formula (19+k)) :=
  u :: (context Ω).map (rename (shiftSlots 19 k))

theorem scopeExt (Ω : List (HF.Formula 1)) (u : HF.Formula (19+k)) :
    Force.extend (shiftSlots 19 k) (context Ω) (scope Ω u) :=
  fun _ a => .tail _ (List.mem_map_of_mem a)

theorem groundAt (Ω : List (HF.Formula 1)) :
    Ground (context (setupTheory Ω)) := by
  have i : Force.extend (shiftSlots 9 10) (withGraph (setupTheory Ω))
      (context (setupTheory Ω)) := fun _ a => extension _ _ (.tail _ a)
  exact (Pin.ground (orderInputs Ω).equality (orderInputs Ω).meet
    (orderInputs Ω).levels).map i

private theorem dischargePairs {v : HF.Formula 1}
    (allocation : Pf (context Ω) (telescope 19 k u) h)
    (size : price (telescope 19 k u) + 64 ≤ K)
    (height : max h (P+974+k*48)+3 ≤ 2^253-3295)
    (body : Pf (scope Ω u) (rename (fun _ => shiftSlots 19 k 18) v) (P+974))
    (cap : price v + 64 ≤ K) :
    Pf (retained Ω) (rename (shiftSlots 1 8) v) (2^253-2800) := by
  let p := rename (shiftSlots 1 8) v
  have a : price p + 64 ≤ K := by
    dsimp only [p]
    rw [price,depth_rename]
    exact cap
  have b : price (rename (shiftSlots 9 10) p) + 64 ≤ K := by
    rw [price,depth_rename]
    exact a
  have w : Pf (scope Ω u)
      (rename (shiftSlots 19 k) (rename (shiftSlots 9 10) p)) (P+974) := by
    simp only [p,Line.rename_comp]
    have e : shiftSlots 19 k ∘ shiftSlots 9 10 ∘ shiftSlots 1 8 =
        fun _ => shiftSlots 19 k 18 := by
      funext j
      exact Fin.cases rfl (fun x => x.elim0) j
    rw [e]
    exact body
  have r := openBlock (n:=19) (m:=k) (u:=u) (v:=rename (shiftSlots 9 10) p)
    allocation w size b
  exact pad (eliminate a (pad r height)) (by decide)

/-- The four designated outputs are the two mixes, the name domain and
the check name. No hypotheses about table construction are required. -/
theorem choose
    (graph : closedAtInput Critical.graph ∈ Ω)
    (gnd : Ground (context Ω))
    (allocation : Pf (context Ω) (telescope 19 k u) h)
    (size : price (telescope 19 k u) + 64 ≤ K)
    (height : max h (P+974+k*48)+3 ≤ 2^253-3295)
    (build : Ground (scope Ω u) →
      Pf (scope Ω u) (rename (graphMap (shiftSlots 19 k)) anchor) 0 →
      Pf (scope Ω u) (rename (graphMap (shiftSlots 19 k)) matrix) 0 →
      All (scope Ω u) (shiftSlots 19 k) →
      Remaining (scope Ω u) (shiftSlots 19 k) d q N z) :
    Pf (Line.acceptable :: Ω) (chosen R) (2^253-2048) := by
  have i := scopeExt Ω u
  obtain ⟨a,b⟩ := graphFacts i
  have g := gnd.map i
  have v := complete i g (build g a b (tables i))
  have cap := chosenRoom small
  exact discharge graph cap (dischargePairs allocation size height v cap)

def setupPlan
    (graph : closedAtInput Critical.graph ∈ Ω)
    (allocation : Pf (context (setupTheory Ω)) (telescope 19 k u) h)
    (size : price (telescope 19 k u) + 64 ≤ K)
    (height : max h (P+974+k*48)+3 ≤ 2^253-3295)
    (build : Ground (scope (setupTheory Ω) u) →
      Pf (scope (setupTheory Ω) u) (rename (graphMap (shiftSlots 19 k)) anchor) 0 →
      Pf (scope (setupTheory Ω) u) (rename (graphMap (shiftSlots 19 k)) matrix) 0 →
      All (scope (setupTheory Ω) u) (shiftSlots 19 k) →
      Remaining (scope (setupTheory Ω) u) (shiftSlots 19 k) d q N z)
    (stages : Prepared.Stages Δ G)
    (sm : ∀ s ∈ Δ, depth s ≤ 2^246)
    (prove : ∀ s ∈ Δ, Pf (expanded (setupTheory Ω)) (atHead s) (floorHeight-630)) :
    SitePlan (setupTheory Ω) :=
  plan stages (choose (setupKept graph) (groundAt Ω) allocation size height build) sm prove

end Five

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingRetainedSetup

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingPinApply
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
open Q5Bounds.Frontend.SetProof.Order
open private Given Given.mk Given.pf Given.left Given.right
  from Hub.CodeEquationForward
namespace Five

variable {Ω Δ : List (HF.Formula 1)} {G : HF.Formula 1}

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
  have h := Saved.lawsDepth.trans (by decide : 120 ≤ 560)
  have first : Saved.At Γ middleSlots Saved.laws 256 :=
    ⟨pad (Given.pf (Given.left j)) (by decide),h⟩
  have last : Saved.At Γ lastSlots Saved.laws 256 :=
    ⟨pad (Given.pf (Given.right j)) (by decide),h⟩
  exact ⟨.inl (Saved.rules (f:=middleSlots) first),.inl (Saved.rules (f:=lastSlots) last),
    pad (Given.pf (Given.left u)) (by decide),pad (Given.pf (Given.left b)) (by decide),
    pad (Given.pf (Given.left c)) (by decide),pad (Given.pf (Given.left d)) (by decide),
    pad (Given.pf (Given.left e)) (by decide),pad (Given.pf (Given.left g)) (by decide)⟩

theorem remaining : Remaining (scope (k:=4) Ω block) (shiftSlots 19 4) 3 2 1 0 :=
  remainingOf (get List.mem_cons_self)

/-- No local witness callback is needed after proving this single allocation. -/
def planOfBlock {h : Nat} (graph : closedAtInput Critical.graph ∈ Ω)
    (allocation : Pf (context (setupTheory Ω)) (telescope 19 4 block) h)
    (height : h ≤ 2^253-3298)
    (stages : Prepared.Stages Δ G)
    (sm : ∀ s ∈ Δ, depth s ≤ 2^246)
    (prove : ∀ s ∈ Δ, Pf (expanded (setupTheory Ω)) (atHead s) (floorHeight-630)) :
    SitePlan (setupTheory Ω) :=
  setupPlan (k:=4) (u:=block) (d:=3) (q:=2) (N:=1) (z:=0)
    graph allocation blockPrice (by unfold P; omega)
    (fun _ _ _ _ => remaining) stages sm prove

end Five

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingPinApply

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingPinBuildRaw
section


/-! # Restricting a raw support at the retained initial level -/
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

open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open GraphKit.Orders (cutF dep_cut regularF dep_relation carrierF relationF stepF)
open private Order.spec from Hub.CodeSetOrderPairs
open private Given Given.mk Given.left Given.right Given.pf Given.split
  from Hub.CodeEquationForward
open private anchorDepth from Hub.ForcingPinnedTest
open private Pin.reg from Hub.ForcingMeasureRegistryMap

namespace PinBuild
variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {t p a b u B L s : Fin n}

/- A row of the cut belongs to p and to V_t. The rank clause for p
at the regular stage t therefore bounds every row of the cut in the
same V_b with b ∈ t. Apply the hierarchy equation to this bound.
Regularity suffices even when t itself is not a forcing coordinate. -/

theorem readCarrier (v : Pf Γ (Pin.carrier B s) 48) (p : Fin n) :
    Pf Γ ((HF.Formula.mem p B).imp (relationF s p p)) 154 ∧
    Pf Γ ((relationF s p p).imp (.mem p B)) 154 := by
  have a := Order.spec (P:=carrierF) (C:=B) (s:=s) (pad v (by decide)) p
    ((dep_relation 1 0 0).trans (by decide))
  rw [renameCarrier] at a
  exact a

theorem rawOfMember (v : Pf Γ (Pin.carrier B s) 48) (vp : Pf Γ (.mem p B) 0) :
    Hit Γ (raw p) 203 := by
  have a := ap (readCarrier v p).1 vp
  have j : Hit Γ (ex (Order.record 0 s.succ p.succ p.succ)) 155 :=
    ⟨a,Order.Compose.small (dep_relation s p p)⟩
  have k := (unpack j.opened.right.pf).right.right.left
  have small := Order.Compose.small (depthRaw p)
  refine ⟨j.elim (p:=raw p) (e:=96) ?_ small,small⟩
  rw [renRaw]
  exact done k.pf

private theorem bound (h : Hit Γ (cutF p t a) 24) (i : Hit Γ (Order.Compose.rank p t b) 24) :
    Pf Γ (bounded a b) 83 := by
  let q := HF.Formula.mem 0 a.succ
  have u := (h.shiftCut (added q Γ)).was (w:=0) (get (u:=q) (d:=0) List.mem_cons_self)
  have j := ((i.fresh.under q).ap u.left.pf).ap u.right.pf
  exact (done j.pf).imp.all (Order.Compose.small (boundedDepth ..))

theorem cutBound (reg : Pf Γ (regularF t) 512)
    (v : Hit Γ (raw p) 203) (h : Hit Γ (cutF p t a) 24) :
    Pf Γ (lowerBound a t) 561 := by
  let P := andF (.mem 0 t.succ) (Order.Compose.rank p.succ t.succ 0)
  have l := v.ranksAt reg
  have z := bound (h.shiftCut (added P Γ)) l.opened.right
  have m := lowerOfBound l.opened.left.pf z
  refine l.elim (e:=119) ?_ (Order.Compose.small (lowerDepth a t))
  rw [renLower]
  exact done m

open Q5Bounds.Theory (ordinalFormula)
theorem ordinal (k : Pf Γ (regularF t) 512) : Pf Γ (ordinalFormula t) 536 := by
  have h := Hit.mk k (Order.Compose.small (regDepth ..))
  rw [regularF,GraphKit.Orders.regular,Line.rename_and] at h
  exact h.left.pf

theorem inFirst (k : Ground Γ) (reg : Pf Γ (regularF t) 512)
    (lev : Pf Γ (level t L) 512) (v : Pf Γ (Pin.carrier B s) 48)
    (vp : Pf Γ (.mem p B) 0) (h : Pf Γ (cutF p t a) 0) :
    Pf Γ (.mem a L) (2^100+64) := by
  have r := cutBound reg (rawOfMember v vp)
    ⟨pad h (by decide),Order.Compose.small (dep_cut ..)⟩
  have j := ((k.uniformAt (ordinal reg)).values lev).character a
  exact pad (j.right.ap r).pf (by decide)

end PinBuild

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingPinBuildRaw

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingPinBuildSource
section


/-! # The first source law from the anchor and the carrier at u -/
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

open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open GraphKit.Orders (cutF dep_cut regularF dep_relation carrierF relationF stepF)
open private Order.spec from Hub.CodeSetOrderPairs
open private Given Given.mk Given.left Given.right Given.pf Given.split
  from Hub.CodeEquationForward
open private anchorDepth from Hub.ForcingPinnedTest
open private Pin.reg from Hub.ForcingMeasureRegistryMap

namespace PinBuild
variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {t p a b u B L s : Fin n}

theorem firstData {j : Fin 8 → Fin n} (h : Pf Γ (rename j anchor) 0) :
    Pf Γ (regularF (j 1)) 512 ∧ Pf Γ (level (j 1) (j 7)) 512 := by
  have b := Given.mk h ((depth_rename j anchor).le.trans (anchorDepth.trans (by decide)))
  have g := Given.left (Given.split b)
  have k := Given.left (Given.split (Given.left (Given.split g)))
  have t := Given.right (Given.split g)
  have u := Given.right (Given.split t)
  have w := Given.right (Given.split u)
  have z := Given.pf (Given.left (Given.split (Given.left (Given.split w))))
  rw [Line.rename_comp,SetArithmetic.two_map] at z
  exact ⟨Pin.reg k (by decide),pad z (by decide)⟩

theorem carryCarrier (i : Force.extend f Γ Δ) (v : Pf Γ (Pin.carrier B s) 48) :
    Pf Δ (Pin.carrier (f B) (f s)) 48 := by
  have k := carry i v
  rw [Pin.carrier,Line.rename_comp,SetArithmetic.two_map] at k
  exact k

theorem sourceDepth : depth Saved.sourceF ≤ 430 := by
  have h := Saved.lawsDepth
  rw [Saved.laws,depth_and] at h
  omega

/-- Open two condition variables and the membership and cut hypotheses.
The parameters may coincide under any substitution. -/
theorem closeCut {d : Nat} (B t L : Fin n)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ p a, Pf Δ (.mem p (f B)) 0 → Pf Δ (cutF p (f t) a) 0 →
        Pf Δ (.mem a (f L)) d) :
    Goal Γ (.all (.all (.imp (.mem 1 B.succ.succ) ((cutF 1 t.succ.succ 0).imp
      (.mem 0 L.succ.succ))))) (d+12) := by
  apply Goal.all
  apply Goal.all
  apply Goal.imp
  apply Goal.imp
  apply done
  apply body (f:=Fin.succ ∘ Fin.succ) _ 1 0
  · exact get (.tail _ List.mem_cons_self)
  · exact get List.mem_cons_self
  · intro v i
    rw [←Line.rename_comp]
    exact .tail _ (.tail _ (List.mem_map_of_mem (List.mem_map_of_mem i)))

theorem source {σ : Fin 10 → Fin n} (k : Ground Γ)
    (reg : Pf Γ (regularF (σ 8)) 512) (lev : Pf Γ (level (σ 8) (σ 0)) 512)
    (v : Pf Γ (Pin.carrier (σ 1) s) 48) :
    Pf Γ (rename σ Saved.sourceF) (2^100+76) := by
  suffices g : Goal Γ (rename σ Saved.sourceF) (2^100+76) from
    g ((depth_rename ..).le.trans sourceDepth)
  simp only [Saved.sourceF,rename,renCut]
  apply closeCut (d:=2^100+64) (σ 1) (σ 8) (σ 0)
  intro m Δ f i p a vp cut
  have h := carry i reg
  have j := carry i lev
  rw [renReg] at h
  rw [renLevel] at j
  exact inFirst (k.map i) h j (carryCarrier i v) vp cut

/-- This conjunct of the 23-slot matrix can be proved before the
mixes or name witnesses have been chosen. -/
theorem middleSource {Ω : List (HF.Formula 1)} {Γ : List (HF.Formula 23)}
    (i : Force.extend (shiftSlots 19 4) (Five.context (setupTheory Ω)) Γ) :
    Pf Γ (rename Five.middleSlots Saved.sourceF) (2^100+76) := by
  obtain ⟨a,b⟩ := firstData (Five.graphFacts i).1
  exact source (σ:=Five.middleSlots) ((Five.groundAt Ω).map i)
    a b (Five.tables i).u.carrier

end PinBuild

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingPinBuildSource

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingPinBuildSlice
section


/-! # Restriction of an earlier test at an arbitrary regular stage -/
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

open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open GraphKit.Orders (cutF dep_cut regularF dep_relation carrierF relationF stepF)
open private Order.spec from Hub.CodeSetOrderPairs
open private Given Given.mk Given.left Given.right Given.pf Given.split
  from Hub.CodeEquationForward
open private anchorDepth from Hub.ForcingPinnedTest
open private Pin.reg from Hub.ForcingMeasureRegistryMap

namespace PinBuild
variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {t p a b u B L s : Fin n}

open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open GraphKit.Orders (dep_in)
variable {c g x r : Fin n}

/- For c ∈ t, a cut of a = x|t at c is a cut of x at c. Membership
in the level at c implies membership in the level at t. The other
direction is just inclusion. This carries the same history test across
the two cuts without using any negative limit-stage hypothesis. -/
structure RegularSlice (Γ : List (HF.Formula n)) (x t a c : Fin n) : Prop extends Ground Γ where
  reg : Pf Γ (regularF t) 512
  lev : Hit Γ (ex (level t.succ 0)) 296
  cut : Hit Γ (cutF x t a) 24
  mem : Pf Γ (.mem c t) 0

theorem RegularSlice.map (h : RegularSlice Γ x t a c) (i : Force.extend f Γ Δ) :
    RegularSlice Δ (f x) (f t) (f a) (f c) := by
  have k := carry i h.reg
  rw [renReg] at k
  exact ⟨h.toGround.map i,k,h.lev.shiftExists i,h.cut.shiftCut i,carry i h.mem⟩

theorem RegularSlice.liftCut (h : RegularSlice Γ x t a c) (i : Hit Γ (cutF a c b) 24) :
    Pf Γ (cutF x c b) (2^100+1200) := by
  let p := HF.Formula.mem 0 b.succ
  let q := Order.Compose.belongs 0 x.succ c.succ
  have j := i.fresh.left.start
  have r := (h.cut.shiftCut (added p Γ)).was j.left.pf
  have u := (done r.left.pf).leftRight (done j.right.pf)
  have z : Hit (q :: Γ.map (rename Fin.succ)) q 0 := by
    have e := dep_in 0 c.succ
    exact ⟨get List.mem_cons_self,by simp only [q,Order.Compose.belongs,depth_and,depth]; omega⟩
  have s := h.map (added q Γ)
  have w := Order.Compose.mono s.toGround (ordinal s.reg) s.lev s.mem z.right.pf
  have l := s.cut.put (pad z.left.pf (by decide : 24 ≤ 2^100+1024)) w
  have k := i.shiftCut (added q Γ)
  have d := k.put l (pad z.right.pf (by decide : 24 ≤ 2^100+1049))
  exact pad ((u.imp.leftRight (done d).imp).all (Order.Compose.small (dep_cut x c b))) (by decide)

theorem RegularSlice.trigger (h : RegularSlice Γ x t a c) (i : Pf Γ (test g a c r) 0) :
    Pf Γ (test g x c r) (2^100+1284) := by
  let P := andF (cutF a.succ c.succ 0) (tripleF g.succ c.succ r.succ 0)
  have z := Hit.mk i (Order.Compose.small (depthTest ..))
  have w := (h.map (added P Γ)).liftCut z.opened.left
  refine z.elim (e:=2^100+1236) ?_ (Order.Compose.small (depthTest g x c r))
  rw [renTest]
  apply Goal.witness (P:=andF (cutF x.succ.succ c.succ.succ 0)
    (tripleF g.succ.succ c.succ.succ r.succ.succ 0)) 0
  rw [Line.rename_and,renCut,renTriple]
  exact (done w).leftRight (done z.opened.right.pf)

open Term (consistentF)
open GraphKit.Orders (dep_con)
open private Order.Compose.one from Hub.CodeComposeCut

private theorem identity (p : HF.Formula n) : Goal Γ (p.imp p) 2 :=
  (done (get (d:=0) (Γ:=p :: Γ) List.mem_cons_self)).imp

/-- For the diagonal comparison, uniqueness transfers by inclusion
alone. The second conjunct is the identity implication. -/
theorem onDiagonal (cut : Hit Γ (cutF x t a) 24)
    (v : Pf Γ (consistentF g x x c r) (2^100+1472)) :
    Pf Γ (consistentF g a a c r) (2^100+1550) := by
  have f := Force.comp (Order.Compose.up Γ) (Order.Compose.up _)
  have j := (Hit.mk v (Order.Compose.small (dep_con ..))).fresh.fresh
  have z := Order.Compose.one (cut.shiftCut f) (g:=g.succ.succ) (c:=c.succ.succ)
    (r:=r.succ.succ) (i:=1) (y:=0) j.left
  exact pad ((z.leftRight (identity _)).all.all
    (Order.Compose.small (dep_con g a a c r))) (by decide)

end PinBuild

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingPinBuildSlice

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingPinBuildStep
section



/-! # Preservation of the recursive carrier test by a regular cut -/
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

open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open GraphKit.Orders (cutF dep_cut regularF dep_relation carrierF relationF stepF)
open private Order.spec from Hub.CodeSetOrderPairs
open private Given Given.mk Given.left Given.right Given.pf Given.split
  from Hub.CodeEquationForward
open private anchorDepth from Hub.ForcingPinnedTest
open private Pin.reg from Hub.ForcingMeasureRegistryMap

namespace PinBuild
variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {t p a b u B L s : Fin n}

open GraphKit.Orders (coordinateF dep_step)
open Term (consistentF)
variable {g x c r : Fin n}

private theorem evaluate (k : Pf Γ (stepF g s x x) 0)
    (i : Pf Γ (.mem c s) 566) (v : Pf Γ (coordinateF c) 0)
    (b : Pf Γ (Order.Compose.test g x c r) (2^100+1284)) :
    Pf Γ (consistentF g x x c r) (2^100+1472) := by
  have a := (unpack k).right.right.right.atSlot c
  simp only [rename,renCoord,renTest,renCons] at a
  have h := ((a.ap i).ap v).atSlot r
  rw [rename,renTest,renCons] at h
  exact pad (h.ap b).pf (by decide)

theorem stepCut (k : Ground Γ) (reg : Pf Γ (regularF t) 512)
    (big : Pf Γ (regularF s) 512) (i : Pf Γ (.mem t s) 0)
    (v : Pf Γ (stepF g s x x) 0) (cut : Hit Γ (cutF x t a) 24) :
    Pf Γ (stepF g t a a) (2^100+1636) := by
  have lev := levelExists (unpack v).left.pf i
  have rawx := (unpack v).right.right.left
  have b := cutBound reg (rawx.pad (by decide)) cut
  have u := fromLower k (ordinal reg) lev b
  refine Order.Compose.build (g:=g) (s:=t) (x:=a) (y:=a) (d:=2^100+1550) (pad u (by decide)) (pad u (by decide))
    (pad (rawCut cut rawx) (by decide)) ?_
  intro m Δ σ j c r mem cc test
  have reg' := carry j reg
  rw [renReg] at reg'
  have h : RegularSlice Δ (σ x) (σ t) (σ a) c :=
    ⟨k.map j,reg',lev.shiftExists j,cut.shiftCut j,mem⟩
  have ord := carry j (ordinal big)
  rw [renOrd] at ord
  have old := Order.Compose.trans ord (t:=σ t) (carry j i) mem
  exact onDiagonal (cut.shiftCut j)
    (evaluate (stepCarry j v) old cc (h.trigger test))

theorem historyCut (big : Pf Γ (regularF s) 512) (i : Pf Γ (.mem t s) 0)
    (h : Pf Γ (Order.history g s) 24) : Pf Γ (Order.history g t) 573 := by
  have z : Hit Γ (.all (.imp (.mem 0 s.succ) (Order.Compose.rows g.succ 0))) 24 :=
    ⟨h,Order.Compose.small (histDepth g s)⟩
  let p := HF.Formula.mem 0 t.succ
  have j := added p Γ
  have a := carry j (ordinal big)
  rw [renOrd] at a
  have b := Order.Compose.trans a (x:=0) (t:=t.succ) (carry j i)
    (get (Γ:=p :: Γ.map (rename Fin.succ)) (u:=p) (d:=0) List.mem_cons_self)
  have r := (z.fresh.under p).ap b
  exact (done r.pf).imp.all (Order.Compose.small (histDepth g t))

end PinBuild

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingPinBuildStep

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingPinBuildRestrict
section


/-! # Preservation of the recursive carrier test by a regular cut -/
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

open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open GraphKit.Orders (cutF dep_cut regularF dep_relation carrierF relationF stepF)
open private Order.spec from Hub.CodeSetOrderPairs
open private Given Given.mk Given.left Given.right Given.pf Given.split
  from Hub.CodeEquationForward
open private anchorDepth from Hub.ForcingPinnedTest
open private Pin.reg from Hub.ForcingMeasureRegistryMap

namespace PinBuild
variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {t p a b u B L s : Fin n}

open GraphKit.Orders (coordinateF dep_step)
open Term (consistentF)
variable {g x c r : Fin n}

theorem recordCut (k : Ground Γ) (reg : Pf Γ (regularF t) 512)
    (big : Pf Γ (regularF s) 512) (i : Pf Γ (.mem t s) 0)
    (v : Hit Γ (Order.record g s x x) 0) (cut : Hit Γ (cutF x t a) 24) :
    Goal Γ (relationF t a a) (2^100+1696) := by
  let p := stepF g s x x
  have j := stepCut (g:=g) (x:=x) (k.push p) (extra p reg) (extra p big) (extra p i)
    (get (u:=p) List.mem_cons_self) (cut.under p)
  have w := j.inlineProof v.right.pf
  have h := historyCut big i v.left.pf
  apply Goal.witness (d:=2^100+1684) (P:=Order.record 0 t.succ a.succ a.succ) g
  rw [renameRecord]
  exact (done h).leftRight (done w)

theorem diagonalCut (k : Ground Γ) (reg : Pf Γ (regularF t) 512)
    (big : Pf Γ (regularF s) 512) (i : Pf Γ (.mem t s) 0)
    (v : Pf Γ (relationF s x x) 155) (cut : Pf Γ (cutF x t a) 0) :
    Pf Γ (relationF t a a) (2^100+1744) := by
  let P := Order.record 0 s.succ x.succ x.succ
  have z : Hit Γ (ex P) 155 := ⟨v,Order.Compose.small (dep_relation s x x)⟩
  have reg' := carry (added P Γ) reg
  have big' := carry (added P Γ) big
  rw [renReg] at reg' big'
  have c : Hit Γ (cutF x t a) 24 :=
    ⟨pad cut (by decide),Order.Compose.small (dep_cut ..)⟩
  refine z.elim (p:=relationF t a a) (e:=2^100+1696) ?_ (Order.Compose.small (dep_relation t a a))
  rw [renameRelation]
  exact recordCut (k.next P) reg' big' (carry (added P Γ) i) z.opened (c.shiftCut (added P Γ))

end PinBuild

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingPinBuildRestrict

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingPinBuildValid
section


/-! # Universal source and target restrictions in any extension -/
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

open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open GraphKit.Orders (cutF dep_cut regularF dep_relation carrierF relationF stepF)
open private Order.spec from Hub.CodeSetOrderPairs
open private Given Given.mk Given.left Given.right Given.pf Given.split
  from Hub.CodeEquationForward
open private anchorDepth from Hub.ForcingPinnedTest
open private Pin.reg from Hub.ForcingMeasureRegistryMap

namespace PinBuild
variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {t p a b u B L s : Fin n}

variable {A : Fin n} {σ : Fin 10 → Fin n}

structure CutData (Γ : List (HF.Formula n)) (A B t s : Fin n) : Prop where
  ground : Ground Γ
  reg : Pf Γ (regularF t) 512
  big : Pf Γ (regularF s) 512
  lt : Pf Γ (.mem t s) 566
  left : Pf Γ (Pin.carrier A t) 48
  right : Pf Γ (Pin.carrier B s) 48

theorem CutData.map (k : CutData Γ A B t s) (i : Force.extend f Γ Δ) :
    CutData Δ (f A) (f B) (f t) (f s) := by
  have a := carry i k.reg
  have b := carry i k.big
  rw [renReg] at a b
  exact ⟨k.ground.map i,a,b,carry i k.lt,carryCarrier i k.left,carryCarrier i k.right⟩

theorem CutData.point (k : CutData Γ A B t s)
    (v : Pf Γ (.mem p B) 0) (h : Pf Γ (cutF p t a) 0) :
    Pf Γ (.mem a A) (2^100+2311) := by
  let q := HF.Formula.mem t s
  have r := ap (readCarrier k.right p).1 v
  have z := diagonalCut (k.ground.push q) (extra q k.reg) (extra q k.big)
    (get List.mem_cons_self) (extra q r) (extra q h)
  exact ap (readCarrier k.left a).2 (z.inlineProof k.lt)

theorem validDepth : depth Saved.validF ≤ 430 := by
  have h := Saved.lawsDepth
  rw [Saved.laws,depth_and,depth_and,depth_and,depth_and] at h
  omega

theorem CutData.valid (k : CutData Γ (σ 2) (σ 3) (σ 9) s) :
    Pf Γ (rename σ Saved.validF) (2^100+2323) := by
  suffices g : Goal Γ (rename σ Saved.validF) (2^100+2323) from
    g ((depth_rename ..).le.trans validDepth)
  simp only [Saved.validF,rename,renCut]
  apply closeCut (d:=2^100+2311) (σ 3) (σ 9) (σ 2)
  intro m Δ f i p a vp cut
  exact (k.map i).point vp cut

theorem CutData.source (k : CutData Γ (σ 0) (σ 1) (σ 8) s) :
    Pf Γ (rename σ Saved.sourceF) (2^100+2323) := by
  suffices g : Goal Γ (rename σ Saved.sourceF) (2^100+2323) from
    g ((depth_rename ..).le.trans sourceDepth)
  simp only [Saved.sourceF,rename,renCut]
  apply closeCut (d:=2^100+2311) (σ 1) (σ 8) (σ 0)
  intro m Δ f i p a vp cut
  exact (k.map i).point vp cut

/-- Restriction from a to u, from v to λ, and from b to v uses
only the retained graph and the five carrier definitions. -/
theorem threeCuts {j : Fin 19 → Fin n} (k : Ground Γ)
    (h : Pf Γ (rename (Five.graphMap j) anchor) 0) (p : Five.All Γ j) :
    CutData Γ (j 8) (j 4) (j 12) (j 14) ∧
    CutData Γ (j 6) (j 2) (j 13) (j 15) ∧
    CutData Γ (j 2) (j 0) (j 15) (j 16) := by
  let a := Five.graphMap j
  have i := Given.mk h ((depth_rename a anchor).le.trans (anchorDepth.trans (by decide)))
  have u := Given.left (Given.split i)
  have k₁ := Given.left (Given.split u)
  have k₂ := Given.right (Given.split k₁)
  have k₃ := Given.right (Given.split k₂)
  have k₄ := Given.right (Given.split k₃)
  have k₅ := Given.right (Given.split k₄)
  have r₂ := Pin.reg (Given.left (Given.split k₂)) (by decide)
  have r₃ := Pin.reg (Given.left (Given.split k₃)) (by decide)
  have r₄ := Pin.reg (Given.left (Given.split k₄)) (by decide)
  have r₅ := Pin.reg (Given.left (Given.split k₅)) (by decide)
  have r₆ := Pin.reg (Given.right (Given.split k₅)) (by decide)
  have c₁ := Given.left (Given.split (Given.right (Given.split u)))
  have c₂ := Given.right (Given.split c₁)
  have c₃ := Given.right (Given.split c₂)
  have c₄ := Given.right (Given.split c₃)
  have x : Pf Γ (.mem (a 2) (a 3)) 512 :=
    pad (Given.pf (Given.left (Given.split c₂))) (by decide)
  have y : Pf Γ (.mem (a 3) (a 4)) 512 :=
    pad (Given.pf (Given.left (Given.split c₃))) (by decide)
  have z : Pf Γ (.mem (a 4) (a 5)) 512 :=
    pad (Given.pf (Given.left (Given.split c₄))) (by decide)
  have w : Pf Γ (.mem (a 5) (a 6)) 566 :=
    pad (Given.pf (Given.right (Given.split c₄))) (by decide)
  have xa := Order.Compose.trans (ordinal r₄) y x
  have lv := Order.Compose.trans (ordinal r₅) z y
  exact ⟨⟨k,r₂,r₄,xa,p.u.carrier,p.a.carrier⟩,
    ⟨k,r₃,r₅,lv,p.middle.carrier,p.v.carrier⟩,
    ⟨k,r₅,r₆,w,p.v.carrier,p.b.carrier⟩⟩

/-- Four of the sixteen universal conjuncts need no new set construction.
All four proofs are available independently of the first four slots. -/
theorem fourLaws {Ω : List (HF.Formula 1)} {Γ : List (HF.Formula 23)}
    (i : Force.extend (shiftSlots 19 4) (Five.context (setupTheory Ω)) Γ) :
    Pf Γ (rename Five.middleSlots Saved.sourceF) (2^100+2323) ∧
    Pf Γ (rename Five.middleSlots Saved.validF) (2^100+2323) ∧
    Pf Γ (rename Five.lastSlots Saved.sourceF) (2^100+2323) ∧
    Pf Γ (rename Five.lastSlots Saved.validF) (2^100+2323) := by
  obtain ⟨a,b,c⟩ := threeCuts ((Five.groundAt Ω).map i) (Five.graphFacts i).1 (Five.tables i)
  exact ⟨pad (middleSource i) (by decide), b.valid (σ:=Five.middleSlots),
    a.source (σ:=Five.lastSlots), c.valid (σ:=Five.lastSlots)⟩

end PinBuild

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingPinBuildValid
