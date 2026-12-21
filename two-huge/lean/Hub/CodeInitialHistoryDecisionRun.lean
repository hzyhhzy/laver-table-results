import Hub.CodeHeadShortDecisionRead
import Hub.CodeInitialListingGraphRows
import Hub.CodeSitePowerShortCandidate
import Hub.CodeSitePowerShortEarlier
import Hub.CodeInitialHistoryStage
import Hub.CodeSiteRankPairLive
import Hub.CodeJointProjectedRank
import Hub.CodeSetFacts
import Hub.CodeHeadShortDensity
import Hub.CodeSitePowerShortRecords
import Hub.CodeSiteChooseEmpty

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryDecisionRun
section




/-! # Reading the full history of the initial-site run

The sequence satisfies the inductive invariant by the very same test
that was used for the dependent choice table. This also handles the
empty history, without an exceptional final step. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth)
open GraphKit.Orders (cutF)
open Force (Site Pf K get ap pad comp carry carryValid carryEdge checkAt edge)
open GroundRules (Ready Rule)
open HeadForcing.Dependent (History Link Run)
open HeadForcing.Dependent.Transition
open Q5Bounds.Theory (ordinalFormula)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {w v : Site n} {α : Fin 7 → Fin n}
  {p t η r x C B T C' B' r' x' q h z i j k a b c I J Y U A X F R κ l s y : Fin n}

open HeadForcing.Dependent.Transition.Short (Rules)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing.BoundedName (Table)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
open SetArithmetic (three)
open Decide (carryCheck)
open DC.First (chainJoin)

def decisionRules : List Rule :=
  [goodRunRule, HeadForcing.Normal.rows.rule, HeadForcing.Dependent.Transition.test.rule,
   Short.Cone.rule, Short.Origin.rule, Short.Projected.test.rule, Short.Comparison.test.rule, sameRule]

theorem decisionSame (C : Rules Γ w) (h : Ready Γ PathName.rules) (paid : Ready Γ decisionRules) :
    Pf Γ (Search.Reflection.Same.allChecks w) (2^246+31) :=
  Search.Reflection.Same.runOf (w:=w)
    ⟨C.E,C.A,Decide.realise _ C.E C.pair C.zero C.uniq⟩
    (h extRule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (paid sameRule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))

theorem decisionRun (C : Rules Γ w) (ready : Ready Γ decisionRules)
    (vp : Pf Γ (Force.valid w p) 512) (ord : Pf Γ (ordinalFormula I) 24)
    (ci : Pf Γ (checkAt J I) 512)
    (vq : Pf Γ (Force.valid w q) 0) (qp : Pf Γ (edge w q p) 0)
    (tbl : Search.Reflection.Operation.Forward.Joint.Lookup.Listing.BoundedName.Table Γ HeadForcing.Dependent.Transition.test (HeadForcing.Dependent.Transition.params w J X X B T t) h R)
    (run : Pf Γ (Run w q J X R y) 0)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ u, Pf Δ (Force.valid (w.map f) u) 512 → Pf Δ (edge (w.map f) u (f p)) (2^239+18) →
      Pf Δ (History (w.map f) u (f J) (f X) (f y)) (2^247) →
      Pf Δ (GoodAt (w.map f) u (f J) (f y) (f X) (f B) (f T) (f t)) (2^247) →
      Pf Δ .bot d) :
    Pf Γ .bot (max d (2^239)+25) := by
  refine pad (HeadForcing.Dependent.parts (κ:=J) (X:=X) (R:=R) (u:=y)
    (e:=d) C.O (pad vq (by decide)) run ?_) (by omega)
  intro m Δ f j v vv vq' seq law
  have vc := pad vv (by decide : 0 ≤ 512)
  have b := C.map j
  have vp' := chainJoin b.O (carryValid j vp) (carryValid j (pad vq (by decide : 0 ≤ 512)))
    vc vq' (carryEdge j qp)
  rw [show (f ∘ Fin.cases y (three R X J)) =
      Fin.cases (f y) (three (f R) (f X) (f J)) from
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun k => k.elim0))))] at law
  have table := mapTable (w:=w) (κ:=J) (X:=X) (U:=X) (B:=B) (T:=T) (t:=t) tbl j
  have o := carry j ord
  rw [Order.Compose.renOrd] at o
  have paid : Ready Γ [goodRunRule] := ready.restrict (fun _ i => by
    rw [List.mem_singleton] at i
    rw [i]
    exact List.mem_cons_self)
  have yes := RunProof.solution b vc (paid.map j) o (carryCheck j ci) table seq law
  exact go j v vc (pad vp' (by decide)) (pad seq (by decide)) yes

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryDecisionRun

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryAllFees
section






/-! # All ground instances used for short-history decisions -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CutoffCompactness ScopeCalculus MoveLive
open CodeInduction
open CodeInduction.Quot
open SetArithmetic (three)
open GraphKit (depth depth_rename)
open GraphKit.Premise (atIndex)
open Force (Site Pf K pad comp carry carryValid checkAt edge)
open GroundRules (Ready Rule)
open Source.Forcing.Realize.Critical
open HeadForcing.Dependent.Transition
open Q5Bounds.Theory (ordinalFormula)
open DC.First (tr)

variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Φ : List (HF.Formula 7)}
  {w : Site n} {q η t B Y X F S σ p : Fin n}

open Search.Reflection.Operation.Forward.Joint.Lookup.Listing

def generalRules : List Rule :=
  lowRule :: Power.Recode.Common.MixedHistory.Projected.allFees

def fullRules : List Rule :=
  Readback.test.rule :: (generalRules ++ decisionRules)

theorem fullLength : fullRules.length ≤ 2^229 := by decide +kernel

theorem splitFees (paid : Ready Γ fullRules) :
    Ready Γ [Readback.test.rule] ∧ Ready Γ generalRules ∧ Ready Γ decisionRules := by
  refine ⟨?_,paid.restrict (fun _ i => .tail _ (List.mem_append_left _ i)),
    paid.restrict (fun _ i => .tail _ (List.mem_append_right _ i))⟩
  intro z hz
  obtain rfl := List.mem_singleton.mp hz
  exact paid _ (.head _)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryAllFees

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryContainsRows
section




/-! # Inclusion of the old image from membership transfer

A forced member of the old image is densely equal to an active
output. Its tag supplies a valid earlier condition and a literal child
active there. Move the child's membership at that condition and
restrict it along the edge recovered from the tag. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (two)
open Force (Pf Site pad ap comp carryValid carryEdge)
open HeadForcing.Dependent.Transition
open DC.First (tr introAt introEvery)
open Atoms.EqLogic (memAt carryEq)
open Decide (carryNotMem denyMem childMember transport)

variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {w v : Site n} {q Y X E x t : Fin n}

namespace Old

def Forward (Γ : List (HF.Formula n)) (w v : Site n) (E x X : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ p a b, Pf Δ (Force.valid (w.map f) p) 512 → Pf Δ (entry (f E) a b) 2048 →
      Pf Δ (memAt (w.map f) p a (f x)) (2^246) →
      Pf Δ (Force.valid (v.map f) p) (2^246+1000) ∧
      Pf Δ (memAt (v.map f) p b (f X)) (2^246+1000)

theorem Forward.map (a : Forward Γ w v E x X) (i : Force.extend f Γ Δ) :
    Forward Δ (w.map f) (v.map f) (f E) (f x) (f X) := fun j => a (comp i j)

private theorem respond {r b z : Fin n} (name : Name Γ w x E Y) (A : Foundation.Data Γ w)
    (D : Short.Rules Γ v) (h : Forward Γ w v E x X)
    (vr : Pf Γ (Force.valid v r) 512) (rz : Pf Γ (Force.edge v r z) 512)
    (active : Pf Γ (Atoms.EqLogic.active v r b Y) 512)
    (eq : Pf Γ (Atoms.EqLogic.eqAt v r t b) 512) (no : Pf Γ (Decide.notMem v z t X) 512) :
    Pf Γ .bot (2^246+18000) := by
  refine pad (name.inspect (r:=r) (b:=b) (d:=2^246+15000) D active ?_) (by decide)
  intro k Θ o u p a vp rp act ab
  have live := carryValid u vr
  have old := childMember (A.map u) vp act
  obtain ⟨vp',fresh⟩ := h u p a (o b) vp ab (pad old (by decide))
  have B := D.A.map u
  have lower := (Force.Laws.here B.order).down (r:=2) (.mem 0 1) p (o r) (two (o b) (o X))
  have here : Pf Θ (memAt (v.map o) (o r) (o b) (o X)) (2^246+2000) :=
    pad (ap (ap (ap (ap lower vp') live) rp) fresh) (by decide)
  have hit := transport B live (B.symmetry live (carryEq u eq))
    (ap (B.here.refl (o r) (o X)) live) here
  exact pad (denyMem live (carryEdge u rz) (carryNotMem u no) hit) (by decide)

private theorem member (name : Name Γ w x E Y) (A : Foundation.Data Γ w)
    (D : Short.Rules Γ v) (h : Forward Γ w v E x X)
    (vq : Pf Γ (Force.valid v q) 512) (mem : Pf Γ (memAt v q t Y) 0) :
    Pf Γ (memAt v q t X) (2^246+2^245) := by
  refine pad (Decide.regular (σ:=two t X) (d:=2^246+20000) D.A vq (.mem 0 1) (by decide) ?_)
    (by decide)
  intro m Δ f i z vz zq no
  rw [SetArithmetic.two_map] at no
  refine pad (Foundation.witness (k:=2^246+18000) (Foundation.carryMem i mem) vz zq ?_)
    (by decide)
  intro l Ξ g j r b vr rz active eq
  have ij := comp i j
  exact respond (r:=r) (b:=b) (z:=g z) (t:=g (f t)) (name.map ij)
    (A.map ij) (D.map ij) (h.map ij) vr rz active eq
    (carryNotMem (x:=f t) (y:=f X) j no)

theorem Name.contains (name : Name Γ w x E Y) (A : Foundation.Data Γ w)
    (D : Short.Rules Γ v) (h : Forward Γ w v E x X) (q : Fin n) :
    Pf Γ (PathName.contains v q Y X) (2^247) := by
  refine pad (introEvery (φ:=.imp (.mem 0 1) (.mem 0 2)) (σ:=two Y X)
    (d:=2^246+2^245+10) (by decide) ?_) (by decide)
  intro m Δ f i t
  refine introAt (a:=.mem 0 1) (b:=.mem 0 2) (σ:=Fin.cases t (f ∘ two Y X))
    (d:=2^246+2^245) (f q) (by decide) ?_
  intro l Θ g j z vz _ mem
  have ij := comp i j
  exact member (t:=g t) (q:=z) (name.map ij) (A.map ij) (D.map ij) (h.map ij)
    (pad vz (by decide)) mem

end Old

variable {α : Fin 7 → Fin n} {p η r C B T C' B' r' x' u : Fin n}

/-- Earlier conditions are fixed. Moving membership in the carrier
therefore puts the same condition in the later carrier. -/
theorem Scope.validLater (s : Scope Γ α p t η r x C B T C' B' r' x' q)
    (h : Pf Γ (.mem u C) 512) : Pf Γ (.mem u C') 2000 := by
  have j := Force.addContext Γ (.mem u C)
  have a := s.map j
  have e := conditionFixedShort (q:=u) a.graph.toCore a.low (Force.get List.mem_cons_self)
  have m := applyTwo (P:=.mem 0 1) (by decide) a.graph.part.test e
    (pad a.images.carrier (by decide))
  have r : Pf _ (.mem u C') 1149 :=
    ap (m.left (of_decide_eq_true rfl)) (Force.get (d:=0) List.mem_cons_self)
  exact pad (r.inlineProof h) (by decide)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryContainsRows

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryPush
section


/-! # Moving a history along the collected graph

The old condition is the first fixed coordinate of the tuple. The two
order tables then move to their images. Each remaining argument follows
the given graph entry, including repetitions. The truth of an entire
sequence statement transfers without transporting its individual rows. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename)
open Force (Site Pf K get pad comp carry checkAt edge)
open HeadForcing.Dependent (History Link)
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice (seqFormula)
open Measure.Pinned (registered)
open Source.Forcing.Realize.Critical
variable {n m k d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w v : Site n} {α : Fin 7 → Fin n}
    {E κ p t η r x C B T C' B' r' x' q y y' a i : Fin n}

open Atoms.EqLogic (memAt eqAt)
open SetArithmetic (rename two)
open Hierarchy.FirstHead

structure Transport (Γ : List (HF.Formula n)) (w v : Site n) (E κ : Fin n) : Prop where
  core : ∃ W R L Y l, Initial.Core Γ E W R L Y κ l
  low : SiteAt Γ w.carrier w.order κ
  checks : GroundRules.Ready Γ CheckLow.rules
  carrier : Pf Γ (entry E w.carrier v.carrier) 0
  order : Pf Γ (entry E w.order v.order) 0
  equality : Pf Γ (testAt E (.eq 0 1 : HF.Formula 2)) 0
  denial : Pf Γ (testAt E (.imp (.eq 0 1) .bot : HF.Formula 2)) 0
  member : Pf Γ (testAt E (.mem 0 1 : HF.Formula 2)) 0
  links : Pf Γ (testAt E (entry 0 1 2 : HF.Formula 3)) 0
  histories : Pf Γ (testAt E (seqFormula 0 1 2 : HF.Formula 3)) 0

theorem Transport.map (h : Transport Γ w v E κ) (j : Force.extend f Γ Δ) :
    Transport Δ (w.map f) (v.map f) (f E) (f κ) := by
  obtain ⟨W,R,L,Y,l,c⟩ := h.core
  exact ⟨⟨_,_,_,_,_,c.map j⟩,h.low.map j,h.checks.map j,carry j h.carrier,
    carry j h.order,renLaw _ j h.equality,renLaw _ j h.denial,
    renLaw _ j h.member,renLaw _ j h.links,renLaw _ j h.histories⟩

theorem Scope.transport (s : Scope Γ α p t η r x C B T C' B' r' x' q)
    (paid : Force.extend α transportTests Γ) :
    Transport Γ ⟨C,B,q⟩ ⟨C',B',q⟩ (α 0) (α 5) := by
  have checks : GroundRules.Ready transportTests CheckLow.rules := by
    have h : GroundRules.Ready fixedTheory CheckLow.rules := GroundRules.ready _ _
    exact fun z hz => List.mem_append_right _ (h z hz)
  have e : Force.extend α licences Γ := fun z hz => paid z (List.mem_append_left _ hz)
  refine ⟨⟨_,_,_,_,_,s.graph.toCore⟩,s.low,checks.map paid,s.images.carrier,
    s.images.order,?_,?_,?_,?_,?_⟩
  · exact renLaw _ e (get (.head _))
  · exact renLaw _ e (get (.tail _ (.head _)))
  · exact renLaw _ e (get (.tail _ (.tail _ (.head _))))
  · exact renLaw _ e (get (.tail _ (.tail _ (.tail _ (.head _)))))
  · exact renLaw _ e (get (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

theorem Transport.fixed (h : Transport Γ w v E κ)
    (vp : Pf Γ (Force.valid w p) 512) : Pf Γ (entry E p p) 1600 := by
  obtain ⟨_,_,_,_,_,c⟩ := h.core
  let j := Force.addContext Γ (Force.valid w p)
  have e := conditionFixedShort (q:=p) (c.map j) (h.low.map j) (get List.mem_cons_self)
  exact pad (e.inlineProof vp) (by decide)

theorem Transport.check (h : Transport Γ w v E κ)
    (lt : Pf Γ (.mem a κ) 72) (ci : Pf Γ (checkAt i a) 120) :
    Pf Γ (entry E i i) (2^248) := by
  obtain ⟨_,_,_,_,_,c⟩ := h.core
  exact checkFixed c h.low h.checks lt ci

theorem Transport.link (h : Transport Γ w v E κ) (vp : Pf Γ (Force.valid w p) 512)
    (er : Pf Γ (entry E r r') (2^248)) (ex : Pf Γ (entry E x x') (2^248))
    (ey : Pf Γ (entry E y y') (2^248)) (yes : Pf Γ (Link w p r x y) (2^248)) :
    Pf Γ (Link v p r' x' y') (2^248+200) :=
  transfer (P:=entry 0 1 2) (by decide) h.links (pad (h.fixed vp) (by decide))
    (pad h.carrier (by decide)) (pad h.order (by decide)) er ex ey yes

theorem Transport.history (h : Transport Γ w v E κ) (vp : Pf Γ (Force.valid w p) 512)
    (ex : Pf Γ (entry E x x') (2^248)) (ei : Pf Γ (entry E r r') (2^248))
    (ey : Pf Γ (entry E y y') (2^248)) (yes : Pf Γ (History w p r y x) (2^248)) :
    Pf Γ (History v p r' y' x') (2^248+200) :=
  transfer (P:=seqFormula 0 1 2) (by decide +kernel) h.histories (pad (h.fixed vp) (by decide))
    (pad h.carrier (by decide)) (pad h.order (by decide)) ex ei ey yes

private def args (w : Site n) (p x y : Fin n) : Fin 5 → Fin n :=
  Fin.cases p (Fin.cases w.carrier (Fin.cases w.order (two x y)))

private theorem unpack (w : Site n) (p x y : Fin n) (A : HF.Formula 2) :
    rename (args w p x y) (atomic.translate A 0 1 2 Atomic.slots) =
    DC.First.tr p w.carrier w.order (two x y) A := by
  rw [Hierarchy.FirstHead.renameAtomic]
  have l : args w p x y ∘ Atomic.slots = two x y := funext fun _ => rfl
  rw [l]
  rfl

private theorem binary (h : Transport Γ w v E κ) (vp : Pf Γ (Force.valid w p) 512)
    (ex : Pf Γ (entry E x x') (2^246)) (ey : Pf Γ (entry E y y') (2^246))
    (A : HF.Formula 2) (sm : depth A ≤ 120) (law : Pf Γ (testAt E A) 0)
    (yes : Pf Γ (DC.First.tr p w.carrier w.order (two x y) A) (2^246)) :
    Pf Γ (DC.First.tr p v.carrier v.order (two x' y') A) (2^246+200) := by
  rw [← unpack w] at yes
  rw [← unpack v]
  apply tuple (clauseSize A sm) (by decide) law _ yes
  exact Fin.cases (pad (h.fixed vp) (by decide)) (Fin.cases (pad h.carrier (by decide))
    (Fin.cases (pad h.order (by decide)) (Fin.cases ex (Fin.cases ey fun i => i.elim0))))

theorem Transport.mem (h : Transport Γ w v E κ) (vp : Pf Γ (Force.valid w p) 512)
    (ex : Pf Γ (entry E x x') (2^246)) (ey : Pf Γ (entry E y y') (2^246))
    (yes : Pf Γ (memAt w p x y) (2^246)) : Pf Γ (memAt v p x' y') (2^246+200) :=
  binary h vp ex ey (.mem 0 1) (by decide) h.member yes

theorem Transport.equal (h : Transport Γ w v E κ) (vp : Pf Γ (Force.valid w p) 512)
    (ex : Pf Γ (entry E x x') (2^246)) (ey : Pf Γ (entry E y y') (2^246))
    (yes : Pf Γ (eqAt w p x y) (2^246)) : Pf Γ (eqAt v p x' y') (2^246+200) :=
  binary h vp ex ey (.eq 0 1) (by decide) h.equality yes

def apart (w : Site n) (p x y : Fin n) :=
  DC.First.tr p w.carrier w.order (two x y) (.imp (.eq 0 1) .bot)

theorem Transport.notEqual (h : Transport Γ w v E κ) (vp : Pf Γ (Force.valid w p) 512)
    (ex : Pf Γ (entry E x x') (2^246)) (ey : Pf Γ (entry E y y') (2^246))
    (yes : Pf Γ (apart w p x y) (2^246)) : Pf Γ (apart v p x' y') (2^246+200) :=
  binary h vp ex ey (.imp (.eq 0 1) .bot) (by decide) h.denial yes

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryPush

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryContains
section




/-! The membership test moves each active old child into the new range. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Force (pad comp)

theorem inclusion : Inclusion transportTests := by
  intro n Γ α paid p t η r x C B T C' B' r' x' q Y s name
  refine name.contains s.early.A s.later ?_ q
  intro m Δ f i u a b vu ab ax
  have k := s.map i
  have g := k.transport (comp paid i)
  refine ⟨pad (k.validLater vu) (by decide),?_⟩
  exact pad (g.mem vu (pad ab (by decide)) (pad k.images.range (by decide)) ax) (by decide)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryContains

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryMixFuse
section



/-! # Amalgamating a condition with a stronger initial cut -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common.GeneralMix
open GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done bounded)
open Force (Pf K Site get ap pad carry comp edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Foundation (carryMem)
open Decide
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {U W M x y c p j q a l H s t r v u θ β : Fin n} {α : Fin 19 → Fin n}
local notation "op" => VonNeumannArithmetic.ordered

open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open GraphKit.Orders (cutF stepF regularF dep_cut dep_step dep_relation relationF)
open Atoms.Equation (Unions)
open Measure.Pinned (joint)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {b g z : Fin n}

open private Measure.Pinned.readStep from Hub.ForcingJointLift
open private Order.spec from Hub.CodeSetOrderPairs
open Atoms.Equation (makeSet openOne)
open Order.Compose.Joint (Merge mergeAtHead)
open GraphKit.Orders (carrierF)
open Measure.Pinned (together)

private theorem emit (R : Region Γ w θ H b M) (h : Merge Γ g θ b x y c z) :
    Pf Γ (joint w x y) (2^200+600) := by
  have tq := h.below h.left (pad (unpack h.high).left.pf (by decide))
  have td := h.below h.right h.rankY
  have dd := h.limits.liftStep h.low h.rankY
  have tt := Measure.Pinned.readStep h.hist (Order.Compose.stepSelf tq)
  have left := R.upper.write (Measure.Pinned.readStep h.hist (Force.pad tq (by decide)))
    (Measure.Pinned.readStep h.hist (Force.pad h.high (by decide)))
  have right := R.upper.write (Measure.Pinned.readStep h.hist (Force.pad td (by decide)))
    (Measure.Pinned.readStep h.hist (Force.pad dd (by decide)))
  have a := (Order.spec R.upper.carrier z
    (show depth carrierF ≤ 420 from (dep_relation 1 0 0).trans (by decide))).2
  rw [Order.renameCarrier] at a
  have vt := Force.ap a tt
  have links := left.andI right (of_decide_eq_true rfl)
  have both := vt.andI links (of_decide_eq_true rfl)
  refine Force.pad (Deriv.exI (p:=together (w.map Fin.succ) 0 x.succ y.succ)
    z (d:=2^200+570) ?_ (of_decide_eq_true rfl)) (by decide)
  exact both

theorem Region.fuse (Z : Region Γ w θ H b M)
    (lt : Pf Γ (.mem θ b) 0) (hist : Pf Γ (history g b) 0)
    (hi : Pf Γ (stepF g b r r) 0) (lo : Pf Γ (stepF g θ a p) 0)
    (cut : Hit Γ (cutF r θ p) 24) :
    Pf Γ (joint w r a) (2^200+696) := by
  refine openOne (q:=joint w r a) (e:=2^200+648) (makeSet Z.pair r a)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
  intro Ξ i h
  rw [jointMap]
  refine openOne (q:=joint (w.map Fin.succ) r.succ a.succ)
    (e:=2^200+600) ((Z.un.map i).give 0)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
  intro Θ j u
  rw [jointMap]
  have k := comp i j
  have R := Z.map k
  have hs := carry k hist
  rw [renameHistory] at hs
  have s := stepCarry k hi
  have t := stepCarry k lo
  have support := Order.Compose.Joint.Ordinals.unionSupport (p:=1) (z:=0) R.env
    R.hi.reg (carry k lt) s t (carry j h) u
  have rev : Order.Compose.Joint.Reverse Θ θ.succ.succ :=
    R.env.reverse (pad (ordOfReg R.lo.reg) (by decide))
  exact emit R (mergeAtHead R.env.ground rev R.lo.reg R.hi.reg (carry k lt) hs s t
    (cut.shiftCut k).pf support)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common.GeneralMix
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryMixFuse

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryMixLift
section



/-! # Amalgamating a condition with a stronger initial cut -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common.GeneralMix
open GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done bounded)
open Force (Pf K Site get ap pad carry comp edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Foundation (carryMem)
open Decide
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {U W M x y c p j q a l H s t r v u θ β : Fin n} {α : Fin 19 → Fin n}
local notation "op" => VonNeumannArithmetic.ordered

open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open GraphKit.Orders (cutF stepF regularF dep_cut dep_step dep_relation relationF)
open Atoms.Equation (Unions)
open Measure.Pinned (joint)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {b g z : Fin n}

open Prepared.Bearing.HeadSite.Five.HistoryTable (atOrdinal)
attribute [local irreducible] stepF regularF cutF history

private theorem synchronized (Z : Region Γ w θ H b M)
    (state : Hit Γ (Order.record g b r r) 0)
    (cut : Hit Γ (cutF r θ p) 24) (lt : Pf Γ (.mem θ b) 0)
    (low : Pf Γ (relationF θ a p) 5318) : Pf Γ (joint w r a) (2^226) := by
  let A := history g b
  let B := stepF g b r r
  let C := stepF g θ a p
  have i : Force.extend id Γ (C :: B :: A :: Γ) := comp (Force.addContext Γ A)
    (comp (Force.addContext _ B) (Force.addContext _ C))
  have older := Prepared.Bearing.HeadSite.PinBuild.historyCut
    (pad Z.hi.reg (by decide)) lt (pad state.left.pf (by decide))
  let X := history g θ
  have moved := atOrdinal (g:=g) (τ:=θ) (Γ:=X::Γ)
    (.tail _ Z.change) (pad (Order.extra X (ordOfReg Z.lo.reg)) (by decide))
    (get List.mem_cons_self) (pad (Order.extra X low) (by decide))
  have step := moved.inlineProof older
  have h := (Z.map i).fuse (g:=g) (a:=a) (p:=p) (r:=r) (carry i lt)
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self) (cut.shiftCut i)
  exact pad (((h.inlineProof (Order.extra B (Order.extra A step))).inlineProof
    (Order.extra A state.right.pf)).inlineProof state.left.pf) (by decide)

private theorem jointOf (Z : Region Γ w θ H b M)
    (vr : Pf Γ (Force.valid w r) 512) (cut : Hit Γ (cutF r θ p) 24)
    (lt : Pf Γ (.mem θ b) 0) (low : Pf Γ (relationF θ a p) 5318) :
    Pf Γ (joint w r a) (2^226+48) := by
  have z := Z.upper.diagonal vr
  have i := added (Order.witness b r r) Γ
  have m := carry i low
  rw [renameRelation] at m
  refine z.elim (p:=joint w r a) (e:=2^226) ?_ (of_decide_eq_true rfl)
  rw [jointMap]
  exact done (synchronized (g:=0) (Z.map i) z.opened (cut.shiftCut i) (carry i lt) m)

theorem Region.jointAt {w₀ : Site n}
    (Z : Region Γ w θ H b M) (base : SiteAt Γ w₀.carrier w₀.order θ)
    (vr : Pf Γ (Force.valid w r) 512)
    (cut : Pf Γ (cutF r θ p) 512) (low : Pf Γ (Force.edge w₀ a p) (2^245)) :
    Pf Γ (joint w r a) (2^246) := by
  have W : PathName.Coverage.Region Γ w₀ θ H :=
    ⟨Z.lo,Z.env,Z.pair,Z.un,base⟩
  let P := HF.Formula.mem θ b
  let Q := cutF r θ p
  let R := Force.edge w₀ a p
  have i : Force.extend id Γ (R :: Q :: P :: Γ) :=
    Atoms.EqLogic.keep fun _ h => .tail _ (.tail _ (.tail _ h))
  have z := (W.map i).readEdge (q:=a) (s:=p) (get List.mem_cons_self)
  have c : Hit (R :: Q :: P :: Γ) (cutF r θ p) 24 :=
    ⟨get (.tail _ List.mem_cons_self),small (dep_cut ..)⟩
  have j := jointOf (Z.map i) (carryValid i vr) c
    (get (.tail _ (.tail _ List.mem_cons_self))) z
  exact pad (((j.inlineProof (Order.extra Q (Order.extra P low))).inlineProof (Order.extra P cut)).inlineProof Z.lt)
    (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common.GeneralMix
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryMixLift

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryContainsEdge
section





/-! # Old edges persist in the later order

The ordered pair coding an old edge lies in the early regular level.
This fixes the pair under the graph. Move its membership in the
earlier order using the graph entry for that order. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Force (Pf Site pad ap comp carry get)
open Order.Compose (Hit done level memOfIn)
open Search.Reflection.Operation.Forward.Joint
open HeadForcing.Dependent.Transition
open private Symmetry.Image.pairIn from Hub.CodeJointProjectedRank
open private Exclusion.diagonallyLow Exclusion.fixedLevel
  from Hub.CodeSitePowerShortEarlier
open private Coverage.stageRegular from Hub.CodeInitialHistoryStage

variable {n : Nat} {Γ : List (HF.Formula n)} {α : Fin 7 → Fin n}
  {p t η r x C B T C' B' r' x' q u v z M : Fin n}
local notation "opair" => VonNeumannArithmetic.ordered

private theorem pairAtLevel (s : Scope Γ α p t η r x C B T C' B' r' x' q)
    (h : Pf Γ (level (α 5) M) 0) (hu : Pf Γ (.mem u C) 0) (hv : Pf Γ (.mem v C) 0)
    (o : Pf Γ (opair u v z) 24) : Pf Γ (.mem z M) (2^224) := by
  have F : Decide.CheckRank.Frame Γ (α 5) M :=
    ⟨Short.Projected.siteGround s.low,Coverage.stageRegular s.low,pad h (by decide)⟩
  have low (a : Fin n) (i : Pf Γ (.mem a C) 0) : Pf Γ (.mem a M) (2^221) :=
    pad (memOfIn F.layer.unif h (Exclusion.diagonallyLow s.low i)) (by decide)
  have g : Hit Γ (ex (empty 0)) 512 := ⟨s.early.zero,of_decide_eq_true rfl⟩
  have i := Order.added (empty 0) Γ
  have a := Symmetry.Image.pairIn (x:=u.succ) (y:=v.succ) (z:=0) (j:=z.succ) (F.map i)
    (s.map i).graph.upper.pairs g.opened.pf (carry i (low u hu)) (carry i (low v hv))
    (pad (carry i o) (by decide))
  exact pad (g.elim (p:=.mem z M) (done a) (of_decide_eq_true rfl)) (by decide)

private theorem pairFixed (s : Scope Γ α p t η r x C B T C' B' r' x' q)
    (hu : Pf Γ (.mem u C) 0) (hv : Pf Γ (.mem v C) 0)
    (o : Pf Γ (opair u v z) 24) : Pf Γ (entry (α 0) z z) (2^225) := by
  have lev := s.graph.upper.total (α 5)
  have i := Order.added (level (α 5).succ 0) Γ
  have k := s.map i
  have a := pairAtLevel (M:=0) (u:=u.succ) (v:=v.succ) (z:=z.succ) k
    lev.opened.pf (carry i hu) (carry i hv) (carry i o)
  have g := Exclusion.fixedLevel (U:=0) k.graph.toCore lev.opened.pf
  have l : Pf _ ((HF.Formula.mem z.succ 0).imp (entry (α 0).succ z.succ z.succ)) 743 :=
    (g.allE z.succ).enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (lev.elim (p:=entry (α 0) z z) (done (ap l a)) (of_decide_eq_true rfl)) (by decide)

private theorem movePair (s : Scope Γ α p t η r x C B T C' B' r' x' q)
    (hu : Pf Γ (.mem u C) 0) (hv : Pf Γ (.mem v C) 0)
    (o : Pf Γ (opair u v z) 24) (m : Pf Γ (.mem z B) 24) :
    Pf Γ (entry B' u v) (2^226) := by
  have e := pairFixed (u:=u) (v:=v) (z:=z) s hu hv o
  have k := applyTwo (P:=.mem 0 1) (by decide) s.graph.part.test e
    (pad s.images.order (by decide))
  have a : Pf Γ (.mem z B') (2^225+125) := ap (k.left (of_decide_eq_true rfl)) m
  unfold entry
  exact pad (Deriv.exI z (o.andI a (of_decide_eq_true rfl)) (of_decide_eq_true rfl)) (by decide)

theorem Scope.edgeAt {d : Nat} (s : Scope Γ α p t η r x C B T C' B' r' x' q)
    (hu : Pf Γ (.mem u C) 512) (hv : Pf Γ (.mem v C) 512)
    (h : Pf Γ (entry B u v) d) :
    Pf Γ (entry B' u v) (max d (2^226)+2048) := by
  let P := HF.Formula.mem u C
  let Q := HF.Formula.mem v C
  have j := Force.addContext Γ P
  have k := Force.addContext (P :: Γ) Q
  have a := comp j k
  have z : Hit (Q :: P :: Γ) (entry B u v) d :=
    ⟨Order.extra Q (Order.extra P h),of_decide_eq_true rfl⟩
  let R := andF (opair u.succ v.succ 0) (.mem 0 B.succ)
  have i := Order.added R (Q :: P :: Γ)
  have t := movePair (u:=u.succ) (v:=v.succ) (z:=0) (s.map (comp a i))
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    z.opened.left.pf z.opened.right.pf
  have l := z.elim (p:=entry B' u v) (done t) (of_decide_eq_true rfl)
  exact pad ((l.inlineProof (Order.extra P hv)).inlineProof hu) (by omega)

theorem Scope.edgeLater (s : Scope Γ α p t η r x C B T C' B' r' x' q)
    (hu : Pf Γ (.mem u C) 512) (hv : Pf Γ (.mem v C) 512)
    (h : Pf Γ (entry B u v) (2^245)) :
    Pf Γ (entry B' u v) (2^246) :=
  pad (s.edgeAt hu hv h) (by decide)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryContainsEdge

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryLifts
section


/-! # Projection and lifting operations used for old histories -/
set_option pp.maxSteps 1800
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three two)
open Force (Pf K Site pad get ap carry comp checkAt edge carryEdge carryValid)
open DC.First
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done)
open HeadForcing
open HeadForcing.Dependent (History Link)
open HeadForcing.Dependent.Transition
open Decide (carryCheck)
open Decide.Graph (carryPair)
open Atoms.EqLogic (active memAt eqAt)
open GroundRules (Ready Rule)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {S Y F E σ p q r z c a i b u x y j H t v : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

open GraphKit.Orders (cutF)
variable {κ : Fin n} {W : Site n}

structure Ramps (Γ : List (HF.Formula n)) (w W : Site n) (κ : Fin n) : Prop where
  early : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ x, Pf Δ (Force.valid (w.map f) x) 512 → Pf Δ (Force.valid (W.map f) x) (2^246)
  both : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ x y, Pf Δ (Force.valid (w.map f) x) 512 → Pf Δ (Force.valid (w.map f) y) 512 →
    Pf Δ (edge (w.map f) x y) (2^245) → Pf Δ (edge (W.map f) x y) (2^246)
  down : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ r p d, Pf Δ (Force.valid (W.map f) r) 512 → Pf Δ (Force.valid (w.map f) p) 512 →
    Pf Δ (edge (W.map f) r p) (2^245) →
    (∀ {l} {Ξ : List (HF.Formula l)} {g : Fin m → Fin l}, Force.extend g Δ Ξ → ∀ h,
      Pf Ξ (Force.valid ((w.map f).map g) h) 512 → Pf Ξ (cutF (g r) (g (f κ)) h) 512 →
      Pf Ξ (edge ((w.map f).map g) h (g p)) (2^245) → Pf Ξ .bot d) →
    Pf Δ .bot (max d (2^247)+2^243)
  rise : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ z a h d, Pf Δ (Force.valid (W.map f) z) 512 → Pf Δ (Force.valid (w.map f) a) 512 →
    Pf Δ (cutF z (f κ) a) 512 → Pf Δ (Force.valid (w.map f) h) 512 →
    Pf Δ (edge (w.map f) h a) (2^245) →
    (∀ {l} {Ξ : List (HF.Formula l)} {g : Fin m → Fin l}, Force.extend g Δ Ξ → ∀ r,
      Pf Ξ (Force.valid ((W.map f).map g) r) 512 → Pf Ξ (edge ((W.map f).map g) r (g z)) (2^245) →
      Pf Ξ (edge ((W.map f).map g) r (g h)) (2^245) → Pf Ξ .bot d) →
    Pf Δ .bot (max d (2^247)+2^243)

theorem Ramps.map (t : Ramps Γ w W κ) (j : Force.extend f Γ Δ) :
    Ramps Δ (w.map f) (W.map f) (f κ) :=
  ⟨fun l => t.early (comp j l),fun l => t.both (comp j l),
   fun l => t.down (comp j l),fun l => t.rise (comp j l)⟩

private theorem stay : Force.extend id Γ Γ := Atoms.EqLogic.keep fun _ h => h

theorem Ramps.up (t : Ramps Γ w W κ) (v : Pf Γ (Force.valid w x) 512) :
    Pf Γ (Force.valid W x) (2^246) := t.early stay x v

theorem Ramps.edgeUp (t : Ramps Γ w W κ) (vx : Pf Γ (Force.valid w x) 512)
    (vy : Pf Γ (Force.valid w y) 512) (e : Pf Γ (edge w x y) (2^245)) :
    Pf Γ (edge W x y) (2^246) := t.both stay x y vx vy e

theorem Ramps.project (t : Ramps Γ w W κ) (vr : Pf Γ (Force.valid W r) 512)
    (vp : Pf Γ (Force.valid w p) 512) (rp : Pf Γ (edge W r p) (2^245))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ h, Pf Δ (Force.valid (w.map f) h) 512 → Pf Δ (cutF (f r) (f κ) h) 512 →
      Pf Δ (edge (w.map f) h (f p)) (2^245) → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^247)+2^243) := t.down stay r p d vr vp rp go

theorem Ramps.lift {h : Fin n} (t : Ramps Γ w W κ) (vz : Pf Γ (Force.valid W z) 512)
    (va : Pf Γ (Force.valid w a) 512) (cut : Pf Γ (cutF z κ a) 512)
    (vh : Pf Γ (Force.valid w h) 512) (ha : Pf Γ (edge w h a) (2^245))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ r, Pf Δ (Force.valid (W.map f) r) 512 → Pf Δ (edge (W.map f) r (f z)) (2^245) →
      Pf Δ (edge (W.map f) r (f h)) (2^245) → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^247)+2^243) := t.rise stay z a h d vz va cut vh ha go
end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryLifts

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryProject
section





/-! # Projecting a later comparison with an earlier condition

The right condition is already below the first height. Its restriction
is itself. This lets us use the comparison of two cut conditions
with the original right condition as the target. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CutoffCompactness ScopeCalculus MoveLive
open CodeInduction
open CodeInduction.Quot
open SetArithmetic (three)
open GraphKit (depth depth_rename)
open GraphKit.Premise (atIndex)
open Force (Site Pf K pad comp carry carryValid checkAt edge)
open GroundRules (Ready Rule)
open Source.Forcing.Realize.Critical
open HeadForcing.Dependent.Transition
open Q5Bounds.Theory (ordinalFormula)
open DC.First (tr)

variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Φ : List (HF.Formula 7)}
  {w : Site n} {q η t B Y X F S σ p : Fin n}

  {α : Fin 7 → Fin n} {d : Nat}
  {x r C T C' B' r' x' z y h : Fin n}

open GraphKit.Orders (cutF relationF)
open Force (get ap carryEdge)
open Prepared.Bearing.HeadSite
open Short.Projected (regular siteGround)
open private Pin.existsAt from Hub.ForcingMeasureRegistryMap
open private Five.fixedLow from Hub.CodeSiteChooseFire
open private Exclusion.cut from Hub.CodeInitialExclusionTablesScope

namespace Scope

variable (s : Scope Γ α p t η r x C B T C' B' r' x' q)
include s

theorem cutSelf (vy : Pf Γ (.mem y C) 512) : Pf Γ (cutF y (α 5) y) (2^101) := by
  have diag := ap (PinBuild.readCarrier (s:=α 5) (B:=C) (pad s.low.carrier (by decide)) y).1 vy
  exact Five.fixedLow (siteGround s.low)
    (pad (s.graph.toCore.ord s.graph.first) (by decide))
    (pad (Hierarchy.FirstHead.inFirst (s:=α 5) (x:=y) (y:=y) diag) (by decide))

theorem edgeDown (_vz : Pf Γ (.mem z C') 512) (vy : Pf Γ (.mem y C) 512)
    (_vh : Pf Γ (.mem h C) 512) (sl : Pf Γ (cutF z (α 5) h) 512)
    (e : Pf Γ (entry B' z y) (2^245)) : Pf Γ (entry B h y) (2^246) := by
  exact pad (with_facts i keep [crit := s.graph.toCore.critical, later := s.validLater vy,
      left := sl, right := s.cutSelf vy, row := e] =>
    Short.Projected.projectEdge (w:=⟨C,B,q⟩) (W:=⟨C',B',q⟩) (κ:=α 5) (δ:=α 6)
      (y:=z) (z:=y) (q:=h) (v:=y) (s.low.map i) (s.high.map i)
      (get crit) (get later) (keep vy) (get row) (get left) (get right)) (by decide)

theorem project (vz : Pf Γ (.mem z C') 512) (vy : Pf Γ (.mem y C) 512)
    (e : Pf Γ (entry B' z y) (2^245))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ h, Pf Δ (.mem h (f C)) 512 → Pf Δ (cutF (f z) (f (α 5)) h) 512 →
      Pf Δ (entry (f B) h (f y)) (2^245) → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^247)+2^243) := by
  let L := HF.Formula.mem (α 5) (α 6)
  let V := HF.Formula.mem z C'
  have i := comp (Force.addContext Γ L) (Force.addContext (L :: Γ) V)
  have lt : Pf (V :: L :: Γ) L 0 := get (.tail _ List.mem_cons_self)
  have point : Pf (V :: L :: Γ) V 0 := get List.mem_cons_self
  have g : PinBuild.CutData (V :: L :: Γ) C C' (α 5) (α 6) :=
    Short.Projected.cutData (w:=⟨C,B,q⟩) (W:=⟨C',B',q⟩) (s.low.map i) (s.high.map i) lt
  have ex := Pin.existsAt g.ground g.reg g.big (pad lt (by decide)) z
  refine pad (Exclusion.cut s.graph.toCore.critical (of_decide_eq_true rfl)
    (Exclusion.cut (Order.extra L vz) (of_decide_eq_true rfl)
      (Five.Mixing.withCutAt (Q:=.bot) (d:=max d (2^246)+12) ex (of_decide_eq_true rfl)
        ?_))) (by omega)
  intro m Δ f j h ch
  have k := comp i j
  have vh := (g.map j).point (carry j point) ch
  let A := HF.Formula.mem h (f C)
  let D := entry (f B) h (f y)
  have l := Force.addContext Δ A
  have u := comp k l
  have e' := (s.map u).edgeDown (z:=f z) (y:=f y) (h:=h) (carry u vz)
    (carry u vy) (get List.mem_cons_self) (Order.extra A (pad ch (by decide))) (carry u e)
  have step := Force.addContext (A :: Δ) D
  have c := go (comp u step) h (get (.tail _ List.mem_cons_self))
    (Order.extra D (Order.extra A (pad ch (by decide)))) (get List.mem_cons_self)
  exact pad (Exclusion.cut vh (of_decide_eq_true rfl)
    (Exclusion.cut e' (of_decide_eq_true rfl) c)) (by omega)

end Scope

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryProject

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryRamps
section





/-! # Lift an arbitrary strengthening of the lower projection -/
set_option pp.maxSteps 1800
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three two)
open Force (Pf K Site pad get ap carry comp checkAt edge carryEdge carryValid)
open DC.First
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done)
open HeadForcing
open HeadForcing.Dependent (History Link)
open HeadForcing.Dependent.Transition
open Search.Reflection.Operation.Forward.Joint
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Transversal (assigned assignedMap assignedSize)
open Decide (carryCheck)
open Decide.Graph (carryPair)
open Atoms.EqLogic (active memAt eqAt)
open GroundRules (Ready Rule)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {S Y F E σ p q r z c a i b u x y j H t v : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

open GraphKit.Orders (cutF)
open Measure.Pinned (joint together)
open Atoms.Equation (openOne)
variable {α : Fin 7 → Fin n}
  {η C B T C' B' r' x' h : Fin n}

private theorem useJoint (k : Pf Γ (joint w z h) (2^246))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ r, Pf Δ (Force.valid (w.map f) r) 512 →
      Pf Δ (edge (w.map f) r (f z)) (2^245) →
      Pf Δ (edge (w.map f) r (f h)) (2^245) → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^246)+256) := by
  refine pad (openOne (q:=.bot) (e:=d) k (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by omega)
  intro Ξ j row
  have t : Hit Ξ (together (w.map Fin.succ) 0 z.succ h.succ) 0 :=
    ⟨row,of_decide_eq_true rfl⟩
  exact go j 0 (pad t.left.pf (by decide)) (pad t.right.left.pf (by decide))
    (pad t.right.right.pf (by decide))

theorem Scope.lift (s : Scope Γ α p t η r x C B T C' B' r' x' q)
    (vz : Pf Γ (.mem z C') 512) (_va : Pf Γ (.mem a C) 512)
    (cut : Pf Γ (cutF z (α 5) a) 512) (_vh : Pf Γ (.mem h C) 512)
    (ha : Pf Γ (entry B h a) (2^245))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ r, Pf Δ (.mem r (f C')) 512 → Pf Δ (entry (f B') r (f z)) (2^245) →
      Pf Δ (entry (f B') r (f h)) (2^245) → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^247)+2^243) := by
  refine pad (s.withArea (d:=max d (2^246)+256) ?_) (by omega)
  intro m Δ f k H M Z
  have c := carry k cut
  rw [Order.Compose.renCut] at c
  have g := Z.jointAt (w₀:=⟨f C,f B,f q⟩) (r:=f z) (a:=f h) (s.low.map k) (carry k vz) c
    (carry k ha)
  exact useJoint (d:=d) g fun l => go (comp k l)

theorem Scope.ramps (s : Scope Γ α p t η r x C B T C' B' r' x' q) :
    Ramps Γ ⟨C,B,q⟩ ⟨C',B',q⟩ (α 5) where
  early := fun j _ v => pad ((s.map j).validLater v) (by decide)
  both := fun j _ _ l h k => (s.map j).edgeLater l h k
  down := fun i r p d vz vy e go => (s.map i).project (z:=r) (y:=p) (d:=d) vz vy e go
  rise := fun i z a h d vz va cut vh ha go =>
    (s.map i).lift (z:=z) (a:=a) (h:=h) (d:=d) vz va cut vh ha go

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryRamps

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortReach
section


/-! A checked quotient comparison yields an actual tag below a common head refinement. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done bounded)
open Force (Pf K Site get ap pad carry comp edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Foundation (carryMem)
open Decide
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {U W M x y c p j q a l H s t r v u θ β : Fin n} {α : Fin 19 → Fin n}
local notation "op" => VonNeumannArithmetic.ordered

open Order.Compose (small)
open Transversal (assigned assignedMap assignedSize)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
open private Union.opening from Hub.CodeSiteRankUnionProjectionRow
variable {b g z h i σ j' : Fin n}

open GraphKit.Orders (carrierF edgeF cutF relationF)
open Prepared.Bearing.HeadSite.PinBuild (readCarrier rawOfMember)
open Prepared.Bearing.HeadSite.Five (cutOrder)
open private LowTag.Cut.readEdge from Hub.CodeJointLowCut
variable {C R κ N X D B T : Fin n}

open QuotientRows (Names cost)
open HeadForcing.Dependent (Link History)
open HeadForcing.Dependent.Transition (GoodAt StepAt)
open HeadForcing.Dependent.Transition.Short (Admits Arc Earlier issue CheckedMoves)
open GraphCollect.Assemble.Gap.Early.Index.DC.First (chainJoin)
open Force (checkAt)
variable {Y : Fin n}

open HeadForcing.Dependent.Transition (validStep prefixArgs pairAt)
open HeadForcing.Dependent.Transition.Short (Rules sameMap linkSlots carryLink)
open HeadForcing.Dependent.Transition.Short.Inject (pairRename)
open HeadForcing.Dependent.Transition.Short.Tight (coordinates)
open private Union.single from Hub.CodeSiteRankPowerEntry
open private lower from Hub.CodeSiteBuildRows
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Greatest.Permutation (cite changeTwo)
attribute [local irreducible] checkAt

namespace MixedHistory.Projected
variable {A : QuotientRows.Args n} {J I F L k Z : Fin n}

abbrev limit := 2^247+2^246+2^245

/-- A comparison tag h is usable at some r below the common head p. -/
def Reach (Γ : List (HF.Formula n)) (A : QuotientRows.Args n) (p x y : Fin n)
    (d : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ r h, Pf Δ (.mem r (f A.C)) 512 → Pf Δ (entry (f A.R) r (f p)) 512 →
    Pf Δ (.mem h (f A.C)) 512 → Pf Δ (entry (f A.R) r h) 512 →
    Pf Δ (covers (A.w.map f) (f x) h (f y)) 512 → Pf Δ .bot d

theorem Reach.map (a : Reach Γ A p x y d) (j : Force.extend f Γ Δ) :
    Reach Δ (A.map f) (f p) (f x) (f y) d := fun k => a (comp j k)

theorem Reach.atHead (a : Reach Γ A p x y d)
    (vr : Pf Γ (.mem r A.C) 512) (rp : Pf Γ (entry A.R r p) e)
    (vh : Pf Γ (.mem h A.C) 512) (rh : Pf Γ (entry A.R r h) (2^240))
    (c : Pf Γ (covers A.w x h y) (2^247+14000)) :
    Pf Γ .bot (max e (max d (2^247+14000))+9) := by
  let P := entry A.R r p
  let Q := entry A.R r h
  let H := covers A.w x h y
  have j := comp (Force.addContext Γ P) (comp (Force.addContext _ Q) (Force.addContext _ H))
  have u := a j r h (carry j vr) (get (.tail _ (.tail _ List.mem_cons_self))) (carry j vh)
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have t := cite (Q:=.bot) (Order.extra Q (Order.extra P c))
    ((coversSize ..).trans (by decide)) (of_decide_eq_true rfl) u
  have v := cite (Q:=.bot) (Order.extra P rh) (of_decide_eq_true rfl) (of_decide_eq_true rfl) t
  exact pad (cite rp (of_decide_eq_true rfl) (of_decide_eq_true rfl) v) (by omega)

theorem Reach.down (a : Reach Γ A p x y d) (O : Force.Preorder Γ A.head)
    (vp : Pf Γ (.mem p A.C) 512) (vq : Pf Γ (.mem q A.C) 512)
    (qp : Pf Γ (entry A.R q p) (2^239)) :
    Reach Γ A q x y (max d (2^247+14000)+40) := by
  intro m Δ f k r h vr rq vh rh c
  have rp := chainJoin (O.map k) (carry k vp) (carry k vq) vr rq (carry k qp)
  exact pad (Reach.atHead (A:=A.map f) (a.map k) vr rp vh (pad rh (by decide))
    (pad c (by decide))) (by omega)

private theorem transfer (E : Order.EqEnv Γ)
    (ex : Pf Γ (.eq j x) (2^247+1)) (ey : Pf Γ (.eq k y) (2^247+1))
    (c : Pf Γ (covers w j h k) 96) : Pf Γ (covers w x h y) (2^247+14000) := by
  let P : HF.Formula 6 := covers ⟨2,3,4⟩ 0 5 1
  let u : Fin 4 → Fin n := Fin.cases w.carrier (three w.order w.names h)
  have sz : depth P ≤ 1000 := (coversSize ..).trans (by decide)
  have a : Pf Γ (rename (Fin.cases j (Fin.cases k u)) P) 96 := c
  exact pad (changeTwo E P sz u ex ey a) (by decide)

theorem Reach.equal (a : Reach Γ A p x y d) (R : Rules Γ A.head)
    (vp : Pf Γ (.mem p A.C) 512) (eq : Pf Γ (.eq x y) 0) :
    Pf Γ .bot (max d (2^247+14000)+12) := by
  let w := A.w.map Fin.succ
  let P := Force.valid w 0
  let Q := edge w 0 x.succ
  let T := edge w 0 p.succ
  have q : Pf (T :: Q :: P :: Γ.map (rename Fin.succ)) Q 0 :=
    get (.tail _ List.mem_cons_self)
  have c : Pf Γ (covers A.w x p x) 96 :=
    pad ((done q).imp.imp.imp.all (of_decide_eq_true rfl)) (by decide)
  have cv := transfer R.E (pad (R.E.refl x) (by decide)) (pad eq (by decide)) c
  have pp := ap (R.O.refl p) vp
  exact pad (a.atHead vp pp vp (pad pp (by decide)) cv) (by omega)

private theorem fromPayload (a : Reach Γ A p x y e) (R : Rules Γ A.head)
    (same : Pf Γ (Same.allChecks A.head) (2^246+31))
    (vq : Pf Γ (.mem q A.C) 512) (qp : Pf Γ (entry A.R q p) 512)
    (vh : Pf Γ (.mem h A.C) 48) (qh : Pf Γ (entry A.R q h) 4096)
    (cx : Pf Γ (checkAt I x) 2000) (cy : Pf Γ (checkAt J y) 2000)
    (cc : Pf Γ (checkAt c z) 2000)
    (act : Pf Γ (pairAt A.head q I J c) (2^246))
    (law : Pf Γ (QuotientRows.payload .below A h z) 72) :
    Pf Γ .bot (max e limit+28400) := by
  have t := Hit.mk law (QuotientRows.payloadSize .below A h z)
  unfold QuotientRows.payload at t
  refine pad (Union.single (Q:=.bot) (d:=max e limit+28300) t
    (of_decide_eq_true rfl) ?_) (by unfold limit; omega)
  intro Δ₁ i k _
  refine pad (Union.single (Q:=.bot) (d:=max e limit+28200) k
    (of_decide_eq_true rfl) ?_) (by unfold limit; omega)
  intro Δ₂ l b _
  have il := comp i l
  have act' := carry il act
  rw [pairRename] at act'
  unfold QuotientRows.belowAt at b
  refine pad (coordinates (e:=max e limit+40) (R.map il) (sameMap il same)
    (carry il vq) (carryCheck il cx) (carryCheck il cy) (carryCheck il cc)
    b.left.pf act' ?_) (by unfold limit; omega)
  intro m Δ f r ex ey
  have ir := comp il r
  have poss := carry r b.right.right.right.pf
  rw [coversMap] at poss
  have cv := transfer (R.E.map ir) ex ey (pad poss (by decide))
  have w := Reach.atHead (A:=A.map (f ∘ Fin.succ ∘ Fin.succ)) (a.map ir)
    (r:=f q.succ.succ) (h:=f h.succ.succ) (carry ir vq) (carry ir qp)
    (pad (carry ir vh) (by decide)) (pad (carry ir qh) (by decide)) cv
  exact pad w (by unfold limit; omega)

theorem Reach.link (a : Reach Γ A p x y e) (R : Rules Γ A.head)
    (N : Names Γ A X U B T) (same : Pf Γ (Same.allChecks A.head) (2^246+31))
    (vp : Pf Γ (.mem p A.C) 512)
    (cx : Pf Γ (checkAt I x) 2000) (cy : Pf Γ (checkAt J y) 2000)
    (hit : Pf Γ (Link A.head p B I J) d) :
    Pf Γ .bot (max d (max e limit)+29400) := by
  refine pad (HeadForcing.Dependent.Transition.Short.openLink
    (e:=max e limit+29100) R vp hit ?_) (by unfold limit; omega)
  intro m Δ f k q c vq qp act pair
  obtain ⟨_,_,_,_,_,tab⟩ := (N.map k).below
  refine pad (QuotientRows.decode (A:=A.map f) (Q:=.bot) (d:=max e limit+28400)
    tab (R.E.map k) act (of_decide_eq_true rfl) ?_) (by unfold limit; omega)
  intro r Ξ g l h z vh qh cc law
  have kl := comp k l
  have pr := carry l pair
  rw [pairRename] at pr
  exact fromPayload (A:=A.map (g ∘ f)) (e:=e) (a.map kl) (R.map kl) (sameMap kl same)
    (carryValid l vq) (carryEdge l qp) vh qh (carryCheck kl cx) (carryCheck kl cy) cc pr law

theorem Reach.start (a : Reach Γ A p x y e) (R : Rules Γ A.head)
    (N : Names Γ A X U B T) (same : Pf Γ (Same.allChecks A.head) (2^246+31))
    (vp : Pf Γ (.mem p A.C) 512)
    (cx : Pf Γ (checkAt I x) 2000) (cy : Pf Γ (checkAt J y) 2000)
    (hit : Pf Γ (StepAt A.head p i s I U B T J) d) :
    Pf Γ .bot (max d (max e limit)+30000) := by
  unfold StepAt validStep HeadForcing.Dependent.Transition.next at hit
  refine pad (HeadForcing.Normal.takeRight (e:=max e limit+29900)
    R.O vp (by decide +kernel) hit ?_) (by unfold limit; omega)
  intro m Δ f k r vr rp body
  have vr' := pad vr (by decide : 0 ≤ 512)
  refine pad (HeadForcing.Dependent.openBoth (a:=entry (4:Fin 7) 0 6)
    (e:=max e limit+29800) (R.O.map k) vr' .arrow
    (by decide +kernel) body ?_) (by unfold limit; omega)
  intro o Ξ g l q vq qr link _
  have j := comp k l
  have vq' := pad vq (by decide : 0 ≤ 512)
  have first : Reach Δ (A.map f) r (f x) (f y) (max e (2^247+14000)+40) :=
    Reach.down (a.map k) (R.O.map k) (carry k vp) vr' rp
  have second : Reach Ξ (A.map (g ∘ f)) q (g (f x)) (g (f y)) _ := Reach.down (A:=A.map (g ∘ f)) (first.map l) (R.O.map j)
    (carry l vr') vq' qr
  erw [linkSlots (w:=A.head.map (g ∘ f))] at link
  have cx' := carryCheck j cx
  have cy' := carryCheck j cy
  exact pad (Reach.link (A:=A.map (g ∘ f)) second (R.map j) (N.map j) (sameMap j same)
    vq' cx' cy' link) (by unfold limit; omega)

private def prior : HF.Formula 7 :=
  .all ((HF.Formula.mem 0 2).imp (.all ((entry 4 1 0).imp (entry 6 2 0))))

private theorem callPrior {ρ : Fin 7 → Fin n}
    (O : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (m : Pf Γ (memAt w p J (ρ 1)) (2^247)) (read : Pf Γ (Link w p (ρ 2) J Y) (2^247))
    (h : Pf Γ (tr p w.carrier w.order ρ prior) 0) :
    Pf Γ (Link w p (ρ 4) (ρ 0) Y) (2^247+12) := by
  unfold prior at h
  have b := everyAt (by decide +kernel) h J
  have pp := ap (O.refl p) vp
  have i : Pf Γ (tr p w.carrier w.order (Fin.cases J ρ) (.mem 0 2)) (2^247) := m
  have r := everyAt (by decide +kernel) (applyAt (by decide +kernel) b vp pp i) Y
  have s : Pf Γ (tr p w.carrier w.order (Fin.cases Y (Fin.cases J ρ))
      (entry 4 1 0)) (2^247) := by
    rw [linkSlots (w:=w)]
    exact read
  have t := applyAt (by decide +kernel) r vp pp s
  rw [linkSlots (w:=w)] at t
  exact pad t (by decide)

theorem Reach.before (a : Reach Γ A p x y e) (R : Rules Γ A.head)
    (N : Names Γ A X U B T) (same : Pf Γ (Same.allChecks A.head) (2^246+31))
    (vp : Pf Γ (.mem p A.C) 512)
    (cx : Pf Γ (checkAt I x) 2000) (cy : Pf Γ (checkAt Y y) 2000)
    (m : Pf Γ (memAt A.head p J i) (2^246))
    (read : Pf Γ (Link A.head p s J Y) (2^246))
    (hit : Pf Γ (StepAt A.head p i s I U B T D) d) :
    Pf Γ .bot (max d (max e limit)+31000) := by
  unfold StepAt validStep HeadForcing.Dependent.Transition.next at hit
  refine pad (HeadForcing.Normal.takeRight (e:=max e limit+30900)
    R.O vp (by decide +kernel) hit ?_) (by unfold limit; omega)
  intro o Δ f k r vr rp body
  have vr' := pad vr (by decide : 0 ≤ 512)
  refine pad (HeadForcing.Normal.takeRight (e:=max e limit+30800)
    (R.O.map k) vr' (by decide +kernel) body ?_) (by unfold limit; omega)
  intro u Ξ g l q vq qr tail
  have kl := comp k l
  have vq' := pad vq (by decide : 0 ≤ 512)
  refine pad (HeadForcing.Normal.takeRight (e:=max e limit+30700)
    (R.O.map kl) vq' (by decide +kernel) tail ?_) (by unfold limit; omega)
  intro b Θ h j t vt tq pr
  have all := comp kl j
  have vt' := pad vt (by decide : 0 ≤ 512)
  have first : Reach Δ (A.map f) r (f x) (f y) (max e (2^247+14000)+40) :=
    Reach.down (a.map k) (R.O.map k) (carry k vp) vr' rp
  have second : Reach Ξ (A.map (g ∘ f)) q (g (f x)) (g (f y))
      (max (max e (2^247+14000)+40) (2^247+14000)+40) :=
    Reach.down (first.map l) (R.O.map kl) (carry l vr') vq' qr
  let z := h ∘ (g ∘ f)
  have third : Reach Θ (A.map z) t (z x) (z y) _ := Reach.down (A:=A.map z) (second.map j) (R.O.map all) (carry j vq') vt' tq
  let w := A.head.map z
  have rr : Pf Θ (Force.valid w (h (g r))) 512 := carry (comp l j) vr'
  have qq : Pf Θ (Force.valid w (h q)) 512 := carry j vq'
  have pp : Pf Θ (Force.valid w (z p)) 512 := carry all vp
  have tr' := chainJoin (R.O.map all) rr qq vt' tq (carry j qr)
  have tp := chainJoin (R.O.map all) pp rr vt' tr' (carry (comp l j) rp)
  have m' := lower (R.A.map all) pp vt' tp (carryMem all m)
  have read' := descendLink (R.O.map all) pp vt' tp (carryLink all read)
  let ρ : Fin 7 → Fin b := h ∘ (g ∘ (f ∘ Fin.cases I (prefixArgs i s U B T D)))
  have link := callPrior (w:=w) (ρ:=ρ) (J:=z J) (Y:=z Y) (R.O.map all) vt'
    (pad m' (by decide)) (pad read' (by decide)) pr
  exact pad (Reach.link (A:=A.map z) third (R.map all) (N.map all) (sameMap all same)
    vt' (carryCheck all cx) (carryCheck all cy) link) (by unfold limit; omega)

end MixedHistory.Projected

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortReach

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortReading
section


/-! Reading both kinds of projected value at a common head. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done bounded)
open Force (Pf K Site get ap pad carry comp edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Foundation (carryMem)
open Decide
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {U W M x y c p j q a l H s t r v u θ β : Fin n} {α : Fin 19 → Fin n}
local notation "op" => VonNeumannArithmetic.ordered

open Order.Compose (small)
open Transversal (assigned assignedMap assignedSize)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
open private Union.opening from Hub.CodeSiteRankUnionProjectionRow
variable {b g z h i σ j' : Fin n}

open GraphKit.Orders (carrierF edgeF cutF relationF)
open Prepared.Bearing.HeadSite.PinBuild (readCarrier rawOfMember)
open Prepared.Bearing.HeadSite.Five (cutOrder)
open private LowTag.Cut.readEdge from Hub.CodeJointLowCut
variable {C R κ N X D B T : Fin n}

open QuotientRows (Names cost)
open HeadForcing.Dependent (Link History)
open HeadForcing.Dependent.Transition (GoodAt StepAt)
open HeadForcing.Dependent.Transition.Short (Admits Arc Earlier issue CheckedMoves)
open GraphCollect.Assemble.Gap.Early.Index.DC.First (chainJoin)
open Force (checkAt)
variable {Y : Fin n}

open HeadForcing.Dependent.Transition (carryHistory refineHistory refinePrefix)
open HeadForcing.Dependent.Transition.Short (Rules sameMap carryLink)
open Greatest.Permutation (cite changeFirst)
open GraphKit.Orders (dep_in)
open Q5Bounds.Theory (ordinalFormula)
open Order.Compose (ordinalDown)
attribute [local irreducible] checkAt Q5Bounds.Choice.SetForcing.Atomic.translate

namespace MixedHistory.Projected
variable {G E L K₀ F k J I Z V : Fin n}
variable {A : QuotientRows.Args n}

/-- The index and checked value of a reading, now at the common head r. -/
structure Reading (Γ : List (HF.Formula n)) (w : Site n)
    (i v s r j J x Y : Fin n) : Prop where
  below : Pf Γ (edge w r v) 512
  member : Pf Γ (.mem j i) 96
  index : Pf Γ (checkAt J j) 512
  value : Pf Γ (checkAt Y x) 512
  link : Pf Γ (Link w r s J Y) 512

theorem Reading.map (u : Reading Γ w i v s r j J x Y) (h : Force.extend f Γ Δ) :
    Reading Δ (w.map f) (f i) (f v) (f s) (f r) (f j) (f J) (f x) (f Y) :=
  ⟨carryEdge h u.below,carry h u.member,carryCheck h u.index,carryCheck h u.value,
    carryLink h u.link⟩

private theorem shiftCheck (E : Order.EqEnv Γ) (eq : Pf Γ (.eq x y) 0)
    (ck : Pf Γ (checkAt I x) 512) : Pf Γ (checkAt I y) 13000 := by
  let a : Fin 1 → Fin n := fun _ => I
  have b : Pf Γ (rename (Fin.cases x a) (checkAt 1 0)) 512 := by rw [renCheck]; exact ck
  have z := changeFirst E (checkAt (1:Fin 2) 0) ((Decide.checkDepth ..).trans (by decide))
    a eq b
  rw [renCheck] at z
  exact pad z (by decide)

private theorem withReading (O : Force.Preorder Γ A.head)
    (vr : Pf Γ (.mem r A.C) 512) (rq : Pf Γ (entry A.R r q) 512)
    (law : Hit Γ (Records.fields A i v s t j q k x J Y) 0)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      Reading Δ (A.head.map f) (f i) (f v) (f s) (f r) (f j) (f J) (f x) (f Y) →
      Pf Δ .bot d) (vv : Pf Γ (.mem v A.C) 512) :
    Pf Γ .bot (max d (2^240)+6) := by
  unfold Records.fields at law
  have head := law.right.right.right
  have vq : Pf Γ (Force.valid A.head q) 512 := pad head.left.pf (by decide)
  have rv := chainJoin O vv vq vr rq head.right.left.pf
  have vals := head.right.right.right
  have link := descendLink O vq vr rq vals.right.right.pf
  have size : depth (Link A.head r s J Y) ≤ 256 :=
    (Source.Forcing.Realize.Critical.forceDepth (entry (0:Fin 3) 1 2) r
      A.head.carrier A.head.order (three s J Y)).trans (by decide +kernel)
  let P := edge A.head r v
  let Q := Link A.head r s J Y
  have h := comp (Force.addContext Γ P) (Force.addContext _ Q)
  have ans := go h ⟨get (.tail _ List.mem_cons_self),
    pad (carry h law.right.right.left.pf) (by decide),
    pad (carryCheck h vals.left.pf) (by decide),
    pad (carryCheck h vals.right.left.pf) (by decide),get List.mem_cons_self⟩
  have a := cite (Q:=.bot) (Order.extra P link)
    (size.trans (by decide)) (of_decide_eq_true rfl) ans
  exact pad (cite rv (of_decide_eq_true rfl) (of_decide_eq_true rfl) a) (by omega)

theorem State.readAt (h : State Ω Γ α θ H u β M t y σ C R κ p X D U B T i a s v K₀ L G F E z)
    (vr : Pf Γ (.mem r C) 512) (rq : Pf Γ (entry R r q) 512)
    (hit : Pf Γ (entry E q x) e)
    (initial : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      Pf Δ (.eq (f t) (f x)) 0 → Pf Δ (checkAt (f D) (f x)) 512 → Pf Δ .bot d)
    (past : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ j J Y, Reading Δ ⟨f C,f R,f (α 16)⟩ (f i) (f v) (f s) (f r) j J (f x) Y →
      Pf Δ .bot d) :
    Pf Γ .bot (max e (max d (2^240))+65000) := by
  refine pad (h.inspect (d:=max d (2^240)+12) hit ?_ ?_) (by omega)
  · intro m Δ f j _ tx
    let P := checkAt (f D) (f x)
    have ck := shiftCheck (h.query.zone.env.ground.equality.map j) tx
      (pad (carryCheck j h.query.start.point) (by decide))
    have ans := initial (comp j (Force.addContext Δ P)) (Order.extra P tx) (get List.mem_cons_self)
    exact pad (cite ck ((checkDepth ..).trans (by decide)) (of_decide_eq_true rfl) ans) (by omega)
  intro m Δ f j b k c J Y law
  refine pad (withReading (d:=d) (A:=(⟨C,R,θ,targetSite α,u,σ,y⟩ : QuotientRows.Args n).map f)
    (h.query.order.map j)
    (r:=f r) (q:=f q) (carry j vr) (carry j rq) law ?_ (carry j h.live)) (by omega)
  intro l Ξ g e' u'
  exact past (comp j e') (g b) (g J) (g Y) u'

theorem Reading.stepAt (u : Reading Γ w i v s r j J x Y) (R : Rules Γ w)
    (vv : Pf Γ (Force.valid w v) 512) (vr : Pf Γ (Force.valid w r) 512)
    (ca : Pf Γ (checkAt a i) 24) (ok : Pf Γ (GoodAt w v a s U B T D) (2^247)) :
    Pf Γ (StepAt w r J s Y U B T D) (2^247+2000) := by
  have act := Decide.Graph.realiseAt w r R.E R.pair R.zero R.uniq
    (pad ca (by decide)) (pad u.member (by decide)) u.index
  have good := refinePrefix R.O vv vr (pad u.below (by decide)) ok
  exact pad (step R.O vr good (pad (childMember R.A vr act) (by decide))
    (pad u.link (by decide))) (by decide)

theorem Reach.identical (a : Reach Γ A p x y d) (R : Rules Γ A.head)
    (vp : Pf Γ (.mem p A.C) 512) (eq : Pf Γ (.eq x y) e) :
    Pf Γ .bot (max e (max d (2^247+14000))+15) := by
  let P := HF.Formula.eq x y
  have j := Force.addContext Γ P
  have ans := Reach.equal (A:=A) (a.map j) (R.map j) (Order.extra P vp)
    (get List.mem_cons_self)
  exact pad (cite eq (of_decide_eq_true rfl) (of_decide_eq_true rfl) ans) (by omega)

end MixedHistory.Projected

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortReading

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortCompare
section


/-! Comparison after reading any two registered values at a common head. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done bounded)
open Force (Pf K Site get ap pad carry comp edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Foundation (carryMem)
open Decide
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {U W M x y c p j q a l H s t r v u θ β : Fin n} {α : Fin 19 → Fin n}
local notation "op" => VonNeumannArithmetic.ordered

open Order.Compose (small)
open Transversal (assigned assignedMap assignedSize)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
open private Union.opening from Hub.CodeSiteRankUnionProjectionRow
variable {b g z h i σ j' : Fin n}

open GraphKit.Orders (carrierF edgeF cutF relationF)
open Prepared.Bearing.HeadSite.PinBuild (readCarrier rawOfMember)
open Prepared.Bearing.HeadSite.Five (cutOrder)
open private LowTag.Cut.readEdge from Hub.CodeJointLowCut
variable {C R κ N X D B T : Fin n}

open QuotientRows (Names cost)
open HeadForcing.Dependent (Link History)
open HeadForcing.Dependent.Transition (GoodAt StepAt)
open HeadForcing.Dependent.Transition.Short (Admits Arc Earlier issue CheckedMoves)
open GraphCollect.Assemble.Gap.Early.Index.DC.First (chainJoin)
open Force (checkAt)
variable {Y : Fin n}

open HeadForcing.Dependent.Transition (refineHistory)
open HeadForcing.Dependent.Transition.Short (Rules)
open Greatest.Permutation (cite)
open Q5Bounds.Theory (ordinalFormula)
open Order.Compose (ordinalDown)

attribute [local irreducible] checkAt Q5Bounds.Choice.SetForcing.Atomic.translate

namespace MixedHistory.Projected
variable {G E L K₀ F k J I Z V b' q' x' : Fin n}
variable {A : QuotientRows.Args n}

private theorem casesAt (env : Order.Compose.Joint.Ordinals.Inputs Γ)
    (ord : Pf Γ (ordinalFormula i) 140)
    (ji : Pf Γ (.mem j i) 96) (ki : Pf Γ (.mem k i) 96)
    (less : ∀ {Δ}, Force.extend id Γ Δ → Pf Δ (.mem j k) 0 → Pf Δ .bot d)
    (more : ∀ {Δ}, Force.extend id Γ Δ → Pf Δ (.mem k j) 0 → Pf Δ .bot d)
    (eq : ∀ {Δ}, Force.extend id Γ Δ → Pf Δ (.eq j k) 0 → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^110)+100) := by
  let P := HF.Formula.mem j k
  let Q := HF.Formula.mem k j
  let E := HF.Formula.eq j k
  have a : Pf Γ (P.imp .bot) (d+3) :=
    (less (Force.addContext Γ P) (get List.mem_cons_self)).impI.enlarge
      (of_decide_eq_true rfl) (by omega)
  have b : Pf Γ (Q.imp .bot) (d+3) :=
    (more (Force.addContext Γ Q) (get List.mem_cons_self)).impI.enlarge
      (of_decide_eq_true rfl) (by omega)
  have gap := env.compare (pad (ordinalDown ord ji) (by decide))
    (pad (ordinalDown ord ki) (by decide))
  have u := eq (Force.addContext Γ E) (get List.mem_cons_self)
  exact pad (cite (ap (ap gap a) b) (of_decide_eq_true rfl) (of_decide_eq_true rfl) u) (by omega)

private theorem starting (h : State Ω Γ α θ H u β M t y σ C R κ p X D U B T i a s v K₀ L G F E z)
    (vr : Pf Γ (.mem r C) 512)
    (l : Reading Γ ⟨C,R,α 16⟩ i v s r j J x Y)
    (c : Pf Γ (checkAt D x') 512)
    (go : Reach Γ ⟨C,R,θ,targetSite α,u,σ,y⟩ r x x' d) :
    Pf Γ .bot (max d limit+30000) := by
  have rules' := rules h.query.paid h.query.order h.query.data
  have same := equality (Ω:=Ω) (C:=C) (R:=R) h.query.scope rules'
  have law := l.stepAt rules' h.live vr h.checked h.good
  exact pad (Reach.start go rules' h.names same vr (pad l.value (by decide))
    (pad c (by decide)) law) (by unfold limit; omega)

private theorem earlier (h : State Ω Γ α θ H u β M t y σ C R κ p X D U B T i a s v K₀ L G F E z)
    (vr : Pf Γ (.mem r C) 512)
    (l : Reading Γ ⟨C,R,α 16⟩ i v s r j J x Y)
    (r' : Reading Γ ⟨C,R,α 16⟩ i v s r k I x' Z)
    (jk : Pf Γ (.mem j k) 0)
    (go : Reach Γ ⟨C,R,θ,targetSite α,u,σ,y⟩ r x' x d) :
    Pf Γ .bot (max d limit+31000) := by
  have rules' := rules h.query.paid h.query.order h.query.data
  have same := equality (Ω:=Ω) (C:=C) (R:=R) h.query.scope rules'
  have law := r'.stepAt rules' h.live vr h.checked h.good
  have act := Decide.Graph.realiseAt (⟨C,R,α 16⟩ : Site n) r rules'.E rules'.pair
    rules'.zero rules'.uniq r'.index (pad jk (by decide)) l.index
  have m := childMember rules'.A vr act
  exact pad (Reach.before go rules' h.names same vr (pad r'.value (by decide))
    (pad l.value (by decide)) (pad m (by decide)) (pad l.link (by decide)) law)
    (by unfold limit; omega)

private theorem duplicate (h : State Ω Γ α θ H u β M t y σ C R κ p X D U B T i a s v K₀ L G F E z)
    (vr : Pf Γ (.mem r C) 512)
    (l : Reading Γ ⟨C,R,α 16⟩ i v s r j J x Y)
    (r' : Reading Γ ⟨C,R,α 16⟩ i v s r k I x' Z)
    (eq : Pf Γ (.eq j k) 0)
    (go : Reach Γ ⟨C,R,θ,targetSite α,u,σ,y⟩ r x x' d) :
    Pf Γ .bot (max d limit+31000) := by
  let P := checkAt J k
  have i' := Force.addContext Γ P
  have hj := h.map i'
  have rules' := rules hj.query.paid hj.query.order hj.query.data
  have same := equality (Ω:=Ω) (C:=C) (R:=R) hj.query.scope rules'
  have law := refineHistory rules'.O hj.live (Order.extra P vr)
    (pad (Order.extra P l.below) (by decide)) hj.history
  have a := Records.agree (j:=k) (J:=J) rules' same (Order.extra P vr)
    (pad law (by decide)) (get List.mem_cons_self) (Order.extra P r'.index)
    (Order.extra P l.value) (Order.extra P r'.value)
    (Order.extra P l.link) (Order.extra P r'.link)
  have ck := MixedHistory.Projected.shiftCheck h.query.zone.env.ground.equality eq l.index
  have b := a.inlineProof ck
  exact pad (Reach.identical go (rules h.query.paid h.query.order h.query.data)
    vr b) (by unfold limit; omega)

private theorem atTwo (h : State Ω Γ α θ H u β M t y σ C R κ p X D U B T i a s v K₀ L G F E z)
    (vr : Pf Γ (.mem r C) 512)
    (l : Reading Γ ⟨C,R,α 16⟩ i v s r j J x Y)
    (r' : Reading Γ ⟨C,R,α 16⟩ i v s r k I x' Z)
    (lr : Reach Γ ⟨C,R,θ,targetSite α,u,σ,y⟩ r x x' d)
    (rl : Reach Γ ⟨C,R,θ,targetSite α,u,σ,y⟩ r x' x d) :
    Pf Γ .bot (max d limit+32000) := by
  have ord : Pf Γ (ordinalFormula i) 140 := by
    rcases h.length with lt | eq
    · exact pad (ordinalDown h.query.ordinal lt) (by decide)
    · rw [eq]; exact pad h.query.ordinal (by decide)
  refine pad (casesAt (d:=max d limit+31000) h.query.zone.env ord l.member r'.member
    ?_ ?_ ?_) (by unfold limit; omega)
  · intro Δ b a'
    exact earlier (h.map b) (carry b vr) (l.map b) (r'.map b) a' (rl.map b)
  · intro Δ b a'
    exact earlier (h.map b) (carry b vr) (r'.map b) (l.map b) a' (lr.map b)
  · intro Δ b a'
    exact duplicate (h.map b) (carry b vr) (l.map b) (r'.map b) a' (lr.map b)

private theorem withBase (h : State Ω Γ α θ H u β M t y σ C R κ p X D U B T i a s v K₀ L G F E z)
    (vr : Pf Γ (.mem r C) 512) (rq : Pf Γ (entry R r q) 512)
    (hit : Pf Γ (entry E q x) e) (tx : Pf Γ (.eq t x') 0) (ck : Pf Γ (checkAt D x') 512)
    (go : Reach Γ ⟨C,R,θ,targetSite α,u,σ,y⟩ r x x' d) :
    Pf Γ .bot (max e (max d limit)+100000) := by
  refine pad (h.readAt (d:=max d limit+30000) vr rq hit ?_ ?_) (by unfold limit; omega)
  · intro m Δ f j eq _
    have a := (h.map j).query
    have E := a.zone.env.ground.equality
    have eq' := E.trans (E.symm eq) (carry j tx)
    exact pad (Reach.identical (go.map j) (rules a.paid a.order a.data)
      (carry j vr) eq') (by unfold limit; omega)
  intro m Δ f j b J Y l
  exact starting (h.map j) (carry j vr) l (carryCheck j ck) (go.map j)

private theorem withOrdinary (h : State Ω Γ α θ H u β M t y σ C R κ p X D U B T i a s v K₀ L G F E z)
    (vr : Pf Γ (.mem r C) 512) (rq : Pf Γ (entry R r q) 512)
    (hit : Pf Γ (entry E q x) e)
    (row : Reading Γ ⟨C,R,α 16⟩ i v s r k I x' Z)
    (lr : Reach Γ ⟨C,R,θ,targetSite α,u,σ,y⟩ r x x' d)
    (rl : Reach Γ ⟨C,R,θ,targetSite α,u,σ,y⟩ r x' x d) :
    Pf Γ .bot (max e (max d limit)+100000) := by
  refine pad (h.readAt (d:=max d limit+32000) vr rq hit ?_ ?_) (by unfold limit; omega)
  · intro m Δ f j _ ck
    exact pad (starting (h.map j) (carry j vr) (row.map j) ck (rl.map j)) (by omega)
  intro m Δ f j b J Y l
  exact atTwo (h.map j) (carry j vr) l (row.map j) (lr.map j) (rl.map j)

/-- Two selectors active below a common head always admit a comparison
tag in one direction at a refinement of that head. -/
theorem State.compare (h : State Ω Γ α θ H u β M t y σ C R κ p X D U B T i a s v K₀ L G F E z)
    (vr : Pf Γ (.mem r C) 512)
    (rq : Pf Γ (entry R r q) 512) (rq' : Pf Γ (entry R r q') 512)
    (first : Pf Γ (entry E q x) e) (second : Pf Γ (entry E q' x') e)
    (lr : Reach Γ ⟨C,R,θ,targetSite α,u,σ,y⟩ r x x' d)
    (rl : Reach Γ ⟨C,R,θ,targetSite α,u,σ,y⟩ r x' x d) :
    Pf Γ .bot (max e (max d limit)+170000) := by
  refine pad (h.readAt (d:=max e (max d limit)+100000) vr rq' second ?_ ?_)
    (by unfold limit; omega)
  · intro m Δ f j tx ck
    exact withBase (h.map j) (carry j vr) (carry j rq) (carry j first) tx ck (lr.map j)
  intro m Δ f j b J Y row
  exact withOrdinary (h.map j) (carry j vr) (carry j rq) (carry j first) row
    (lr.map j) (rl.map j)

end MixedHistory.Projected

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortCompare

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHeadShortMixFire
section




/-! # Firing a projected history row

A common refinement of the mixture and its selector also refines the
low cut of the chosen value. Synchronize the three order tests with
one history before applying the ordinary trigger. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done bounded small level ordOfReg)
open Force (Pf K Site get ap pad carry comp edge carryEdge carryValid)
open Decide
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open Prepared.Bearing.HeadSite.Five.Mixing (TriggerInputs Prompt Stage spec specMap SupportData TriggerBasis nextStepOf)
open Prepared.Bearing.HeadSite.Five.HistoryTable (atOrdinal)
open GraphKit.Orders (carrierF edgeF cutF relationF stepF regularF)
open private Line.rename_comp from Hub.ClassCost
open private LowTag.Cut.readEdge from Hub.CodeJointLowCut
open private Common.diagonal from Hub.CodeSiteRankPairLive
open private Union.opening from Hub.CodeSiteRankUnionProjectionRow
open private Order.recordFits from Hub.CodeEquationForward
open Greatest.Permutation.Mixed (carryLaw)
open HeadForcing.Dependent.Transition.Short (Admits)
namespace MixedHistory.Projected
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {U W M x y c p j q a l H s t r v u θ β : Fin n} {α : Fin 19 → Fin n}
  {b g z h i σ C R κ N X D B T Y G E L K₀ F o : Fin n}

open Prepared (shiftSlots localAt)

private theorem inputs (h : Query Ω Γ α θ H u β M t y σ C R κ p X D) :
    TriggerInputs (Prepared.Bearing.HeadSite.Five.initial (site Ω)) Γ (α 18) := by
  let Λ := target (site Ω)
  have j₁ : Force.extend (shiftSlots 1 5) Λ (localAt Λ Prepared.Bearing.HeadSite.R) :=
    fun _ k => .tail _ (.tail _ (List.mem_map_of_mem (.tail _ k)))
  have j₂ : Force.extend (shiftSlots 6 8) (localAt Λ Prepared.Bearing.HeadSite.R)
      (Prepared.Bearing.HeadSite.diagram Λ) := fun _ k => .tail _ (List.mem_map_of_mem k)
  have j₃ : Force.extend (shiftSlots 14 5) (Prepared.Bearing.HeadSite.diagram Λ) (expanded Λ) :=
    fun _ k => .tail _ (List.mem_map_of_mem k)
  have j := comp j₁ (comp j₂ (comp j₃ h.scope))
  intro P hP
  have r : P ∈ Λ := hP
  have a := j _ r
  rw [show ((α ∘ shiftSlots 14 5) ∘ shiftSlots 6 8) ∘ shiftSlots 1 5 =
    (fun _ : Fin 1 => α 18) from funext (Fin.cases rfl (fun x => x.elim0))] at a
  exact a

attribute [local irreducible] stepF regularF cutF Order.history

/-- Only the carrier, both comparison directions and the two regular
stages are used. The upper stage need not satisfy the final-height test. -/
structure FireData (Γ : List (HF.Formula n)) (w : Site n) (θ H h M : Fin n) : Prop where
  lo : CheckRank.Frame Γ θ H
  hi : CheckRank.Frame Γ h M
  env : Order.Compose.Joint.Ordinals.Inputs Γ
  lt : Pf Γ (.mem θ h) 24
  carrier : Pf Γ (Order.describes carrierF w.carrier h) 128
  read : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ {a b}, Pf Δ (edge (w.map f) a b) 512 → Pf Δ (relationF (f h) a b) 5318
  write : ∀ {m d} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ {a b}, Pf Δ (relationF (f h) a b) d → Pf Δ (relationF (f h) b b) d →
      Pf Δ (edge (w.map f) a b) (max d 512 + 256)

theorem FireData.map (Z : FireData Γ w θ H h M) (i : Force.extend f Γ Δ) :
    FireData Δ (w.map f) (f θ) (f H) (f h) (f M) := by
  have a := carry i Z.carrier
  rw [Order.describes,Line.rename_comp,SetArithmetic.two_map] at a
  exact ⟨Z.lo.map i,Z.hi.map i,Z.env.map i,carry i Z.lt,a,
    fun j => Z.read (comp i j), fun j => Z.write (comp i j)⟩

theorem fireData (Z : Region Γ w θ H h M) : FireData Γ w θ H h M :=
  ⟨Z.lo,Z.hi,Z.env,Z.lt,Z.table.carrier,
   fun {_ _ f} i => LowTag.Cut.readEdge (w:=w.map f) (Z.map i).env.ground.equality (Z.map i).table,
   fun i => (Z.map i).table.write (Z.map i).pair⟩

private theorem atPrompt (S : TriggerBasis Ω Γ o)
    (Z : FireData Γ w θ H h M) (law : Order.closed n Order.Change.law ∈ Γ)
    (P : Prompt Γ g θ C w.carrier θ h Y M z v E q x b)
    (rz : Pf Γ (edge w r z) 0) (rq : Pf Γ (edge w r q) 0)
    (qb : Pf Γ (relationF h q b) 0) : Pf Γ (edge w r x) (2^235) := by
  have step {a c} (rel : Pf Γ (relationF h a c) 7300) :=
    atOrdinal law (pad (ordOfReg Z.hi.reg) (by decide)) (pad P.top.history (by decide)) rel
  have keep : Force.extend id Γ Γ := Atoms.EqLogic.keep fun _ t => t
  have read {a} (tag : Pf Γ (edge w r a) 0) :=
    step (a:=r) (c:=a) (pad (Z.read keep (a:=r) (b:=a) (pad tag (by decide))) (by decide))
  have a₂ := with_facts i _keep [zstep := read rz, qstep := read rq,
      bstep := step (pad qb (by decide))] =>
    let base := nextStepOf (TriggerBasis.map S i) (P.top.map i) (r:=r) (a:=q) (p:=b)
      (get qstep) (get bstep)
    with_facts k up [rstep := base] =>
      let j := comp i k
      (P.map j).triggerStepOf (t:=r) (TriggerBasis.map S j)
        (up (get zstep)) (up (get qstep)) (get rstep)
  have rel := Order.introduce (P.top.history.andI a₂ (Order.recordFits g h r x))
  have diag := ap (Prepared.Bearing.HeadSite.PinBuild.readCarrier P.data.target x).1 P.hy
  exact pad (Z.write keep rel (pad diag (by decide))) (by decide)

private theorem atStage (S : TriggerBasis Ω Γ o)
    (Z : FireData Γ w θ H h M) (law : Order.closed n Order.Change.law ∈ Γ)
    (support : SupportData Γ C w.carrier θ θ h)
    (lim : Pf Γ (Head.limitAt θ) 0) (top : Stage Γ g h M)
    (desc : Pf Γ (spec z M v C w.carrier θ E) 0)
    (vq : Pf Γ (.mem q C) 0) (vx : Pf Γ (Force.valid w x) 0)
    (hit : Pf Γ (entry E q x) 0) (cut : Pf Γ (cutF x θ b) 0)
    (rz : Pf Γ (edge w r z) 0) (rq : Pf Γ (edge w r q) 0)
    (qb : Pf Γ (relationF h q b) 0) : Pf Γ (edge w r x) (2^236) := by
  refine pad (top.lower (Q:=edge w r x) (η:=θ) (d:=2^235) (pad Z.lo.reg (by decide))
    (pad Z.lt (by decide)) (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f i Y bot _
  have a := carry i lim
  have c := carry i cut
  have u := carry i desc
  rw [Head.limitAt,Line.rename_comp] at a
  rw [Order.Compose.renCut] at c
  rw [specMap] at u
  have P : Prompt Δ (f g) (f θ) (f C) (f w.carrier) (f θ) (f h) Y (f M) (f z)
      (f v) (f E) (f q) (f x) (f b) :=
    ⟨support.map i,bot,top.map i,pad a (by decide),u,carry i vq,carryValid i vx,carry i hit,c⟩
  have e := carry i qb
  rw [Order.renameRelation] at e
  exact atPrompt (TriggerBasis.map S i) (Z.map i) (carryLaw i law) P
    (carryEdge i rz) (carryEdge i rq) e

theorem fireAtRecord (S : TriggerBasis Ω Γ o)
    (Z : FireData Γ w θ H h M) (law : Order.closed n Order.Change.law ∈ Γ)
    (label : Pf Γ (Order.describes carrierF C θ) 24)
    (lim : Pf Γ (Head.limitAt θ) 0)
    (desc : Pf Γ (spec z M v C w.carrier θ E) 0)
    (vq : Pf Γ (.mem q C) 0) (vx : Pf Γ (Force.valid w x) 0)
    (hit : Pf Γ (entry E q x) 0) (cut : Pf Γ (cutF x θ b) 0)
    (rz : Pf Γ (edge w r z) 0) (rq : Pf Γ (edge w r q) 0)
    (qb : Pf Γ (relationF h q b) 0)
    (rec₀ : Hit Γ (Order.record g h r r) 0) : Pf Γ (edge w r x) (2^237) := by
  exact pad (with_facts i put [reg := Z.hi.reg, lev := Z.hi.lev,
      hist := rec₀.left.pf, right := Z.carrier] =>
    let top : Stage _ g h M := ⟨Z.env.ground.map i, get reg, get lev, get hist⟩
    let sup : SupportData _ C w.carrier θ θ h :=
      ⟨Z.env.map i,pad (put label) (by decide),get right,.inr rfl⟩
    atStage (w:=w) (TriggerBasis.map S i) (Z.map i) (carryLaw i law)
      sup (put lim) top (put desc) (put vq) (put vx) (put hit) (put cut) (put rz) (put rq) (put qb))
    (by decide)

/-- A single history for an arbitrary valuation, recovered from its
diagonal in the high order. No new history table is required. -/
theorem fireAt (h : Query Ω Γ α θ H u β M t y σ C R κ p X D)
    (desc : Pf Γ (spec z M v C (α 14) θ E) 0)
    (vq : Pf Γ (.mem q C) 0) (vx : Pf Γ (Force.valid (targetSite α) x) 0)
    (hit : Pf Γ (entry E q x) 0) (cut : Pf Γ (cutF x θ b) 0)
    (vr : Pf Γ (Force.valid (targetSite α) r) 0)
    (rz : Pf Γ (edge (targetSite α) r z) 0) (rq : Pf Γ (edge (targetSite α) r q) 0)
    (qb : Pf Γ (relationF (α 11) q b) 0) :
    Pf Γ (edge (targetSite α) r x) (2^238) := by
  have p := Common.diagonal (r:=r) h.zone (pad vr (by decide))
  have l := Union.opening p
  have H' := h.map l
  have d := carry l desc
  have c := carry l cut
  have e := carry l qb
  rw [specMap] at d
  rw [Order.Compose.renCut] at c
  rw [Order.renameRelation] at e
  refine pad (p.elim (p:=edge (targetSite α) r x) (e:=2^237) ?_
    (of_decide_eq_true rfl)) (by decide)
  exact done (fireAtRecord (g:=0) (r:=r.succ) (x:=x.succ) (q:=q.succ) (E:=E.succ)
    (TriggerInputs.basis (inputs H')) (fireData H'.zone) H'.law H'.slice.choice.carrier H'.slice.limit d
    (carry l vq) (carryValid l vx) (carry l hit) c (carryEdge l rz) (carryEdge l rq) e p.opened)

end MixedHistory.Projected
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHeadShortMixFire

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHeadShortMixCover
section




/-! # Every admitted projection is covered by the mixed condition -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done bounded small level ordOfReg)
open Force (Pf K Site get ap pad carry comp edge carryEdge carryValid)
open Decide
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open Q5Bounds.Frontend.SetProof.Order (extra)
open Prepared.Bearing.HeadSite.Five.Mixing (spec specMap)

open GraphKit.Orders (carrierF edgeF cutF relationF stepF regularF)
open HeadForcing.Dependent.Transition.Short (Admits)
namespace MixedHistory.Projected
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {U W M x y c p j q a l H s t r v u θ β : Fin n} {α : Fin 19 → Fin n}
  {b g z h i σ C R κ N X D B T Y G E L K₀ F o : Fin n}

private theorem compareFixed (h : Query Ω Γ α θ H u β M t y σ C R κ p X D)
    (desc : Pf Γ (spec z M v C (α 14) θ E) 0)
    (vq : Pf Γ (.mem q C) 0) (vx : Pf Γ (Force.valid (targetSite α) x) 0)
    (hit : Pf Γ (entry E q x) 0) (cut : Pf Γ (cutF x θ b) 0)
    (qb : Pf Γ (relationF (α 11) q b) 0) :
    Pf Γ (covers (targetSite α) z q x) (2^238+500) := by
  let W := (targetSite α).map Fin.succ
  let Δ := edge W 0 q.succ :: edge W 0 z.succ :: Force.valid W 0 :: Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ Δ := fun _ h =>
    .tail _ (.tail _ (.tail _ (List.mem_map_of_mem h)))
  have d := carry i desc
  have c := carry i cut
  have e := carry i qb
  rw [specMap] at d
  rw [Order.Compose.renCut] at c
  rw [Order.renameRelation] at e
  have a := fireAt (r:=0) (q:=q.succ) (x:=x.succ) (E:=E.succ) (h.map i)
    d (carry i vq) (carryValid i vx) (carry i hit) c
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self) e
  exact pad ((done a).imp.imp.imp.all ((coversSize ..).trans (by decide))) (by decide)

private theorem compareAdmitted (h : Query Ω Γ α θ H u β M t y σ C R κ p X D)
    (desc : Pf Γ (spec z M v C (α 14) θ E) 0)
    (vq : Pf Γ (.mem q C) 512) (vx : Pf Γ (Force.valid (targetSite α) x) 512)
    (hit : Pf Γ (entry E q x) (2^240+900))
    (allowed : Admits Γ ⟨C,R,α 16⟩ θ q x 512) :
    Pf Γ (covers (targetSite α) z q x) (2^240+2^239) := by
  obtain ⟨b,cut,vb,link⟩ := allowed
  have rel := h.raiseRelation vq vb link
  exact pad (with_facts i keep [left := vq, right := vx, row := hit, bound := cut, link := rel] =>
    compareFixed (x:=x) (q:=q) (b:=b) (h.map i) (keep desc)
      (get left) (get right) (get row) (get bound) (get link)) (by decide)

theorem coversAll : CoversAll Ω := by
  intro n Γ α θ H u β M t y σ C R κ p X D U B T i a s v K₀ L G F E z h _
    m Δ f j q x vq vx hit
  let P := covers (targetSite (f ∘ α)) (f z) q x
  let N := P.imp .bot
  have k := Force.addContext Δ N
  have hn : Pf (N :: Δ) N 0 := get List.mem_cons_self
  have no : Pf (N :: Δ) .bot (max (2^240+900) (2^240+2^239+1) + 2^240) := by
    refine (h.map (comp j k)).admitsAt (q:=q) (x:=x) (Order.extra N hit) ?_
    intro l Ξ g e admissible
    have b := comp k e
    have a := h.map (comp j b)
    have u := carry b hit
    rw [Order.renameEntry] at u
    have ok := compareAdmitted (q:=g q) (x:=g x) a.query a.spec
      (carry b vq) (carryValid b vx) u admissible
    have p := carry e hn
    unfold N P at p
    rw [rename,coversMap] at p
    exact ap p ok
  have sm : depth P ≤ 90 := coversSize ..
  refine no.impI.classical.enlarge ?_ (by decide)
  simp only [N,price,depth,K]
  omega

end MixedHistory.Projected
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHeadShortMixCover
