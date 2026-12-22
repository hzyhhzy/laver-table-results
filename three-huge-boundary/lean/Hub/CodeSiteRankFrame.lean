import Hub.CodeSiteRankListing
import Hub.ForcingJointSetup
import Hub.ForcingMeasureRegistryMap
import Hub.CodeJointLocalRow
import Hub.CodeSearchAdjoinPatch
import Hub.CodeRowLogicSpecialDiv
import Hub.CodeHistoryAgreementPaid
import Hub.CodeRowDecoderWitness
import Hub.CodeRowGateRejectKey
import Hub.CodeRowTrailProof
import Hub.CodeRowMPTagInjective
import Hub.CodeRowLogicMultipleConflict
import Hub.CodeRowLogicSpecial
import Hub.CodeSiteSeedImage
import Hub.ForcingGraphBatch
import Hub.ForcingGraphDownBase
import Q5Bounds.Q5.Lower.Frontend.ForcingHeadSitePlan
import Hub.ForcingBearingPin
import Hub.ForcingMeasureMonotone
import Hub.CodeRowUnaryLookupBase
import Hub.CodeRowTheory

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankFrame
section


/-! # Using the two levels from the retained graph

We need the old level L itself after the family premises have been
installed. The general FamilySite.Use interface hides the two indices
from its caller. Here the continuation names all three old slots.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done level)
open Force (Pf K T Site named get ap pad carry comp)
open Decide
open Decide.CheckSeparation (describe takeTest useFilter carryDescription)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {W κ L b M U x y c p : Fin n} {q : HF.Formula n}

open Order.Compose (renLevel levelDepth)
open FamilySite (Basis Data above)
open GraphKit.Orders (regularF carrierF)
open private renameId from Hub.CodeSetBlock

def Use (Γ : List (HF.Formula n)) (w : Site n) (κ L b : Fin n)
    (q : HF.Formula n) (d : Nat) :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ W M, Data Δ (w.map f) W (f κ) (f L) (f b) M → Pf Δ (rename f q) d

private theorem install (a : Basis Γ w κ L b)
    (s : Pf Γ (.mem W κ) 24) (t : Pf Γ (numbers W) 48) (l : Pf Γ (level b M) 0)
    (body : Use Γ w κ L b q d) : Pf Γ q (8192+d) := by
  let A := regularF κ :: level κ L :: regularF b :: HF.Formula.mem κ b ::
    Order.describes carrierF w.carrier b :: rename (two w.names b) GraphKit.NameTests.nameSet :: Γ
  have sub : ∀ p ∈ Γ, p ∈ A :=
    fun _ j => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ j)))))
  have e := Atoms.EqLogic.keep sub
  have k := a.ground.map e
  have u : Data A w W κ L b M :=
    ⟨⟨k,get List.mem_cons_self,get (.tail _ List.mem_cons_self)⟩,
     ⟨k,get (.tail _ (.tail _ List.mem_cons_self)),pad (l.weaken sub) (by decide)⟩,
     s.weaken sub,get (.tail _ (.tail _ (.tail _ List.mem_cons_self))),t.weaken sub,
     get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))),
     get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))⟩
  have r := body e W M u
  rw [renameId] at r
  apply r.supplyAll le_rfl
  intro p j
  simp only [A,List.mem_cons] at j
  rcases j with rfl | rfl | rfl | rfl | rfl | rfl | i
  · exact a.regular
  · exact a.levelAt
  · exact a.last
  · exact a.rise
  · exact a.carrier
  · exact a.names
  exact get i

theorem atLevels (a : Basis Γ w κ L b) (low : Pf Γ (FamilySite.above κ) 8192)
    (high : Pf Γ (ex (level b.succ 0)) 8192)
    (size : price q + 64 ≤ K) (body : Use Γ w κ L b q d) :
    Pf Γ q (8192+d+96) := by
  let p := andF (.mem 0 κ.succ) (numbers 0)
  let r := level b.succ.succ 0
  let Δ := p :: Γ.map (rename Fin.succ)
  have i := Order.added p Γ
  have j := Order.added r Δ
  have s : price (FamilySite.above κ)+64 ≤ K := by
    have v := numbersDepth (0 : Fin (n+1))
    rw [price,FamilySite.above,depth_ex,depth_and,depth]; unfold K; omega
  have sp : price p ≤ K := by
    rw [price,FamilySite.above,depth_ex] at s
    unfold p price
    omega
  have sr : price (ex r) + 64 ≤ K := by
    have v := levelDepth b.succ.succ 0
    rw [price,depth_ex]; unfold r K; omega
  have sn : price (rename Fin.succ q)+64 ≤ K := by rw [price,depth_rename]; exact size
  have y : Pf Δ p 0 := get List.mem_cons_self
  have e := comp i j
  have run : Use (r :: Δ.map (rename Fin.succ)) (w.map (Fin.succ ∘ Fin.succ)) κ.succ.succ L.succ.succ b.succ.succ
      (rename Fin.succ (rename Fin.succ q)) d := by
    intro m Θ g u W M z
    rw [Line.rename_comp,Line.rename_comp]
    exact body (f:=g ∘ (Fin.succ ∘ Fin.succ)) (comp e u) W M z
  have h := install (M:=0) (W:=1) (a.map e) (carry j (y.left sp))
    (pad (carryNumbers j (y.right sp)) (by decide)) (get List.mem_cons_self) run
  have v := carry i high
  rw [Line.rename_ex,renLevel] at v
  have ret := v.exE (q:=rename Fin.succ q) h sr sn
  exact pad (low.exE (q:=q) ret s size) (by omega)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankFrame

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankAnchor
section




/-! # The two specific levels and the last forcing order

The lower index is the critical point, and the upper height is the last
one in the same graph. We use the level named in its last free slot.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done level)
open Force (Pf K T Site named get ap pad carry comp)
open Decide
open Decide.CheckSeparation (describe takeTest useFilter carryDescription)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {W κ L b M U x y c p : Fin n} {q : HF.Formula n}

open GraphKit.Orders (regularF carrierF)
open Prepared.Bearing (anchor)
open Prepared.Bearing.HeadSite (graphSlots expanded)
open Measure.Pinned (targetSite)
open Order.Compose (Ground trans)
open Order.Compose.Joint.Ordinals (regulars)
open private Order.Given Order.Given.mk Order.Given.pf Order.Given.left Order.Given.right
  Order.Given.split from Hub.CodeEquationForward
open private Prepared.Bearing.anchorDepth from Hub.ForcingPinnedTest
open private FamilySite.omegaField from Hub.CodeFamilyCleanValue

structure Bounds (Γ : List (HF.Formula n)) (κ L b : Fin n) (d : Nat) : Prop where
  lower : Pf Γ (regularF κ) d
  levelAt : Pf Γ (level κ L) d
  upper : Pf Γ (regularF b) d
  rise : Pf Γ (.mem κ b) d
  low : Pf Γ (FamilySite.above κ) d
  high : Pf Γ (ex (level b.succ 0)) d

private theorem read {j : Fin 8 → Fin n} (h : Pf Γ (rename j anchor) 0) :
    Bounds Γ (j 1) (j 7) (j 6) 6000 := by
  obtain ⟨lo,lv⟩ := Prepared.Bearing.HeadSite.PinBuild.firstData h
  obtain ⟨_,hi,bc⟩ := regulars h
  have o := Prepared.Bearing.HeadSite.PinBuild.ordinal hi
  have g := Order.Given.left (Order.Given.split (Order.Given.mk h
    ((depth_rename j anchor).le.trans (Prepared.Bearing.anchorDepth.trans (by decide)))))
  have stage := Order.Given.left (Order.Given.split (Order.Given.left (Order.Given.split g)))
  rw [GraphKit.Premise.atIndex,Line.rename_comp] at stage
  have st : Pf Γ (rename (fun _ => j 1) GraphKit.stage) 5000 :=
    pad (Order.Given.pf (Order.Given.left (Order.Given.split stage))) (by decide)
  have tail := Order.Given.right (Order.Given.split g)
  have c := Order.Given.left (Order.Given.split tail)
  have c₂ := Order.Given.right (Order.Given.split c)
  have c₃ := Order.Given.right (Order.Given.split c₂)
  have l {x y : Fin 8} {d e : Nat} (q : Pf Γ (.mem (j y) (j 6)) d)
      (v : Order.Given Γ (rename j (.mem x y)) e) := trans o q (Order.Given.pf v)
  have d₃ := l (y:=4) bc (Order.Given.left (Order.Given.split c₃))
  have d₂ := l d₃ (Order.Given.left (Order.Given.split c₂))
  have d₁ := l d₂ (Order.Given.left (Order.Given.split c))
  have fixed := Order.Given.right (Order.Given.split (Order.Given.right (Order.Given.split tail)))
  have nums := Order.Given.pf (Order.Given.left (Order.Given.split
    (Order.Given.right (Order.Given.split fixed))))
  rw [FamilySite.omegaField] at nums
  have top := NameLevel.ofStage st (pad o (by decide)) (pad d₁ (by decide))
  exact ⟨pad lo (by decide),pad lv (by decide),pad hi (by decide),pad d₁ (by decide),
    pad nums (by decide),pad top.pf (by decide)⟩

theorem bounds (Ω : List (HF.Formula 1)) : Bounds (expanded Ω) 6 12 11 6384 := by
  let P := rename graphSlots anchor
  have h : Pf (expanded Ω) P 384 := Prepared.Bearing.HeadSite.asAnchor
    (Prepared.Bearing.HeadSite.full _)
  have a := read (j:=graphSlots) (get (Γ:=P :: expanded Ω) List.mem_cons_self)
  exact ⟨a.lower.inlineProof h,a.levelAt.inlineProof h,a.upper.inlineProof h,
    a.rise.inlineProof h,a.low.inlineProof h,a.high.inlineProof h⟩

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankAnchor

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankData
section




/-! # Allocate the rank name under the retained graph

This construction uses the original nineteen slots, followed by
fresh variables for the naturals, last level and listing. All three
variables disappear on return to the original conclusion.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done level)
open Force (Pf K T Site named get ap pad carry comp)
open Decide
open Decide.CheckSeparation (describe takeTest useFilter carryDescription)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {W κ L b M U x y c p : Fin n} {q : HF.Formula n}

open Prepared (shiftSlots)
open Prepared.Bearing (terminal terminalDepth)
open Prepared.Bearing.HeadSite (graphSlots expanded)
open Measure.Pinned (targetSite)
open Order.Compose (Ground levelsOf)
open Order.Compose.Joint.Ordinals (headClosed)
open private Order.Given Order.Given.mk Order.Given.pf Order.Given.left Order.Given.right
  Order.Given.split from Hub.CodeEquationForward
open private setupLaws from Hub.CodeSearchProject

private theorem lastSets (Ω : List (HF.Formula 1)) :
    Pf (expanded Ω) (Order.describes GraphKit.Orders.carrierF 14 11) 72 ∧
    Pf (expanded Ω) (rename (two 16 11) GraphKit.NameTests.nameSet) 96 := by
  have x : Pf (Prepared.Bearing.HeadSite.diagram Ω) Prepared.Bearing.HeadSite.data 0 := get List.mem_cons_self
  have b := Order.Given.left (Order.Given.right (Order.Given.mk x Prepared.Bearing.HeadSite.dataDepth))
  have e : Force.extend (shiftSlots 14 5) (Prepared.Bearing.HeadSite.diagram Ω) (expanded Ω) :=
    fun _ i => .tail _ (List.mem_map_of_mem i)
  have a := Order.Given.mk (carry e (Order.Given.pf b))
    ((depth_rename _ terminal).le.trans (terminalDepth.trans (by decide)))
  have r := Order.Given.split a
  have k := Order.Given.pf (Order.Given.left r)
  have l := Order.Given.pf (Order.Given.right (Order.Given.split (Order.Given.right r)))
  rw [Line.rename_comp,SetArithmetic.two_map] at k l
  exact ⟨k,l⟩

theorem frames {q : HF.Formula 19} (size : price q + 64 ≤ K)
    (body : Use (expanded (setupTheory Ω)) (targetSite id) 6 12 11 q d) :
    Pf (expanded (setupTheory Ω)) q (8192+d+96) := by
  let Δ := expanded (setupTheory Ω)
  have h := headClosed (setupTheory Ω)
  have k := orderInputs Ω
  have a := k.equality
  have r : Ground Δ := ⟨⟨h _ a.refl,h _ a.symm,h _ a.trans,h _ a.mem⟩,h _ k.meet,levelsOf (h _ k.levels)⟩
  obtain ⟨lo,l,b,j,s,t⟩ := bounds (setupTheory Ω)
  obtain ⟨car,nms⟩ := lastSets (setupTheory Ω)
  have v : FamilySite.Basis Δ (targetSite id) 6 12 11 :=
    ⟨r,pad lo (by decide),pad l (by decide),pad b (by decide),pad j (by decide),
      pad car (by decide),pad nms (by decide)⟩
  exact atLevels v (pad s (by decide)) (pad t (by decide)) size body

structure Universe (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n) (U W M : Fin n) : Prop where
  data : FamilySite.Data Γ (targetSite α) W (α 6) (α 12) (α 11) M
  name : Pf Γ (named (targetSite α) U) 0
  law : Pf Γ (Law (targetSite α) (α 12) U) 0

theorem Universe.map {α : Fin 19 → Fin n} (r : Universe Γ α U W M)
    (e : Force.extend f Γ Δ) : Universe Δ (f ∘ α) (f U) (f W) (f M) :=
  ⟨r.data.map e,carry e r.name,carryDescription e r.law⟩

theorem withUniverse {q : HF.Formula 19} (size : price q + 64 ≤ K)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {α : Fin 19 → Fin m},
      Force.extend α (expanded (setupTheory Ω)) Δ →
      ∀ U W M, Universe Δ α U W M → Pf Δ (rename α q) d) :
    Pf (expanded (setupTheory Ω)) q (8192+(max 10 (2^142+d)+48)+96) := by
  apply frames size
  intro m Δ f e W M a
  have t : price (rename f q) + 64 ≤ K := by rw [price,depth_rename]; exact size
  have h := comp (Select.headExtension (setupTheory Ω)) e
  refine choose a ((setupLaws Ω).map h) (setupSeparation Ω)
    ((headClosed (setupTheory Ω)).map e) t ?_
  intro l Θ g i U proof u
  rw [Line.rename_comp]
  exact body (comp e i) U (g W) (g M) ⟨a.map i,u,proof⟩

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankData

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteBuildSupply
section



/-! # Adjunction at the selected decoding condition

The diagram stores the header at a key outside its ordinary region.
To separate on a domain which includes this one extra pair, retain
the existing forced adjunction law in the local decoder assumptions.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup
open Q5Bounds.Q5.Lower
open LaverWA0
open CodeInduction
open Force Decide
open GraphKit (depth depth_rename)
open private Force.trRename from Hub.CodeSiteTagRank
open private Prepared.fiveFields from Hub.CodeEquationForward
open private Prepared.bearingSize from Hub.CodeForceCongruence

def decoderExtras := closedAtInput adjoinF :: Prepared.Parse.extras

theorem decoderExtrasSmall : ∀ u ∈ decoderExtras, depth u ≤ 2^246 := by
  intro u hu
  rcases List.mem_cons.mp hu with rfl | hu
  · rw [closedAtInput,depth_rename]
    decide +kernel
  exact Prepared.Parse.extrasSmall _ hu

theorem decoderFacts {Ω : List (HF.Formula 1)} {R : HF.Formula 6}
    (o : Orders (Joint.augment (baseList Ω)))
    (mp : closedAtInput (Filter.law DecoderLookup.mpTest) ∈ Ω)
    (test : closedAtInput (Filter.law Prepared.Parse.test) ∈ Ω)
    (sm : depth R ≤ 2^252) :
    ∀ u ∈ decoderExtras, Pf (Prepared.localAt (target Ω) R)
      (tr Prepared.location 0 Prepared.checkSlots u) floorHeight := by
  intro u hu
  rcases List.mem_cons.mp hu with rfl | hu
  · rw [closedAtInput,Force.trRename,show Prepared.checkSlots ∘ Fin.elim0 = Fin.elim0
      from funext fun i => i.elim0]
    let Λ := target Ω
    have i := Select.localExtension Λ R
    have v := (Prepared.fiveFields (Γ:=Prepared.localAt Λ R)
      (Prepared.bearingSize sm) (.tail _ List.mem_cons_self)).2.2.1
    exact pad (adjoinAt (Joint.full (Joint.augment (baseList Ω))) i (p:=0) v) (by decide)
  exact seedFacts o mp test sm u hu

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteBuildSupply

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteBuildContext
section




/-! # Building tables before entering the history context
Recover the arithmetic and Separation assumptions from the same input
list that is available to the subsequent history and tag checks.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Construct
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open Strong (Pf fit)
open HistoryAgreement (background)
open HistoryAgreement.Graph (Ground)
open Row.MP.Witness.Reach (Base)
open Search.Reflection.Operation.Forward
open private Line.rename_and Line.rename_comp from Hub.ClassCost
variable {n : Nat} {Γ : List (HF.Formula n)} {θ : Fin 1 → Fin n} {U : Fin n}
    {Λ : List (HF.Formula 1)}

theorem base (inc : ∀ u ∈ Joint.Lookup.decoderExtras, u ∈ Λ)
    (h : Force.extend θ (background Λ) Γ) : Base Γ :=
  (Parse.basis (Λ:=Λ) (fun u hu => inc u (.tail _ hu))).1.map h

theorem adjunction (inc : ∀ u ∈ Joint.Lookup.decoderExtras, u ∈ Λ)
    (h : Force.extend θ (background Λ) Γ) :
    Order.closed n Joint.adjoinF ∈ Γ :=
  DecoderArithmetic.Values.closedMap h (List.mem_append_right _ (inc _ List.mem_cons_self))

theorem ground (inc : ∀ u ∈ Joint.Lookup.decoderExtras, u ∈ Λ)
    (h : Force.extend θ (background Λ) Γ)
    (u : Pf Γ (rename (fun _ => U) Line.closedF) 96) : Ground Γ U := by
  have a := base inc h
  refine ⟨⟨a.eq,?_,θ,?_⟩,a.facts.data.basis.env,u⟩
  · have d : depth (rename (fun _ => U) Line.closedF) ≤ 950 := by
      rw [depth_rename]; decide +kernel
    rw [Line.closedF,Line.rename_and] at d u
    exact u.left (fit (by omega))
  · exact fun p m => h p (List.mem_append_left _ (List.mem_append_left _ m))

theorem inNumbers (Δ : List (HF.Formula 1)) :
    Force.extend (shiftSlots 1 3) Δ (numbers Δ) :=
  fun _ i => .tail _ (List.mem_map_of_mem (show _ ∈ inputs Δ from .tail _ (.tail _ i)))

theorem inHistory (Δ : List (HF.Formula 1)) (G : HF.Formula 1) :
    Force.extend (shiftSlots 4 3 ∘ shiftSlots 1 3) Δ (history Δ G) :=
  Force.comp (inNumbers Δ) (fun _ i => .tail _ (List.mem_map_of_mem i))

end Q5Bounds.Frontend.SetProof.Prepared.Construct
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteBuildContext

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteBuildPoint
section





/-! # The retained table at one live assignment

Read a separated triple, or recover the guard on its value from the
history witness before storing it. The temporary lookup table then
identifies that history predicate with the original term equation.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Construct
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K get extra carry fit room pad ap)
open DecoderLookup (termTest iffF readF stepF histF readDepth stepDepth histDepth numberDepth iffDepth)
open GuardRewrite.Lookup (table original tripleDepth originalDepth)
open HistoryAgreement.Graph (Ground)
open Row.Rejection.Term
open private Line.rename_and Line.rename_comp Line.rename_number Line.rename_ex
  from Hub.ClassCost
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {U L T i s x : Fin n} {p : HF.Formula n}

def slots (U L : Fin n) : Fin 4 → Fin n :=
  Fin.cases U (fun _ => L)

theorem slotsMap (f : Fin n → Fin m) :
    f ∘ slots U L = slots (f U) (f L) :=
  funext (Fin.cases rfl fun _ => rfl)

theorem termMap (e : Force.extend f Γ Δ)
    (a : Pf Γ (Strong.law termTest U T (slots U L)) 0) :
    Pf Δ (Strong.law termTest (f U) (f T) (slots (f U) (f L))) 0 := by
  have r := carry e a
  rw [Strong.renameLaw,slotsMap] at r
  exact r

private theorem liveValue (m : Pf Γ (readF L U s i x) 0) :
    Pf Γ (.mem x U) 128 := by
  let B := andF (histF L.succ U.succ s.succ 0 i.succ)
    (stepF L.succ U.succ s.succ 0 i.succ x.succ)
  have a : Pf (B :: Γ.map (rename Fin.succ)) B 0 := get List.mem_cons_self
  have b := a.right (fit (by simp only [depth_and,histDepth,stepDepth]; decide))
  have c := b.left (fit ((stepDepth L.succ U.succ s.succ 0 i.succ x.succ).le.trans (by decide)))
  exact pad (m.exE (p:=B) (q:=.mem x U) c
    (room (by simp only [depth_ex,B,depth_and,histDepth,stepDepth]; decide))
    (room (by rw [depth]; decide))) (by decide)

private theorem writeTerm (G : Ground Γ U)
    (law : Pf Γ (Strong.law termTest U T (slots U L)) 0)
    (ni : Pf Γ (number i) 512) (hs : Pf Γ (.mem s U) 128)
    (h : Pf Γ (readF L U s i x) 0) : Pf Γ (tripleF T i s x) 30000 := by
  rw [termSelector] at law
  refine pad (writeTriple G termPayloadSize law ni hs (liveValue h) ?_) (by decide)
  rw [termActual]
  exact h

theorem point (G : Ground Γ U) (lt : Pf Γ (table L U) 512)
    (law : Pf Γ (Strong.law termTest U T (slots U L)) 0)
    (ni : Pf Γ (number i) 512) (hs : Pf Γ (.mem s U) 128) (x : Fin n) :
    Pf Γ (iffF (tripleF T i s x) (original.satF U s i x)) 30357 := by
  let A := tripleF T i s x
  let B := readF L U s i x
  have e := Force.addContext Γ A
  have g := Force.addContext Γ B
  have l : Pf (A :: Γ) B 30000 :=
    readTerm (i:=i) (s:=s) (x:=x) (G.map e) (termMap e law) (get List.mem_cons_self)
  have r : Pf (B :: Γ) A 30000 :=
    writeTerm (G.map g) (termMap g law) (extra B ni) (extra B hs) (get List.mem_cons_self)
  have fwd : Pf Γ (A.imp B) 30002 := l.impI.enlarge
    (max_le le_rfl (fit (by simp only [A,B,depth,tripleDepth,readDepth]; decide))) le_rfl
  have rev : Pf Γ (B.imp A) 30002 := r.impI.enlarge
    (max_le le_rfl (fit (by simp only [A,B,depth,tripleDepth,readDepth]; decide))) le_rfl
  have v : Pf Γ (iffF A B) 30026 := fwd.andI rev
    (fit (by simp only [A,B,depth_and,depth,tripleDepth,readDepth]; decide))
  exact GuardRewrite.Lookup.row (pad lt (by decide)) (pad hs (by decide))
    (pad ni (by decide)) (pad (G.belowNumber (pad ni (by decide))) (by decide)) v (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Construct
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteBuildPoint

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteBuildTerms
section


/-! # Constructing the term book

Choose one separated term table before any assignment or term index.
After closing its equation, discharge both Separation instances. Only
the retained table occurs in the conclusion.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Construct
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K get extra carry fit room pad ap)
open DecoderLookup (termTest iffF readF stepF histF readDepth stepDepth histDepth numberDepth iffDepth)
open GuardRewrite.Lookup (table original tripleDepth originalDepth)
open HistoryAgreement.Graph (Ground)
open Row.Rejection.Term
open private Line.rename_and Line.rename_comp Line.rename_number Line.rename_ex
  from Hub.ClassCost
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {U L T i s x : Fin n} {p : HF.Formula n}
open private Row.Rejection.Term.result Row.Rejection.Term.rows Row.Rejection.Term.book
  Row.Rejection.Term.bookMap from Hub.CodeRowGateRejectKey
open private Line.terms_depth from Q5Bounds.Q5.Lower.Frontend.CodeLineDepth

private theorem tableTransfer (e : Force.extend f Γ Δ)
    (lt : Pf Γ (table L U) 512) : Pf Δ (table (f L) (f U)) 512 := by
  have t := carry e lt
  rw [tableMap] at t
  exact t

private theorem allValues (G : Ground Γ U) (lt : Pf Γ (table L U) 512)
    (law : Pf Γ (Strong.law termTest U T (slots U L)) 0)
    (ni : Pf Γ (number i) 512) (hs : Pf Γ (.mem s U) 128) :
    Pf Γ (Row.Rejection.Term.result U T s i) 30361 := by
  have e : Force.extend Fin.succ Γ (Γ.map (rename Fin.succ)) := fun _ h => List.mem_map_of_mem h
  have x := point (G.map e) (tableTransfer e lt) (termMap e law)
    (i:=i.succ) (s:=s.succ) (carry e ni) (carry e hs) 0
  exact x.allI.enlarge (max_le le_rfl (fit
    (by simp only [depth,iffDepth,tripleDepth,originalDepth]; decide))) le_rfl

private theorem allCodes (G : Ground Γ U) (lt : Pf Γ (table L U) 512)
    (law : Pf Γ (Strong.law termTest U T (slots U L)) 0)
    (hs : Pf Γ (.mem s U) 128) : Pf Γ (Row.Rejection.Term.rows U T s) 30367 := by
  have e := Strong.bind Γ (number 0)
  have u := allValues (G.map e) (tableTransfer e lt) (termMap e law)
    (i:=0) (s:=s.succ) (get List.mem_cons_self) (carry e hs)
  exact u.impI.allI.enlarge (max_le (max_le le_rfl
    (fit (by simp only [Row.Rejection.Term.result,depth,numberDepth,iffDepth,tripleDepth,originalDepth]; decide)))
    (fit (by simp only [Row.Rejection.Term.result,depth,numberDepth,iffDepth,tripleDepth,originalDepth]; decide))) le_rfl

theorem allStacks (G : Ground Γ U) (lt : Pf Γ (table L U) 512)
    (law : Pf Γ (Strong.law termTest U T (slots U L)) 0) :
    Pf Γ (rename (two U T) Line.termsF) 30373 := by
  change Pf Γ (rename (two U T) (Row.Rejection.Term.book 0 1)) _
  rw [Row.Rejection.Term.bookMap]
  have e := Strong.bind Γ (.mem 0 U.succ)
  have u := allCodes (G.map e) (tableTransfer e lt) (termMap e law)
    (s:=0) (get List.mem_cons_self)
  exact u.impI.allI.enlarge (max_le (max_le le_rfl
    (fit (by simp only [Row.Rejection.Term.rows,Row.Rejection.Term.result,depth,numberDepth,iffDepth,tripleDepth,originalDepth]; decide)))
    (fit (by simp only [Row.Rejection.Term.rows,Row.Rejection.Term.result,depth,numberDepth,iffDepth,tripleDepth,originalDepth]; decide))) le_rfl

def existsTerms (U : Fin n) := ex (rename (two U.succ 0) Line.termsF)

theorem existsTermsSize (U : Fin n) : depth (existsTerms U) ≤ 1000 := by
  rw [existsTerms,depth_ex,depth_rename]
  have h := Line.terms_depth
  omega

theorem existsTermsMap (f : Fin n → Fin m) :
    rename f (existsTerms U) = existsTerms (f U) := by
  rw [existsTerms,Line.rename_ex,Line.rename_comp,SetArithmetic.two_map]
  rfl

private theorem chooseTerms (G : Ground Γ U) (lt : Pf Γ (table L U) 512) :
    Pf Γ (existsTerms U) 32000 := by
  obtain ⟨_,e⟩ := G.site.testInputs
  have h : depth termTest ≤ 1000 := DecoderLookup.termTestDepth.le.trans (by decide)
  have ch := Strong.separate (Strong.paid e (P:=termTest)
    (.tail _ (.tail _ List.mem_cons_self))) h U (slots U L)
  let W := Strong.law termTest U.succ (0 : Fin (n+1)) (slots U.succ L.succ)
  have j := Strong.bind Γ W
  have a : Pf (W :: Γ.map (rename Fin.succ)) W 0 := get List.mem_cons_self
  have sb := Strong.subsetSize h U (slots U L)
  rw [Strong.subset,slotsMap] at ch sb
  have filled := allStacks (G.map j) (tableTransfer j lt) a
  have m : Pf (W :: Γ.map (rename Fin.succ)) (rename Fin.succ (existsTerms U)) 30385 := by
    rw [existsTermsMap]
    refine Deriv.exI (p:=rename (two U.succ.succ 0) Line.termsF) 0 ?_
      (fit ((existsTermsSize U.succ).trans (by decide)))
    rw [Line.rename_comp,SetArithmetic.two_map]
    exact filled
  exact pad (ch.exE (q:=existsTerms U) m
    (room (sb.trans (by decide)))
    (room ((existsTermsSize U).trans (by decide)))) (by decide)

theorem terms (G : Ground Γ U) : Pf Γ (existsTerms U) (2^228) := by
  refine pad (withLookup ⟨readLookup,writeLookup⟩ G
    ((existsTermsSize U).trans (by decide)) (d:=32000) ?_) (by decide)
  intro m Δ f e L b
  rw [existsTermsMap]
  exact chooseTerms (G.map e) b

end Q5Bounds.Frontend.SetProof.Prepared.Construct
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteBuildTerms

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteBuildPack
section




/-! # Assembling all three witnesses in the order of the decoder book

The choices were U, T and D. Existential introduction reverses and
permutes these witnesses so that the table has the original slot order.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Construct
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K get extra carry fit room pad ap)
open DecoderLookup (record diagramTest recordDepth entryDepth orderedDepth numberDepth atomTest)
open HistoryAgreement.Graph (Ground)
open Search.Reflection.Operation.Forward.Joint (insertAt)
open private Line.rename_or from Hub.ClassCost
open private Line.rename_and Line.rename_comp Line.rename_number Line.rename_ex
  from Hub.ClassCost
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {U D T r i j s t X v w : Fin n} {p : HF.Formula n}
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Fits done)
open DecoderLookup (iffF iffDepth)
open HistoryAgreement.Graph (mapIff)
open private Line.diagram_depth from Q5Bounds.Q5.Lower.Frontend.CodeLineDepth
open private Prepared.recordsSize Prepared.tablesSize
  from Q5Bounds.Q5.Lower.Frontend.CodePreparedInside
variable {G : HF.Formula 1} {θ : Fin 4 → Fin n}

def region (G : HF.Formula 1) : HF.Formula 0 := ex (andF Line.closedF G)

def ready (G : HF.Formula 1) (U : Fin n) :=
  andF (rename (fun _ => U) Line.closedF) (rename (fun _ => U) G)

theorem readyMap (f : Fin n → Fin m) :
    rename f (ready G U) = ready G (f U) := by
  rw [ready,Line.rename_and,Line.rename_comp,Line.rename_comp]
  rfl

theorem readySize (sm : depth G ≤ 2^245) (U : Fin n) : depth (ready G U) ≤ 2^245+1000 := by
  have c : depth Line.closedF ≤ 900 := by decide +kernel
  rw [ready,depth_and,depth_rename,depth_rename]
  omega

theorem readyPrice (sm : depth G ≤ 2^245) (U : Fin n) : price (ready G U) ≤ K := by
  have h := readySize sm U
  unfold price K
  omega

theorem openRegion :
    Order.closed n (region G) = ex (ready G 0) := by
  rw [Order.closed,region,Line.rename_ex,Line.rename_and,ready]
  have e : (Fin.cases 0 (Fin.succ ∘ (Fin.elim0 : Fin 0 → Fin n))) =
      (fun _ : Fin 1 => (0 : Fin (n+1))) := funext (Fin.cases rfl fun i => i.elim0)
  rw [e]

theorem packageRoom (sm : depth G ≤ 2^245) :
    price (telescope 4 3 (tables G))+64 ≤ K := by
  have a := Prepared.tablesSize sm
  rw [price,telescopeDepth]
  unfold K
  omega

private def fill (θ : Fin 4 → Fin n) (U D T : Fin n) : Fin 7 → Fin n :=
  Fin.cases U (Fin.cases D (Fin.cases T θ))

theorem assemble (sm : depth G ≤ 2^245) (θ : Fin 4 → Fin n)
    (ok : Pf Γ (ready G U) 0)
    (terms : Pf Γ (rename (two U T) Line.termsF) 0)
    (header : Pf Γ (rename (three U D (θ 0)) Line.headerF) 24)
    (diagram : Pf Γ (rename (three U D T) Line.diagramF) 24) :
    Pf Γ (rename θ (telescope 4 3 (tables G))) 156 := by
  let φ := fill θ U D T
  have c := ok.left (readyPrice sm U)
  have b := ok.right (readyPrice sm U)
  have kept : Pf Γ (rename φ records) 96 := by
    have q : depth (rename φ records) ≤ 2^245 :=
      (depth_rename ..).le.trans (Prepared.recordsSize.trans (by decide))
    suffices Fits Γ (rename φ records) 96 from this q
    simp only [records,Line.rename_and,Line.rename_comp,SetArithmetic.two_map,
      SetArithmetic.three_map]
    exact (done header).and ((done terms).and ((done diagram).and (done c)))
  have filled : Pf Γ (rename φ (tables G)) 120 := by
    have a := Prepared.tablesSize sm
    have room : price (rename φ (tables G)) ≤ K := by
      rw [price,depth_rename]; unfold K; omega
    rw [tables,Line.rename_and,Line.rename_comp] at room ⊢
    exact kept.andI b room
  have h := closeBlock (r:=4) (m:=3) (u:=tables G) (f:=φ) filled
    ((Nat.le_add_right _ 64).trans (packageRoom sm))
  have e : φ ∘ shiftSlots 4 3 = θ := by
    funext t
    rfl
  rw [e] at h
  exact h

end Q5Bounds.Frontend.SetProof.Prepared.Construct
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteBuildPack

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteBuildBare
section


/-! # Witness requested of the chosen condition -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Construct
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K get extra carry fit room pad ap)
open DecoderLookup (termTest iffF readF stepF histF readDepth stepDepth histDepth numberDepth iffDepth)
open GuardRewrite.Lookup (table original tripleDepth originalDepth)
open HistoryAgreement.Graph (Ground)
open Row.Rejection.Term
open private Line.rename_and Line.rename_comp Line.rename_number Line.rename_ex
  from Hub.ClassCost
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {U L T i s x : Fin n} {p : HF.Formula n}
variable {G : HF.Formula 1}

def bare (G : HF.Formula 1) : HF.Formula 0 := ex (andF Line.regionF G)

theorem bareSize (sm : depth G ≤ 2^245) : depth (bare G) ≤ 2^246 := by
  have p := Line.region_depth
  rw [bare,depth_ex,depth_and]
  omega

def good (G : HF.Formula 1) (U : Fin n) :=
  andF (rename (fun _ => U) Line.regionF) (rename (fun _ => U) G)

theorem openBare :
    Order.closed n (bare G) = ex (good G 0) := by
  rw [Order.closed,bare,Line.rename_ex,Line.rename_and,good]
  have e : (Fin.cases 0 (Fin.succ ∘ (Fin.elim0 : Fin 0 → Fin n))) =
      (fun _ : Fin 1 => (0 : Fin (n+1))) := funext (Fin.cases rfl fun i => i.elim0)
  rw [e]

end Q5Bounds.Frontend.SetProof.Prepared.Construct
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteBuildBare

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteParseCompiled
section




/-! # Passing the common multiple to the literal reach test -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Parse
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Probe.Logic.Finite (Common Nonzero existsCommon)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open AddSeed (Pf get ap pad extra)
open Values (fit room carry bind)
open private Line.rename_ex Line.rename_and Line.rename_number
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {p q : HF.Formula n}
    {M l i j x y z a b s u v : Fin n}

open Row.MP.Witness.Reach.Pure
open Row.MP.Witness.Reach.Pure.Multiple
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (numeralF)
open private Line.rename_prod Line.rename_num from Hub.ClassCost
open private DecoderArithmetic.Path.multipleMap from Hub.CodeDecoderReachOpen

open private Unpair.prodDepth from Hub.CodeAddSeedMul

local macro "rowDepth" : tactic =>
  `(tactic| (simp only [price, Multiple.positive, Multiple.less, Multiple.check, Multiple.row,
    Multiple.eqn, Multiple.mul, Multiple.inc, depth_ex, depth_and, depth,
    Unpair.prodDepth, AddAdvance.succDepth, AddAdvance.numDepth, numeralF, empty]; exact of_decide_eq_true rfl))

private theorem low (A : Base Γ) (h : Pf Γ (less i l) 0) :
    Pf Γ (.mem i l) 160 := by
  refine pad (openTwo (T:=.mem i l) (e:=59) h (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) ?_) (by decide)
  intro Δ k a b c
  exact ap ((A.map k).facts.data.basis.env.mem a b) c

private theorem atRow (f : Fin n → Fin m) (i M : Fin n) :
    rename f (Multiple.row i M) = Multiple.row (f i) (f M) := by
  simp only [Multiple.row,eqn,mul,inc,Line.rename_ex,Line.rename_and,Line.rename_number,
    Line.rename_prod,rename]
  rfl

private theorem emit (A : Base Γ) (nx : Pf Γ (number x) 0)
    (s : Pf Γ (successor i j) 0) (p : Pf Γ (prodF j x M) 0) :
    Pf Γ (Multiple.row i M) 158 := by
  let E := A.facts.data.basis.env
  have a : Build Γ (inc i j) AddSeed.K 38 := by
    apply Build.one (d:=26) i
    rw [Line.rename_and,rename]
    exact (done (E.refl i)).and (done s)
  have b : Build Γ (mul i x M) AddSeed.K 86 := by
    apply Build.two (d:=62) j x
    unfold inc
    simp only [Line.rename_and,Line.rename_prod,Line.rename_ex,rename]
    exact a.and ((done (E.refl x)).and (done p))
  have c : Build Γ (eqn i x M) AddSeed.K 122 := by
    apply Build.one (d:=110) M
    unfold mul inc
    simp only [Line.rename_and,Line.rename_prod,Line.rename_ex,rename]
    exact b.and (done (E.refl M))
  have h : Build Γ (Multiple.row i M) AddSeed.K 158 := by
    apply Build.one (d:=146) x
    unfold eqn mul inc
    simp only [Line.rename_and,Line.rename_number,Line.rename_prod,Line.rename_ex,rename]
    exact (done nx).and c
  exact h (by rowDepth)

private theorem pickRow (A : Base Γ) (c : Pf Γ (Common l M) 48)
    (ni : Pf Γ (number i) 0) (lo : Pf Γ (less i l) 0) : Pf Γ (Multiple.row i M) 1900 := by
  let L := HF.Formula.mem i l
  let e := Force.addContext Γ L
  refine pad (Deriv.inlineProof (v:=L) (d:=1300) ?_ (low A lo)) (by decide)
  refine pad (Values.pickSucc (p:=Multiple.row i M) (e:=1200) (A.map e).facts.data
    (pad (extra L ni) (by decide)) (by rowDepth) ?_) (by decide)
  intro m Δ f k j _ t
  rw [atRow]
  let S := successor (f i) j
  let u := Force.addContext Δ S
  let h := Force.comp k u
  have cc := carry (Force.comp e h) c
  rw [Common.map] at cc
  have il : Pf (S::Δ) (.mem (f i) (f l)) 0 :=
    carry h (get (Γ:=L::Γ) (p:=L) List.mem_cons_self)
  have sj : Pf (S::Δ) S 0 := get List.mem_cons_self
  have div := Common.hit cc (Values.num (Force.comp e h) (pad ni (by decide))) il sj
  refine pad (Deriv.inlineProof (v:=S) (d:=940) ?_ t) (by decide)
  refine pad (divOpen (q:=Multiple.row (f i) (f M)) (e:=158) div (by rowDepth) ?_) (by decide)
  intro r Θ g ext x nx prod
  rw [atRow]
  exact emit (A.map (Force.comp (Force.comp e h) ext)) nx (Values.succMap ext sj) prod

private theorem pos (A : Base Γ) (nz : Pf Γ (Nonzero M) 48) : Pf Γ (Multiple.positive M) 144 := by
  refine useSlot (p:=Multiple.positive M) (e:=96) nz (of_decide_eq_true rfl) (by rowDepth) ?_
  intro Δ k v
  simp only [Multiple.positive,Line.rename_ex,Line.rename_and,Line.rename_num,rename]
  have eq := (A.map k).facts.data.basis.env.refl M.succ
  have h : Build Δ (Multiple.positive M.succ) AddSeed.K 96 := by
    apply Build.two (d:=72) 0 M.succ
    rw [Line.rename_and,Line.rename_num,Line.rename_and,rename,rename,numeralF]
    exact (done (v.left (of_decide_eq_true rfl))).and
      ((done eq).and (done (v.right (of_decide_eq_true rfl))))
  exact h (by rowDepth)

theorem packed (A : Base Γ) (nz : Pf Γ (Nonzero M) 48) (c : Pf Γ (Common l M) 48) :
    Pf Γ (DecoderArithmetic.Path.multiple l M) 1932 := by
  let N := number (0 : Fin (n+1))
  let L := less 0 l.succ
  let e := Force.comp (bind Γ N) (Force.addContext _ L)
  have cc := carry e c
  rw [Common.map] at cc
  have t := pickRow (i:=0) (A.map e) cc (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  have w : Pf Γ (check l M) 1908 := t.impI.impI.allI.enlarge (by unfold L N; rowDepth) le_rfl
  exact (pos A nz).andI w (by rowDepth)

end Q5Bounds.Frontend.SetProof.Prepared.Parse
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteParseCompiled

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteParseCommon
section


/-! # The compiled common multiple law in the pre-parse context -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Parse
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Probe.Logic.Finite (Common Nonzero existsCommon)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open AddSeed (Pf get ap pad extra)
open Values (fit room carry bind)
open private Line.rename_ex Line.rename_and Line.rename_number
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {p q : HF.Formula n}
    {M l i j x y z a b s u v : Fin n}

open private DecoderArithmetic.Path.multipleMap from Hub.CodeDecoderReachOpen

private def hit (l : Fin n) := ex (andF (number 0) (DecoderArithmetic.Path.multiple l.succ 0))

private theorem hitMap (f : Fin n → Fin m) (l : Fin n) :
    rename f (hit l) = hit (f l) := by
  rw [hit,Line.rename_ex,Line.rename_and,Line.rename_number,
    DecoderArithmetic.Path.multipleMap,hit]
  rfl

private theorem hitDepth (l : Fin n) : depth (hit l) ≤ 1000 := by
  have e := depth_rename (fun _ => l) (hit (0 : Fin 1))
  rw [hitMap] at e
  exact e.le.trans (by decide +kernel)

private theorem commonAt (A : Base Γ) (paid : Order.closed n (RawSeparate.sepF test) ∈ Γ)
    (nl : Pf Γ (number l) 512) : Pf Γ (hit l) (2^230+48) := by
  let N := number (0 : Fin (n+1))
  let W := andF (Nonzero 0) (Common l.succ 0)
  let P := andF N W
  let Δ := P :: Γ.map (rename Fin.succ)
  have e := bind Γ P
  have a : Pf Δ P 0 := get List.mem_cons_self
  have sm : depth W ≤ 230 := by
    have := Nonzero.size (0 : Fin (n+1))
    have := Common.size l.succ 0
    rw [show W = andF (Nonzero 0) (Common l.succ 0) by rfl,depth_and]
    omega
  have ps : price P ≤ AddSeed.K := fit (by
    rw [show P = andF N W by rfl,depth_and,show depth N = 19 by rfl];omega)
  have w := a.right ps
  have wr := fit (sm.trans (show 230 ≤ 4000 by decide))
  have b := packed (l:=l.succ) (M:=0) (A.map e) (w.left wr) (w.right wr)
  have k : Build Δ (hit l.succ) AddSeed.K 1968 := by
    apply Build.one (d:=1956) 0
    rw [Line.rename_and,Line.rename_number,DecoderArithmetic.Path.multipleMap]
    exact (done (a.left ps)).and (done b)
  have v := k (fit ((hitDepth ..).trans (by decide)))
  rw [← hitMap Fin.succ l] at v
  exact Deriv.exE (p:=P) (q:=hit l) (multiple A paid nl) v
    (room ((existsCommon.size ..).trans (by decide))) (room ((hitDepth ..).trans (by decide)))

theorem common (A : Base Γ) (paid : Order.closed n (RawSeparate.sepF test) ∈ Γ) :
    Pf Γ (Order.closed n DecoderArithmetic.Path.common) (2^231) := by
  let N := number (0 : Fin (n+1))
  let e := bind Γ N
  have h := commonAt (l:=0) (A.map e) (Values.closedMap e paid) (get List.mem_cons_self)
  change Pf Γ (rename Fin.elim0 (.all (.imp (number 0) (hit 0)))) _
  rw [rename,rename,Line.rename_number,hitMap]
  apply h.impI.allI.enlarge _ (by decide)
  have s := hitDepth (0 : Fin (n+1))
  simp only [N,price,depth,AddAdvance.numDepth,AddSeed.K,GroundMatrix.Terms.Addition.cap]
  omega

end Q5Bounds.Frontend.SetProof.Prepared.Parse
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteParseCommon

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteParseConflict
section



/-! # A compiled path modulus with positive scale cannot divide one

Read the positive witness from the compiled 'multiple' formula and the
zero predecessor from the compiled numeral. The existing arithmetic
cancellation proof applies to these actual witnesses and their product.
-/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Parse
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Row.MP.Witness.Reach (Base)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open AddSeed (Pf get ap pad extra)
open Values (fit room carry bind)
open private Line.rename_ex Line.rename_and Line.rename_number
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {p q : HF.Formula n}
    {M l i j x y z a b s u v : Fin n}

open Row.MP.Witness.Reach.Pure
open Row.Rejection.Probe.Logic.Finite (notOne)
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (numeralF)
open private Line.rename_prod Line.rename_num from Hub.ClassCost
open private DecoderArithmetic.Path.multipleMap DecoderArithmetic.Path.boundMap
  DecoderArithmetic.Path.outputMap from Hub.CodeDecoderReachOpen
variable {D t r w : Fin n}

private theorem conflictStep (A : Base Γ) (mark : Mod Γ M i s z D)
    (nv : Pf Γ (number v) 0) (small : Pf Γ (.mem x M) 59)
    (one : Pf Γ (numeralF v 1) 0) (bad : Pf Γ (Div D v) 0) :
    Pf Γ .bot (2^230+160) := by
  rw [numeralF,numeralF] at one
  refine pad (useSlot (p:=.bot) (e:=2^230+100) one (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) ?_) (by decide)
  intro Δ k vz
  let L := HF.Formula.mem x.succ M.succ
  let S := successor 0 v.succ
  let e := Force.comp (Force.addContext Δ L) (Force.addContext (L::Δ) S)
  let h := Force.comp k e
  have no := carry h bad
  rw [divRename] at no
  have t := notOne (x:=x.succ) (y:=0) (A.map h) (mark.map h)
    (pad (Values.num h nv) (by decide)) (get (.tail _ List.mem_cons_self))
    (carry e (vz.left (of_decide_eq_true rfl))) (get List.mem_cons_self) no
  exact pad ((t.inlineProof (extra L (vz.right (of_decide_eq_true rfl)))).inlineProof
    (carry k small)) (by decide)

private theorem conflict (A : Base Γ) (mark : Mod Γ M i s z D) (nv : Pf Γ (number v) 0)
    (pos : Pf Γ (Multiple.positive M) 24)
    (one : Pf Γ (numeralF v 1) 0) (bad : Pf Γ (Div D v) 0) : Pf Γ .bot (2^230+300) := by
  unfold Multiple.positive at pos
  rw [numeralF] at pos
  refine pad (openTwo (T:=.bot) (e:=2^230+160) pos (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) ?_) (by decide)
  intro Δ e _ eq mem
  have E := (A.map e).facts.data.basis.env
  have one' := carry e one
  rw [Line.rename_num] at one'
  have div := carry e bad
  rw [divRename] at div
  exact conflictStep (A.map e) (mark.map e) (Values.num e nv) (ap (E.mem (E.refl 1) eq) mem)
    one' div

theorem noDivision (A : Base Γ) (src : Pf Γ (modulus a M D) 0)
    (multi : Pf Γ (DecoderArithmetic.Path.multiple l M) 0)
    (nv : Pf Γ (number v) 0) (one : Pf Γ (numeralF v 1) 0)
    (nx : Pf Γ (number x) 0) (mul : Pf Γ (prodF D x v) 0) : Pf Γ .bot (2^231) := by
  let T := Div D v
  have b := divIntro (pad nx (by decide)) mul
  refine pad (Deriv.inlineProof (v:=T) (d:=2^230+10300) ?_ b) (by decide)
  let e := Force.addContext Γ T
  refine openModulus (Q:=.bot) (d:=2^230+300) (A.map e)
    (extra T src) (of_decide_eq_true rfl) ?_
  intro m Δ f j i s z _ mark
  let k := Force.comp e j
  have one' := carry k one
  rw [Line.rename_num] at one'
  have div := carry j (get (Γ:=T::Γ) (p:=Div D v) (d:=0) List.mem_cons_self)
  rw [divRename] at div
  have u : Pf Γ (andF (Multiple.positive M) (Multiple.check l M)) 0 := multi
  have sm : price (andF (Multiple.positive M) (Multiple.check l M)) ≤ AddSeed.K := by
    apply fit
    have h := depth_rename (SetArithmetic.two l M) (DecoderArithmetic.Path.multiple 0 1)
    rw [DecoderArithmetic.Path.multipleMap] at h
    exact h.le.trans (by decide +kernel)
  have pos := carry k (u.left sm)
  simp only [Multiple.positive,Line.rename_ex,Line.rename_and,Line.rename_num,rename] at pos
  exact conflict (A.map k) mark (Values.num k nv) pos one' div

end Q5Bounds.Frontend.SetProof.Prepared.Parse
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteParseConflict

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteParseUnique
section


/-! # Cancellation on a singleton path

If a second point was marked, cancelling the contribution of the first
point would leave the second modulus dividing one. The two address
bounds needed by cancellation are precisely those in the mark tests.
-/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Parse
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Row.MP.Witness.Reach (Base)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf get ap pad extra fit room carry bind)
open private Line.rename_ex Line.rename_and Line.rename_number
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {p q : HF.Formula n}
    {M l i j x y z a b s u v : Fin n}

open Row.MP.Witness.Reach.Pure
open Row.Rejection.Probe.Logic.Finite (notOne)
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (numeralF)
open private Line.rename_prod Line.rename_num from Hub.ClassCost
open private DecoderArithmetic.Path.multipleMap DecoderArithmetic.Path.boundMap
  DecoderArithmetic.Path.outputMap from Hub.CodeDecoderReachOpen
variable {D t r w : Fin n}

open Row.MP.Witness.Reach (openMul num Scale pull)
open DecoderArithmetic.Path (bound divides output factor)

private theorem productFails (A : Base Γ) (src : Pf Γ (modulus a M D) 24)
    (multi : Pf Γ (DecoderArithmetic.Path.multiple l M) 48)
    (nv : Pf Γ (number v) 512) (one : Pf Γ (numeralF v 1) 24)
    (nx : Pf Γ (number x) 24) (mul : Pf Γ (prodF D x v) 2000) : Pf Γ .bot (2000+2^231) := by
  let rows := [modulus a M D, DecoderArithmetic.Path.multiple l M, number v, numeralF v 1,
    number x, prodF D x v]
  have e : Force.extend id Γ (rows ++ Γ) :=
    fun z hz => List.mem_append_right _ (Force.sameContext Γ z hz)
  have slot (j : Fin 6) : AddSeed.Pf (rows ++ Γ) (rows.get j) 0 :=
    AddSeed.get (List.mem_append_left Γ (List.get_mem rows j))
  have t := noDivision (a:=a) (M:=M) (D:=D) (l:=l) (v:=v) (x:=x) (A.map e)
    (slot 0) (slot 1) (slot 2) (slot 3) (slot 4) (slot 5)
  refine t.supplyAll (show AddSeed.K ≤ Strong.K by decide) ?_
  simp only [rows,List.cons_append,List.nil_append,List.forall_mem_cons]
  exact ⟨pad src (by decide), pad multi (by decide), pad nv (by decide), pad one (by decide),
    pad nx (by decide), mul, fun _ hz => get hz⟩

private theorem dividesOne (A : Base Γ) (multi : Pf Γ (DecoderArithmetic.Path.multiple l M) 48)
    (nv : Pf Γ (number v) 512) (one : Pf Γ (numeralF v 1) 24)
    (h : Pf Γ (divides a M v) (2^234)) : Pf Γ .bot (2^234+48) := by
  let Q := factor a.succ M.succ v.succ
  let Δ := Q :: Γ.map (rename Fin.succ)
  let k := bind Γ Q
  have w : Pf Δ Q 0 := get List.mem_cons_self
  have s := divSize a M v
  have c : price Q ≤ Strong.K := by
    change depth (ex Q) ≤ 1200 at s
    rw [depth_ex] at s
    exact fit (by omega)
  refine h.exE (p:=Q) (q:=.bot) (e:=2^232) ?_
    (room (s.trans (by decide))) (of_decide_eq_true rfl)
  refine pad (openMul (p:=.bot) (x:=0) (a:=a.succ) (M:=M.succ) (v:=v.succ)
    (e:=2000+2^231) (A.map k) (w.right c) (of_decide_eq_true rfl) ?_) (by decide)
  intro m Θ g j D mark mul
  have u := Force.comp k j
  have e := carry u multi
  have o := carry u one
  rw [DecoderArithmetic.Path.multipleMap] at e
  rw [Line.rename_num] at o
  exact productFails (A.map u) mark e (num u nv) o (num j (w.left c)) mul

theorem uniqueMark (A : Base Γ) (nr : Pf Γ (number r) 0) (nl : Pf Γ (number l) 0)
    (nM : Pf Γ (number M) 0) (nw : Pf Γ (number w) 0)
    (br : Pf Γ (bound r l) 0) (multi : Pf Γ (DecoderArithmetic.Path.multiple l M) 0)
    (out : Pf Γ (output r M w) 0) (na : Pf Γ (number a) 0)
    (ba : Pf Γ (bound a l) 0) (hit : Pf Γ (divides a M w) 0) :
    Pf Γ (.eq a r) (2^235) := by
  let N := (HF.Formula.eq a r).imp .bot
  let Q := andF (numeralF 0 1) (factor r.succ M.succ w.succ)
  let Δ := Q :: (N::Γ).map (rename Fin.succ)
  have t : Pf Δ Q 0 := get List.mem_cons_self
  have s := Values.outputSize r M w
  have c : price Q ≤ Strong.K := by
    change depth (ex Q) ≤ 2060 at s
    rw [depth_ex] at s
    exact fit (by omega)
  let k := bind (N::Γ) Q
  let h := Force.comp (Force.addContext Γ N) k
  let E := A.map h
  have i := t.right c
  have j : price (factor r.succ M.succ w.succ) ≤ Strong.K := by
    unfold Q at c
    rw [price,depth_and] at c
    unfold price
    omega
  have boundR := carry h br
  have boundA := carry h ba
  have mult := carry h multi
  have div := carry h hit
  rw [DecoderArithmetic.Path.boundMap] at boundR boundA
  rw [DecoderArithmetic.Path.multipleMap] at mult
  rw [divMap] at div
  have pack : Scale Δ r.succ M.succ 0 w.succ :=
    ⟨E,num h (pad nr (by decide)),num h (pad nM (by decide)),pad (i.left j) (by decide),
      num h (pad nw (by decide)),i.right j⟩
  have ne : Pf Δ ((HF.Formula.eq a.succ r.succ).imp .bot) 256 :=
    carry k (get (p:=N) List.mem_cons_self)
  have d := pull pack (num h (pad nl (by decide))) (pad mult (by decide))
    (pad boundR (by decide)) (num h (pad na (by decide))) (pad boundA (by decide))
    ne (pad div (by decide))
  have bad := dividesOne E (pad mult (by decide)) pack.nv (t.left c) d
  have z := (extra N out).exE (p:=Q) (q:=.bot) bad
    (room (s.trans (by decide))) (of_decide_eq_true rfl)
  exact z.impI.classical.enlarge (of_decide_eq_true rfl) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Parse
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteParseUnique

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteParseCancel
section


/-! # Closing the singleton path cancellation law at the parser's arity -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Parse
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Row.MP.Witness.Reach (Base)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf get ap pad extra fit room carry bind)
open private Line.rename_ex Line.rename_and Line.rename_number
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {p q : HF.Formula n}
    {M l i j x y z a b s u v : Fin n}

open Row.MP.Witness.Reach.Pure (divMap)
open private DecoderArithmetic.Path.multipleMap DecoderArithmetic.Path.boundMap
  DecoderArithmetic.Path.outputMap DecoderArithmetic.Path.cancelSize
  from Hub.CodeDecoderReachOpen

private def Request (Γ : List (HF.Formula n)) (p : HF.Formula n) (d : Nat) :=
  Base Γ → depth p ≤ 4000 → Pf Γ p d

private theorem Request.all {r : HF.Formula (n+1)}
    (h : Request (Γ.map (rename Fin.succ)) r d) : Request Γ (.all r) (d+4) := by
  intro A sm
  have e : Force.extend Fin.succ Γ (Γ.map (rename Fin.succ)) :=
    fun _ i => List.mem_map_of_mem i
  exact (h (A.map e) (by rw [depth] at sm;omega)).allI.enlarge (max_le le_rfl (fit sm)) le_rfl

private theorem Request.imp (h : Request (p::Γ) q d) : Request Γ (.imp p q) (d+2) := by
  intro A sm
  exact (h (A.map (Force.addContext Γ p)) (by rw [depth] at sm;omega)).impI.enlarge
    (max_le le_rfl (fit sm)) le_rfl

private theorem abstractCancel : Request Γ (Order.closed n DecoderArithmetic.Path.cancel)
    (2^235+40) := by
  simp only [Order.closed,DecoderArithmetic.Path.cancel,DecoderArithmetic.Path.cancelAt,
    DecoderArithmetic.Path.unique,rename,Line.rename_number,divMap,
    DecoderArithmetic.Path.multipleMap,DecoderArithmetic.Path.boundMap,
    DecoderArithmetic.Path.outputMap]
  refine Request.all (Request.all (Request.all (Request.all ?_)))
  refine Request.imp (Request.imp (Request.imp (Request.imp ?_)))
  refine Request.imp (Request.imp (Request.imp ?_))
  refine Request.all (Request.imp (Request.imp (Request.imp ?_)))
  simp only [List.map_cons,Line.rename_number,DecoderArithmetic.Path.multipleMap,
    DecoderArithmetic.Path.boundMap,DecoderArithmetic.Path.outputMap]
  intro A _
  exact uniqueMark (r:=4) (l:=3) (M:=2) (w:=1) (a:=0) A
    (get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))))))
    (get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))))))
    (get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))))
    (get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))))
    (get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))
    (get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
    (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)

theorem cancel (A : Base Γ) : Pf Γ (Order.closed n DecoderArithmetic.Path.cancel) (2^236) := by
  refine pad (abstractCancel A ?_) (by decide)
  have h := DecoderArithmetic.Path.cancelSize
  rw [Order.closed,depth_rename,DecoderArithmetic.Path.cancel,depth,depth,depth,depth]
  omega

end Q5Bounds.Frontend.SetProof.Prepared.Parse
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteParseCancel

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteParse
section




/-! # Parsing the accepted input at the actual decoder site

A positive common multiple and cancellation give a singleton path to
the root. The number seed and two fixed separation laws are the only
additional assumptions. They are supplied at the chosen condition
by `Joint.Lookup.seedFacts` in `CodeSiteSeed`.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Parse
open LaverWA0
open CodeInduction DecoderArithmetic
open Search.Reflection.Operation.Forward

/-- The first field of the lookup plan that requires a deduction.
Any other laws for tables or the final comparison can be present in Λ. -/
theorem derive {Λ : List (HF.Formula 1)} (inc : ∀ u ∈ extras, u ∈ Λ) :
    Children.D (inputs (DecoderLookup.inputs ++ Joint.Mono.inputs ++ Λ))
      (telescope 1 3 parsed) stageCost := by
  obtain ⟨A,F⟩ := basis inc
  let Δ := DecoderLookup.inputs ++ Joint.Mono.inputs ++ Λ
  have keep : ∀ u ∈ Δ, u ∈ inputs Δ := fun _ h => .tail _ (.tail _ h)
  have paid : Order.closed 1 (RawSeparate.sepF test) ∈ Δ :=
    List.mem_append_right _ (inc _ (.tail _ (.tail _ List.mem_cons_self)))
  apply Unpair.Ground.parseFromTwo F
  · exact ((common A paid).weaken keep).enlarge (by decide) (by decide)
  · exact ((cancel A).weaken keep).enlarge (by decide) (by decide)

/-- No parse-specific hypothesis is needed beyond the supplied arithmetic. -/
theorem forExtras :
    Children.D (inputs (DecoderLookup.inputs ++ Joint.Mono.inputs ++ extras))
      (telescope 1 3 parsed) stageCost :=
  derive (fun _ h => h)

end Q5Bounds.Frontend.SetProof.Prepared.Parse
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteParse

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTarget
section







/-! # A single forcing context for the parser, graph and decoder

Adjoin the eligibility separation and graph to the input theory before
registering the filters. The condition proof and every local decoder
law then refer to the same prepared site. Additional decoder hypotheses
may be installed together, without rebuilding the arithmetic parser. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup
open Q5Bounds.Q5.Lower
open LaverWA0
open CodeInduction CodeInduction.ForcedFinish
open Force Decide
open GraphKit (depth)
open Prepared.Bearing Prepared.Bearing.HeadSite Source.Forcing.Realize
open Row.Rejection (registrations smallRegistrations)
open Symmetry.Image (selected graphRules)
variable {Ω : List (HF.Formula 1)}

def endowed (Ω : List (HF.Formula 1)) :=
  closedAtInput Five.domainLaw :: closedAtInput Critical.graph :: Ω

theorem endowedBackground (h : Background Ω) (s : GraphCollect.Assemble.Levels) : Background (endowed Ω) :=
  Five.domainBackground (GraphCollect.addGraph h (GraphCollect.Assemble.ofInputs s GraphCollect.Assemble.registeredAll))

abbrev site (Ω : List (HF.Formula 1)) := seedSelected [] (endowed Ω)

theorem retained {p : HF.Formula 1} (i : p ∈ endowed Ω) : p ∈ site Ω :=
  List.mem_append_right _ (List.mem_append_right _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ i)))))))

theorem fixedFacts :
    ∀ u ∈ decoderExtras, Pf (Prepared.localAt (target (site Ω)) HeadSite.R)
      (tr Prepared.location 0 Prepared.checkSlots u) floorHeight := by
  apply decoderFacts (seedOrders [] (endowed Ω)) _ _ HeadSite.small
  · exact Mono.Extra.contains registrations _ _
      (List.mem_append_right _ List.mem_cons_self)
  · exact List.mem_append_right _ (List.mem_append_right _
      (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))

def laws (Λ : List (HF.Formula 1)) :=
  DecoderLookup.inputs ++ Mono.inputs ++ (decoderExtras ++ Λ)

structure Work (Ω Λ : List (HF.Formula 1)) (G : HF.Formula 1) : Prop where
  small : depth G ≤ 2^245
  sizes : ∀ u ∈ Λ, depth u ≤ 2^246
  supply : ∀ u ∈ Λ, Pf (Prepared.localAt (target (site Ω)) HeadSite.R)
    (tr Prepared.location 0 Prepared.checkSlots u) floorHeight
  build : Children.D (Prepared.numbers (laws Λ)) (Prepared.telescope 4 3 (Prepared.tables G))
    Prepared.stageCost
  tag : Children.D (Prepared.history (laws Λ) G)
    (SetArithmetic.rename (SetArithmetic.two 0 1) Line.theoryF) Prepared.stageCost
  comparison : Children.D (Prepared.response :: Prepared.history (laws Λ) G)
    Prepared.positive Prepared.stageCost

theorem assemble {Λ : List (HF.Formula 1)} {G : HF.Formula 1}
    (body : Work Ω Λ G)
    (pins : Pf (Five.context (target (site Ω))) (Prepared.telescope 19 2 Five.Four)
      (2^253-3307)) : Nonempty (Plan (site Ω)) := by
  refine ⟨⟨decoderExtras ++ Λ,G,HeadSite.R,⟨body.small,Prepared.Parse.derive ?_,
    body.build,body.tag,body.comparison⟩,HeadSite.small,?_,?_,?_⟩⟩
  · exact fun _ h => List.mem_append_left _ (.tail _ h)
  · exact Five.chooseWithFour (Ω:=endowed Ω) (retained List.mem_cons_self)
      (retained (.tail _ List.mem_cons_self)) pins le_rfl
  · intro u hu
    exact (List.mem_append.mp hu).elim (decoderExtrasSmall u) (body.sizes u)
  · intro u hu
    exact (List.mem_append.mp hu).elim (fixedFacts u) (body.supply u)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTarget

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteBuildHead
section






/-! # Citing the rank at the actual last condition

The two facts must concern the same name, condition and forcing order.
The proof may choose the name in an extension of the 19-slot context.
It can discharge that extension after existential introduction.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force
open GraphKit (depth depth_rename depth_and depth_ex)
open SetArithmetic (rename)
open Prepared.Bearing.HeadSite (expanded atHead)
open Prepared.Construct (bare bareSize)
open Measure.Pinned (targetSite)
open private Force.trRename from Hub.CodeSiteTagRank
open private renameId from Hub.CodeSetBlock
variable {n h : Nat} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n}
  {G : HF.Formula 1} {Ω : List (HF.Formula 1)} {U : Fin n}

def rankLaw (G : HF.Formula 1) := closedAtInput (bare G)

theorem rankLawSize (sm : depth G ≤ 2^245) : depth (rankLaw G) ≤ 2^246 := by
  rw [rankLaw,closedAtInput,depth_rename]
  exact bareSize sm

private theorem introduce (sm : depth G ≤ 2^219) :
    Deriv [Line.regionF,G] (rankLaw G) (4*2^220) 36 := by
  have v := Line.region_depth
  have a : Deriv [Line.regionF,G] Line.regionF (4*2^220) 0 :=
    (Deriv.hyp List.mem_cons_self).enlarge (Nat.zero_le _) le_rfl
  have b : Deriv [Line.regionF,G] G (4*2^220) 0 :=
    (Deriv.hyp (.tail _ List.mem_cons_self)).enlarge (Nat.zero_le _) le_rfl
  have u := a.andI b (by rw [price,depth_and]; omega)
  rw [rankLaw,closedAtInput,bare,show (Fin.elim0 : Fin 0 → Fin 1) = Fin.succ
    from funext fun z => z.elim0]
  exact u.exFresh (by rw [price,depth_ex,depth_and]; omega)

attribute [local irreducible] Force.tr

theorem namedRank (sm : depth G ≤ 2^219)
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    (u : Pf Γ (named (targetSite α) U) T)
    (reg : Pf Γ (tr (targetSite α) (α 13) (fun _ => U) Line.regionF) h)
    (ok : Pf Γ (tr (targetSite α) (α 13) (fun _ => U) G) h)
    (enough : 2*T ≤ h) :
    Pf Γ (rename α (atHead (rankLaw G))) (h+720) := by
  have ready : Bundle.Ready Γ (targetSite α) (α 13) (fun _ => U) [Line.regionF,G] h := by
    refine ⟨⟨fun q j => ?_⟩, Measure.Pinned.validAt e, fun _ => u⟩
    rcases List.mem_cons.mp j with rfl | j
    · exact reg
    obtain rfl := List.mem_singleton.mp j
    exact ok
  have small : ∀ q ∈ [Line.regionF,G], depth q ≤ 2^220 := by
    intro q i
    rcases List.mem_cons.mp i with rfl | j
    · exact Line.region_depth.trans (by decide)
    obtain rfl := List.mem_singleton.mp j
    exact sm.trans (by decide)
  let baseΩ := full (Joint.augment (baseList (site Ω)))
  have laws := Measure.Pinned.siteAt e (setupSite (collectionInputs (Operation.base baseΩ)))
  have r := ready.force (introduce sm) le_rfl small laws.order enough
  rw [rankLaw,closedAtInput,Force.trRename,show (fun _ : Fin 1 => U) ∘ Fin.elim0 = Fin.elim0
    from funext fun z => z.elim0] at r
  rw [atHead,rankLaw,closedAtInput,Force.trRename,
    show (fun _ : Fin 1 => (17 : Fin 19)) ∘ Fin.elim0 = Fin.elim0
      from funext fun z => z.elim0,tr,Line.Ground.renameTranslate,
    show α ∘ Fin.elim0 = Fin.elim0 from funext fun z => z.elim0]
  rw [tr] at r
  exact r

def atRank (Ω : List (HF.Formula 1)) (G : HF.Formula 1) :=
  Pf (expanded (target (site Ω))) (atHead (rankLaw G)) (floorHeight-630)

theorem rankAtSite (sm : depth G ≤ 2^245) (h : atRank Ω G) :
    Pf (Prepared.localAt (target (site Ω)) Prepared.Bearing.HeadSite.R)
      (tr Prepared.location 0 Prepared.checkSlots (rankLaw G)) floorHeight :=
  Prepared.Bearing.HeadSite.fromHead (rankLawSize sm) h

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteBuildHead

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteBuildRead
section




/-! # Reading an entry from the selected atomic diagram

Cancellation of a single ordered pair identifies the actual key and stack.
The header case needs the same cancellation as the atomic entries.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Construct
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K get extra carry fit room pad ap)
open DecoderLookup (record diagramTest recordDepth entryDepth orderedDepth numberDepth atomTest)
open HistoryAgreement.Graph (Ground)
open Row.Unary.Lookup (entryI openEntry member)
open Search.Reflection.Operation.Forward.Joint (insertAt)
open private Line.rename_or from Hub.ClassCost
open private Line.rename_and Line.rename_comp Line.rename_number Line.rename_ex
  from Hub.ClassCost
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {U D T r i j s t X v w : Fin n} {p : HF.Formula n}
open private HistoryAgreement.Graph.equalPair
  from Hub.CodeRowLogicSpecialDiv

def keys (U T r : Fin n) : Fin 4 → Fin n :=
  Fin.cases U (Fin.cases T (fun _ => r))

theorem keysMap (f : Fin n → Fin m) :
    f ∘ keys U T r = keys (f U) (f T) (f r) :=
  funext (Fin.cases rfl (Fin.cases rfl fun _ => rfl))

theorem recordMap (f : Fin n → Fin m) :
    rename f (record i s U T r) = record (f i) (f s) (f U) (f T) (f r) := by
  simp only [record,Line.rename_or,Line.rename_and,Line.rename_number,rename,
    Line.rename_comp,SetArithmetic.three_map]

def marked (U T r w : Fin n) :=
  ex (ex (andF (ordered 1 0 w.succ.succ)
    (record 1 0 U.succ.succ T.succ.succ r.succ.succ)))

theorem shape (U T r w : Fin n) :
    Strong.test diagramTest (keys U T r) w = marked U T r w := by
  rw [Strong.test,diagramTest,Line.rename_ex,Line.rename_ex,Line.rename_and,
    Order.renameOrdered,recordMap]
  rfl

theorem diagramMap (e : Force.extend f Γ Δ)
    (l : Pf Γ (Strong.law diagramTest X D (keys U T r)) 0) :
    Pf Δ (Strong.law diagramTest (f X) (f D) (keys (f U) (f T) (f r))) 0 := by
  have g := carry e l
  rw [Strong.renameLaw,keysMap] at g
  exact g

private def fields (i s U T r : Fin n) : Fin 5 → Fin n :=
  Fin.cases i (Fin.cases s (three U T r))

private theorem atFields (i s U T r : Fin n) :
    rename (fields i s U T r) (record 0 1 2 3 4) = record i s U T r := by
  rw [recordMap]
  rfl

private theorem moveRecord (E : Order.EqEnv Γ) (ei : Pf Γ (.eq j i) 524)
    (es : Pf Γ (.eq t s) 524) (a : Pf Γ (record j t U T r) 24) :
    Pf Γ (record i s U T r) 3000 := by
  have e : Order.AtRank.Agree K Γ (fields j t U T r) (fields i s U T r) 529 := by
    intro u
    refine Fin.cases ?_ (Fin.cases ?_ (fun y => ?_)) u
    · exact ⟨pad ei (by decide),Order.AtRank.symm (by decide) E ei⟩
    · exact ⟨pad es (by decide),Order.AtRank.symm (by decide) E es⟩
    · have b := pad (e:=529) (Order.AtRank.refl (k:=K) (by decide) E (three U T r y)) (by decide)
      exact ⟨b,b⟩
  have g := Order.AtRank.congr E (record 0 1 2 3 4)
    (by rw [recordDepth]; decide) _ _ e (by decide)
  rw [atFields,atFields,recordDepth] at g
  exact pad (ap g a) (by decide)

private theorem decode (G : Ground Γ U) (o : Pf Γ (ordered i s w) 24)
    (a : Pf Γ (marked U T r w) 51) :
    Pf Γ (record i s U T r) 3100 := by
  let h := shiftSlots n 2
  let P := andF (ordered 1 0 (h w)) (record 1 0 (h U) (h T) (h r))
  let Θ := P :: Γ.map (rename h)
  have e : Force.extend h Γ Θ := fun _ l => .tail _ (List.mem_map_of_mem l)
  have k : Pf Θ P 0 := get List.mem_cons_self
  have b : price P ≤ K := fit (by simp only [P,depth_and,orderedDepth,recordDepth]; decide)
  have y := carry e o
  rw [Order.renameOrdered] at y
  have eqs := HistoryAgreement.Graph.equalPair (G.map e).env (k.left b) y
  have q : Pf Θ (rename h (record i s U T r)) 3000 := by
    rw [recordMap]
    exact moveRecord (G.map e).site.eq (eqs.left (of_decide_eq_true rfl))
      (eqs.right (of_decide_eq_true rfl)) (k.right b)
  have g : Pf Γ (telescope n 2 P) 51 := a
  exact pad (openBlock g q
    (room (by simp only [telescopeDepth,P,depth_and,orderedDepth,recordDepth]; decide))
    (room (by rw [recordDepth]; decide))) (by decide)

theorem diagramDepth : depth diagramTest ≤ 1000 :=
  DecoderLookup.diagramTestDepth.le.trans (by decide)

theorem readDiagram (G : Ground Γ U)
    (l : Pf Γ (Strong.law diagramTest X D (keys U T r)) 0)
    (h : Pf Γ (entry D i s) 0) : Pf Γ (record i s U T r) 3148 := by
  refine openEntry (d:=3100) h (by rw [recordDepth]; decide) ?_
  intro m Δ f e w o mw
  have c := diagramMap e l
  let σ := keys (f U) (f T) (f r)
  have b := Strong.rowSize diagramDepth (f X).succ (f D).succ (Fin.succ ∘ keys (f U) (f T) (f r)) 0
  have u := (c.allE w).enlarge (max_le le_rfl (fit (by rw [depth]; omega))) le_rfl
  rw [Strong.renameRow] at u
  change Pf _ (Strong.row diagramTest (f X) (f D) (keys (f U) (f T) (f r)) w) 2 at u
  have a := u.left (fit ((Strong.rowSize diagramDepth (f X) (f D) σ w).trans (by decide)))
  have t := (ap a mw).right (fit ((Strong.partSize diagramDepth (f X) σ w).trans (by decide)))
  rw [shape] at t
  rw [recordMap]
  exact decode (G.map e) o t

end Q5Bounds.Frontend.SetProof.Prepared.Construct
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteBuildRead

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteBuildSelect
section



/-! # Distinguishing the header from the ordinary diagram

A numerical key lies in U. If it were U itself, substitution would
produce a membership cycle. Thus the root designation and ordinary
entries live in disjoint parts of the separated diagram.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Construct
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K get extra carry fit room pad ap)
open DecoderLookup (record diagramTest recordDepth entryDepth orderedDepth numberDepth atomTest)
open HistoryAgreement.Graph (Ground)
open Row.Unary.Lookup (entryI openEntry member)
open Search.Reflection.Operation.Forward.Joint (insertAt)
open private Line.rename_or from Hub.ClassCost
open private Line.rename_and Line.rename_comp Line.rename_number Line.rename_ex
  from Hub.ClassCost
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {U D T r i j s t X v w : Fin n} {p : HF.Formula n}
open Row.Rejection.Trail (Fits done)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail.Native (casesAt)

def headerKey (D i s : Fin n) :=
  andF (entry D i s) (.imp (number i) .bot)

theorem headerSize (D i s : Fin n) : depth (headerKey D i s) ≤ 100 := by
  simp only [headerKey,depth_and,entryDepth,depth,numberDepth]
  decide

theorem headerMap (f : Fin n → Fin m) :
    rename f (headerKey D i s) = headerKey (f D) (f i) (f s) := by
  rw [headerKey,Line.rename_and,Order.renameEntry,rename,Line.rename_number]
  rfl

theorem conflict (A : Base Γ) (G : Ground Γ U) (ni : Pf Γ (number i) 0)
    (eq : Pf Γ (.eq i U) 24) : Pf Γ .bot 200 := by
  have h : depth (rename (fun _ => U) Line.closedF) ≤ 950 := by
    rw [depth_rename]; decide +kernel
  have y := G.closed
  rw [Line.closedF,Line.rename_and,Line.rename_and] at y h
  have t := y.right (fit (by omega))
  rw [depth_and] at h
  have l : Pf Γ (.all (.imp (number 0) (.mem 0 U.succ))) 144 := t.left (fit (by omega))
  have v : Pf Γ ((number i).imp (.mem i U)) 146 :=
    (l.allE i).enlarge (of_decide_eq_true rfl) le_rfl
  have b := ap (Order.AtRank.mem (by decide) G.site.eq eq
    (Order.AtRank.refl (by decide) G.site.eq U)) (ap v ni)
  have no : Deriv Γ (.all (.all (.imp (.mem 1 0) (.imp (.mem 0 1) .bot)))) 0 0 :=
    .hyp A.facts.data.basis.reg
  exact ((((no.allE U).allE U).mp b).mp b).enlarge (of_decide_eq_true rfl) (by decide)

theorem headerComplete (A : Base Γ) (G : Ground Γ U)
    (head : Pf Γ (entry D U r) 237)
    (a : Pf Γ (andF (.eq i U) (.eq s r)) 0) : Pf Γ (headerKey D i s) 2000 := by
  let e := Force.addContext Γ (number U)
  have v := Order.AtRank.refl (k:=K) (by decide) G.site.eq U
  have b := conflict (i:=U) (A.map e) (G.map e) (get List.mem_cons_self)
    (pad (extra _ v) (by decide))
  have c : Pf Γ (headerKey D U r) 261 :=
    ((done head).and (done b).imp) ((headerSize ..).trans (by decide))
  have p : Order.AtRank.Agree K Γ (three D U r) (three D i s) 29 := by
    intro x
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun j => j.elim0))) x
    · have t := pad (e:=29) (Order.AtRank.refl (k:=K) (by decide) G.site.eq D) (by decide)
      exact ⟨t,t⟩
    · have t := a.left (of_decide_eq_true rfl)
      exact ⟨Order.AtRank.symm (by decide) G.site.eq t,pad t (by decide)⟩
    · have t := a.right (of_decide_eq_true rfl)
      exact ⟨Order.AtRank.symm (by decide) G.site.eq t,pad t (by decide)⟩
  have d := headerSize (0 : Fin 3) 1 2
  have g := Order.AtRank.congr G.site.eq (headerKey 0 1 2)
    (by unfold K; omega) _ _ p (by decide)
  rw [headerMap,headerMap] at g
  exact pad (ap g c) (by omega)

theorem headerSound
    (a : Pf Γ (record i s U T r) 3148)
    (b : Pf Γ (.imp (number i) .bot) 24) : Pf Γ (andF (.eq i U) (.eq s r)) 4000 := by
  let H := andF (.eq i U) (.eq s r)
  let R := andF (number i) (andF (.mem s U) (rename (three s i T) atomTest))
  let Γ' := record i s U T r :: Γ
  have s1 : depth (orF H R) ≤ 800 := (recordDepth i s U T r).le.trans (by decide)
  have t : Pf (R :: Γ') R 0 := get List.mem_cons_self
  have k := ap (extra R (extra _ b))
    (t.left (fit ((Row.Rejection.Trail.Native.orSize s1).2.trans (by decide))))
  have z : Pf (R :: Γ') H 500 :=
    (extra (H.imp .bot) k).impI.classical.enlarge (of_decide_eq_true rfl) (by decide)
  have v := casesAt (Q:=H) (P:=H) (R:=R) (get (Γ:=Γ') List.mem_cons_self) s1
    (of_decide_eq_true rfl) (get List.mem_cons_self) z
  exact pad (v.inlineProof a) (by decide)

theorem atomSound (A : Base Γ) (G : Ground Γ U)
    (a : Pf Γ (record i s U T r) 3148)
    (ni : Pf Γ (number i) 0) : Pf Γ (rename (three s i T) atomTest) 4000 := by
  let H := andF (.eq i U) (.eq s r)
  let R := andF (number i) (andF (.mem s U) (rename (three s i T) atomTest))
  let Γ' := record i s U T r :: Γ
  let Q := rename (three s i T) atomTest
  have s1 : depth (orF H R) ≤ 800 := (recordDepth i s U T r).le.trans (by decide)
  have b : Pf (H :: Γ') H 0 := get List.mem_cons_self
  have e := Force.comp (Force.addContext Γ (record i s U T r)) (Force.addContext Γ' H)
  have k := conflict (A.map e) (G.map e) (extra H (extra _ ni))
    (b.left (of_decide_eq_true rfl))
  have u : depth Q ≤ 200 := by unfold Q; rw [depth_rename,DecoderLookup.atomDepth]; decide
  have z : Pf (H :: Γ') Q 500 := by
    apply (extra (Q.imp .bot) k).impI.classical.enlarge _ (by decide)
    simp only [price,depth,K]; omega
  have w : Pf (R :: Γ') R 0 := get List.mem_cons_self
  have hr := (Row.Rejection.Trail.Native.orSize s1).2
  have v := casesAt (Q:=Q) (P:=H) (R:=R) (get (Γ:=Γ') List.mem_cons_self) s1
    (room (u.trans (by decide))) z
    (pad ((w.right (fit (hr.trans (by decide)))).right
      (fit ((Row.Rejection.Trail.Native.andSize hr).2.trans (by decide)))) (by decide))
  exact pad (v.inlineProof a) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Construct
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteBuildSelect

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteBuildWrite
section


/-! # Writing the designation and live atomic entries to the same diagram -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Construct
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K get extra carry fit room pad ap)
open DecoderLookup (record diagramTest recordDepth entryDepth orderedDepth numberDepth atomTest)
open HistoryAgreement.Graph (Ground)
open Row.Unary.Lookup (entryI openEntry member)
open Search.Reflection.Operation.Forward.Joint (insertAt)
open private Line.rename_or from Hub.ClassCost
open private Line.rename_and Line.rename_comp Line.rename_number Line.rename_ex
  from Hub.ClassCost
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {U D T r i j s t X v w : Fin n} {p : HF.Formula n}
open Row.Rejection.Trail (Fits done)
open Row.Unary.Lookup (newest)
open HistoryAgreement.Graph (within)

private theorem mark (o : Pf Γ (ordered i s w) 24)
    (a : Pf Γ (record i s U T r) 128) :
    Pf Γ (Strong.test diagramTest (keys U T r) w) 176 := by
  rw [shape]
  have sz : depth (marked U T r w) ≤ 2^245 := by
    simp only [marked,depth_ex,depth_and,orderedDepth,recordDepth]
    decide
  refine Fits.some (a:=ex (andF (ordered 1 0 w.succ.succ)
    (record 1 0 U.succ.succ T.succ.succ r.succ.succ))) i ?_ sz
  rw [Line.rename_ex,Line.rename_and,Order.renameOrdered,recordMap]
  refine Fits.some s ?_
  rw [Line.rename_and,Order.renameOrdered,recordMap]
  exact (done o).and (done a)

theorem writeDiagram
    (l : Pf Γ (Strong.law diagramTest X D (keys U T r)) 0)
    (o : Pf Γ (ordered i s w) 24) (mw : Pf Γ (.mem w X) 48)
    (a : Pf Γ (record i s U T r) 128) :
    Pf Γ (entry D i s) 237 := by
  let σ := keys U T r
  have b := Strong.rowSize diagramDepth X.succ D.succ (Fin.succ ∘ keys U T r) 0
  have u := (l.allE w).enlarge (max_le le_rfl (fit (by rw [depth]; omega))) le_rfl
  rw [Strong.renameRow] at u
  change Pf _ (Strong.row diagramTest X D (keys U T r) w) 2 at u
  have law := u.right (fit ((Strong.rowSize diagramDepth X D σ w).trans (by decide)))
  have data := mw.andI (mark o a)
    (fit ((Strong.partSize diagramDepth X σ w).trans (by decide)))
  exact entryI o (ap law data)

theorem headerWrite (G : Ground Γ U)
    (l : Pf Γ (Strong.law diagramTest X D (keys U T r)) 0)
    (o : Pf Γ (ordered U r w) 0) (j : Pf Γ (insertAt U w X) 0) :
    Pf Γ (entry D U r) 237 := by
  have e := Order.AtRank.refl (k:=K) (by decide) G.site.eq w
  have a : Pf Γ (orF (.mem w U) (.eq w w)) 4 :=
    Fits.right _ (done e) (of_decide_eq_true rfl)
  have m := ap ((member j w).right (of_decide_eq_true rfl)) a
  refine writeDiagram l (pad o (by decide)) (pad m (by decide)) ?_
  have b := Order.AtRank.refl (k:=K) (by decide) G.site.eq U
  have c := Order.AtRank.refl (k:=K) (by decide) G.site.eq r
  have k : depth (record U r U T r) ≤ 2^245 := by rw [recordDepth]; decide
  exact pad (Fits.left _ ((done b).and (done c)) k) (by decide)

theorem atomWrite (G : Ground Γ U)
    (l : Pf Γ (Strong.law diagramTest X D (keys U T r)) 0)
    (j : Pf Γ (insertAt U w X) 0) (ni : Pf Γ (number i) 0) (ms : Pf Γ (.mem s U) 0)
    (a : Pf Γ (rename (three s i T) atomTest) 0) :
    Pf Γ (entry D i s) 568 := by
  have k : depth (record i s U T r) ≤ 2^245 := by rw [recordDepth]; decide
  have b : Pf Γ (record i s U T r) 50 :=
    Fits.right _ ((done ni).and ((done ms).and (done a))) k
  have z := HistoryAgreement.Graph.close G.closed (pad ni (by decide)) (pad ms (by decide))
  let H := andF (.mem 0 U.succ) (ordered i.succ s.succ 0)
  let Θ := H :: Γ.map (rename Fin.succ)
  have u : Pf Θ H 0 := get List.mem_cons_self
  have e := Strong.bind Γ H
  have c : Pf Θ (orF (.mem 0 U.succ) (.eq 0 w.succ)) 37 :=
    Fits.left _ (done (u.left (of_decide_eq_true rfl))) (of_decide_eq_true rfl)
  have ins : Pf Θ (insertAt U.succ w.succ X.succ) 0 := carry e j
  have y := ap ((member ins 0).right (of_decide_eq_true rfl)) c
  have d := carry e b
  rw [recordMap] at d
  refine z.exE (p:=H) (q:=entry D i s) (e:=237) ?_
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  rw [Order.renameEntry]
  exact writeDiagram (w:=0) (diagramMap e l) (u.right (of_decide_eq_true rfl))
    (pad y (by decide)) (pad d (by decide))

end Q5Bounds.Frontend.SetProof.Prepared.Construct
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteBuildWrite
