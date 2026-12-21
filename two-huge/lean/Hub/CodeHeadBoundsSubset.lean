import Hub.CodeSiteRankPairReverse
import Hub.CodeInitialExclusionLocal
import Hub.CodeHeadSpace
import Hub.CodeSiteSelectorStageAssignment
import Hub.ForcingCheckLowRules

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsSubset
section


/-! # The forced subset bound for arbitrary histories

At a possible denial of membership, inspect just the one entry in
question. A refinement gives the two ground coordinates and a proof
that this entry belongs to the checked bound, refuting the denial.
Regularity gives membership at the original condition of the entry.
The ground bound is independent of the requested history.
-/
set_option pp.maxSteps 2500
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing.Normal
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three two)
open GraphKit (depth)
open Force (Pf K Site get pad carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt)
open Order.Compose (sub)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Decide (carryCheck notMem carryNotMem denyMem)
open Decide.Graph (carryPair)
open Foundation (carryMem)
open Dependent (History)
open Q5Bounds.Theory (ordinalFormula)
open Q5Bounds.Choice (seqFormula)
open private lower from Hub.CodeSiteBuildRows
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {p q z s i j J Y I X B V H L : Fin n}

namespace Bounds
private theorem impossible (h : Bounds Γ w I X B V H L)
    (E : Order.EqEnv Γ) (O : Force.Preorder Γ w) (A : Foundation.Data Γ w)
    (pair : Order.pairLaw n ∈ Γ) (zero : Pf Γ (ex (empty 0)) 512)
    (uniq : Decide.CheckUnique.Small Γ)
    (no : Pf Γ (notMem w p z V) 512) : AtCoordinates Γ w p I X z (2^248+1393) := by
  intro m Δ f k q i x a b u v vq qp hi hx ca cb ua vb name
  have yes := (h.map k).pairMem (A.map k) (E.map k) (O.map k)
    (carryPair k pair) (carry k zero) (uniq.map k) vq hi hx ca cb ua vb name
  exact denyMem vq qp (carryNotMem k no) yes

private theorem toMember {σ : Fin 3 → Fin n}
    (h : Pf Γ (tr p w.carrier w.order σ (.mem 0 1)) d) :
    Pf Γ (memAt w p (σ 0) (σ 1)) d := h

private theorem fromMember {σ : Fin 3 → Fin n}
    (h : Pf Γ (memAt w p (σ 0) (σ 2)) d) :
    Pf Γ (tr p w.carrier w.order σ (.mem 0 2)) d := h

private theorem memSize : depth (memAt w p j J) ≤ 100 :=
  (Source.Forcing.Realize.Critical.forceDepth (.mem (0:Fin 2) 1)
    p w.carrier w.order (two j J)).trans (by decide)

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate eqAt memAt checkAt

private theorem noDenial (h : Bounds Γ w I X B V H L)
    (E : Order.EqEnv Γ) (O : Force.Preorder Γ w) (A : Foundation.Data Γ w)
    (pair : Order.pairLaw n ∈ Γ) (zero : Pf Γ (ex (empty 0)) 512)
    (uniq : Decide.CheckUnique.Small Γ) (vp : Pf Γ (Force.valid w p) 512)
    (ord : Pf Γ (ordinalFormula I) 24)
    (cj : Pf Γ (checkAt J I) 512) (cy : Pf Γ (checkAt Y X) 512)
    (hj : Pf Γ (memAt w p j J) (2^245+1428))
    (hist : Pf Γ (History w p j Y s) (2^245+1428))
    (hz : Pf Γ (memAt w p z s) (2^245)) (no : Pf Γ (notMem w p z V) 512) :
    Pf Γ .bot (2^248+2^245+6000) := by
  let Θ := History w p j Y s :: memAt w p j J :: Γ
  have inc : ∀ a ∈ Γ, a ∈ Θ := fun _ t => .tail _ (.tail _ t)
  have k : Force.extend id Γ Θ := Atoms.EqLogic.keep inc
  have bad : AtCoordinates Θ w p I X z (2^248+1393) :=
    (h.map k).impossible (E.map k) (O.map k) (A.map k)
      (carryPair k pair) (zero.weaken inc) (uniq.map k) (no.weaken inc)
  have done := readCoordinates (w:=w) (j:=j) (E.map k) (A.map k) (O.map k) (vp.weaken inc)
    (ord.weaken inc) (cj.weaken inc) (cy.weaken inc)
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self) (hz.weaken inc) bad
  -- Histories may occur repeatedly. Ordinary cuts share the hypotheses
  -- and pay the maximum of the branch heights at each use.
  apply (hj.cut ((Order.extra _ hist).cut done)).enlarge _ (by decide)
  have dm : depth (memAt w p j J) ≤ 100 := memSize
  have ds : depth (History w p j Y s) ≤ 640 :=
    (Source.Forcing.Realize.Critical.forceDepth (seqFormula (0:Fin 3) 1 2)
      p w.carrier w.order (three s j Y)).trans (by decide +kernel)
  simp only [price,depth,K]
  omega

private theorem intoAt (h : Bounds Γ w I X B V H L)
    (E : Order.EqEnv Γ) (O : Force.Preorder Γ w) (A : Foundation.Data Γ w)
    (pair : Order.pairLaw n ∈ Γ) (zero : Pf Γ (ex (empty 0)) 512)
    (uniq : Decide.CheckUnique.Small Γ) (vp : Pf Γ (Force.valid w p) 512)
    (ord : Pf Γ (ordinalFormula I) 24)
    (cj : Pf Γ (checkAt J I) 512) (cy : Pf Γ (checkAt Y X) 512)
    (hj : Pf Γ (memAt w p j J) (2^245))
    (hist : Pf Γ (History w p j Y s) (2^245))
    (vq : Pf Γ (Force.valid w q) 512) (qp : Pf Γ (edge w q p) 512)
    (hz : Pf Γ (memAt w q z s) 0) :
    Pf Γ (memAt w q z V) (2^248+2^245+6016) := by
  unfold memAt
  refine pad (Decide.regular (d:=2^248+2^245+6000) (σ:=two z V)
    A vq (.mem 0 1) (by decide) ?_) (by decide)
  intro m Δ f k r vr rq no
  rw [SetArithmetic.two_map] at no
  have B := A.map k
  have v := carryValid k vp
  have u := carryValid k vq
  have rp := chainJoin (O.map k) v u vr rq (carryEdge k qp)
  have len := lower B v vr rp (carryMem k hj)
  have seq := carryAt (σ:=three s j Y) (a:=seqFormula (0:Fin 3) 1 2) k hist
  rw [SetArithmetic.three_map] at seq
  have seq' := descend (a:=seqFormula (0:Fin 3) 1 2) (O.map k) .arrow (by decide +kernel)
    v vr (pad rp (by decide)) seq
  have hz' := lower B u vr rq (carryMem k hz)
  have ord' := carry k ord
  rw [Order.Compose.renOrd] at ord'
  exact (h.map k).noDenial (E.map k) (O.map k) B (carryPair k pair)
    (carry k zero) (uniq.map k) vr ord' (carryCheck k cj) (carryCheck k cy)
    (pad len (by decide)) (pad seq' (by decide +kernel)) (pad hz' (by decide)) no

/-- The universal ranges over arbitrary names for entries, including names
created after the ground bound. -/
theorem historySubsetTight (h : Bounds Γ w I X B V H L)
    (E : Order.EqEnv Γ) (O : Force.Preorder Γ w) (A : Foundation.Data Γ w)
    (pair : Order.pairLaw n ∈ Γ) (zero : Pf Γ (ex (empty 0)) 512)
    (uniq : Decide.CheckUnique.Small Γ) (vp : Pf Γ (Force.valid w p) 512)
    (ord : Pf Γ (ordinalFormula I) 24)
    (cj : Pf Γ (checkAt J I) 512) (cy : Pf Γ (checkAt Y X) 512)
    (hj : Pf Γ (memAt w p j J) (2^245))
    (hist : Pf Γ (History w p j Y s) (2^245)) :
    Pf Γ (tr p w.carrier w.order (two s V) (sub 0 1)) (2^248+2^245+7000) := by
  unfold sub
  refine pad (d:=2^248+2^245+6016+10+4) ?_ (by decide)
  apply introEvery (by decide +kernel)
  intro m Δ f k z
  apply introAt _ (by decide +kernel)
  intro l Θ g t q vq qp hit
  have kt := comp k t
  have ord' := carry kt ord
  rw [Order.Compose.renOrd] at ord'
  have seq := carryAt (σ:=three s j Y) (a:=seqFormula (0:Fin 3) 1 2) kt hist
  rw [SetArithmetic.three_map] at seq
  have hz := toMember (w:=w.map (g ∘ f)) hit
  have m := (h.map kt).intoAt (E.map kt) (O.map kt) (A.map kt) (carryPair kt pair)
    (carry kt zero) (uniq.map kt) (carryValid kt vp) ord' (carryCheck kt cj) (carryCheck kt cy)
    (carryMem kt hj) seq (pad vq (by decide)) (pad qp (by decide)) hz
  exact fromMember (w:=w.map (g ∘ f)) (σ:=g ∘ Fin.cases z (f ∘ two s V)) m

theorem historySubset (h : Bounds Γ w I X B V H L)
    (E : Order.EqEnv Γ) (O : Force.Preorder Γ w) (A : Foundation.Data Γ w)
    (pair : Order.pairLaw n ∈ Γ) (zero : Pf Γ (ex (empty 0)) 512)
    (uniq : Decide.CheckUnique.Small Γ) (vp : Pf Γ (Force.valid w p) 512)
    (ord : Pf Γ (ordinalFormula I) 24)
    (cj : Pf Γ (checkAt J I) 512) (cy : Pf Γ (checkAt Y X) 512)
    (hj : Pf Γ (memAt w p j J) (2^245))
    (hist : Pf Γ (History w p j Y s) (2^245)) :
    Pf Γ (tr p w.carrier w.order (two s V) (sub 0 1)) (2^249) := by
  exact pad (h.historySubsetTight E O A pair zero uniq vp ord cj cy hj hist) (by decide)

/-- The normal form, membership in its ground bound, and forced equality
are obtained at once, with the input head unchanged. -/
theorem normalizeHistoryTight (h : Bounds Γ w I X B V H L)
    {rules : List GroundRules.Rule} (ready : GroundRules.Ready Γ rules)
    (paid : rows.rule ∈ rules)
    (E : Order.EqEnv Γ) (O : Force.Preorder Γ w) (A : Foundation.Data Γ w)
    (pair : Order.pairLaw n ∈ Γ) (zero : Pf Γ (ex (empty 0)) 512)
    (uniq : Decide.CheckUnique.Small Γ) (vp : Pf Γ (Force.valid w p) 512)
    (ord : Pf Γ (ordinalFormula I) 24)
    (cj : Pf Γ (checkAt J I) 512) (cy : Pf Γ (checkAt Y X) 512)
    (hj : Pf Γ (memAt w p j J) (2^245))
    (hist : Pf Γ (History w p j Y s) (2^245))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ z, Sheet Δ (w.map f) (f p) (f s) (f V) (f H) z →
        Pf Δ (.mem z (f L)) 513 →
        Pf Δ (eqAt (w.map f) (f p) (f s) z) (2^248+2^245+7027) →
        Pf Δ .bot e) : Pf Γ .bot (e+96) :=
  h.normalize ready paid E O A pair vp
    (h.historySubsetTight E O A pair zero uniq vp ord cj cy hj hist) go

theorem normalizeHistory (h : Bounds Γ w I X B V H L)
    {rules : List GroundRules.Rule} (ready : GroundRules.Ready Γ rules)
    (paid : rows.rule ∈ rules)
    (E : Order.EqEnv Γ) (O : Force.Preorder Γ w) (A : Foundation.Data Γ w)
    (pair : Order.pairLaw n ∈ Γ) (zero : Pf Γ (ex (empty 0)) 512)
    (uniq : Decide.CheckUnique.Small Γ) (vp : Pf Γ (Force.valid w p) 512)
    (ord : Pf Γ (ordinalFormula I) 24)
    (cj : Pf Γ (checkAt J I) 512) (cy : Pf Γ (checkAt Y X) 512)
    (hj : Pf Γ (memAt w p j J) (2^245))
    (hist : Pf Γ (History w p j Y s) (2^245))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ z, Sheet Δ (w.map f) (f p) (f s) (f V) (f H) z →
        Pf Δ (.mem z (f L)) 513 →
        Pf Δ (eqAt (w.map f) (f p) (f s) z) (2^249+27) →
        Pf Δ .bot e) : Pf Γ .bot (e+96) :=
  h.normalize ready paid E O A pair vp
    (h.historySubset E O A pair zero uniq vp ord cj cy hj hist) go

end Bounds
end Q5Bounds.Frontend.SetProof.HeadForcing.Normal
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsSubset

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsCloseProposal
section



/-! # The unbounded existential used before assembling the transition table

The placeholder for the eventual ordered pair is ignored by the move
formula, so the local choice argument uses only the actual history. -/
set_option pp.maxSteps 2500
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Foundation (carryMem)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Theory (ordinalFormula)
open Q5Bounds.Choice (seqFormula)
open Decide (carryCheck)
open Decide.Graph (carryPair)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing.BoundedName (Table)
open private lower from Hub.CodeSiteBuildRows
namespace Dependent.Transition
variable {n m d h e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {p q z s i κ I X Y R B V H L U J T t b y a : Fin n}

private def swapOut (j : Fin 10) : Fin 10 :=
  if j = 0 then 2 else if j = 2 then 0 else j

def proposal : HF.Formula 9 := ex (rename swapOut allowed)

theorem proposalDepth : depth proposal ≤ 140 := by
  rw [proposal,GraphKit.depth_ex,GraphKit.depth_rename]
  decide +kernel

def offer (w : Site n) (p i s κ X U B T t : Fin n) : HF.Formula n :=
  tr p w.carrier w.order (arguments s i s κ X U B T t) proposal

private theorem indexOffer (f : Fin n → Fin m) (y : Fin m) :
    Fin.cases y (f ∘ arguments s i s κ X U B T t) ∘ swapOut =
    Fin.cases (f i) (arguments (f s) y (f s) (f κ) (f X) (f U) (f B) (f T) (f t)) := by
  exact funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))))))))

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

theorem propose (O : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (law : Pf Γ (moveAt w p i s y b κ X U B T t) d) :
    Pf Γ (offer w p i s κ X U B T t) (max d (2^239)+1500) := by
  refine forceEx (φ:=rename swapOut allowed) (σ:=arguments s i s κ X U B T t) (i:=y)
    O vp .arrow proposalDepth ?_
  have eq := indexOffer (s:=s) (i:=i) (κ:=κ) (X:=X) (U:=U) (B:=B) (T:=T) (t:=t) id y
  rw [reindex]
  rw [Function.id_comp] at eq
  rw [eq]
  exact changePair s law

theorem openOffer (O : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (law : Pf Γ (offer w p i s κ X U B T t) d)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q y, Pf Δ (Force.valid (w.map f) q) 0 → Pf Δ (edge (w.map f) q (f p)) 0 →
        Pf Δ (moveAt (w.map f) q (f i) (f s) y (f s) (f κ) (f X)
          (f U) (f B) (f T) (f t)) 0 →
        Pf Δ .bot e) : Pf Γ .bot (max (max d (2^239)) e + 19) := by
  refine openEx (a:=rename swapOut allowed) (σ:=arguments s i s κ X U B T t)
    O vp proposalDepth law ?_
  intro m Δ f j q y vq qp a
  rw [reindex,indexOffer] at a
  exact go j q y vq qp a

/-- Totality of the legal move on actual histories. There is no bound,
chosen representative or relation name in this hypothesis. -/
def LocalMoves (Γ : List (HF.Formula n)) (w : Site n) (p κ X U B T t : Fin n)
    (d : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ i s v, Pf Δ (Force.valid (w.map f) v) 0 → Pf Δ (edge (w.map f) v (f p)) (2^239) →
      Pf Δ (memAt (w.map f) v i (f κ)) (2^245) →
      Pf Δ (History (w.map f) v i (f X) s) (2^245) →
      Pf Δ (offer (w.map f) v i s (f κ) (f X) (f U) (f B) (f T) (f t)) d

theorem LocalMoves.map (u : LocalMoves Γ w p κ X U B T t d) (j : Force.extend f Γ Δ) :
    LocalMoves Δ (w.map f) (f p) (f κ) (f X) (f U) (f B) (f T) (f t) d := by
  intro m Ξ g k
  exact u (comp j k)

end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsCloseProposal

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsCloseCases
section


/-! # Forcing an admissible move in each prefix case

For a good prefix the new step supplies all the positive requirements.
When the prefix test is forced false we can instead use the starting point.
Neither implication requires deciding a forcing assertion in the ground. -/
set_option pp.maxSteps 2500
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Foundation (carryMem)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Theory (ordinalFormula)
open Q5Bounds.Choice (seqFormula)
open Decide (carryCheck)
open Decide.Graph (carryPair)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing.BoundedName (Table)
open private lower from Hub.CodeSiteBuildRows
namespace Dependent.Transition
variable {n m d h e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {p q z s i κ I X Y R B V H L U J T t b y a : Fin n}

namespace Cases
variable {σ : Fin 10 → Fin n}
def admissible : HF.Formula 10 := good 0 1 6 7 8 9
def fresh : HF.Formula 10 := next 0 1 2 6 7 8 9
def left : HF.Formula 10 := admissible.imp fresh
def right : HF.Formula 10 := (admissible.imp .bot).imp (.eq 2 9)
def sequence : HF.Formula 10 := seqFormula 1 0 5

private theorem explode {k : Nat} {σ : Fin k → Fin n} {u : HF.Formula k}
    (p C D : Fin n) (sm : depth u ≤ 140) (no : Pf Γ .bot d) :
    Pf Γ (tr p C D σ u) (d+10) := by
  have up : Pf ((tr p C D σ u).imp .bot :: Γ) .bot d :=
    no.weaken (fun _ h => List.Mem.tail _ h)
  apply up.impI.classical.enlarge _ le_rfl
  have sz : depth (tr p C D σ u) ≤ 86 + 4 * depth u :=
    Source.Forcing.Realize.Critical.forceDepth u p C D σ
  simp only [price,depth,K]
  omega

private theorem assemble (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (sq : Pf Γ (tr p w.carrier w.order σ sequence) d)
    (value : Pf Γ (memAt w p (σ 2) (σ 5)) d)
    (positive : Pf Γ (tr p w.carrier w.order σ left) e)
    (negative : Pf Γ (tr p w.carrier w.order σ right) e) :
    Pf Γ (tr p w.carrier w.order σ allowed) (max (max d e) (2^244) + 4800) := by
  have l := forceBoth (P:=left) (S:=right) A O vp
    (.inl .arrow) .arrow (by decide +kernel) positive negative
  have mem : Pf Γ (tr p w.carrier w.order σ (.mem 2 5)) d := value
  have r := forceBoth (P:=.mem (2:Fin 10) 5) (S:=andF left right) A O vp
    (.inr ⟨2,5,rfl⟩) .arrow (by decide +kernel) mem l
  exact pad (forceBoth (P:=sequence) (S:=andF (.mem 2 5) (andF left right)) A O vp
    (.inl .arrow) .arrow (by decide +kernel) sq r) (by omega)

theorem success (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (sq : Pf Γ (tr p w.carrier w.order σ sequence) d)
    (value : Pf Γ (memAt w p (σ 2) (σ 5)) d)
    (ok : Pf Γ (tr p w.carrier w.order σ admissible) d)
    (step : Pf Γ (tr p w.carrier w.order σ fresh) d) :
    Pf Γ (tr p w.carrier w.order σ allowed) (max d (2^244) + 6400) := by
  refine pad (assemble (e:=max d (2^239)+1600) A O vp sq value ?_ ?_) (by omega)
  · have sm : depth fresh ≤ 140 := by decide +kernel
    refine pad (introAt (σ:=σ) (C:=w.carrier) (D:=w.order) (a:=admissible) (b:=fresh) (d:=max d (2^239)+1590) p
      (by decide +kernel) ?_) le_rfl
    intro m Δ f j q vq qp _
    exact pad (descend (O.map j) .arrow sm (carryValid j vp) (pad vq (by decide))
      (pad qp (by decide)) (carryAt j step)) (by omega)
  · have sm : depth admissible ≤ 140 := by decide +kernel
    refine pad (introAt (σ:=σ) (C:=w.carrier) (D:=w.order) (a:=admissible.imp .bot) (b:=.eq 2 9) (d:=max d (2^239)+1590) p
      (by decide +kernel) ?_) le_rfl
    intro m Δ f j q vq qp no
    have down := descend (a:=admissible) (O.map j) (.every .arrow) sm (carryValid j vp) (pad vq (by decide))
      (pad qp (by decide)) (carryAt j ok)
    have bad := applyAt (a:=admissible) (b:=.bot) (by decide +kernel) no vq
      (ap ((O.map j).refl _) vq) down
    exact pad (explode (σ:=f ∘ σ) (u:=.eq (2:Fin 10) 9) q (f w.carrier) (f w.order) (by decide) bad) (by omega)

theorem fallback (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (sq : Pf Γ (tr p w.carrier w.order σ sequence) d)
    (value : Pf Γ (memAt w p (σ 2) (σ 5)) d)
    (same : σ 2 = σ 9)
    (no : Pf Γ (tr p w.carrier w.order σ (admissible.imp .bot)) d) :
    Pf Γ (tr p w.carrier w.order σ allowed) (max d (2^244) + 6400) := by
  refine pad (assemble (e:=max d (2^244)+1600) A O vp sq value ?_ ?_) (by omega)
  · refine pad (introAt (σ:=σ) (C:=w.carrier) (D:=w.order) (a:=admissible) (b:=fresh) (d:=max d (2^244)+1590) p
      (by decide +kernel) ?_) le_rfl
    intro m Δ f j q vq qp ok
    have bad := applyAt (a:=admissible) (b:=.bot) (by decide +kernel) (carryAt j no) vq qp ok
    exact pad (explode (σ:=f ∘ σ) (u:=fresh) q (f w.carrier) (f w.order) (by decide +kernel) bad) (by omega)
  · refine pad (introAt (σ:=σ) (C:=w.carrier) (D:=w.order) (a:=admissible.imp .bot) (b:=.eq 2 9) (d:=max d (2^244)+1590) p
      (by decide +kernel) ?_) le_rfl
    intro m Δ f j q vq qp no
    have r : Pf Δ (eqAt (w.map f) q (f (σ 2)) (f (σ 9))) (Force.T+1) := by
      rw [same]
      exact pad (ap ((A.map j).here.refl q _) vq) (by decide)
    exact pad r (by unfold Force.T; omega)
end Cases

end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsCloseCases

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsClosePoint
section


/-! # Public prefix and step tests without spare slots -/
set_option pp.maxSteps 2500
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Foundation (carryMem)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Theory (ordinalFormula)
open Q5Bounds.Choice (seqFormula)
open Decide (carryCheck)
open Decide.Graph (carryPair)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing.BoundedName (Table)
open private lower from Hub.CodeSiteBuildRows
namespace Dependent.Transition
variable {n m d h e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {p q z s i κ I X Y R B V H L U J T t b y a : Fin n}

def prefixArgs (i s U B T t : Fin n) : Fin 6 → Fin n :=
  Fin.cases i (Fin.cases s (Fin.cases U (three B T t)))

def validPrefix : HF.Formula 6 := good 0 1 2 3 4 5
def validStep : HF.Formula 7 := next 1 2 0 3 4 5 6

abbrev GoodAt (w : Site n) (p i s U B T t : Fin n) :=
  tr p w.carrier w.order (prefixArgs i s U B T t) validPrefix

abbrev StepAt (w : Site n) (p i s y U B T t : Fin n) :=
  tr p w.carrier w.order (Fin.cases y (prefixArgs i s U B T t)) validStep

theorem prefixMap (f : Fin n → Fin m) (i s U B T t : Fin n) :
    f ∘ prefixArgs i s U B T t = prefixArgs (f i) (f s) (f U) (f B) (f T) (f t) :=
  funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))))

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate
namespace Cases

private theorem seqMap (σ : Fin 10 → Fin n) :
    tr p w.carrier w.order σ sequence = History w p (σ 0) (σ 5) (σ 1) := by
  rw [show sequence = rename (three 1 0 5) (seqFormula 0 1 2) by rfl,
    reindex,SetArithmetic.three_map]

private theorem preMap (σ : Fin 10 → Fin n) :
    tr p w.carrier w.order σ admissible =
      GoodAt w p (σ 0) (σ 1) (σ 6) (σ 7) (σ 8) (σ 9) := by
  rw [show admissible = rename (prefixArgs 0 1 6 7 8 9) validPrefix by rfl,
    reindex,prefixMap]

private theorem notMap (σ : Fin 10 → Fin n) :
    tr p w.carrier w.order σ (admissible.imp .bot) =
      tr p w.carrier w.order (prefixArgs (σ 0) (σ 1) (σ 6) (σ 7) (σ 8) (σ 9))
        (validPrefix.imp .bot) := by
  rw [show admissible.imp .bot =
    rename (prefixArgs 0 1 6 7 8 9) (validPrefix.imp .bot) by rfl,reindex,prefixMap]

private theorem stepMap (σ : Fin 10 → Fin n) :
    tr p w.carrier w.order σ fresh =
      StepAt w p (σ 0) (σ 1) (σ 2) (σ 6) (σ 7) (σ 8) (σ 9) := by
  rw [show fresh =
    rename (Fin.cases 2 (prefixArgs 0 1 6 7 8 9)) validStep by rfl,reindex]
  have h : σ ∘ Fin.cases 2 (prefixArgs 0 1 6 7 8 9) =
      Fin.cases (σ 2) (σ ∘ prefixArgs 0 1 6 7 8 9) := funext (Fin.cases rfl (fun _ => rfl))
  rw [h,prefixMap]

end Cases

theorem offerSuccess (κ : Fin n) (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (hist : Pf Γ (History w p i X s) d) (mem : Pf Γ (memAt w p y X) d)
    (pre : Pf Γ (GoodAt w p i s U B T t) d) (step : Pf Γ (StepAt w p i s y U B T t) d) :
    Pf Γ (offer w p i s κ X U B T t) (max d (2^244)+7900) := by
  let σ : Fin 10 → Fin n := Fin.cases i (arguments s y s κ X U B T t)
  have a : Pf Γ (tr p w.carrier w.order σ Cases.sequence) d := by
    rw [Cases.seqMap (w:=w)]; exact hist
  have b : Pf Γ (tr p w.carrier w.order σ Cases.admissible) d := by
    rw [Cases.preMap (w:=w)]; exact pre
  have c : Pf Γ (tr p w.carrier w.order σ Cases.fresh) d := by
    rw [Cases.stepMap (w:=w)]; exact step
  have v : Pf Γ (memAt w p (σ 2) (σ 5)) d := mem
  have u := Cases.success A O vp a v b c
  exact pad (propose (i:=i) (s:=s) (y:=y) (b:=s) (κ:=κ) (X:=X)
    (U:=U) (B:=B) (T:=T) (t:=t) O vp u) (by omega)

theorem offerFallback (κ : Fin n) (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (hist : Pf Γ (History w p i X s) d) (mem : Pf Γ (memAt w p t X) d)
    (no : Pf Γ (tr p w.carrier w.order (prefixArgs i s U B T t) (validPrefix.imp .bot)) d) :
    Pf Γ (offer w p i s κ X U B T t) (max d (2^244)+7900) := by
  let σ : Fin 10 → Fin n := Fin.cases i (arguments s t s κ X U B T t)
  have a : Pf Γ (tr p w.carrier w.order σ Cases.sequence) d := by
    rw [Cases.seqMap (w:=w)]; exact hist
  have b : Pf Γ (tr p w.carrier w.order σ (Cases.admissible.imp .bot)) d := by
    rw [Cases.notMap (w:=w)]; exact no
  have v : Pf Γ (memAt w p (σ 2) (σ 5)) d := mem
  have u := Cases.fallback A O vp a v rfl b
  exact pad (propose (i:=i) (s:=s) (y:=t) (b:=s) (κ:=κ) (X:=X)
    (U:=U) (B:=B) (T:=T) (t:=t) O vp u) (by omega)

end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsClosePoint

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsCloseDeny
section


/-! # Persistence for a rejected move and the actual history -/
set_option pp.maxSteps 2500
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Foundation (carryMem)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Theory (ordinalFormula)
open Q5Bounds.Choice (seqFormula)
open Decide (carryCheck)
open Decide.Graph (carryPair)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing.BoundedName (Table)
open private lower from Hub.CodeSiteBuildRows
namespace Dependent.Transition
variable {n m d h e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {p q z s i κ I X Y R B V H L U J T t b y a : Fin n}



def denyAll : HF.Formula 9 := .all ((rename swapOut allowed).imp .bot)
abbrev DenyAt (w : Site n) (p i s κ X U B T t : Fin n) :=
  tr p w.carrier w.order (arguments s i s κ X U B T t) denyAll

theorem argumentsMap (f : Fin n → Fin m) :
    f ∘ arguments s i s κ X U B T t =
    arguments (f s) (f i) (f s) (f κ) (f X) (f U) (f B) (f T) (f t) :=
  funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (fun i => i.elim0))))))))))

theorem lowerDenial (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (vq : Pf Γ (Force.valid w q) 512)
    (qp : Pf Γ (edge w q p) (2^239))
    (no : Pf Γ (DenyAt w p i s κ X U B T t) d) :
    Pf Γ (DenyAt w q i s κ X U B T t) (max d (2^239)+1500) := by
  have sm : depth denyAll ≤ 140 := by
    have v : depth (denyAll.imp .bot) ≤ 140 := proposalDepth
    simp only [depth] at v; omega
  exact pad (descend (a:=denyAll) O (.every .arrow) sm vp vq qp no) (by omega)

theorem carryDenial (j : Force.extend f Γ Δ)
    (no : Pf Γ (DenyAt w p i s κ X U B T t) d) :
    Pf Δ (DenyAt (w.map f) (f p) (f i) (f s) (f κ) (f X) (f U) (f B) (f T) (f t)) d := by
  have u := carryAt j no
  rw [argumentsMap] at u
  exact u

theorem reject (O : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (no : Pf Γ (DenyAt w p i s κ X U B T t) d)
    (yes : Pf Γ (offer w p i s κ X U B T t) e) :
    Pf Γ .bot (max (max d e) (2^239)+5) := by
  have pp : Pf Γ (edge w p p) (2^239) := pad (ap (O.refl p) vp) (by decide)
  exact pad (applyAt (a:=denyAll) (b:=.bot) proposalDepth yes vp pp no) (by omega)

theorem refineHistory (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (vq : Pf Γ (Force.valid w q) 512)
    (qp : Pf Γ (edge w q p) (2^239))
    (hist : Pf Γ (History w p i X s) d) :
    Pf Γ (History w q i X s) (max d (2^239)+1500) := by
  have sm : depth (seqFormula (0:Fin 3) 1 2) ≤ 140 := by decide +kernel
  exact pad (descend (a:=seqFormula (0:Fin 3) 1 2) O .arrow sm vp vq qp hist) (by omega)

theorem carryHistory (j : Force.extend f Γ Δ)
    (hist : Pf Γ (History w p i X s) d) :
    Pf Δ (History (w.map f) (f p) (f i) (f X) (f s)) d := by
  have r := carryAt (a:=seqFormula (0:Fin 3) 1 2) (σ:=three s i X) j hist
  rw [SetArithmetic.three_map] at r
  exact r

theorem refinePrefix (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (vq : Pf Γ (Force.valid w q) 512)
    (qp : Pf Γ (edge w q p) (2^239))
    (yes : Pf Γ (GoodAt w p i s U B T t) d) :
    Pf Γ (GoodAt w q i s U B T t) (max d (2^239)+1500) := by
  have sm : depth validPrefix ≤ 140 := by decide +kernel
  exact pad (descend (a:=validPrefix) O (.every .arrow) sm vp vq qp yes) (by omega)

theorem carryPrefix (j : Force.extend f Γ Δ)
    (yes : Pf Γ (GoodAt w p i s U B T t) d) :
    Pf Δ (GoodAt (w.map f) (f p) (f i) (f s) (f U) (f B) (f T) (f t)) d := by
  have r := carryAt (a:=validPrefix) (σ:=prefixArgs i s U B T t) j yes
  rw [prefixMap] at r
  exact r

end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsCloseDeny

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsCloseValue
section



/-! # Finding a live representative of an allowed value

A proposed move carries its own proof that the output is in the value
set. Read that conjunct, then choose a live child and transfer the
whole move to it in the same refinement. -/
set_option pp.maxSteps 2500
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (active eqAt memAt carryEq carryActive)
open Foundation (carryMem)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Theory (ordinalFormula)
open Q5Bounds.Choice (seqFormula)
open Decide (carryCheck)
open Decide.Graph (carryPair)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing.BoundedName (Table)
open private lower from Hub.CodeSiteBuildRows
namespace Dependent.Transition
variable {n m d h e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {p q z s i κ I X Y R B V H L U J T t b y a : Fin n}

private def conditions : HF.Formula 10 :=
  let g := good (0:Fin 10) 1 6 7 8 9
  andF (g.imp (next 0 1 2 6 7 8 9)) ((g.imp .bot).imp (.eq 2 9))

private theorem contradictValue {σ : Fin 10 → Fin n}
    (A : Foundation.Data Γ w) (O : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (no : Pf Γ (Decide.notMem w p (σ 2) (σ 5)) 512)
    (law : Pf Γ (tr p w.carrier w.order σ allowed) d) :
    Pf Γ .bot (max d (2^245)+50) := by
  refine pad (Normal.takeRight (σ:=σ) (a:=seqFormula (1:Fin 10) 0 5)
    (b:=andF (.mem 2 5) conditions) (e:=2^245+25)
    O vp (by decide +kernel) law ?_) (by omega)
  intro m Δ f u r vr rp rest
  have v := pad vr (by decide : 0 ≤ 512)
  refine pad (Normal.takeMember (σ:=f ∘ σ) (j:=2) (u:=5) (b:=conditions) (e:=2^245)
    (A.map u) (O.map u) v (by decide +kernel) rest ?_) (by decide)
  intro k Ξ g l q vq qr hit _
  have j := comp u l
  have vq' := pad vq (by decide : 0 ≤ 512)
  have vr' := carryValid l v
  have rp' := carry l rp
  have qp := chainJoin (p:=g (f p)) (q:=g r) (u:=q) (O.map j) (carryValid j vp) vr' vq' qr rp'
  have lifted := Decide.carryNotMem j no
  exact pad (Decide.denyMem vq' qp lifted hit) (by decide)

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

private theorem decNo {x : Fin n} (σ : Fin 10 → Fin n) (e₁ : σ 2 = x) (e₂ : σ 5 = X)
    (no : Pf Γ (Decide.notMem w p x X) 512) : Pf Γ (Decide.notMem w p (σ 2) (σ 5)) 512 := by
  rw [e₁,e₂]; exact no

theorem moveMember (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (law : Pf Γ (moveAt w p i s y b κ X U B T t) d) :
    Pf Γ (memAt w p y X) (max d (2^245)+2000) := by
  have small : depth allowed ≤ 140 := by decide +kernel
  unfold memAt
  refine pad (Decide.regular (d:=max d (2^245)+1600) (σ:=two y X)
    A vp (.mem 0 1) (by decide) ?_) (by unfold Force.T; omega)
  intro m Δ f j q vq qp no
  rw [SetArithmetic.two_map] at no
  change Pf Δ (Decide.notMem (w.map f) q (f y) (f X)) 512 at no
  have r := descend (σ:=Fin.cases (f i) (arguments (f s) (f y) (f b) (f κ) (f X) (f U) (f B) (f T) (f t))) (a:=allowed) (O.map j) .arrow small (carryValid j vp) vq
    (pad qp (by decide)) (carryMove j law)
  have smallR : max d (2^239) + 10 * depth allowed + 28 ≤ max d (2^245)+1500 := by omega
  have z := decNo (x:=f y) (X:=f X) (Fin.cases (f i) (arguments (f s) (f y) (f b) (f κ) (f X) (f U) (f B) (f T) (f t))) rfl rfl no
  have u := contradictValue (A.map j) (O.map j) vq z (pad r smallR)
  exact pad u (by omega)

private theorem changed (A : Foundation.Data Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (same : Pf Γ (eqAt w p y z) 512) (law : Pf Γ (moveAt w p i s y b κ X U B T t) d) :
    Pf Γ (moveAt w p i s z b κ X U B T t) (max d (2^245)+1) := by
  have refl (x : Fin n) : Pf Γ (eqAt w p x x) (Force.T+1) :=
    pad (ap (A.here.refl p x) vp) (by unfold Force.T; omega)
  have a : EqualAt Γ w p (arguments s y b κ X U B T t) (arguments s z b κ X U B T t)
      (Force.T+1) :=
    ⟨Fin.cases (refl s) (Fin.cases (pad same (by decide))
        (fun j => refl (arguments s y b κ X U B T t j.succ.succ))),
      Fin.cases (refl s) (Fin.cases (pad (A.symmetry vp same) (by decide))
        (fun j => refl (arguments s y b κ X U B T t j.succ.succ)))⟩
  have small : depth allowed ≤ 140 := by decide +kernel
  exact pad (ap ((a.fresh A vp i le_rfl).transfer A vp le_rfl small) law)
    (by unfold Force.T; omega)

/-- Only the proposed move and validity of the current condition are required.
The active child supplied to the callback is the very output of its legal move. -/
theorem withActive (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (law : Pf Γ (moveAt w p i s y b κ X U B T t) d)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q z, Pf Δ (Force.valid (w.map f) q) 512 → Pf Δ (edge (w.map f) q (f p)) 512 →
        Pf Δ (Atoms.EqLogic.active (w.map f) q z (f X)) 512 →
        Pf Δ (moveAt (w.map f) q (f i) (f s) z (f b) (f κ) (f X)
          (f U) (f B) (f T) (f t)) (max d (2^245)+1500) →
        Pf Δ .bot e) : Pf Γ .bot (max (max d (2^245)+2000) e + 160) := by
  have pp : Pf Γ (edge w p p) (2^239) := pad (ap (O.refl p) vp) (by decide)
  refine pad (Foundation.witness (k:=e) (e:=2^239) (moveMember A O vp law) (pad vp (by decide)) pp ?_)
    (by omega)
  intro m Δ f j q z vq qp act eq
  have small : depth allowed ≤ 140 := by decide +kernel
  have r := descend (σ:=Fin.cases (f i) (arguments (f s) (f y) (f b) (f κ) (f X) (f U) (f B) (f T) (f t))) (a:=allowed) (O.map j) .arrow small (carryValid j vp) vq
    (pad qp (by decide)) (carryMove j law)
  have smallR : max d (2^239) + 10 * depth allowed + 28 ≤ max d (2^245)+1490 := by omega
  have u := changed (i:=f i) (s:=f s) (b:=f b) (κ:=f κ) (X:=f X) (U:=f U) (B:=f B) (T:=f T) (t:=f t) (A.map j) vq eq (pad r smallR)
  exact go j q z vq qp act (pad u (by omega))

end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsCloseValue

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsClose
section



/-! # Closing the transition table under arbitrary histories

The chosen representative lies in the precomputed ground bound. Only
the construction of the row needs the representative. The move and the
returned relation entry both use the caller's actual history. -/
set_option pp.maxSteps 2500
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Foundation (carryMem)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Theory (ordinalFormula)
open Q5Bounds.Choice (seqFormula)
open Decide (carryCheck)
open Decide.Graph (carryPair)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing.BoundedName (Table)
open private lower from Hub.CodeSiteBuildRows
namespace Dependent.Transition
variable {n m d h e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {p q z s i κ I X Y R B V H L U J T t b y a : Fin n}

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

/-- Reserve for a normalized history, its two transports and the
call to the supplied rule. This is strictly below 2^248 + 2^246. -/
abbrev historyCost := 2^248 + 2^245 + 2^244 + 65536

private theorem Ground.respondAt {cost kk : Nat}
    (size : 2^248 + 24000 ≤ cost) (room : kk + 2^244 + 24000 ≤ cost) (u : Ground Γ w L X J)
    (table : Table Γ test (params w κ X U B T t) J R)
    (A : Foundation.Data Γ w) (O : Force.Preorder Γ w) (E : Order.EqEnv Γ)
    (pair : Order.pairLaw n ∈ Γ) (vp : Pf Γ (Force.valid w p) 512)
    (mem : Pf Γ (.mem a L) 513) (eq : Pf Γ (eqAt w p s a) kk)
    (idx : Pf Γ (memAt w p i κ) (2^245))
    (law : Pf Γ (offer w p i s κ X U B T t) d)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q z, Pf Δ (Force.valid (w.map f) q) 512 → Pf Δ (edge (w.map f) q (f p)) (2^239) →
        Pf Δ (memAt (w.map f) q z (f X)) cost →
        Pf Δ (Link (w.map f) q (f R) (f s) z) cost →
        Pf Δ .bot e) : Pf Γ .bot (max (max d e) cost + 200) := by
  refine pad (openOffer (e:=max e cost+160) O vp law ?_) (by omega)
  intro m Δ f j q y vq qp mv
  have v := pad vq (by decide : 0 ≤ 512)
  refine pad (withActive (e:=e) (A.map j) (O.map j) v mv ?_) (by omega)
  intro l Ξ g k r z vr rq act changedMove
  have jk := comp j k
  have vg := carryValid jk vp
  have qg := carryValid k v
  have qpg := carryEdge k qp
  have rp := chainJoin (O.map jk) vg qg vr rq qpg
  have ag := A.map jk
  have idx' := lower ag vg vr rp (carryMem jk idx)
  have eq' := ag.lowerEq vg vr rp (carryEq jk eq)
  have link := (u.map jk).transport (mapTable table jk) ag (O.map jk) (E.map jk)
    (carryPair jk pair) vr (carry jk mem) act idx' changedMove eq'
  refine go jk r z vr (pad rp (by decide))
    (pad (Decide.childMember ag vr act) (le_trans (by decide) size)) (pad link ?_)
  let cap := max (2^248) (kk + 2^244 + 10)
  have final : cap + 20000 ≤ cost := by
    unfold cap
    rcases le_total (2^248) (kk + 2^244 + 10) with a|a
    · rw [max_eq_right a]
      rw [Nat.add_assoc]
      exact le_trans (Nat.add_le_add_left (by decide) _) room
    · rw [max_eq_left a]
      exact le_trans (by decide) size
  refine le_trans (Nat.add_le_add_right ?_ 20000) final
  have base : 2^248 ≤ cap := le_max_left _ _
  refine max_le (le_trans (by decide) base) (max_le (le_trans (by decide) base)
    (max_le ?_ base))
  let j₀ := max (max 512 0) (2^238) + 6
  have small : j₀ ≤ Force.T := by decide
  rcases le_total kk Force.T with a|a
  · have lo : max j₀ kk ≤ Force.T := max_le small a
    rw [max_eq_left lo]
    exact le_trans (by decide) base
  · rw [max_eq_right (le_trans small a),max_eq_right a]
    rw [Nat.add_assoc kk, Nat.add_assoc kk, Nat.add_comm 4]
    have small' : Force.T + 4 + 1 ≤ 2^244 + 10 := by decide
    unfold cap
    rw [Nat.add_assoc kk (2^244) 10]
    exact le_trans (Nat.add_le_add_left small' kk) (le_max_right _ _)

theorem Ground.respond (u : Ground Γ w L X J)
    (table : Table Γ test (params w κ X U B T t) J R)
    (A : Foundation.Data Γ w) (O : Force.Preorder Γ w) (E : Order.EqEnv Γ)
    (pair : Order.pairLaw n ∈ Γ) (vp : Pf Γ (Force.valid w p) 512)
    (mem : Pf Γ (.mem a L) 513) (eq : Pf Γ (eqAt w p s a) (2^249+27))
    (idx : Pf Γ (memAt w p i κ) (2^245))
    (law : Pf Γ (offer w p i s κ X U B T t) d)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q z, Pf Δ (Force.valid (w.map f) q) 512 → Pf Δ (edge (w.map f) q (f p)) (2^239) →
        Pf Δ (memAt (w.map f) q z (f X)) (2^250) →
        Pf Δ (Link (w.map f) q (f R) (f s) z) (2^250) →
        Pf Δ .bot e) : Pf Γ .bot (max (max d e) (2^250) + 200) := by
  exact u.respondAt (by decide) (by decide) table A O E pair vp mem eq idx law go

theorem Ground.stepsAt {cost : Nat} (room : historyCost ≤ cost) {Z : Fin n} (u : Ground Γ w L Y J)
    (table : Table Γ test (params w κ Y U B T t) J R)
    (h : Normal.Bounds Γ w I X Z V H L)
    {rules : List GroundRules.Rule} (ready : GroundRules.Ready Γ rules)
    (paid : Normal.rows.rule ∈ rules)
    (E : Order.EqEnv Γ) (O : Force.Preorder Γ w) (A : Foundation.Data Γ w)
    (pair : Order.pairLaw n ∈ Γ) (zero : Pf Γ (ex (empty 0)) 512)
    (uniq : Decide.CheckUnique.Small Γ) (vp : Pf Γ (Force.valid w p) 512)
    (ord : Pf Γ (ordinalFormula I) 24)
    (cj : Pf Γ (checkAt κ I) 512) (cy : Pf Γ (checkAt Y X) 512)
    (moves : LocalMoves Γ w p κ Y U B T t d) :
    Steps Γ w p κ Y R (max d cost) := by
  have size : 2^248 + 24000 ≤ cost := le_trans (by decide) room
  apply Steps.ofLocal A O vp
  intro m Δ f j i s v vv vp' idx hist go
  have vv' := pad vv (by decide : 0 ≤ 512)
  have ord' := carry j ord
  rw [Order.Compose.renOrd] at ord'
  refine pad ((h.map j).normalizeHistoryTight (e:=max d cost+3000) (ready.map j) paid
    (E.map j) (O.map j) (A.map j) (carryPair j pair) (carry j zero) (uniq.map j)
    vv' ord' (carryCheck j cj) (carryCheck j cy) idx hist ?_) (by omega)
  intro l Ξ g k z _ mem eq
  have jk := comp j k
  have seq := carryAt (σ:=three s i (f Y)) (a:=seqFormula (0:Fin 3) 1 2) k hist
  rw [SetArithmetic.three_map] at seq
  have hit := carryMem k idx
  have offered := moves jk (g i) (g s) (g v) (carryValid k vv) (carryEdge k vp') hit seq
  have up := u.map jk
  have table' := mapTable table jk
  have valid := carryValid k vv'
  have ans := up.respondAt (s:=g s) (i:=g i) (a:=z) (p:=g v)
    (e:=max (max d cost) (2^245)+2048)
    size (le_trans (by decide) room) table' (A.map jk) (O.map jk) (E.map jk) (carryPair jk pair)
    valid mem eq hit offered
  refine pad (ans ?_) (by omega)
  intro o Θ α b q y vq qv member link
  exact go (comp k b) q y vq qv (pad member (by omega)) (pad link (by omega))

theorem Ground.steps {Z : Fin n} (u : Ground Γ w L Y J)
    (table : Table Γ test (params w κ Y U B T t) J R)
    (h : Normal.Bounds Γ w I X Z V H L)
    {rules : List GroundRules.Rule} (ready : GroundRules.Ready Γ rules)
    (paid : Normal.rows.rule ∈ rules)
    (E : Order.EqEnv Γ) (O : Force.Preorder Γ w) (A : Foundation.Data Γ w)
    (pair : Order.pairLaw n ∈ Γ) (zero : Pf Γ (ex (empty 0)) 512)
    (uniq : Decide.CheckUnique.Small Γ) (vp : Pf Γ (Force.valid w p) 512)
    (ord : Pf Γ (ordinalFormula I) 24)
    (cj : Pf Γ (checkAt κ I) 512) (cy : Pf Γ (checkAt Y X) 512)
    (moves : LocalMoves Γ w p κ Y U B T t d) :
    Steps Γ w p κ Y R (max d (2^250)) := by
  exact u.stepsAt (by decide) table h ready paid E O A pair zero uniq vp ord cj cy moves

end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsClose

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsCloseRun
section


/-! # Running the choice argument from local totality

All ground bounds and the transition table are constructed internally.
The final callback receives the one fixed solution along with its table. -/
set_option pp.maxSteps 2500
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Foundation (carryMem)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Theory (ordinalFormula)
open Q5Bounds.Choice (seqFormula)
open Decide (carryCheck)
open Decide.Graph (carryPair)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing.BoundedName (Table)
open private lower from Hub.CodeSiteBuildRows
namespace Dependent.Transition
variable {n m d h e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {p q z s i κ I X Y R B V H L U J T t b y a : Fin n}

open Atoms.Equation (Unions)
open Hierarchy.FirstHead (powerLaw)
open DecoderArithmetic.Values (closedMap)
open Source.Forcing.Realize (allForceDC)
open Q5Bounds.Choice (dcFormula)

/-- A single condition forcing dependent choice at the required length
suffices. This applies in particular to proper initial segments of a
history in the exclusion argument. -/
theorem LocalMoves.runTight {k : Nat} (moves : LocalMoves Γ w p κ Y U B T t d)
    {rules : List GroundRules.Rule} (ready : GroundRules.Ready Γ rules)
    (paid : Normal.rows.rule ∈ rules) (trPaid : test.rule ∈ rules)
    (E : Order.EqEnv Γ) (O : Force.Preorder Γ w) (A : Foundation.Data Γ w)
    (pair : Order.pairLaw n ∈ Γ) (un : Unions Γ) (pwr : Order.closed n powerLaw ∈ Γ)
    (zero : Pf Γ (ex (empty 0)) 512) (checks : Checks Γ)
    (uniq : Decide.CheckUnique.Small Γ) (vp : Pf Γ (Force.valid w p) 512)
    (ord : Pf Γ (ordinalFormula I) 24)
    (cj : Pf Γ (checkAt κ I) 512) (cy : Pf Γ (checkAt Y X) 512)
    (dc : Pf Γ (dcAt w.carrier w.order p κ) h)
    (first : Pf Γ (memAt w p t Y) e)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q bound R y, Pf Δ (Force.valid (w.map f) q) 0 → Pf Δ (edge (w.map f) q (f p)) 0 →
        Table Δ test (params (w.map f) (f κ) (f Y) (f U) (f B) (f T) (f t)) bound R →
        Pf Δ (Run (w.map f) q (f κ) (f Y) R y) 0 → Pf Δ .bot k) :
    Pf Γ .bot (max (max h e) (max (max d historyCost) k) + 5990) := by
  let l := max (max h e) (max (max d historyCost) k)
  refine pad (Normal.withBounds (d:=l+5380) w I X E pair un pwr checks ?_) (by unfold l historyCost; omega)
  intro m Δ f j Z V H L bounds
  refine pad (withGround (d:=l+4390) (w.map f) L (f Y) (E.map j)
    (carryPair j pair) (un.map j) (closedMap j pwr) (carry j zero) ?_) (by unfold l historyCost; omega)
  intro r Ξ g b J u
  have jb := comp j b
  have dc' := carryAt (a:=dcFormula) (σ:=fun _ => κ) jb dc
  have init := start (A.map jb) (O.map jb) (carryValid jb vp) (carryMem jb first) (g (f κ))
  refine pad (withSequence (P:=test) (κ:=g (f κ)) (l:=max d historyCost) (l':=k)
    (ready.map jb) trPaid (params (w.map (g ∘ f)) (g (f κ)) (g (f Y)) (g (f U))
      (g (f B)) (g (f T)) (g (f t))) J (g (f Y)) (A.map jb) (O.map jb) (carryValid jb vp)
    dc' init ?_ ?_) (by unfold l historyCost; omega)
  · intro o Θ α r R table
    rw [paramsMap] at table
    have jbr := comp jb r
    have ord' := carry jbr ord
    rw [Order.Compose.renOrd] at ord'
    have valid := carryValid jbr vp
    have checkedIndex := carryCheck jbr cj
    have checkedSet := carryCheck jbr cy
    intro m' Δ' f' j'
    exact (u.map r).stepsAt (cost:=historyCost) le_rfl table (bounds.map (comp b r)) (ready.map jbr) paid
      (E.map jbr) (O.map jbr) (A.map jbr) (carryPair jbr pair) (carry jbr zero)
      (uniq.map jbr) valid ord' checkedIndex checkedSet
      (moves.map jbr) j'
  · intro o Θ α r q R y vq qp table run
    rw [paramsMap] at table
    exact go (comp jb r) q (α J) R y vq qp table run

theorem LocalMoves.runAt {k : Nat} (moves : LocalMoves Γ w p κ Y U B T t d)
    {rules : List GroundRules.Rule} (ready : GroundRules.Ready Γ rules)
    (paid : Normal.rows.rule ∈ rules) (trPaid : test.rule ∈ rules)
    (E : Order.EqEnv Γ) (O : Force.Preorder Γ w) (A : Foundation.Data Γ w)
    (pair : Order.pairLaw n ∈ Γ) (un : Unions Γ) (pwr : Order.closed n powerLaw ∈ Γ)
    (zero : Pf Γ (ex (empty 0)) 512) (checks : Checks Γ)
    (uniq : Decide.CheckUnique.Small Γ) (vp : Pf Γ (Force.valid w p) 512)
    (ord : Pf Γ (ordinalFormula I) 24)
    (cj : Pf Γ (checkAt κ I) 512) (cy : Pf Γ (checkAt Y X) 512)
    (dc : Pf Γ (dcAt w.carrier w.order p κ) h)
    (first : Pf Γ (memAt w p t Y) e)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q bound R y, Pf Δ (Force.valid (w.map f) q) 0 → Pf Δ (edge (w.map f) q (f p)) 0 →
        Table Δ test (params (w.map f) (f κ) (f Y) (f U) (f B) (f T) (f t)) bound R →
        Pf Δ (Run (w.map f) q (f κ) (f Y) R y) 0 → Pf Δ .bot k) :
    Pf Γ .bot (max (max h e) (max (max d (2^250)) k) + 5990) := by
  exact pad (moves.runTight ready paid trPaid E O A pair un pwr zero checks
    uniq vp ord cj cy dc first go) (by unfold historyCost; omega)

theorem LocalMoves.run {k : Nat} (moves : LocalMoves Γ w p κ Y U B T t d)
    {rules : List GroundRules.Rule} (ready : GroundRules.Ready Γ rules)
    (paid : Normal.rows.rule ∈ rules) (trPaid : test.rule ∈ rules)
    (E : Order.EqEnv Γ) (O : Force.Preorder Γ w) (A : Foundation.Data Γ w)
    (pair : Order.pairLaw n ∈ Γ) (un : Unions Γ) (pwr : Order.closed n powerLaw ∈ Γ)
    (zero : Pf Γ (ex (empty 0)) 512) (checks : Checks Γ)
    (uniq : Decide.CheckUnique.Small Γ) (vp : Pf Γ (Force.valid w p) 512)
    (ord : Pf Γ (ordinalFormula I) 24)
    (cj : Pf Γ (checkAt κ I) 512) (cy : Pf Γ (checkAt Y X) 512)
    (dc : Pf Γ (rename (three w.carrier w.order κ) allForceDC) h)
    (first : Pf Γ (memAt w p t Y) e)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q bound R y, Pf Δ (Force.valid (w.map f) q) 0 → Pf Δ (edge (w.map f) q (f p)) 0 →
        Table Δ test (params (w.map f) (f κ) (f Y) (f U) (f B) (f T) (f t)) bound R →
        Pf Δ (Run (w.map f) q (f κ) (f Y) R y) 0 → Pf Δ .bot k) :
    Pf Γ .bot (max (max h e) (max (max d (2^250)) k) + 6000) := by
  have atP := atHead (κ:=κ) dc vp
  exact pad (LocalMoves.runAt moves ready paid trPaid E O A pair un pwr zero checks
    uniq vp ord cj cy atP first go) (by omega)

end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsCloseRun

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsCloseGood
section



/-! # Reduction to the good-history extension

A denial of every move at a refinement rules out every further
refinement satisfying the prefix test. This forces the negated test
at the denying condition itself, so the default point is a legal
move there. The good case needs only one live response after refining. -/
set_option pp.maxSteps 2500
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Foundation (carryMem)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Theory (ordinalFormula)
open Q5Bounds.Choice (seqFormula)
open Decide (carryCheck)
open Decide.Graph (carryPair)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing.BoundedName (Table)
open private lower from Hub.CodeSiteBuildRows
namespace Dependent.Transition
variable {n m d h e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {p q z s i κ I X Y R B V H L U J T t b y a : Fin n}

variable {v : Fin n}

/-- The remaining geometric obligation. Given a forced good prefix, find
a stronger condition and one admissible output. The caller need not make
the prefix test decidable, choose a name for a selector, or register a
transition relation. -/
def GoodMoves (Γ : List (HF.Formula n)) (w : Site n) (p κ X U B T t : Fin n)
    (d : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ i s v, Pf Δ (Force.valid (w.map f) v) 0 →
      Pf Δ (edge (w.map f) v (f p)) (2^239+12) →
      Pf Δ (memAt (w.map f) v i (f κ)) (2^246) →
      Pf Δ (History (w.map f) v i (f X) s) (2^246) →
      Pf Δ (GoodAt (w.map f) v i s (f U) (f B) (f T) (f t)) 0 →
      ∀ {e : Nat},
      (∀ {l} {Ξ : List (HF.Formula l)} {g : Fin m → Fin l}, Force.extend g Δ Ξ →
        ∀ q y, Pf Ξ (Force.valid (w.map (g ∘ f)) q) 512 →
          Pf Ξ (edge (w.map (g ∘ f)) q (g v)) (2^239) →
          Pf Ξ (memAt (w.map (g ∘ f)) q y (g (f X))) d →
          Pf Ξ (StepAt (w.map (g ∘ f)) q (g i) (g s) y
            (g (f U)) (g (f B)) (g (f T)) (g (f t))) d → Pf Ξ .bot e) →
      Pf Δ .bot (max d e + 2^246)

theorem GoodMoves.map (u : GoodMoves Γ w p κ X U B T t d) (j : Force.extend f Γ Δ) :
    GoodMoves Δ (w.map f) (f p) (f κ) (f X) (f U) (f B) (f T) (f t) d := by
  intro m Ξ g k
  exact u (comp j k)

private theorem GoodMoves.cancel (u : GoodMoves Γ w p κ X U B T t d)
    (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vv : Pf Γ (Force.valid w v) 0)
    (vp : Pf Γ (edge w v p) (2^239+12))
    (idx : Pf Γ (memAt w v i κ) (2^246))
    (hist : Pf Γ (History w v i X s) (2^246))
    (ok : Pf Γ (GoodAt w v i s U B T t) 0)
    (no : Pf Γ (DenyAt w v i s κ X U B T t) (2^246)) :
    Pf Γ .bot (max d (2^246)+2^246+10000) := by
  have vv' := pad vv (by decide : 0 ≤ 512)
  refine pad (u (e:=max d (2^246)+10000) (Force.sameContext Γ) i s v vv vp idx hist ok ?_)
    (by omega)
  intro m Δ f j q y vq qv mem step
  have o := O.map j
  have a := A.map j
  have localV := carryValid j vv'
  have negative := lowerDenial o localV vq qv (carryDenial j no)
  have valid := refinePrefix o localV vq qv (carryPrefix j ok)
  have sq := refineHistory o localV vq qv (carryHistory j hist)
  have yes := offerSuccess (d:=max d (2^246)+1500) (f κ) a o vq
    (pad sq (by omega)) (pad mem (by omega)) (pad valid (by omega)) (pad step (by omega))
  exact pad (reject o vq negative yes) (by omega)

private theorem GoodMoves.response (u : GoodMoves Γ w p κ X U B T t d)
    (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (first : Pf Γ (memAt w p t X) h)
    (vq : Pf Γ (Force.valid w q) 0)
    (qp : Pf Γ (edge w q p) (2^239+6))
    (idx : Pf Γ (memAt w q i κ) (2^245+4))
    (hist : Pf Γ (History w q i X s) (2^245+1500))
    (no : Pf Γ (DenyAt w q i s κ X U B T t) 0) :
    Pf Γ .bot (max (max d h) (2^246) + 2^246 + 18000) := by
  have vq' := pad vq (by decide : 0 ≤ 512)
  have bad : Pf Γ (tr q w.carrier w.order (prefixArgs i s U B T t)
      (validPrefix.imp .bot)) (max d (2^246)+2^246+10000+10) := by
    apply introAt _ (by decide +kernel)
    intro m Δ f j v vv vq₁ ok
    rw [prefixMap] at ok
    have o := O.map j
    have b := A.map j
    have fvp := carryValid j vp
    have fvq := carryValid j vq'
    have vv' := pad vv (by decide : 0 ≤ 512)
    have pv := chainJoin o fvp fvq vv' vq₁ (carryEdge j qp)
    have vq₂ := pad vq₁ (by decide : 0 ≤ 2^239)
    have den := lowerDenial o fvq vv' vq₂ (carryDenial j no)
    have len := lower b fvq vv' vq₂ (carryMem j idx)
    have sq := refineHistory o fvq vv' vq₂ (carryHistory j hist)
    exact GoodMoves.cancel (u.map j) b o vv (pad pv (by decide)) (pad len (by decide))
      (pad sq (by decide)) ok (pad den (by decide))
  have start := lower A vp vq' qp first
  have yes := offerFallback (d:=max (max d h) (2^246) + 2^246+10010) κ A O vq'
    (pad hist (by omega)) (pad start (by unfold Force.T; omega)) (pad bad (by omega))
  exact pad (reject O vq' no yes) (by omega)

/-- Eliminate the fallback branch and recover totality on *all* histories. -/
theorem GoodMoves.total (u : GoodMoves Γ w p κ X U B T t d)
    (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (first : Pf Γ (memAt w p t X) h) :
    LocalMoves Γ w p κ X U B T t (max (max d h) (2^246) + 2^246+18000+10) := by
  intro m Δ f j i s v vv vp₁ idx hist
  change Pf Δ (tr v (f w.carrier) (f w.order) (arguments s i s (f κ) (f X) (f U) (f B) (f T) (f t)) (denyAll.imp .bot)) _
  refine pad (introAt (d:=max (max d h) (2^246) + 2^246 + 18000) (a:=denyAll) (b:=.bot)
    (σ:=arguments s i s (f κ) (f X) (f U) (f B) (f T) (f t))
    (C:=f w.carrier) (D:=f w.order) v proposalDepth ?_) le_rfl
  intro l Ξ g k q vq qv no
  rw [argumentsMap] at no
  have jk := comp j k
  have o := O.map jk
  have a := A.map jk
  have fvp := carryValid jk vp
  have fvv := pad (carryValid k vv) (by decide : 0 ≤ 512)
  have vq' := pad vq (by decide : 0 ≤ 512)
  have qp := chainJoin o fvp fvv vq' qv (carryEdge k vp₁)
  have qv' := pad qv (by decide : 0 ≤ 2^239)
  have lev := carryMem k idx
  have prev := carryHistory k hist
  have len := lower (x:=g i) (y:=g (f κ)) ((A.map j).map k) fvv vq' qv' lev
  have sq := refineHistory (i:=g i) (X:=g (f X)) (s:=g s) ((O.map j).map k) fvv vq' qv' prev
  have one := carryMem jk first
  exact GoodMoves.response (i:=g i) (s:=g s) (q:=q) (u.map jk) a o fvp one vq (pad qp (by decide)) (pad len (by decide))
    (pad sq (by decide)) no

end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsCloseGood

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionPieces
section



/-! # Reading a forced first failure at one condition

Conjunction is negatively encoded. Each opening can refine the head,
so carry the earlier components to the final head by persistence.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_and)
open SetArithmetic (three)
open Force (Pf pad carry comp Site carryValid carryEdge)
open DC.First (tr nonemptyF descend carryAt)
open Q5Bounds.Choice (solution)
open private Q5Bounds.Choice.total from Q5Bounds.Choice.Dependent
open HeadForcing.Dependent (openBoth)
variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {C D N p r x t W κ η T q : Fin n} {σ : Fin 3 → Fin n}

structure Pieces (Γ : List (HF.Formula n)) (p C D r x t : Fin n) : Prop where
  previous : Pf Γ (tr p C D (three r x t) First.previous) (2^241)
  inhabited : Pf Γ (tr p C D (three r x t) nonemptyF) (2^241)
  total : Pf Γ (tr p C D (three r x t) Q5Bounds.Choice.total) (2^241)
  denied : Pf Γ (tr p C D (three r x t) (.imp solution .bot)) (2^241)

theorem Pieces.map (h : Pieces Γ p C D r x t) (i : Force.extend f Γ Δ) :
    Pieces Δ (f p) (f C) (f D) (f r) (f x) (f t) := by
  have a := carryAt i h.previous
  have b := carryAt i h.inhabited
  have c := carryAt i h.total
  have e := carryAt i h.denied
  rw [SetArithmetic.three_map] at a b c e
  exact ⟨a,b,c,e⟩

theorem keep {q : Fin m} {a : HF.Formula 3} (g : First.Guarded a) (sz : depth a ≤ 140)
    (o : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 0)
    (i : Force.extend f Γ Δ) (vq : Pf Δ (Force.valid (w.map f) q) 0)
    (edge : Pf Δ (Force.edge (w.map f) q (f p)) (2^239))
    (u : Pf Γ (tr p w.carrier w.order σ a) (2^240+k)) :
    Pf Δ (tr q (f w.carrier) (f w.order) (f ∘ σ) a) (2^240+(k+1500)) := by
  have h := descend (o.map i) g sz
    (pad (carryValid i vp) (by decide)) (pad vq (by decide)) edge (carryAt i u)
  exact pad h (by omega)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionPieces

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHeadShortChoice
section



/-! # Running head choice at a proper initial segment of the first failure

The only choice premise is the previous-length conjunct of the
actual local failure. It is used at the projected working condition. -/
set_option pp.maxSteps 2500
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Foundation (carryMem)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Theory (ordinalFormula)
open Q5Bounds.Choice (seqFormula)
open Decide (carryCheck)
open Decide.Graph (carryPair)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing.BoundedName (Table)
open private lower from Hub.CodeSiteBuildRows
namespace Dependent.Transition
variable {n m d h e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {p q z s i κ I X Y R B V H L U J T t b y a : Fin n}

open Atoms.Equation (Unions)
open Hierarchy.FirstHead (powerLaw)
open Q5Bounds.Choice (dcFormula)
open GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion (Pieces LocalFailure)
variable {W high η r x t₀ T₀ : Fin n}

theorem shortChoice (E : Order.EqEnv Γ) (A : Foundation.Data Γ w)
    (pair : Order.pairLaw n ∈ Γ) (zero : Pf Γ (ex (empty 0)) 512)
    (uniq : Decide.CheckUnique.Small Γ) (vp : Pf Γ (Force.valid w p) 512)
    (fail : LocalFailure Γ W high z t₀ η r x w.carrier w.order T₀)
    (pieces : Pieces Γ q w.carrier w.order r x t₀)
    (pq : Pf Γ (edge w p q) (2^245))
    (ci : Pf Γ (checkAt κ I) 512) (short : Pf Γ (.mem I η) 512) :
    Pf Γ (dcAt w.carrier w.order p κ) (2^245+5) := by
  have c : Pf Γ (checkAt t₀ η) 512 := pad fail.check (by decide)
  have live := Decide.Graph.realiseAt w p E pair zero uniq c short ci
  have hit := Decide.childMember A vp live
  let σ : Fin 4 → Fin n := Fin.cases κ (three r x t₀)
  have index : Pf Γ (tr p w.carrier w.order σ (.mem 0 3)) (2^245) :=
    pad hit (by decide)
  have use := everyAt (φ:=.imp (.mem 0 3) (rename (fun _ => 0) dcFormula))
    (by decide +kernel) pieces.previous κ
  have ans := applyAt (σ:=σ) (a:=.mem (0:Fin 4) 3) (b:=rename (fun _ => 0) dcFormula)
    (by decide +kernel) use vp pq index
  rw [reindex] at ans
  exact pad ans (by decide)

theorem GoodMoves.shortRun {k : Nat} (moves : GoodMoves Γ w p κ Y U B T t d)
    {rules : List GroundRules.Rule} (ready : GroundRules.Ready Γ rules)
    (paid : Normal.rows.rule ∈ rules) (trPaid : test.rule ∈ rules)
    (E : Order.EqEnv Γ) (O : Force.Preorder Γ w) (A : Foundation.Data Γ w)
    (pair : Order.pairLaw n ∈ Γ) (un : Unions Γ) (pwr : Order.closed n powerLaw ∈ Γ)
    (zero : Pf Γ (ex (empty 0)) 512) (checks : Checks Γ)
    (uniq : Decide.CheckUnique.Small Γ) (vp : Pf Γ (Force.valid w p) 512)
    (fail : LocalFailure Γ W high z t₀ η r x w.carrier w.order T₀)
    (pieces : Pieces Γ q w.carrier w.order r x t₀)
    (pq : Pf Γ (edge w p q) (2^245)) (short : Pf Γ (.mem I η) 512)
    (ord : Pf Γ (ordinalFormula I) 24)
    (ci : Pf Γ (checkAt κ I) 512) (cy : Pf Γ (checkAt Y X) 512)
    (first : Pf Γ (memAt w p t Y) e)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q bound R y, Pf Δ (Force.valid (w.map f) q) 0 → Pf Δ (edge (w.map f) q (f p)) 0 →
        Table Δ test (params (w.map f) (f κ) (f Y) (f U) (f B) (f T) (f t)) bound R →
        Pf Δ (Run (w.map f) q (f κ) (f Y) R y) 0 → Pf Δ .bot k) :
    Pf Γ .bot (max (max (max d e) (2^250)) k + 2^246 + 24000) := by
  have dc := shortChoice E A pair zero uniq vp fail pieces pq ci short
  exact pad (LocalMoves.runAt (GoodMoves.total moves A O vp first) ready paid trPaid
    E O A pair un pwr zero checks uniq vp ord ci cy dc first go) (by omega)

end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHeadShortChoice

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHeadShortIndex
section


/-! # Choosing a ground index only when the move is requested

The history and the admissible-prefix test move to the checked length.
The produced step moves back to the actual length at the condition
chosen by the response, with the same output name. -/
set_option pp.maxSteps 2500
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Foundation (carryMem)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Theory (ordinalFormula)
open Q5Bounds.Choice (seqFormula)
open Decide (carryCheck)
open Decide.Graph (carryPair)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing.BoundedName (Table)
open private lower from Hub.CodeSiteBuildRows
namespace Dependent.Transition
variable {n m d h e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {p q z s i κ I X Y R B V H L U J T t b y a : Fin n}

namespace Short
variable {v : Fin n}

theorem belowEqual {r : Nat} {σ τ : Fin r → Fin n} (u : EqualAt Γ w p σ τ (2^245))
    (A : Foundation.Data Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (vq : Pf Γ (Force.valid w q) 512) (qp : Pf Γ (edge w q p) (2^239)) :
    EqualAt Γ w q σ τ (2^245+4) :=
  ⟨fun j => pad (A.lowerEq vp vq qp (u.go j)) (by decide),
    fun j => pad (A.lowerEq vp vq qp (u.back j)) (by decide)⟩

private theorem toChecked (A : Foundation.Data Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (e : Pf Γ (eqAt w p i a) 512) :
    EqualAt Γ w p (prefixArgs i s U B T t) (prefixArgs a s U B T t) (2^245) ∧
    EqualAt Γ w p (three s i X) (three s a X) (2^245) := by
  have self (z : Fin n) : Pf Γ (eqAt w p z z) (2^245) :=
    pad (ap (A.here.refl p z) vp) (by decide)
  have ia := pad e (by decide : 512 ≤ 2^245)
  have ai := pad (A.symmetry vp e) (by decide : Force.T ≤ 2^245)
  exact ⟨⟨Fin.cases ia (fun j => self (prefixArgs i s U B T t j.succ)),
           Fin.cases ai (fun j => self (prefixArgs i s U B T t j.succ))⟩,
         ⟨Fin.cases (self s) (Fin.cases ia (fun _ => self X)),
           Fin.cases (self s) (Fin.cases ai (fun _ => self X))⟩⟩

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

theorem checkedAt (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (vq : Pf Γ (Force.valid w q) 512)
    (qp : Pf Γ (edge w q p) 512)
    (same : Pf Γ (eqAt w q i a) 512)
    (hist : Pf Γ (History w p i X s) (2^246))
    (ok : Pf Γ (GoodAt w p i s U B T t) 0) :
    EqualAt Γ w q (prefixArgs a s U B T t) (prefixArgs i s U B T t) (2^245) ∧
    Pf Γ (History w q a X s) (2^247) ∧
    Pf Γ (GoodAt w q a s U B T t) (2^247) := by
  obtain ⟨f,g⟩ := toChecked (s:=s) (U:=U) (B:=B) (T:=T) (t:=t) (X:=X) A vq same
  have small : depth (seqFormula (0:Fin 3) 1 2) ≤ 140 := by decide +kernel
  have sz : depth validPrefix ≤ 140 := by decide +kernel
  have qv := pad qp (by decide : 512 ≤ 2^239)
  have sq := refineHistory O vp vq qv hist
  have pre := refinePrefix O vp vq qv ok
  exact ⟨f.flip,pad (ap (g.transfer A vq (by decide) small) sq) (by omega),
    pad (ap (f.transfer A vq (by decide) sz) pre) (by omega)⟩

theorem backAt (A : Foundation.Data Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (vq : Pf Γ (Force.valid w q) 512)
    (qp : Pf Γ (edge w q p) (2^239))
    (same : EqualAt Γ w p (prefixArgs a s U B T t) (prefixArgs i s U B T t) (2^245))
    (step : Pf Γ (StepAt w q a s y U B T t) d) :
    Pf Γ (StepAt w q i s y U B T t) (max d (2^246)+1) := by
  have small : depth validStep ≤ 140 := by decide +kernel
  have eq := (belowEqual same A vp vq qp).fresh A vq y (by decide)
  exact pad (ap (eq.transfer A vq (by decide) small) step) (by omega)

/-- The reduced assignment, with a genuine member of the ground length.
The premises on the history are still at its own forcing condition. -/
def CheckedMoves (Γ : List (HF.Formula n)) (w : Site n) (p I X U B T t : Fin n) (d : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ x a s v, Pf Δ (.mem x (f I)) 24 → Pf Δ (checkAt a x) 24 →
      Pf Δ (Force.valid (w.map f) v) 512 → Pf Δ (edge (w.map f) v (f p)) (2^239+18) →
      Pf Δ (History (w.map f) v a (f X) s) (2^247) →
      Pf Δ (GoodAt (w.map f) v a s (f U) (f B) (f T) (f t)) (2^247) →
      ∀ {e : Nat},
      (∀ {l} {Ξ : List (HF.Formula l)} {g : Fin m → Fin l}, Force.extend g Δ Ξ →
        ∀ q y, Pf Ξ (Force.valid (w.map (g ∘ f)) q) 512 →
          Pf Ξ (edge (w.map (g ∘ f)) q (g v)) 512 →
          Pf Ξ (memAt (w.map (g ∘ f)) q y (g (f X))) d →
          Pf Ξ (StepAt (w.map (g ∘ f)) q (g a) (g s) y
            (g (f U)) (g (f B)) (g (f T)) (g (f t))) d → Pf Ξ .bot e) →
      Pf Δ .bot (max d e + 2^245)

theorem CheckedMoves.good (u : CheckedMoves Γ w p I X U B T t d)
    (A : Foundation.Data Γ w) (O : Force.Preorder Γ w) (E : Order.EqEnv Γ)
    (vp : Pf Γ (Force.valid w p) 512) (ci : Pf Γ (checkAt κ I) 512) :
    GoodMoves Γ w p κ X U B T t (max d (2^246)+1) := by
  intro m Δ f j i s v vv pv idx hist ok e go
  have vv' := pad vv (by decide : 0 ≤ 512)
  refine pad (Normal.readMember (e:=max d e + 2^245) (E.map j) (O.map j) vv'
    (carryCheck j ci) idx ?_) (by omega)
  intro l Ξ g k q x a vq qv hx ca eq
  have jk := comp j k
  have b := A.map jk
  have o := O.map jk
  have vvp := carryValid jk vp
  have vc := carryValid k vv'
  have pv' := carryEdge k pv
  have qp := chainJoin o vvp vc vq qv pv'
  have sq := carryHistory k hist
  have pre := carryPrefix k ok
  obtain ⟨same,sq',pre'⟩ := checkedAt b o vc vq qv eq sq pre
  refine u jk x a (g s) q hx ca vq (pad qp (by decide)) sq' pre' ?_
  intro r Θ h l z y vz zq vy step
  have hq := carryValid l vq
  have hv := carryValid l vc
  have qv' := carryEdge l qv
  have zv := chainJoin (o.map l) hv hq vz zq qv'
  have map := same.map l
  rw [prefixMap,prefixMap] at map
  have real := backAt (b.map l) hq vz (pad zq (by decide)) map step
  exact go (comp k l) z y vz (pad zv (by decide)) (pad vy (by omega)) real

end Short
end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHeadShortIndex

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonReceipt
section




/-! # Paying for head choice at a live query

The three filter and check registrations and the low check laws
are already present in the common funded theory. Reuse the empty
set given by numeral zero. The membership of the starting value
follows by checking the actual upper carrier and condition.
-/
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
open Source.Forcing.Realize (goodHead dcOrder allForceDC)
open GraphKit.Orders (carrierF edgeF coordinateF regularF)
open Prepared.Bearing.HeadSite (orderBody atCoordinate)
open private Order.Given Order.Given.mk Order.Given.pf Order.Given.size Order.Given.left
  Order.Given.right Order.Given.split Order.space from Hub.CodeEquationForward
variable {C R κ : Fin n}
open Order.Compose (renReg ordOfReg)
open GraphKit.Orders (cutF relationF)
open Prepared.Bearing.HeadSite.PinBuild (readCarrier diagonalCut)
open Force (checkAt)
open HeadForcing (Checks withCheck)
open Hierarchy.FirstHead
open Greatest.Permutation.Mixed (carryLaw)
variable {N X D : Fin n}
open HeadForcing.Dependent (Run atHead)
open HeadForcing.Dependent.Transition (params)
open HeadForcing.Dependent.Transition.Short (CheckedMoves)
open BoundedName (Table)
open Q5Bounds.Theory (ordinalFormula)
local notation "transition" => HeadForcing.Dependent.Transition.test
variable {B T : Fin n}

structure Paid (Ω : List (HF.Formula 1)) : Prop where
  checks : HeadForcing.checkLaw ∈ Ω
  normal : closedAtInput HeadForcing.Normal.rows.rule.sentence ∈ Ω
  history : closedAtInput HeadForcing.Dependent.Transition.test.rule.sentence ∈ Ω
  low : ∀ r ∈ CheckLow.rules, closedAtInput r.sentence ∈ Ω

structure Receipt (Γ : List (HF.Formula n)) : Prop where
  checks : Checks Γ
  rules : GroundRules.Ready Γ [HeadForcing.Normal.rows.rule,HeadForcing.Dependent.Transition.test.rule]
  basis : CheckLow.Basis Γ
  zero : Pf Γ (ex (empty 0)) 512

theorem Receipt.map (r : Receipt Γ) (i : Force.extend f Γ Δ) : Receipt Δ :=
  ⟨r.checks.map i,r.rules.map i,r.basis.map i,carry i r.zero⟩

theorem receipt (paid : Paid Ω) (e : Force.extend α (expanded (target (site Ω))) Γ) :
    Receipt Γ := by
  let Λ := Prepared.Bearing.HeadSite.Five.initial (site Ω)
  have c := (Order.Compose.Joint.Ordinals.headClosed (setupTheory Λ)).map e
  have seed : closedAtInput NumberSetup.seed ∈ setupTheory Λ :=
    inductionKept (.tail _ (numberSeed _))
  have zero : Pf Γ (ex (empty 0)) 512 := NumberCases.obtainZero (get (c _ seed))
  refine ⟨HeadForcing.atSite e paid.checks,?_,CheckLow.basis ?_,zero⟩
  · intro r h
    rcases List.mem_cons.mp h with rfl|h
    · exact BoundedName.receipt e paid.normal _ List.mem_cons_self
    · exact BoundedName.receipt e paid.history _ h
  · intro r h
    exact BoundedName.receipt e (paid.low r h) _ List.mem_cons_self

theorem Start.member (s : Start Γ w θ H t p C X D) (r : Receipt Γ)
    (A : Foundation.Data Γ ⟨C,R,N⟩) (v : Pf Γ (Force.valid w t) 512) :
    Pf Γ (memAt ⟨C,R,N⟩ p D X) (2^245) := by
  have h := HeadForcing.putCheck (w:=⟨C,R,N⟩) (p:=p) r.basis.ords.ground.equality
    r.basis.pair r.zero r.basis.unique s.space v s.point
  exact pad (childMember A s.low h) (by decide)

/-- The actual transition table and complete history at a refinement.
The consuming proof may use the table law at subsequent refinements. -/
def Return (Γ : List (HF.Formula n)) (w : Site n) (p κ X U B T D : Fin n)
    (d : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ q bound r y, Pf Δ (Force.valid (w.map f) q) 0 → Pf Δ (edge (w.map f) q (f p)) 0 →
      Table Δ transition (params (w.map f) (f κ) (f X) (f U) (f B) (f T) (f D)) bound r →
      Pf Δ (Run (w.map f) q (f κ) (f X) r y) 0 → Pf Δ .bot d

theorem Return.map (h : Return Γ w p κ X U B T D d) (k : Force.extend f Γ Δ) :
    Return Δ (w.map f) (f p) (f κ) (f X) (f U) (f B) (f T) (f D) d := by
  intro o Ξ g j q a r y v l t u
  exact h (comp k j) q a r y v l t u

abbrev moveBudget := 2^248 - 2^244
abbrev returnBudget := 2^248 + 2^245

theorem Start.history (s : Start Γ w θ H t p C X D)
    (z : Region Γ w θ H b M) (a : Slice Γ θ β σ C R κ) (r : Receipt Γ)
    (O : Force.Preorder Γ ⟨C,R,N⟩) (A : Foundation.Data Γ ⟨C,R,N⟩)
    (v : Pf Γ (Force.valid w t) 512) (ord : Pf Γ (ordinalFormula σ) 24)
    (moves : CheckedMoves Γ ⟨C,R,N⟩ p σ X U B T D moveBudget)
    (go : Return Γ ⟨C,R,N⟩ p κ X U B T D returnBudget) :
    Pf Γ .bot (2^248+2^245+2^244+80000) := by
  have v₀ : Pf Γ (Force.valid ⟨C,R,N⟩ p) 512 := s.low
  have E := z.env.ground.equality
  have first := s.member r A v
  have dc := atHead (κ:=κ) (w:=⟨C,R,N⟩) a.choice.law v₀
  have ci := pad a.choice.input (by decide : 24 ≤ 512)
  have cy := pad s.space (by decide : 0 ≤ 512)
  have l : HeadForcing.Dependent.Transition.GoodMoves Γ ⟨C,R,N⟩ p κ X U B T D
      (max moveBudget (2^246)+1) := moves.good A O E v₀ ci
  exact pad (HeadForcing.Dependent.Transition.LocalMoves.runTight (k:=returnBudget)
    (l.total A O v₀ first) r.rules List.mem_cons_self
    (.tail _ List.mem_cons_self) E O A z.pair z.un r.basis.power r.zero r.checks
    r.basis.unique v₀ ord ci cy dc first go) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonReceipt

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonHistory
section


/-! # The remaining quotient names and the two history lemmas

The start condition, both ambient orders, the check names and the
length are fixed first. The quotient can then be supplied by three
names, a step on correct prefixes at checked indices, and closure at
the full length. The same three names are used on both sides of DC.
-/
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
open Source.Forcing.Realize (goodHead dcOrder allForceDC)
open GraphKit.Orders (carrierF edgeF coordinateF regularF)
open Prepared.Bearing.HeadSite (orderBody atCoordinate)
open private Order.Given Order.Given.mk Order.Given.pf Order.Given.size Order.Given.left
  Order.Given.right Order.Given.split Order.space from Hub.CodeEquationForward
variable {C R κ : Fin n}
open Order.Compose (renReg ordOfReg)
open GraphKit.Orders (cutF relationF)
open Prepared.Bearing.HeadSite.PinBuild (readCarrier diagonalCut)
open Force (checkAt)
open HeadForcing (Checks withCheck)
open Hierarchy.FirstHead
open Greatest.Permutation.Mixed (carryLaw)
variable {N X D : Fin n}
open HeadForcing.Dependent (Run atHead)
open HeadForcing.Dependent.Transition (params)
open HeadForcing.Dependent.Transition.Short (CheckedMoves)
open BoundedName (Table)
open Q5Bounds.Theory (ordinalFormula)
local notation "transition" => HeadForcing.Dependent.Transition.test
variable {B T : Fin n}

structure Query (Ω : List (HF.Formula 1)) (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n)
    (θ H u β M t y σ C R κ p X D : Fin n) : Prop where
  scope : Force.extend α (expanded (target (site Ω))) Γ
  zone : Region Γ (targetSite α) θ H (α 11) M
  law : Order.closed n Order.Change.law ∈ Γ
  low : Order.closed n LowTag.law ∈ Γ
  slice : Slice Γ θ β σ C R κ
  size : Pf Γ (bounded u β) 24
  live : Pf Γ (Force.valid (targetSite α) t) 512
  name : Pf Γ (Force.named (targetSite α) y) 512
  dense : DenseIndices Γ (targetSite α) u y
  start : Start Γ (targetSite α) θ H t p C X D
  paid : Receipt Γ
  ordinal : Pf Γ (ordinalFormula σ) 24
  order : Force.Preorder Γ ⟨C,R,α 16⟩
  data : Foundation.Data Γ ⟨C,R,α 16⟩

theorem Query.map (a : Query Ω Γ α θ H u β M t y σ C R κ p X D)
    (i : Force.extend f Γ Δ) : Query Ω Δ (f ∘ α) (f θ) (f H) (f u) (f β) (f M)
    (f t) (f y) (f σ) (f C) (f R) (f κ) (f p) (f X) (f D) := by
  have b := carry i a.size
  rw [Order.Compose.renBounded] at b
  exact ⟨comp a.scope i,a.zone.map i,carryLaw i a.law,DecoderArithmetic.Values.closedMap i a.low,
    a.slice.map i,b,carryValid i a.live,carry i a.name,DenseIndices.map a.dense i,
    a.start.map i,a.paid.map i,by
      have o := carry i a.ordinal
      rw [Order.Compose.renOrd] at o
      exact o,a.order.map i,a.data.map i⟩

/-- Full-length closure may consume the indexed answer continuation
only after the solution and its transition table have been supplied. -/
def Close (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n)
    (C R p κ σ X D U B T u H t y : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ q bound r z, Pf Δ (.mem q (f C)) 0 → Pf Δ (entry (f R) q (f p)) 0 →
      Table Δ transition
        (params ⟨f C,f R,f (α 16)⟩ (f κ) (f X) (f U) (f B) (f T) (f D)) bound r →
      Pf Δ (Run ⟨f C,f R,f (α 16)⟩ q (f κ) (f X) r z) 0 →
      AtLength Δ (targetSite (f ∘ α)) (f u) (f H) (f σ) (f t) (f y) (2^248+1) →
      Pf Δ .bot returnBudget

def Quotient (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n}
    {θ H u β M t y σ C R κ p X D}, Query Ω Γ α θ H u β M t y σ C R κ p X D →
    (∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ U B T, CheckedMoves Δ ⟨f C,f R,f (α 16)⟩ (f p) (f σ) (f X) U B T (f D) moveBudget →
      Close Δ (f ∘ α) (f C) (f R) (f p) (f κ) (f σ) (f X) (f D) U B T
        (f u) (f H) (f t) (f y) → Pf Δ .bot (2^248+2^245+2^244+80000)) →
    Pf Γ .bot (2^248+2^245+2^244+2^243)

theorem Query.solve (a : Query Ω Γ α θ H u β M t y σ C R κ p X D)
    (supply : Quotient Ω) (answer : AtLength Γ (targetSite α) u H σ t y (2^248+1)) :
    Pf Γ .bot (2^248+2^245+2^244+2^243) := by
  apply supply a
  intro m Δ f i U B T mvs close
  have v := a.map i
  refine v.start.history v.zone v.slice v.paid v.order v.data v.live v.ordinal mvs ?_
  intro o Ξ g j q bound r z live tag table run
  exact close j q bound r z live tag table run (AtLength.map answer (comp i j))

theorem runDC (paid : Paid Ω) (supply : Quotient Ω) : RunDC Ω := by
  intro n Γ α e θ H u β M t y σ C R κ Z law low S bd vt ly dense answer
  have r := receipt paid e
  let l := 2^248+2^245+2^244+2^243
  refine pad (withStart (d:=l+120) Z S low r.checks vt ?_) (by unfold l; decide)
  intro m Δ f i p X D start
  refine pad (withLaws (d:=l+48) (comp e i) (S.map i) (f (α 16)) ?_) (by unfold l; decide)
  intro Ξ j O A
  have k := comp i j
  let P := ordinalFormula (f σ)
  have g := Force.addContext Ξ P
  have z := comp k g
  have b := carry z bd
  rw [Order.Compose.renBounded] at b
  have a : Query Ω (P :: Ξ) (f ∘ α) (f θ) (f H) (f u) (f β) (f M)
      (f t) (f y) (f σ) (f C) (f R) (f κ) p X D :=
    ⟨comp e z,Z.map z,carryLaw z law,DecoderArithmetic.Values.closedMap z low,
      S.map z,b,carryValid z vt,carry z ly,DenseIndices.map dense z,start.map (comp j g),
      r.map z,get List.mem_cons_self,O.map g,A.map g⟩
  have ord := ordOfReg (Order.Compose.regularAt (S.map k).coord)
  exact pad ((a.solve supply (AtLength.map answer z)).inlineProof ord) (by unfold l; omega)

theorem ofQuotient (paid : Paid Ω) (coordinate : closedAtInput Transversal.coordinateRule.sentence ∈ Ω)
    (supply : Quotient Ω) : Predensity Ω := atDC coordinate (runDC paid supply)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonHistory
