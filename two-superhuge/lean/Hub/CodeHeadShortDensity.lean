import Hub.CodeInitialExclusionPick
import Hub.CodeInitialExclusionTablesScope
import Hub.CodeSiteChooseEmpty
import Hub.CodeFamilyCheckFirst
import Hub.CodeSitePowerCommonRows
import Hub.CodeJointLocalRow
import Hub.CodeDecideChecks
import Hub.ForcingJointLift

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHeadShortDensity
section


/-! # Publishing the actual projected row and covering the density premise -/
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
open GraphKit.Orders (cutF)
open GraphKit (depth_rename)
open private Line.rename_comp from Hub.ClassCost
variable {W : Site n} {v u r x c l F : Fin n}

namespace Projected
open Search.Reflection.Operation.Forward.Joint
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open GraphKit (depth_and depth_ex)
open Order.Compose (Hit Goal done)
open private Line.rename_and Line.rename_ex from Hub.ClassCost
variable {j k u' v' g a' b' : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

private theorem activate (g : Normal.Bounds Γ w I F J V H L) (C : Rules Γ w)
    (tbl : Table Γ test (args w I F R κ) H T)
    (h : Fact Γ w I F R κ p x y)
    (xy : Pf Γ (op x y s) 0) (ck : Pf Γ (checkAt c s) 0)
    (one : Pf Γ (doubleton p p l) 0) (pair : Pf Γ (op c l r) 0) :
    Pf Γ (Atoms.EqLogic.active w p c T) (2^246) := by
  have m := Comparison.tagged g C h.valid h.ix h.member xy ck one pair
  have ok := includeRow h xy ck one pair
  rw [←atRow] at ok
  have e := Decide.Graph.entryIntro pair (tbl.put m ok)
  exact pad (Filter.activateAt h.valid h.valid (pad (ap (C.O.refl p) h.valid) (by decide))
    one e (by decide)) (by decide)

theorem put (g : Normal.Bounds Γ w I F J V H L) (C : Rules Γ w)
    (tbl : Table Γ test (args w I F R κ) H T)
    (h : Fact Γ w I F R κ p x y)
    (xy : Pf Γ (op x y s) 0) (ck : Pf Γ (checkAt c s) 0) :
    Pf Γ (Atoms.EqLogic.active w p c T) (2^247) := by
  have small := (Atoms.EqLogic.activeDepth w p c T).trans (by decide : _ ≤ 256)
  refine pad (Atoms.Equation.openOne (e:=2^246+48) (Atoms.Equation.makeSet C.pair p p)
    (of_decide_eq_true rfl) small ?_) (by decide)
  intro Δ j tag
  refine pad (Atoms.Equation.openOne (e:=2^246) (Order.makePairs (carryPair j C.pair) c.succ 0)
    (of_decide_eq_true rfl) ((depth_rename ..).le.trans small) ?_) (by decide)
  intro Θ k o
  have jk := comp j k
  have tb := tbl.map jk
  rw [params] at tb
  have xy' : Pf Θ (op x.succ.succ y.succ.succ s.succ.succ) 0 := carry jk xy
  have tag' : Pf Θ (doubleton p.succ.succ p.succ.succ 1) 0 := carry k tag
  rw [Line.rename_comp]
  have ck' := carryCheck jk ck
  exact activate (g.map jk) (C.map jk) tb (h.map jk)
    xy' ck' tag' o

theorem post (g : Normal.Bounds Γ w I F J V H L) (C : Rules Γ w)
    (tbl : Table Γ test (args w I F R κ) H T)
    (h : Fact Γ w I F R κ p x y) : Posts Γ w p T x y := by
  intro m Δ f j s c xy ck
  have tb := tbl.map j
  rw [params] at tb
  exact pad (put (g.map j) (C.map j) tb (h.map j) xy ck) (by decide)

/-- Density in the later ground order, before any projected tags are made. -/
def Dense (Γ : List (HF.Formula n)) (W : Site n) (I F R : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ x z, Pf Δ (.mem x (f I)) 24 → Pf Δ (.mem z (f F)) 512 →
      ∀ {e : Nat}, (∀ {l} {Ξ : List (HF.Formula l)} {g : Fin m → Fin l}, Force.extend g Δ Ξ →
        ∀ y, Pf Ξ (.mem y (g (f F))) 512 → Pf Ξ (entry (g (f R)) (g x) y) 512 →
          Pf Ξ (edge (W.map (g ∘ f)) y (g z)) (2^245) → Pf Ξ .bot e) →
      Pf Δ .bot (max (2^249) e + 2^242)

/-- A stronger cone condition cuts to a stronger head. -/
def Projects (Γ : List (HF.Formula n)) (w W : Site n) (F κ : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ v z y, Pf Δ (Force.valid (w.map f) v) 512 → Pf Δ (.mem z (f F)) 512 →
      Pf Δ (cutF z (f κ) v) 512 → Pf Δ (.mem y (f F)) 512 → Pf Δ (edge (W.map f) y z) (2^245) →
      ∀ {e : Nat}, (∀ {l} {Ξ : List (HF.Formula l)} {g : Fin m → Fin l}, Force.extend g Δ Ξ →
        ∀ q, Pf Ξ (Force.valid (w.map (g ∘ f)) q) 512 →
          Pf Ξ (edge (w.map (g ∘ f)) q (g v)) 512 → Pf Ξ (cutF (g y) (g (f κ)) q) 512 →
          Pf Ξ (Force.valid (W.map (g ∘ f)) (g y)) 512 →
          Pf Ξ (Force.valid (W.map (g ∘ f)) (g z)) 512 → Pf Ξ .bot e) →
      Pf Δ .bot (max (2^249) e + 2^242)

theorem density (g : Normal.Bounds Γ w I F J V H L) (C : Rules Γ w)
    (tbl : Table Γ test (args w I F R κ) H T)
    (rows : Dense Γ W I F R) (proj : Projects Γ w W F κ) : Density Γ w W I F T κ := by
  intro m Δ f j x v z hx vv hz cut e go
  refine pad (rows (e:=max (2^249) e+2^242) j x z hx hz ?_) (by omega)
  intro l Ξ h k y hy xy yz
  have jk := comp j k
  have cv := carry k cut
  rw [Order.Compose.renCut] at cv
  have hv := carryValid k vv
  refine proj (e:=e) jk (h v) (h z) y hv (carry k hz) cv hy yz ?_
  intro o Λ α i q vq qv new vu vz
  have all := comp jk i
  have ki := comp k i
  have tb := tbl.map all
  rw [params] at tb
  have member := carry i hy
  have fact : Fact Λ (w.map (α ∘ h ∘ f)) (α (h (f I))) (α (h (f F))) (α (h (f R)))
      (α (h (f κ))) q (α (h x)) (α y) :=
    ⟨vq,pad (carry ki hx) (by decide),member,new,carry i xy⟩
  have step := carryEdge i yz
  exact go ki q (α y) vq qv member new vu vz step (post (g.map all) (C.map all) tb fact)
end Projected
end Short
end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHeadShortDensity

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHeadShortProjectOrder
section




/-! # Cutting a comparison in the two orders supplied by local failure

The right-hand condition is in the later carrier, which is what supplies
the raw row bound used by the order restriction proof. Both the diagonal
and the comparison at the earlier stage use the same cut. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing.Dependent.Transition.Short.Projected
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two)
open GraphKit (depth depth_rename)
open GraphKit.Orders (cutF regularF relationF limitStage)
open Force (Pf K Site get pad ap carry comp edge carryEdge carryValid)
open GraphCollect.Assemble.Gap.Early.Index.DC.First (ordList ordLaws)
open GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion (SiteAt orderTheory)
open Order.Compose (renCut)
open Order.Compose.Joint.Ordinals (writeAt diagonalAt)
open Prepared.Bearing.HeadSite
open private Line.rename_comp Line.rename_and from Hub.ClassCost
open private Order.Compose.Joint.Ordinals.readEntry from Hub.ForcingJointSetup
open private GraphCollect.Assemble.Gap.Early.Index.DC.First.steps
  GraphCollect.Assemble.Gap.Early.Index.DC.First.base
  from Hub.ForcingGraphFirstFrame

variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w W : Site n} {κ δ F z v y q C B : Fin n}

private theorem shared (A : SiteAt Γ C B κ) (p : HF.Formula 0)
    (hp : p ∈ ordList) : Order.closed n p ∈ Γ := by
  obtain ⟨f,e⟩ := A.ground
  have a := e _ (List.mem_map_of_mem (f:=Order.closed 7) hp)
  rw [Order.closed,Line.rename_comp,show f ∘ (Fin.elim0 : Fin 0 → Fin 7) =
    Fin.elim0 from funext fun i => i.elim0] at a
  exact a

theorem siteGround (A : SiteAt Γ C B κ) : Order.Compose.Ground Γ := by
  have eq : Order.EqEnv Γ := by
    constructor
    · exact shared A _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    · exact shared A _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    · exact shared A _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    · exact shared A _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
  exact ⟨eq,shared A _ (.head _),Order.Compose.levelsOf (shared A _ (.tail _ (.tail _ (.head _))))⟩

theorem regular (A : SiteAt Γ C B κ) : Pf Γ (regularF κ) 512 := by
  have l := A.limit
  have sz : depth limitStage ≤ 1000 := by decide +kernel
  rw [GraphKit.Premise.atIndex,limitStage,Line.rename_and] at l
  exact pad (l.left (GraphCollect.Assemble.Gap.capGap (by
    rw [← Line.rename_and,depth_rename]; exact sz))) (by decide)

private theorem decoded (A : SiteAt Γ C B δ) (h : Pf Γ (entry B y z) 0) :
    Pf Γ (relationF δ y z) (2^230+147) := by
  have a : Order.Inputs ordLaws Γ δ := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    rw [closedAtInput,Line.rename_comp,show (fun _ : Fin 1 => δ) ∘
      (Fin.elim0 : Fin 0 → Fin 1) = Fin.elim0 from funext fun j => j.elim0]
    exact shared A q hq
  exact Order.Compose.Joint.Ordinals.readEntry (s:=δ) (R:=B) (d:=y) (c:=z)
    (GraphCollect.Assemble.Gap.Early.Index.DC.First.steps.rules
      GraphCollect.Assemble.Gap.Early.Index.DC.First.base.equality) a A.order h

theorem cutData (a : SiteAt Γ w.carrier w.order κ) (b : SiteAt Γ W.carrier W.order δ)
    (lt : Pf Γ (.mem κ δ) 0) : PinBuild.CutData Γ w.carrier W.carrier κ δ :=
  ⟨siteGround a,regular a,regular b,pad lt (by decide),pad a.carrier (by decide),pad b.carrier (by decide)⟩

theorem projectEdge (a : SiteAt Γ w.carrier w.order κ) (b : SiteAt Γ W.carrier W.order δ)
    (lt : Pf Γ (.mem κ δ) 0) (vz : Pf Γ (Force.valid W z) 0)
    (vv : Pf Γ (Force.valid w v) 512) (yz : Pf Γ (edge W y z) 0)
    (cy : Pf Γ (cutF y κ q) 0) (cz : Pf Γ (cutF z κ v) 0) :
    Pf Γ (edge w q v) (2^231) := by
  let P := relationF δ y z
  have r := decoded b yz
  have hz := PinBuild.rawOfMember (B:=W.carrier) (s:=δ) (p:=z) (pad b.carrier (by decide)) vz
  have s := Five.cutOrder (x:=y) (y:=z) (a:=q) (b:=v)
    ((siteGround a).push P) (Order.extra P (regular a)) (Order.extra P (regular b))
    (Order.extra P lt) (get List.mem_cons_self) (hz.under P)
    (Order.extra P cy) (Order.extra P cz)
  have diag := ap (PinBuild.readCarrier (B:=w.carrier) (s:=κ) (pad a.carrier (by decide)) v).1 vv
  have pair : Order.pairLaw n ∈ Γ := shared a _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  exact pad (writeAt (D:=w.order) (s:=κ) (p:=q) (q:=v) (d:=2^230+2^160)
    a.order pair (pad (s.inlineProof r) (by decide)) (pad diag (by decide))) (by decide)

open private Pin.existsAt from Hub.ForcingMeasureRegistryMap

/-- Install both the cut and its comparison at once. Future uses may look
up the two conclusions as hypotheses regardless of their construction cost. -/
private theorem install (a : SiteAt Γ w.carrier w.order κ) (b : SiteAt Γ W.carrier W.order δ)
    (lt : Pf Γ (.mem κ δ) 0) (vy : Pf Γ (Force.valid W y) 0) (vz : Pf Γ (Force.valid W z) 0)
    (vv : Pf Γ (Force.valid w v) 512) (yz : Pf Γ (edge W y z) 0)
    (cy : Pf Γ (cutF y κ q) 0) (cz : Pf Γ (cutF z κ v) 0)
    (go : ∀ {Ξ}, Force.extend id Γ Ξ → Pf Ξ (Force.valid w q) 512 →
      Pf Ξ (edge w q v) 512 → Pf Ξ .bot d) : Pf Γ .bot (d+2^232) := by
  have vq := (cutData (w:=w) (W:=W) a b lt).point vy cy
  have link := projectEdge (w:=w) (W:=W) a b lt vz vv yz cy cz
  let A := Force.valid w q
  let B := edge w q v
  have i := comp (Force.addContext Γ A) (Force.addContext (A :: Γ) B)
  have u := go i (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact pad ((u.inlineProof (Order.extra A link)).inlineProof vq) (by omega)

private theorem atCut (a : SiteAt Γ w.carrier w.order κ) (b : SiteAt Γ W.carrier W.order δ)
    (lt : Pf Γ (.mem κ δ) 0) (vy : Pf Γ (Force.valid W y) 0) (vz : Pf Γ (Force.valid W z) 0)
    (vv : Pf Γ (Force.valid w v) 512) (yz : Pf Γ (edge W y z) 0)
    (cz : Pf Γ (cutF z κ v) 0)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q, Pf Δ (Force.valid (w.map f) q) 512 → Pf Δ (edge (w.map f) q (f v)) 512 →
        Pf Δ (cutF (f y) (f κ) q) 512 → Pf Δ .bot d) : Pf Γ .bot (d+2^233) := by
  have cut := Pin.existsAt (siteGround a) (regular a) (regular b) (pad lt (by decide)) y
  refine pad (Five.Mixing.withCutAt (Q:=.bot) (d:=d+2^232) cut (of_decide_eq_true rfl) ?_) (by omega)
  intro m Δ f j q cy
  have cv := carry j cz
  rw [renCut] at cv
  refine install (w:=w.map f) (W:=W.map f) (a.map j) (b.map j) (carry j lt)
    (carryValid j vy) (carryValid j vz) (carryValid j vv) (carryEdge j yz) cy cv ?_
  intro Ξ k vq qv
  have cy' := carry k cy
  rw [renCut] at cy'
  exact go (comp j k) q vq qv (pad cy' (by decide))

private theorem assumeAt {a : HF.Formula n} (v : Pf Γ a d) (small : depth a ≤ 430)
    (go : ∀ {Δ}, Force.extend id Γ Δ → Pf Δ a 0 → Pf Δ .bot h) :
    Pf Γ .bot (max d h + 3) := by
  have t := go (Force.addContext Γ a) (get List.mem_cons_self)
  exact (v.cut t).enlarge (by simp only [price,K,depth]; omega) (by omega)

private theorem memberOf {z : Fin n} (s : Pf Γ (Order.Compose.sub F C) d)
    (zF : Pf Γ (.mem z F) 512) : Pf Γ (.mem z C) (max (d+2) 512 + 1) := by
  have u : Pf Γ ((HF.Formula.mem z F).imp (.mem z C)) (d+2) :=
    (s.allE z).enlarge (max_le le_rfl (of_decide_eq_true rfl)) le_rfl
  exact ap u zF

/-- The cone may be any subset of the later carrier. There is no
requirement that an arbitrary member already be a projected condition. -/
theorem projects (a : SiteAt Γ w.carrier w.order κ) (b : SiteAt Γ W.carrier W.order δ)
    (lt : Pf Γ (.mem κ δ) (2^249))
    (sub : Pf Γ (Order.Compose.sub F W.carrier) (2^249)) : Projects Γ w W F κ := by
  intro m Δ f j v z y vv hz cz hy yz e go
  have subset : Pf Δ (Order.Compose.sub (f F) (f W.carrier)) (2^249) := carry j sub
  let u := max (2^249) e
  refine pad (assumeAt (h:=u+2^238) (carry j lt) (of_decide_eq_true rfl) ?_) (by unfold u; omega)
  intro Ξ i l
  refine pad (assumeAt (h:=u+2^237) (carryEdge i yz) (of_decide_eq_true rfl) ?_) (by omega)
  intro Θ k step
  have j' := comp i k
  refine pad (assumeAt (h:=u+2^236) (memberOf (F:=f F) (C:=f W.carrier)
    (carry j' subset) (carry j' hy)) (of_decide_eq_true rfl) ?_) (by unfold u; omega)
  intro Λ α vy
  have r := comp j' α
  refine pad (assumeAt (h:=u+2^235) (memberOf (F:=f F) (C:=f W.carrier)
    (carry r subset) (carry r hz)) (of_decide_eq_true rfl) ?_) (by unfold u; omega)
  intro Ω β vz
  have s := comp r β
  have c := carry s cz
  rw [renCut] at c
  refine pad (assumeAt (h:=e+2^233) c (Order.Compose.small (GraphKit.Orders.dep_cut ..)) ?_)
    (by unfold u; omega)
  intro Φ χ cut
  have ix := comp s χ
  have jx := comp j ix
  refine atCut (κ:=f κ) (δ:=f δ) (y:=y) (z:=z) (v:=v) (w:=w.map f) (W:=W.map f) (a.map jx) (b.map jx)
    (carry (comp k (comp α (comp β χ))) l) (carry (comp β χ) vy) (carry χ vz)
    (carryValid (w:=w.map f) (f:=id) ix vv) (carryEdge (w:=W.map f) (f:=id) (comp α (comp β χ)) step) cut ?_
  intro o Ψ g η q vq qv cy
  exact go (comp ix η) q vq qv cy (pad (carry (comp (comp β χ) η) vy) (by decide))
    (pad (carry (comp χ η) vz) (by decide))
end Q5Bounds.Frontend.SetProof.HeadForcing.Dependent.Transition.Short.Projected
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHeadShortProjectOrder

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionChoose
section


/-! # A prefix and its first available successor witness the row predicate -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open Force (Site Pf edge checkAt pad ap)
open GraphKit (depth)
open DC.First
open HeadForcing.Dependent.Transition (forceBoth forceEx)
open Q5Bounds.Choice.SetForcing
open private Paths.pathF Paths.pickF from Q5Bounds.Choice.LongPaths

def legal : HF.Formula 6 := Paths.pathF 2 3 5 4 0 1

def pick : HF.Formula 6 := Paths.pickF 2 3 5 4 0 1

private theorem joined :
    nextF = ex (andF (rename (slots 0 1 3 4 5 6) legal)
        (rename (slots 0 2 3 4 5 6) pick)) := by rfl

variable {n d : Nat} {Γ : List (HF.Formula n)}
  {w : Site n} {p s i b Y B F S : Fin n}

def legalAt (w : Site n) (p s i Y B F S : Fin n) :=
  tr p w.carrier w.order (slots s i Y B F S) legal

def pickAt (w : Site n) (p s b Y B F S : Fin n) :=
  tr p w.carrier w.order (slots s b Y B F S) pick

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

theorem choose (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (v : Pf Γ (Force.valid w p) 512)
    (history : Pf Γ (legalAt w p s i Y B F S) d)
    (step : Pf Γ (pickAt w p s b Y B F S) d) :
    Pf Γ (nextAt w p i b Y B F S) (max d (2^244)+3100) := by
  unfold nextAt
  rw [joined]
  let P := rename (slots (n:=7) 0 1 3 4 5 6) legal
  let Q := rename (slots (n:=7) 0 2 3 4 5 6) pick
  have sm : depth (ex (andF P Q)) ≤ 140 := by unfold P Q; rw [← joined]; exact nextDepth.trans (by decide)
  have sz : depth (andF P Q) ≤ 140 := by rw [GraphKit.depth_ex] at sm; omega
  refine pad (forceEx (φ:=andF P Q) (i:=s) (d:=max d (2^244)+1600)
    O v .arrow sm ?_) (by omega)
  refine pad (forceBoth (P:=P) (S:=Q) (d:=d) (e:=d) A O v (.inl .arrow) .arrow sz ?_ ?_) (by omega)
  · unfold P
    rw [reindex,slotsMap]
    exact history
  · unfold Q
    rw [reindex,slotsMap]
    exact step

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionChoose

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionInsert
section



/-! # Delivering a chosen checked value from the concrete path -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open Force (Site Pf edge checkAt pad ap carry comp carryValid carryEdge)
open GraphKit (depth depth_rename)
open DC.First
open HeadForcing.Dependent (Link)
open HeadForcing.Dependent.Transition (pairAt link)
open Hierarchy.FirstHead (renameAtomic)
open Atoms.Equation (child joinIntro)
open Decide.Graph (carryPair)

variable {n d : Nat} {Γ : List (HF.Formula n)}
  {w : Site n} {p q i a b η Y B F S H T t : Fin n}

/-- The checked index and the active value fit the two supports used
at allocation. They need not be available at allocation time. -/
theorem Allocated.insert (tab : Allocated Γ w t η q Y B F S T)
    (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (E : Order.EqEnv Γ) (pair : Order.pairLaw n ∈ Γ)
    (zero : Pf Γ (ex (empty 0)) 512) (unq : Decide.CheckUnique.Small Γ)
    (vp : Pf Γ (Force.valid w p) 512) (low : Pf Γ (edge w p q) (2^246))
    (parent : Pf Γ (checkAt t η) 512) (lt : Pf Γ (.mem a η) 512) (ck : Pf Γ (checkAt i a) 512)
    (y : Pf Γ (Atoms.EqLogic.active w p b Y) 512) (go : Pf Γ (nextAt w p i b Y B F S) d) :
    Pf Γ (Link w p T i b) (max d (2^248)+9000) := by
  obtain ⟨I,H,bi,gr,u⟩ := tab.witnesses
  obtain ⟨D,M,L,ε,bd,mix,union,c⟩ := gr.data
  have ix := Decide.Graph.realiseAt w p E pair zero unq parent lt ck
  have xI := (Atoms.Equation.child (w:=w) (D:=I) (s:=p) (u:=i)
    (Order.extra (Atoms.EqLogic.active w p i t) bi) (Force.get List.mem_cons_self)).inlineProof ix
  have yD := (Atoms.Equation.child (w:=w) (D:=D) (s:=p) (u:=b)
    (Order.extra (Atoms.EqLogic.active w p b Y) bd) (Force.get List.mem_cons_self)).inlineProof y
  have xl := joinIntro union (E.leftMem mix) xI
  have yl := joinIntro union (E.rightMem mix) yD
  have sz := Source.Forcing.Realize.Critical.forceDepth (entry 0 1 2)
    p w.carrier w.order (three T i b)
  have n₂ : depth (entry (0:Fin 3) 1 2) = 24 := by decide +kernel
  rw [n₂] at sz
  refine pad (c.withPair (Q:=Link w p T i b) (d:=max d (2^248)+8000)
    (k:=2^246) A O E pair vp (pad xl (by decide)) (pad yl (by decide))
    (sz.trans (by decide)) ?_) (by omega)
  intro m Δ f j z pr room
  have moved := carry j go
  rw [nextMap] at moved
  let e := max d (2^248)+6200
  have result := write (d:=e) (carryName u j) (A.map j) (O.map j) (carryPair j pair)
    (carryValid j vp) (pad (carryEdge j low) (by unfold e; omega))
    (pad (carry j lt) (by unfold e; omega)) (pad (Decide.carryCheck j ck) (by unfold e; omega))
    (pad pr (by unfold e; omega)) (pad moved (by unfold e; omega))
    (fun l v r a b => pad (room l v r a b) (by unfold e; omega))
  unfold Link tr
  rw [renameAtomic,SetArithmetic.three_map]
  exact pad result (by unfold e; omega)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionInsert

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionCandidate
section



/-! # Returning the original value after inserting an active representative

The candidate proof is about a possibly new name. Membership in Y
supplies a refinement where the name agrees with a literal child.
Only that child goes into the bounded pair constructor. Two equality
transfers then justify the row for the candidate itself.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open Force (Site Pf edge checkAt pad ap carry comp carryValid carryEdge)
open GraphKit (depth)
open DC.First
open HeadForcing.Dependent (Link History)
open Atoms.EqLogic (eqAt memAt)
open Q5Bounds.Choice (seqFormula)

variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {p q i a b η Y B F S X T t s z y : Fin n}

structure Candidate (Γ : List (HF.Formula n)) (w : Site n) (p i T X Y B F S s b : Fin n) : Prop where
  legal : Pf Γ (legalAt w p s i Y B F S) (2^248)
  selected : Pf Γ (pickAt w p s b Y B F S) (2^248)
  member : Pf Γ (memAt w p b Y) (2^248)
  hist : Pf Γ (History w p i X s) (2^248)
  common : Pf Γ (tr p w.carrier w.order (three T s i) agrees) (2^248)
  rule : Pf Γ (Link w p B s b) (2^248)

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate memAt eqAt

theorem Candidate.map {f : Fin n → Fin m}
    (h : Candidate Γ w p i T X Y B F S s b) (j : Force.extend f Γ Δ) :
    Candidate Δ (w.map f) (f p) (f i) (f T) (f X) (f Y) (f B) (f F) (f S) (f s) (f b) := by
  have l := carryAt j h.legal
  have r := carryAt j h.selected
  have m := carryAt j h.hist
  have c := carryAt j h.common
  have u := carryAt j h.rule
  rw [slotsMap] at l r
  rw [SetArithmetic.three_map] at m c u
  exact ⟨l,r,Foundation.carryMem j h.member,m,c,u⟩

private theorem accompany (A : Foundation.Data Γ w) (vz : Pf Γ (Force.valid w z) 512)
    (same : Pf Γ (eqAt w z b y) 512) (i Y B F S T : Fin n) :
    EqualAt Γ w z (slots i b Y B F S) (slots i y Y B F S) (2^245) ∧
    EqualAt Γ w z (three T i y) (three T i b) (2^245) := by
  have self (v : Fin n) : Pf Γ (eqAt w z v v) (2^245) :=
    pad (ap (A.here.refl z v) vz) (by decide)
  have f := pad same (by decide : 512 ≤ 2^245)
  have g := pad (A.symmetry vz same) (by decide : Force.T ≤ 2^245)
  exact ⟨⟨Fin.cases (self i) (Fin.cases f (fun j => self (tail B F S Y j))),
           Fin.cases (self i) (Fin.cases g (fun j => self (tail B F S Y j)))⟩,
         ⟨Fin.cases (self T) (Fin.cases (self i) (fun _ => g)),
           Fin.cases (self T) (Fin.cases (self i) (fun _ => f))⟩⟩

theorem Candidate.realize (h : Candidate Γ w p i T X Y B F S s b)
    (tab : Allocated Γ w t η q Y B F S T)
    (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (E : Order.EqEnv Γ) (pair : Order.pairLaw n ∈ Γ)
    (zero : Pf Γ (ex (empty 0)) 512) (unq : Decide.CheckUnique.Small Γ)
    (vp : Pf Γ (Force.valid w p) 512) (vz : Pf Γ (Force.valid w z) 512)
    (zp : Pf Γ (edge w z p) (2^239)) (low : Pf Γ (edge w z q) (2^246))
    (parent : Pf Γ (checkAt t η) 512) (lt : Pf Γ (.mem a η) 512) (ck : Pf Γ (checkAt i a) 512)
    (act : Pf Γ (Atoms.EqLogic.active w z y Y) 512) (eq : Pf Γ (eqAt w z b y) 512) :
    RowAt Γ w z B X T i s b := by
  have sm := nextDepth.trans (by decide : 76 ≤ 140)
  have bound : depth (entry (0:Fin 3) 1 2) ≤ 140 := by decide +kernel
  have h₁ : depth (seqFormula (0:Fin 3) 1 2) ≤ 140 := by decide +kernel
  have h₂ : depth agrees ≤ 140 := by decide +kernel
  have r := choose A O vp h.legal h.selected
  have moved := descend (a:=nextF) O .arrow sm vp vz zp r
  obtain ⟨toChild,back⟩ := accompany A vz eq i Y B F S T
  have next := ap (toChild.transfer A vz (by decide) sm) moved
  have link := tab.insert A O E pair zero unq vz low parent lt ck act next
  have give := ap (back.transfer A vz (by decide) bound) link
  exact ⟨pad (descend (a:=seqFormula (0:Fin 3) 1 2) O .arrow h₁ vp vz zp h.hist) (by omega),
    pad (descend (a:=agrees) O (.every .arrow) h₂ vp vz zp h.common) (by omega),
    pad give (by omega),
    pad (descend (a:=entry (0:Fin 3) 1 2) O .arrow bound vp vz zp h.rule) (by omega)⟩

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionCandidate

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionMoves
section


/-! # A dense family of legal prefix moves supplies all the rows -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (three)
open Force (Site Pf edge checkAt pad ap carry comp carryValid carryEdge)
open DC.First
open HeadForcing.Dependent (History)
open Atoms.EqLogic (eqAt memAt)
open Decide (carryCheck)
open Decide.Graph (carryPair)
open Q5Bounds.Choice (solution)

variable {n : Nat} {Γ : List (HF.Formula n)}
  {w : Site n} {q η Y B F S X T t : Fin n}

def Moves (Γ : List (HF.Formula n)) (w : Site n) (q η T X Y B F S : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ v a i, Pf Δ (Force.valid (w.map f) v) 512 → Pf Δ (edge (w.map f) v (f q)) (2^239) →
      Pf Δ (.mem a (f η)) 24 → Pf Δ (checkAt i a) 24 →
      (∀ {k} {Ξ : List (HF.Formula k)} {g : Fin m → Fin k}, Force.extend g Δ Ξ →
        ∀ p s b, Pf Ξ (Force.valid (w.map (g ∘ f)) p) 512 →
          Pf Ξ (edge (w.map (g ∘ f)) p (g v)) (2^238+64) →
          Candidate Ξ (w.map (g ∘ f)) p (g i) (g (f T)) (g (f X)) (g (f Y))
            (g (f B)) (g (f F)) (g (f S)) s b →
          Pf Ξ .bot (2^249+2^245+160)) →
      Pf Δ .bot (2^249+2^247)

theorem Allocated.dense (tab : Allocated Γ w t η q Y B F S T)
    (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (E : Order.EqEnv Γ) (pair : Order.pairLaw n ∈ Γ)
    (zero : Pf Γ (ex (empty 0)) 512) (unq : Decide.CheckUnique.Small Γ)
    (vq : Pf Γ (Force.valid w q) 512) (parent : Pf Γ (checkAt t η) 512)
    (moves : Moves Γ w q η T X Y B F S) : Dense Γ w q η B X T := by
  intro m Δ f j v a i vv vq' lt ck answer
  refine moves j v a i vv vq' lt ck ?_
  intro k Ξ g l p s b vp pv row
  have jl := comp j l
  have o := O.map jl
  have pp := pad (ap (o.refl p) vp) (by decide : _ ≤ 2^239)
  refine Foundation.witness (k:=2^249+2^245) row.member (pad vp (by decide)) pp ?_
  intro d Θ h r z y vz zp act eq
  have lr := comp l r
  have all := comp jl r
  have vv₁ := carryValid lr vv
  have vp₁ := carryValid r vp
  have vq₁ := carryValid all vq
  have pv₁ := carryEdge r pv
  have vq₂ := carryEdge lr vq'
  have zv := chainJoin (O.map all) vv₁ vp₁ vz zp pv₁
  have zq := chainJoin (O.map all) vq₁ vv₁ vz zv vq₂
  have ck₁ := carryCheck lr ck
  have z₀ : Pf Θ (ex (empty 0)) 512 := carry all zero
  have proof := (row.map r).realize (a:=h (g a)) (tab.map all) (A.map all) (O.map all) (E.map all)
      (carryPair all pair) z₀ (Decide.CheckUnique.Small.map unq all)
      vp₁ vz (pad zp (by decide)) (pad zq (by decide)) (carryCheck all parent)
      (pad (carry lr lt) (by decide)) (pad ck₁ (by decide)) act eq
  exact answer lr z (h s) (h b) vz (pad zv (by decide)) proof

theorem Allocated.solve (tab : Allocated Γ w t η q Y B F S T)
    (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (E : Order.EqEnv Γ) (pair : Order.pairLaw n ∈ Γ)
    (zero : Pf Γ (ex (empty 0)) 512) (unq : Decide.CheckUnique.Small Γ)
    (vq : Pf Γ (Force.valid w q) 512) (parent : Pf Γ (checkAt t η) 512)
    (hist : Pf Γ (History w q t X T) (2^249)) (moves : Moves Γ w q η T X Y B F S) :
    Pf Γ (tr q w.carrier w.order (three B X t) solution) (2^250) :=
  Dense.solution (tab.dense A O E pair zero unq vq parent moves) A O E vq parent hist

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionMoves

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionPathLaws
section



/-! # Ground laws for constructing the checked path name -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CutoffCompactness ScopeCalculus MoveLive
open CodeInduction
open CodeInduction.Quot
open GraphKit (depth depth_rename)
open Force (Pf K)
open Hierarchy.FirstHead (powerLaw)
open GroundRules (Ready Rule)
open Source.Forcing.Realize.Critical
open Source.Forcing.Realize.Critical.Local.Vacant (emptySet groundEmpty)
open private Stored.grow from Hub.ForcingGraphEntrySet
open private depthClose from Hub.CodeSitePowerShortEarlier

def emptyRule : Rule :=
  ⟨0,emptySet,by decide,by decide,5961,145,groundEmpty,by decide,by decide⟩

def powerRule : Rule :=
  ⟨0,powerLaw,by decide,by decide,32768,14147,Hierarchy.Power.ground,by decide,by decide⟩

def unionRule : Rule :=
  ⟨0,PureZFCore.sentence .union,by decide,by decide,32768,14249,RawUnion.ground,by decide,by decide⟩

def extRule : Rule :=
  ⟨0,PureZFCore.sentence .extensionality,by decide,by decide,
     16000,14017,Hierarchy.extensionality,by decide,by decide⟩

def checkRule : Rule :=
  Rule.induct Decide.CheckUnique.predicate (by decide)
    ((Decide.CheckUnique.claimDepth 0).trans (by decide))

def rules : List Rule := [test.rule, emptyRule, powerRule, unionRule, extRule, checkRule]

def theory : List (HF.Formula 7) := rules.map (fun r => Order.closed 7 r.sentence)

theorem paid : Shared theory := by
  refine ⟨liveSeven,?_⟩
  intro p hp
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hp
  rw [Line.read_ambient,Order.closed,Local.ambientRename,
    show (nm ∘ seven) ∘ (Fin.elim0 : Fin 0 → Fin 7) = Fin.elim0 from funext fun i => i.elim0]
  exact Stored.grow (atRanks (GroundRules.atInput rules z hz))

theorem cost (p : HF.Formula 7) (hp : p ∈ theory) : price p ≤ K := by
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hp
  have h := z.safe
  rw [price,Order.closed,depth_rename,GroundRules.Rule.sentence,depthClose]
  unfold K
  omega

theorem len : theory.length = 6 := rfl

variable {n : Nat} {Γ : List (HF.Formula n)}

theorem vacant (h : Ready Γ rules) : Pf Γ (ex (empty 0)) 512 :=
  Force.get (h emptyRule (.tail _ (.head _)))

theorem pwr (h : Ready Γ rules) : Order.closed n powerLaw ∈ Γ :=
  h powerRule (.tail _ (.tail _ (.head _)))

theorem unions (h : Ready Γ rules) : Atoms.Equation.Unions Γ :=
  h unionRule (.tail _ (.tail _ (.tail _ (.head _))))

theorem unique (h : Ready Γ rules) (E : Order.EqEnv Γ) : Decide.CheckUnique.Small Γ :=
  Decide.CheckUnique.derive E (h extRule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (h checkRule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionPathLaws

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionListing
section


/-! # Reducing the path response to a listing and prefix induction

The supplier may strengthen the condition before choosing the listing.
The generic construction chooses a name T at that condition for every
accepted row. It remains to verify the history and obtain legal moves
along its prefixes. The supplier also has the registrations for applying
the same construction at shorter lengths.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit.Premise (atIndex)
open Force (Site Pf K pad comp carry)
open HeadForcing.Dependent (History)
open Decide.Graph (carryPair)
open GroundRules (Ready)

variable {n : Nat} {Γ : List (HF.Formula n)} {Φ : List (HF.Formula 7)}

def Finish (Γ : List (HF.Formula n)) (w : Site n) (q t η B X : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ v Y F S, Pf Δ (Force.valid (w.map f) v) 512 →
      Pf Δ (Force.edge (w.map f) v (f q)) (2^249) →
      (∀ {k} {Ξ : List (HF.Formula k)} {g : Fin m → Fin k}, Force.extend g Δ Ξ →
        ∀ T, Allocated Ξ (w.map (g ∘ f)) (g (f t)) (g (f η)) (g v) (g Y) (g (f B)) (g F) (g S) T →
         Pf Ξ (History (w.map (g ∘ f)) (g v) (g (f t)) (g (f X)) T) (2^249) ∧
           Moves Ξ (w.map (g ∘ f)) (g v) (g (f η)) T (g (f X)) (g Y) (g (f B)) (g F) (g S)) →
      Pf Δ .bot (2^250+1300)

theorem finish {q t η C D B X : Fin n} (r : Ready Γ rules)
    (E : Order.EqEnv Γ) (pair : Order.pairLaw n ∈ Γ)
    (A : Foundation.Data Γ ⟨C,D,q⟩) (O : Force.Preorder Γ ⟨C,D,q⟩)
    (check : Pf Γ (Force.checkAt t η) 120) (reply : AcceptPath Γ q t η C D B X) :
    Finish Γ ⟨C,D,q⟩ q t η B X := by
  intro m Δ f j v Y F S vv vq use
  let w : Site n := ⟨C,D,q⟩
  have r₁ := r.map j
  refine pad (allocate (d:=2^250+5) r₁ (.head _) (w.map f) (f t) (f η) v Y (f B) F S
    (E.map j) (carryPair j pair) (unions r₁) (pwr r₁) (vacant r₁) ?_) (by decide)
  intro k Ξ g l T a
  obtain ⟨hist,moves⟩ := use l T a
  have all := comp j l
  have vv₁ := Force.carryValid l vv
  have vq₁ := Force.carryEdge l vq
  have r₂ := r.map all
  have e := E.map all
  have ct := Decide.carryCheck all check
  refine reply (f:=g ∘ f) all (g v) T vv₁ vq₁ hist ?_
  exact Allocated.dense (w:=w.map (g ∘ f)) (X:=g (f X)) a (A.map all) (O.map all) e
    (carryPair all pair) (vacant r₂) (unique r₂ e) vv₁ (pad ct (by decide)) moves

def Listing (Φ : List (HF.Formula 7)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {f : Fin 7 → Fin n}, Force.extend f Φ Γ →
    Ready Γ rules →
    Initial.Context Γ (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) →
    Pf Γ (atIndex GraphKit.Orders.both (f 5)) (2^241) →
    ∀ p t η r x C B T C' B' r' x' q,
    LocalFailure Γ (f 1) (f 5) p t η r x C B T →
    Images Γ (f 0) C B r x (f 6) C' B' r' x' →
    SiteAt Γ C B (f 5) → SiteAt Γ C' B' (f 6) →
    Pf Γ (.mem q C) 0 → Pf Γ (entry B q p) (2^239+32) →
    Pieces Γ q C B r x t →
    Foundation.Data Γ ⟨C,B,q⟩ → Foundation.Data Γ ⟨C',B',q⟩ →
    Pf Γ (.mem q C') 0 → Finish Γ ⟨C',B',q⟩ q t η r' x' →
    Pf Γ .bot (2^250+2^248)

theorem Listing.paths (a : Listing Φ) : Paths (theory ++ Φ) := by
  intro n Γ f i c o p t η r x C B T C' B' r' x' q z im low high v qp parts A H valid reply
  have j : Force.extend f Φ Γ := fun _ h => i _ (List.mem_append_right _ h)
  have h : Ready Γ rules := (GroundRules.ready rules Φ).map i
  exact a j h c o p t η r x C B T C' B' r' x' q z im low high v qp parts A H valid
    (finish h c.upper.eq c.upper.pairs H (high.pre q) z.check reply)

theorem ofListing (s : Shared Φ) (priceOK : ∀ p ∈ Φ, price p ≤ K)
    (lengthOK : Φ.length ≤ 2^235) (stable : Stable Φ) (a : Listing Φ) : DC.Exclusion := by
  refine ofPaths (Shared.append paid s) ?_ ?_
    (by have z : Stable theory := Stable.closedMap rules _; exact fun {_} f g e => Stable.append z stable f g e) a.paths
  · intro p h
    exact (List.mem_append.mp h).elim (cost p) (priceOK p)
  · rw [List.length_append,len]; omega

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionListing

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionPathSupply
section



/-! # Paying for arbitrary check witnesses in the shared context -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CutoffCompactness ScopeCalculus MoveLive
open CodeInduction
open CodeInduction.Quot
open GraphKit (depth depth_rename)
open Force (Site Pf K)
open Hierarchy.FirstHead.CheckLow.Build (allChecks)
open GroundRules (Ready)
open Source.Forcing.Realize.Critical
open HeadForcing.Dependent.Transition
open private Stored.grow from Hub.ForcingGraphEntrySet

variable {n : Nat} {Γ : List (HF.Formula n)} {Φ : List (HF.Formula 7)} {w : Site n}

def checked (Φ : List (HF.Formula 7)) := Order.closed 7 allChecks :: Φ

theorem useChecks {f : Fin 7 → Fin n}
    (j : Force.extend f (checked Φ) Γ) (h : Ready Γ rules)
    (E : Order.EqEnv Γ) (pair : Order.pairLaw n ∈ Γ)
    (A : Foundation.Data Γ w) (O : Force.Preorder Γ w) : Short.Rules Γ w :=
  ⟨A,O,E,pair,vacant h,unique h E, HeadForcing.Checks.map (Γ:=checked Φ) (.head _) j⟩

private theorem paidChecks (s : Shared Φ) : Shared (checked Φ) := by
  refine ⟨s.live,?_⟩
  intro p hp
  rcases List.mem_cons.mp hp with rfl|hp
  · rw [Line.read_ambient,Order.closed,Local.ambientRename,
      show (nm ∘ seven) ∘ (Fin.elim0 : Fin 0 → Fin 7) = Fin.elim0 from funext fun i => i.elim0]
    exact Stored.grow (atRanks Hierarchy.FirstHead.CheckLow.Build.atSetup)
  exact s.facts p hp

theorem ofChecked (s : Shared Φ) (cost : ∀ p ∈ Φ, price p ≤ K)
    (len : Φ.length ≤ 2^234) (stable : Stable Φ) (a : Listing (checked Φ)) : DC.Exclusion := by
  refine ofListing (paidChecks s) ?_ ?_
    (Stable.consClosed _ stable) a
  · intro p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · exact capGap (by rw [Order.closed,depth_rename]; decide +kernel)
    exact cost p hp
  · rw [checked,List.length_cons]; omega

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionPathSupply

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryFunctional
section








/-! # Functionality at arbitrary refinements -/
set_option pp.maxSteps 2000
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three two)
open Force (Pf Site pad get ap carry comp checkAt edge carryEdge carryValid)
open DC.First
open GraphKit (depth)
open HeadForcing.Dependent (History Link openEx openBoth)
open HeadForcing.Dependent.Transition
open Atoms.EqLogic (eqAt memAt carryEq)
open Q5Bounds.Theory (ordinalFormula)
open Decide (carryCheck)
open Foundation (carryMem)

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {q p r s t x y z a b i j u v Y B F S σ T η : Fin n}

/-- Equality of two legal histories at a common checked length. -/
def UniqueLegal (Γ : List (HF.Formula n)) (w : Site n) (q η Y B F S : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ p a i s t, Pf Δ (Force.valid (w.map f) p) 512 →
      Pf Δ (edge (w.map f) p (f q)) (2^241) →
      Pf Δ (.mem a (f η)) 512 → Pf Δ (checkAt i a) 512 →
      Pf Δ (legalAt (w.map f) p s i (f Y) (f B) (f F) (f S)) (2^245) →
      Pf Δ (legalAt (w.map f) p t i (f Y) (f B) (f F) (f S)) (2^245) →
      Pf Δ (eqAt (w.map f) p s t) (2^248+2^246+2^242)

/-- Equality of two least-listed moves from the same history. -/
def UniquePick (Γ : List (HF.Formula n)) (w : Site n) (q Y B F S : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ p s x y, Pf Δ (Force.valid (w.map f) p) 512 →
      Pf Δ (edge (w.map f) p (f q)) (2^241) →
      Pf Δ (pickAt (w.map f) p s x (f Y) (f B) (f F) (f S)) (2^248+2^245) →
      Pf Δ (pickAt (w.map f) p s y (f Y) (f B) (f F) (f S)) (2^248+2^245) →
      Pf Δ (eqAt (w.map f) p x y) (2^248+2^246)

def Single (Γ : List (HF.Formula n)) (w : Site n) (q T : Fin n) (d : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ p i x y, Pf Δ (Force.valid (w.map f) p) 512 →
      Pf Δ (edge (w.map f) p (f q)) (2^239) →
      Pf Δ (Link (w.map f) p (f T) i x) (2^240) →
      Pf Δ (Link (w.map f) p (f T) i y) (2^240) →
      Pf Δ (eqAt (w.map f) p x y) d

theorem UniqueLegal.map (h : UniqueLegal Γ w q η Y B F S) (k : Force.extend f Γ Δ) :
    UniqueLegal Δ (w.map f) (f q) (f η) (f Y) (f B) (f F) (f S) :=
  fun l => h (comp k l)

theorem UniquePick.map (h : UniquePick Γ w q Y B F S) (k : Force.extend f Γ Δ) :
    UniquePick Δ (w.map f) (f q) (f Y) (f B) (f F) (f S) :=
  fun l => h (comp k l)

open private Short.rawLinkSlots from Hub.CodeSitePowerCommonRows

private theorem toEq {k : Nat} {ρ : Fin k → Fin n} {u v : Fin k}
    (h : Pf Γ (eqAt w p (ρ u) (ρ v)) d) :
    Pf Γ (tr p w.carrier w.order ρ (.eq u v)) d := h

private theorem fromEq {k : Nat} {ρ : Fin k → Fin n} {u v : Fin k}
    (h : Pf Γ (tr p w.carrier w.order ρ (.eq u v)) d) :
    Pf Γ (eqAt w p (ρ u) (ρ v)) d := h

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

theorem Single.force (h : Single Γ w q T d)
    (O : Force.Preorder Γ w) (vq : Pf Γ (Force.valid w q) 512) (t X : Fin n) :
    Pf Γ (tr q w.carrier w.order (three T t X) (functional 0)) (d+10+10+4+4+4) := by
  apply introEvery (by decide +kernel)
  intro n₁ Γ₁ f₁ k₁ i
  apply introEvery (by decide +kernel)
  intro n₂ Γ₂ f₂ k₂ x
  apply introEvery (by decide +kernel)
  intro n₃ Γ₃ f₃ k₃ y
  apply introAt _ (by decide +kernel)
  intro n₄ Γ₄ f₄ k₄ r vr rq rx
  apply introAt _ (by decide +kernel)
  intro n₅ Γ₅ f₅ k₅ p vp pr py
  have k := comp (comp (comp (comp k₁ k₂) k₃) k₄) k₅
  have o := O.map k
  have live := pad vp (by decide : 0 ≤ 512)
  have old := pad (carry k₅ vr) (by decide : 0 ≤ 512)
  have pq := chainJoin o (carryValid k vq) old live pr (carry k₅ rq)
  rw [Short.rawLinkSlots] at rx py
  have rx' := Short.carryLink (w:=w.map (f₄ ∘ f₃ ∘ f₂ ∘ f₁)) k₅ rx
  have px := Short.belowLink o old live (pad pr (by decide)) rx'
  let ρ : Fin 6 → Fin n₃ := Fin.cases y (f₃ ∘ Fin.cases x (f₂ ∘ Fin.cases i (f₁ ∘ three T t X)))
  refine toEq (ρ:=f₅ ∘ f₄ ∘ ρ) (u:=1) (v:=0) (w:=w.map (f₅ ∘ f₄ ∘ f₃ ∘ f₂ ∘ f₁)) ?_
  exact h k p (f₅ (f₄ (f₃ (f₂ i)))) (f₅ (f₄ (f₃ x))) (f₅ (f₄ y)) live
    (pad pq (by decide)) (pad px (by decide)) (pad py (by decide))

private def singleF : HF.Formula 6 :=
  .imp (entry 3 2 1) (.imp (entry 3 2 0) (.eq 1 0))

theorem atSingle (O : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (pq : Pf Γ (edge w p q) e)
    (one : Pf Γ (tr q w.carrier w.order (three F S Y) (functional 0)) d)
    (ix : Pf Γ (Link w p F i x) (2^247)) (iy : Pf Γ (Link w p F i y) (2^247)) :
    Pf Γ (eqAt w p x y) (max (max d e) (2^247)+16) := by
  have a := everyAt (φ:=.all (.all singleF)) (by decide +kernel) one i
  have b := everyAt (φ:=.all singleF) (by decide +kernel) a x
  have c := everyAt (φ:=singleF) (by decide +kernel) b y
  let ρ : Fin 6 → Fin n := Fin.cases y (Fin.cases x (Fin.cases i (three F S Y)))
  have hi : Pf Γ (tr p w.carrier w.order ρ (entry 3 2 1)) (2^247) := by
    rw [Short.linkSlots (w:=w)]; exact ix
  have hj : Pf Γ (tr p w.carrier w.order ρ (entry 3 2 0)) (2^247) := by
    rw [Short.linkSlots (w:=w)]; exact iy
  have l := applyAt (σ:=ρ) (a:=entry 3 2 1) (b:=.imp (entry 3 2 0) (.eq 1 0))
    (by decide +kernel) c vp pq hi
  have r := applyAt (by decide +kernel) l vp (ap (O.refl p) vp) hj
  exact pad (fromEq (w:=w) (ρ:=ρ) (u:=1) (v:=0) r) (by omega)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end

/-! # Recovering the checked least index of a forced move -/
set_option pp.maxSteps 2000
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three two)
open Force (Pf Site pad get ap carry comp checkAt edge carryEdge carryValid)
open DC.First
open GraphKit (depth)
open HeadForcing.Dependent (History Link openEx openBoth)
open HeadForcing.Dependent.Transition
open Atoms.EqLogic (eqAt memAt carryEq)
open Q5Bounds.Theory (ordinalFormula)
open Decide (carryCheck)
open Foundation (carryMem)

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {q p r s t x y z a b i j u v Y B F S σ T η : Fin n}

open HeadForcing.Normal (takeMember readMember)
open private Short.rawLinkSlots from Hub.CodeSitePowerCommonRows
open private lower from Hub.CodeSiteBuildRows
open private Q5Bounds.Choice.SetForcing.Paths.availableF from Q5Bounds.Choice.LongPaths

namespace Least

def noneBefore : HF.Formula 7 := .all (.imp (.mem 0 1)
  (.imp (Q5Bounds.Choice.SetForcing.Paths.availableF 4 5 6 2 0) .bot))

def indexed : HF.Formula 7 := andF (entry 5 0 2) noneBefore
def witnessF : HF.Formula 7 := andF (.mem 0 6) indexed
def afterMem : HF.Formula 6 := andF (entry 3 0 1) (ex witnessF)

structure Choice (Γ : List (HF.Formula n)) (w : Site n) (p s x Y B F S σ a i : Fin n) (d : Nat) : Prop where
  lt : Pf Γ (.mem a σ) 24
  ck : Pf Γ (checkAt i a) 24
  member : Pf Γ (memAt w p x Y) d
  move : Pf Γ (Link w p B s x) d
  listed : Pf Γ (Link w p F i x) d
  first : Pf Γ (tr p w.carrier w.order (Fin.cases i (slots s x Y B F S)) noneBefore) d

theorem mapArgs (f : Fin n → Fin m) :
    f ∘ Fin.cases i (slots s x Y B F S) =
      Fin.cases (f i) (slots (f s) (f x) (f Y) (f B) (f F) (f S)) := by
  rw [← slotsMap]
  exact funext (Fin.cases rfl fun _ => rfl)

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

theorem Choice.map (h : Choice Γ w p s x Y B F S σ a i d) (k : Force.extend f Γ Δ) :
    Choice Δ (w.map f) (f p) (f s) (f x) (f Y) (f B) (f F) (f S) (f σ) (f a) (f i) d := by
  have u := carryAt k h.first
  rw [mapArgs] at u
  exact ⟨carry k h.lt,carryCheck k h.ck,carryMem k h.member,Short.carryLink k h.move,
    Short.carryLink k h.listed,u⟩

theorem Choice.below (h : Choice Γ w p s x Y B F S σ a i (2^246))
    (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (vq : Pf Γ (Force.valid w q) 512) (qp : Pf Γ (edge w q p) (2^240)) :
    Choice Γ w q s x Y B F S σ a i (2^247) := by
  let l := edge w q p
  have k := Force.addContext Γ l
  have L : Short.Rules (l :: Γ) w := C.map k
  have v := Order.extra l vp
  have u := Order.extra l vq
  have e : Pf (l :: Γ) (edge w q p) (2^239) := get List.mem_cons_self
  have g := Short.belowLink L.O v u e (Order.extra l h.move)
  have t := Short.belowLink L.O v u e (Order.extra l h.listed)
  have sm : depth noneBefore ≤ 140 := by decide +kernel
  have z := descend (a:=noneBefore) L.O (.every .arrow) sm v u e (Order.extra l h.first)
  exact ⟨h.lt,h.ck,pad (lower C.A vp vq qp h.member) (by decide),
    pad (g.inlineProof qp) (by decide),pad (t.inlineProof qp) (by decide),
    pad (z.inlineProof qp) (by omega)⟩

private theorem transport (C : Short.Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (vq : Pf Γ (Force.valid w q) 512)
    (qp : Pf Γ (edge w q p) 512) (eq : Pf Γ (eqAt w q i j) 512)
    (h : Pf Γ (tr p w.carrier w.order (Fin.cases i (slots s x Y B F S)) indexed) 0) :
    Pf Γ (tr q w.carrier w.order (Fin.cases j (slots s x Y B F S)) indexed) (2^246) := by
  have sm : depth indexed ≤ 140 := by decide +kernel
  let ρ := slots s x Y B F S
  have self (a : Fin 6) : Pf Γ (eqAt w q (ρ a) (ρ a)) (2^245) :=
    pad (ap (C.A.here.refl q (ρ a)) vq) (by decide)
  have same : EqualAt Γ w q (Fin.cases i ρ) (Fin.cases j ρ) (2^245) :=
    ⟨Fin.cases (pad eq (by decide)) self,
      Fin.cases (pad (C.A.symmetry vq eq) (by decide)) self⟩
  have u := descend (a:=indexed) C.O .arrow sm vp vq (pad qp (by decide)) h
  exact pad (ap (same.transfer C.A vq (by decide) sm) u) (by omega)

set_option maxHeartbeats 560000 in
private theorem readIndex (C : Short.Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (ck : Pf Γ (checkAt S σ) 512)
    (h : Pf Γ (tr p w.carrier w.order (slots s x Y B F S) (ex witnessF)) 0)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ r a i, Pf Δ (Force.valid (w.map f) r) 512 → Pf Δ (edge (w.map f) r (f p)) (2^239+32) →
        Pf Δ (.mem a (f σ)) 24 → Pf Δ (checkAt i a) 24 →
        Pf Δ (Link (w.map f) r (f F) i (f x)) (2^240) →
        Pf Δ (tr r (f w.carrier) (f w.order)
            (Fin.cases i (slots (f s) (f x) (f Y) (f B) (f F) (f S))) noneBefore) 0 →
        Pf Δ .bot e) : Pf Γ .bot (max e (2^246)+320) := by
  let k := max e (2^246)
  refine pad (openEx (e:=k+280) C.O vp (by decide +kernel) h ?_) (by unfold k; omega)
  intro n₁ Γ₁ f₁ j₁ u l vu up hl
  have v₁ := pad vu (by decide : 0 ≤ 512)
  have L := C.map j₁
  rw [slotsMap] at hl
  refine pad (takeMember (e:=k+250) (j:=0) (u:=6) (b:=indexed) L.A L.O v₁
    (by decide +kernel) hl ?_) (by unfold k; omega)
  intro n₂ Γ₂ f₂ j₂ v vv vu' mem row
  have path := comp j₁ j₂
  have v₂ := pad vv (by decide : 0 ≤ 512)
  have M := C.map path
  have v₁' := carryValid j₂ v₁
  have vp' := chainJoin M.O (carryValid path vp) v₁' v₂ vu' (carryEdge j₂ up)
  rw [mapArgs] at row
  refine pad (readMember (e:=k+30) (y:=f₂ l) M.E M.O v₂ (carryCheck path ck) mem ?_)
    (by unfold k; omega)
  intro n₃ Γ₃ f₃ j₃ q a i vq qv lt hi same
  have path' := comp path j₃
  have N := C.map path'
  have v₂' := carryValid j₃ v₂
  have qp := chainJoin N.O (carryValid path' vp) v₂' vq qv (carryEdge j₃ vp')
  have old := carryAt j₃ row
  rw [mapArgs] at old
  have new := transport N v₂' vq qv same old
  refine pad (openBoth (a:=entry (5:Fin 7) 0 2) (b:=noneBefore) (e:=e)
    N.O vq .arrow (by decide +kernel) new ?_) (by unfold k; omega)
  intro n₄ Γ₄ f₄ j₄ r vr rq listed first
  have all := comp path' j₄
  have v₄ := pad vr (by decide : 0 ≤ 512)
  have q₁ := carryValid j₄ vq
  have rp := chainJoin (C.O.map all) (carryValid all vp) q₁ v₄ rq (carryEdge j₄ qp)
  rw [mapArgs] at first
  rw [Short.rawLinkSlots] at listed
  exact go all r (f₄ a) (f₄ i) v₄ (pad rp (by decide)) (carry j₄ lt) (carryCheck j₄ hi) listed first

private theorem readAtIndex (C : Short.Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (ck : Pf Γ (checkAt S σ) 512)
    (m : Pf Γ (memAt w p x Y) (2^245))
    (step : Pf Γ (Link w p B s x) (2^240))
    (h : Pf Γ (tr p w.carrier w.order (slots s x Y B F S) (ex witnessF)) 0)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ r a i, Pf Δ (Force.valid (w.map f) r) 512 → Pf Δ (edge (w.map f) r (f p)) (2^239+32) →
        Choice Δ (w.map f) r (f s) (f x) (f Y) (f B) (f F) (f S) (f σ) a i (2^246) →
        Pf Δ .bot e) : Pf Γ .bot (max e (2^246)+320) := by
  refine readIndex C vp ck h ?_
  intro l Ξ g j r a i vr rp lt ci listed first
  have D := C.map j
  have v := carryValid j vp
  have old := Short.carryLink j step
  let P := edge (w.map g) r (g p)
  have O : Force.Preorder (P :: Ξ) (w.map g) := D.O.map (Force.addContext Ξ P)
  have below := Short.belowLink O (Order.extra P v)
    (Order.extra P vr) (get List.mem_cons_self) (Order.extra P old)
  have low := lower D.A v vr rp (carryMem j m)
  exact go j r a i vr rp ⟨lt,ci,pad low (by decide),
    pad (below.inlineProof rp) (by decide),pad listed (by decide),pad first (by decide)⟩

private theorem pickShape :
    pick = andF (.mem 1 2) afterMem := rfl

set_option maxHeartbeats 620000 in
theorem readPick (C : Short.Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (ck : Pf Γ (checkAt S σ) 512)
    (h : Pf Γ (pickAt w p s x Y B F S) d)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ r a i, Pf Δ (Force.valid (w.map f) r) 512 → Pf Δ (edge (w.map f) r (f p)) (2^240) →
        Choice Δ (w.map f) r (f s) (f x) (f Y) (f B) (f F) (f S) (f σ) a i (2^246) →
        Pf Δ .bot e) : Pf Γ .bot (max (max d e) (2^246)+420) := by
  let k := max (max d e) (2^246)
  rw [pickAt,pickShape] at h
  refine pad (takeMember (e:=k+370) (σ:=slots s x Y B F S) (b:=afterMem) (j:=1) (u:=2) C.A C.O vp
    (by decide +kernel) h ?_) (by unfold k; omega)
  intro n₁ Γ₁ f₁ j₁ u vu up member rest
  have v₁ := pad vu (by decide : 0 ≤ 512)
  have L := C.map j₁
  rw [slotsMap] at rest
  unfold afterMem at rest
  refine pad (openBoth (e:=k+320) (a:=entry (3:Fin 6) 0 1) (b:=ex witnessF) L.O v₁
    .arrow (by decide +kernel) rest ?_) (by unfold k; omega)
  intro n₂ Γ₂ f₂ j₂ v vv vu' step row
  have path := comp j₁ j₂
  have v₂ := pad vv (by decide : 0 ≤ 512)
  have M := C.map path
  have v₁' := carryValid j₂ v₁
  have vp' := chainJoin M.O (carryValid path vp) v₁' v₂ vu' (carryEdge j₂ up)
  have old := carryMem j₂ member
  have m := lower M.A v₁' v₂ vu' old
  rw [slotsMap] at row
  rw [Short.rawLinkSlots] at step
  have checked := carryCheck path ck
  refine pad (readAtIndex (e:=e) (s:=f₂ (f₁ s)) (x:=f₂ (f₁ x)) (Y:=f₂ (f₁ Y))
    (B:=f₂ (f₁ B)) (F:=f₂ (f₁ F)) M v₂ checked (pad m (by decide)) step row ?_)
      (by unfold k; omega)
  intro n₃ Γ₃ f₃ j₃ r a i vr rv choice
  have all := comp path j₃
  have v₂' := carryValid j₃ v₂
  have rp := chainJoin (C.O.map all) (carryValid all vp) v₂' vr rv (carryEdge j₃ vp')
  exact go all r a i vr (pad rp (by decide)) choice

end Least

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end

/-! # Comparing the two least indices -/
set_option pp.maxSteps 2000
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three two)
open Force (Pf Site pad get ap carry comp checkAt edge carryEdge carryValid)
open DC.First
open GraphKit (depth)
open HeadForcing.Dependent (History Link openEx openBoth)
open HeadForcing.Dependent.Transition
open Atoms.EqLogic (eqAt memAt carryEq)
open Q5Bounds.Theory (ordinalFormula)
open Decide (carryCheck)
open Foundation (carryMem)

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {q p r s t x y z a b i j u v Y B F S σ T η : Fin n}

open private reverseEq from Hub.CodeInitialExclusionPick
namespace Least

open private Q5Bounds.Choice.SetForcing.Paths.availableF from Q5Bounds.Choice.LongPaths
open Order.Compose.Joint.Ordinals (Inputs)

private def available : HF.Formula 8 :=
  Q5Bounds.Choice.SetForcing.Paths.availableF 4 5 6 2 0

private theorem asMem {k : Nat} {ρ : Fin k → Fin n} {u v : Fin k}
    (h : Pf Γ (memAt w p (ρ u) (ρ v)) d) :
    Pf Γ (tr p w.carrier w.order ρ (.mem u v)) d := h

private theorem asBot {k : Nat} {ρ : Fin k → Fin n} {C D : Fin n}
    (h : Pf Γ (tr p C D ρ .bot) d) : Pf Γ .bot d := h

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

private theorem readyAt {ρ : Fin 8 → Fin n}
    (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (h : Choice Γ w p (ρ 2) x (ρ 4) (ρ 5) (ρ 6) S σ a (ρ 0) (2^247)) :
    Pf Γ (tr p w.carrier w.order ρ available) (2^247+4700) := by
  let τ : Fin 9 → Fin n := Fin.cases x ρ
  let P := entry (6:Fin 9) 3 0
  let Q := entry (7:Fin 9) 1 0
  have l : Pf Γ (tr p w.carrier w.order τ P) (2^247) := by
    unfold P
    rw [Short.linkSlots (w:=w)]; exact h.move
  have r : Pf Γ (tr p w.carrier w.order τ Q) (2^247) := by
    unfold Q
    rw [Short.linkSlots (w:=w)]; exact h.listed
  have both := forceBoth (P:=P) (S:=Q) C.A C.O vp (.inl .arrow) .arrow
    (by unfold P Q; decide +kernel) l r
  have together := forceBoth (σ:=τ) (P:=.mem 0 5) (S:=andF P Q) C.A C.O vp
    (.inr ⟨0,5,rfl⟩) .arrow (by unfold P Q; decide +kernel)
    (asMem (w:=w) (ρ:=τ) (u:=0) (v:=5) h.member) both
  exact forceEx (φ:=andF (.mem 0 5) (andF P Q)) (σ:=ρ) (i:=x) C.O vp
    .arrow (by unfold P Q; decide +kernel) together

private theorem excludes (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (l : Choice Γ w p s x Y B F S σ a i (2^247))
    (r : Choice Γ w p s y Y B F S σ b j (2^247)) :
    Pf Γ (Force.N (.mem a b)) (2^247+4720) := by
  let P := HF.Formula.mem a b
  have K := C.map (Force.addContext Γ P)
  have act := Decide.Graph.realiseAt w p K.E K.pair K.zero K.uniq
    (Order.extra P (pad r.ck (by decide))) (get List.mem_cons_self)
    (Order.extra P (pad l.ck (by decide)))
  have mem := Decide.childMember K.A (Order.extra P vp) act
  let ρ : Fin 8 → Fin n := Fin.cases i (Fin.cases j (slots s y Y B F S))
  have ready := readyAt (ρ:=ρ) C vp l
  have top := everyAt (φ:=.imp (.mem 0 1) (.imp available .bot))
    (by decide +kernel) r.first i
  have pp := ap (C.O.refl p) vp
  have no := applyAt (σ:=ρ) (a:=.mem 0 1) (b:=.imp available .bot) (by decide +kernel)
    (Order.extra P top) (Order.extra P vp) (Order.extra P pp)
    (asMem (w:=w) (ρ:=ρ) (u:=0) (v:=1) mem)
  have bad := applyAt (a:=available) (b:=.bot) (by decide +kernel) no
    (Order.extra P vp) (Order.extra P pp) (Order.extra P ready)
  have b₀ : Pf (P :: Γ) .bot (2^247+4710) := pad (asBot bad) (by decide)
  exact b₀.impI.enlarge (of_decide_eq_true rfl) (by decide)

private theorem sameIndex (K : Inputs Γ) (ol : Pf Γ (ordinalFormula σ) 512)
    (l : Pf Γ (.mem a σ) 24) (r : Pf Γ (.mem b σ) 24)
    (lr : Pf Γ (Force.N (.mem a b)) (2^247+4720))
    (rl : Pf Γ (Force.N (.mem b a)) (2^247+4720)) :
    Pf Γ (.eq a b) (2^247+4800) := by
  let P := ordinalFormula σ
  have j := Force.addContext Γ P
  have o : Pf (P :: Γ) (ordinalFormula σ) 0 := get List.mem_cons_self
  have u := Order.Compose.ordinalDown o (Order.extra P l)
  have v := Order.Compose.ordinalDown o (Order.extra P r)
  have cmp := (K.map j).compare (pad u (by decide)) (pad v (by decide))
  exact pad (ap (ap (cmp.inlineProof ol) lr) rl) (by decide)

private theorem sameValue (C : Short.Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (ci : Pf Γ (checkAt i a) 24) (cj : Pf Γ (checkAt j b) 24)
    (same : Pf Γ (.eq a b) (2^247+4800))
    (pq : Pf Γ (edge w p q) (2^242))
    (one : Pf Γ (tr q w.carrier w.order (three F S Y) (functional 0)) (2^247))
    (ix : Pf Γ (Link w p F i x) (2^247))
    (jy : Pf Γ (Link w p F j y) (2^247)) :
    Pf Γ (eqAt w p x y) (2^248) := by
  let P := HF.Formula.eq a b
  let L := Link w p F i x
  have k := comp (Force.addContext Γ P) (Force.addContext (P :: Γ) L)
  have D : Short.Rules (L :: P :: Γ) w := C.map k
  have v := Order.extra L (Order.extra P vp)
  have e : Pf (L :: P :: Γ) (.eq a b) (Decide.J+10) := get (.tail _ List.mem_cons_self)
  have u := Decide.checkedEqual D.E (Decide.CheckUnique.Small.unique D.uniq)
    (pad (Order.extra L (Order.extra P ci)) (by decide))
    (pad (Order.extra L (Order.extra P cj)) (by decide)) e
  have ij := Decide.toForced D.E D.A v u
  have ji := reverseEq D.A v ij
  have self (z : Fin n) : Pf (L :: P :: Γ) (eqAt w p z z) (2^246) :=
    pad (ap (D.A.here.refl p z) v) (by decide)
  have eq : EqualAt (L :: P :: Γ) w p (three F i x) (three F j x) (2^246) :=
    ⟨Fin.cases (self F) (Fin.cases (pad ij (by decide)) (fun _ => self x)),
     Fin.cases (self F) (Fin.cases (pad ji (by decide)) (fun _ => self x))⟩
  have sm : depth (entry (0:Fin 3) 1 2) ≤ 140 := by decide +kernel
  have t := eq.transfer D.A v (by decide) sm
  have jx : Pf (L :: P :: Γ) (Link w p F j x) (2^247) :=
    pad (ap t (get (d:=0) List.mem_cons_self)) (by omega)
  have ans := atSingle D.O v (Order.extra L (Order.extra P pq))
    (Order.extra L (Order.extra P one)) jx (Order.extra L (Order.extra P jy))
  have sl : depth L ≤ 256 :=
    (Source.Forcing.Realize.Critical.forceDepth (entry (0:Fin 3) 1 2)
      p w.carrier w.order (three F i x)).trans (by decide +kernel)
  refine (same.cut ((Order.extra P ix).cut ans)).enlarge ?_ (by decide)
  have := Atoms.EqLogic.eqDepth w p x y
  unfold L at sl
  simp only [price,depth,Force.K]; omega

private theorem downPick (C : Short.Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (vq : Pf Γ (Force.valid w q) 512)
    (qp : Pf Γ (edge w q p) (2^241)) (h : Pf Γ (pickAt w p s x Y B F S) (2^248+2^245)) :
    Pf Γ (pickAt w q s x Y B F S) (2^248+2^245+2^243) := by
  let P := edge w q p
  have k := Force.addContext Γ P
  have sm : depth pick ≤ 140 := by decide +kernel
  have d := descend (a:=pick) (C.O.map k) .arrow sm (Order.extra P vp)
    (Order.extra P vq) (get List.mem_cons_self) (Order.extra P h)
  exact pad (d.inlineProof qp) (by omega)

private theorem pickMap (k : Force.extend f Γ Δ) (h : Pf Γ (pickAt w p s x Y B F S) d) :
    Pf Δ (pickAt (w.map f) (f p) (f s) (f x) (f Y) (f B) (f F) (f S)) d := by
  have r := carryAt k h
  rw [slotsMap] at r
  exact r

set_option maxHeartbeats 650000 in
theorem uniquePick (C : Short.Rules Γ w) (vq : Pf Γ (Force.valid w q) 512)
    (K : Inputs Γ) (ck : Pf Γ (checkAt S σ) 512) (ol : Pf Γ (ordinalFormula σ) 512)
    (listed : Pf Γ (tr q w.carrier w.order (three F S Y) (functional 0)) (2^247)) :
    UniquePick Γ w q Y B F S := by
  intro m Δ f k p s x y vp pq left right
  let budget := 2^248+2^245+2^244
  refine pad (Decide.regular (σ:=two x y) (d:=budget+1000) (C.A.map k) vp (.eq 0 1)
    (by decide) ?_) (by decide)
  intro n₁ Γ₁ f₁ j₁ u vu up deny
  rw [SetArithmetic.two_map] at deny
  have k₁ := comp k j₁
  have M := C.map k₁
  have vp₁ := carryValid j₁ vp
  have l := downPick M vp₁ vu (pad up (by decide)) (pickMap j₁ left)
  refine pad (readPick (e:=budget+500) M vu (carryCheck k₁ ck) l ?_) (by decide)
  intro n₂ Γ₂ f₂ j₂ v a i vv vu' l₁
  have k₂ := comp k₁ j₂
  have path := comp j₁ j₂
  have N := C.map k₂
  have vp₂ := carryValid path vp
  have vu₂ := carryValid j₂ vu
  have vp' := chainJoin N.O vp₂ vu₂ vv vu' (carryEdge j₂ up)
  have r := downPick N vp₂ vv (pad vp' (by decide)) (pickMap path right)
  refine pad (readPick (e:=budget) N vv (carryCheck k₂ ck) r ?_) (by decide)
  intro n₃ Γ₃ f₃ j₃ z b j vz zv r₁
  have all := comp k₂ j₃
  have D := C.map all
  have vv' := carryValid j₃ vv
  have l₂ := (l₁.map j₃).below D vv' vz zv
  have r₂ := r₁.below D vz vz (pad (ap (D.O.refl z) vz) (by decide))
  have ord : Pf Γ₃ (ordinalFormula ((f₃ ∘ f₂ ∘ f₁ ∘ f) σ)) 512 := by
    rw [← Order.Compose.renOrd]
    exact carry all ol
  have eq := sameIndex (K.map all) ord l₂.lt r₂.lt (excludes D vz l₂ r₂) (excludes D vz r₂ l₂)
  have v' := carryValid j₃ vp₂
  have zp := chainJoin D.O v' vv' vz zv (carryEdge j₃ vp')
  have zq := chainJoin D.O (carryValid all vq) v' vz zp (carryEdge (comp path j₃) pq)
  have one := carryAt all listed
  rw [SetArithmetic.three_map] at one
  have agree := sameValue D vz l₂.ck r₂.ck eq (pad zq (by decide)) one l₂.listed r₂.listed
  have vu₃ := carryValid (comp j₂ j₃) vu
  have zu := chainJoin D.O vu₃ vv' vz zv (carryEdge j₃ vu')
  have no := Decide.carryNotEq (w:=((w.map f).map f₁)) (comp j₂ j₃) deny
  exact pad (Decide.denyEq vz zu no agree) (by decide)

end Least

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end

/-! # The checked path is forced to be single-valued -/
set_option pp.maxSteps 2000
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three two)
open Force (Pf Site pad get ap carry comp checkAt edge carryEdge carryValid)
open DC.First
open GraphKit (depth)
open HeadForcing.Dependent (History Link openEx openBoth)
open HeadForcing.Dependent.Transition
open Atoms.EqLogic (eqAt memAt carryEq)
open Q5Bounds.Theory (ordinalFormula)
open Decide (carryCheck)
open Foundation (carryMem)

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {q p r s t x y z a b i j u v Y B F S σ T η : Fin n}


open private reverseEq from Hub.CodeInitialExclusionPick

theorem pickDepth : depth pick ≤ 140 := by decide +kernel
theorem legalDepth : depth legal ≤ 140 := by decide +kernel

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

/-- Open a legal-history witness and the associated move at one refinement. -/
theorem openNext (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (h : Pf Γ (nextAt w p i x Y B F S) d)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ r s, Pf Δ (Force.valid (w.map f) r) 512 → Pf Δ (edge (w.map f) r (f p)) (2^240) →
        Pf Δ (legalAt (w.map f) r s (f i) (f Y) (f B) (f F) (f S)) (2^240) →
        Pf Δ (pickAt (w.map f) r s (f x) (f Y) (f B) (f F) (f S)) 0 →
        Pf Δ .bot e) : Pf Γ .bot (max (max d e) (2^239)+60) := by
  let P := rename (slots (n:=7) 0 1 3 4 5 6) legal
  let Q := rename (slots (n:=7) 0 2 3 4 5 6) pick
  have sm : depth (ex (andF P Q)) ≤ 140 := by
    unfold P Q
    rw [← joined]
    exact nextDepth.trans (by decide)
  have sz : depth (andF P Q) ≤ 140 := by rw [GraphKit.depth_ex] at sm; omega
  unfold nextAt at h
  rw [joined] at h
  refine pad (openEx (a:=andF P Q) (e:=max e (2^239)+25) C.O vp sm h ?_) (by omega)
  intro m Δ f k v s vv low legal
  have v₁ := pad vv (by decide : 0 ≤ 512)
  refine pad (openBoth (a:=P) (b:=Q) (e:=e) (C.O.map k) v₁ .arrow sz legal ?_) (by omega)
  intro l Ξ g j r vr rv h₁ h₂
  have all := comp k j
  have live := pad vr (by decide : 0 ≤ 512)
  have v₂ := carryValid j v₁
  have rp := chainJoin (C.O.map all) (carryValid all vp) v₂ live rv (carryEdge j low)
  unfold P at h₁
  unfold Q at h₂
  rw [reindex,slotsMap] at h₁ h₂
  exact go all r (g s) live (pad rp (by decide)) h₁ h₂

/-- The two histories need only agree in forcing at the final comparison. -/
theorem changeHistory (C : Short.Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (eq : Pf Γ (eqAt w p s t) (2^248))
    (h : Pf Γ (pickAt w p s x Y B F S) (2^245)) :
    Pf Γ (pickAt w p t x Y B F S) (2^248+2^245) := by
  let k := 2^248+2^244
  have rev := reverseEq C.A vp eq
  have self (a : Fin n) : Pf Γ (eqAt w p a a) k :=
    pad (ap (C.A.here.refl p a) vp) (by decide)
  have same : EqualAt Γ w p (slots s x Y B F S) (slots t x Y B F S) k :=
    ⟨Fin.cases (pad eq (by decide)) (fun j => self (slots s x Y B F S j.succ)),
     Fin.cases (pad rev (by decide)) (fun j => self (slots s x Y B F S j.succ))⟩
  exact pad (ap (same.transfer C.A vp (by decide) pickDepth) h)
    (by have := pickDepth; unfold k; omega)

private theorem downBoth (C : Short.Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (vr : Pf Γ (Force.valid w r) 512) (rp : Pf Γ (edge w r p) (2^240))
    (l : Pf Γ (legalAt w p s i Y B F S) (2^240))
    (m : Pf Γ (pickAt w p s x Y B F S) 0) :
    Pf Γ (legalAt w r s i Y B F S) (2^245) ∧ Pf Γ (pickAt w r s x Y B F S) (2^245) := by
  let P := edge w r p
  have O : Force.Preorder (P :: Γ) w := C.O.map (Force.addContext Γ P)
  have u := Order.extra P vp
  have v := Order.extra P vr
  have k : Pf (P :: Γ) P (2^239) := get List.mem_cons_self
  have one := descend (a:=legal) O .arrow legalDepth u v k (Order.extra P l)
  have two := descend (a:=pick) O .arrow pickDepth u v k (Order.extra P m)
  exact ⟨pad (one.inlineProof rp) (by have := legalDepth; omega),
    pad (two.inlineProof rp) (by have := pickDepth; omega)⟩

private theorem refineNext (C : Short.Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (vr : Pf Γ (Force.valid w r) 512) (rp : Pf Γ (edge w r p) (2^240+16))
    (h : Pf Γ (nextAt w p i x Y B F S) d) :
    Pf Γ (nextAt w r i x Y B F S) (max d (2^239)+2^241) := by
  let P := edge w r p
  have O : Force.Preorder (P :: Γ) w := C.O.map (Force.addContext Γ P)
  have low := descend (a:=nextF) O .arrow (nextDepth.trans (by decide)) (Order.extra P vp)
    (Order.extra P vr) (get List.mem_cons_self) (Order.extra P h)
  exact pad (low.inlineProof rp) (by have := nextDepth; omega)

/-- Cut the equality of the histories once before using the two least moves. -/
theorem comparePicks (C : Short.Rules Γ w) (u : UniquePick Γ w q Y B F S)
    (vp : Pf Γ (Force.valid w p) 512) (pq : Pf Γ (edge w p q) (2^241))
    (eq : Pf Γ (eqAt w p s t) d)
    (l : Pf Γ (pickAt w p s x Y B F S) (2^245))
    (r : Pf Γ (pickAt w p t y Y B F S) (2^245)) :
    Pf Γ (eqAt w p x y) (max d (2^248+2^246)+4) := by
  let P := eqAt w p s t
  have i := Force.addContext Γ P
  have D : Short.Rules (P :: Γ) w := C.map i
  have same := changeHistory (t:=t) D (Order.extra P vp) (get List.mem_cons_self)
    (Order.extra P l)
  have answer : Pf (P :: Γ) (eqAt w p x y) (2^248+2^246) :=
    u i p t x y (Order.extra P vp) (Order.extra P pq) same
    (pad (Order.extra P r) (by decide))
  apply (eq.cut answer).enlarge _ (by omega)
  have a := Atoms.EqLogic.eqDepth w p s t
  have b := Atoms.EqLogic.eqDepth w p x y
  simp only [price,depth,Force.K]
  omega

set_option maxHeartbeats 650000 in
theorem uniqueNext (C : Short.Rules Γ w) (h : UniqueLegal Γ w q η Y B F S)
    (u : UniquePick Γ w q Y B F S)
    (vq : Pf Γ (Force.valid w q) 512) (vp : Pf Γ (Force.valid w p) 512)
    (pq : Pf Γ (edge w p q) (2^240)) (lt : Pf Γ (.mem a η) 512)
    (ci : Pf Γ (checkAt i a) 512)
    (l : Pf Γ (nextAt w p i x Y B F S) (2^248+2^246+6000))
    (r : Pf Γ (nextAt w p i y Y B F S) (2^248+2^246+6000)) :
    Pf Γ (eqAt w p x y) (2^248+2^246+2^244) := by
  let k := 2^248+2^246+2^243
  refine pad (Decide.regular (σ:=two x y) (d:=k+200) C.A vp (.eq 0 1) (by decide) ?_) (by decide)
  intro n₁ Γ₁ f₁ j₁ v vv low deny
  rw [SetArithmetic.two_map] at deny
  have l' := carry j₁ l
  rw [nextMap] at l'
  have L := C.map j₁
  have left := refineNext L (carryValid j₁ vp) vv (pad low (by decide)) l'
  refine pad (openNext (e:=k+100) L vv left ?_) (by decide)
  intro n₂ Γ₂ f₂ j₂ z s vz zv hs mx
  have j := comp j₁ j₂
  have M := C.map j
  have v₀ := carryValid j₂ vv
  have zp := chainJoin M.O (carryValid j vp) v₀ vz zv (carryEdge j₂ low)
  have r' := carry j r
  rw [nextMap] at r'
  have right := refineNext M (carryValid j vp) vz (pad zp (by decide)) r'
  refine pad (openNext (e:=k) M vz right ?_) (by decide)
  intro n₃ Γ₃ f₃ j₃ z' t vz' zz ht my
  have all := comp j j₃
  have back := comp j₂ j₃
  have D := C.map all
  have v₁ := carryValid j₃ vz
  have v₂ := carryValid back vv
  have v₃ := carryValid all vp
  have zv' := chainJoin D.O v₂ v₁ vz' zz (carryEdge j₃ zv)
  have zp' := chainJoin D.O v₃ v₁ vz' zz (carryEdge j₃ zp)
  have zq := chainJoin D.O (carryValid all vq) v₃ vz' zp' (carryEdge all pq)
  have share := carryAt j₃ hs
  have pick₁ := carryAt j₃ mx
  rw [slotsMap] at share pick₁
  obtain ⟨shared,pick₂⟩ := downBoth D v₁ vz' zz share pick₁
  have checked := carryCheck all ci
  have eq := h all z' (f₃ (f₂ (f₁ a))) (f₃ (f₂ (f₁ i))) (f₃ s) t vz' (pad zq (by decide))
    (carry all lt) checked shared (pad ht (by decide))
  have final := comparePicks D (u.map all) vz' (pad zq (by decide)) eq pick₂ (pad my (by decide))
  have no := Decide.carryNotEq (w:=w.map f₁) back deny
  exact pad (Decide.denyEq vz' zv' no final) (by decide)

private theorem linkIndex (C : Short.Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (same : Pf Γ (eqAt w p j i) (2^248+30000))
    (l : Pf Γ (Link w p T i y) (2^241)) :
    Pf Γ (Link w p T j y) (2^248+2^246) := by
  let k := 2^248+2^245
  have rev := reverseEq C.A vp same
  have self (x : Fin n) : Pf Γ (eqAt w p x x) k :=
    pad (ap (C.A.here.refl p x) vp) (by decide)
  have eq : EqualAt Γ w p (three T i y) (three T j y) k :=
    ⟨Fin.cases (self T) (Fin.cases (pad rev (by decide)) (fun _ => self y)),
      Fin.cases (self T) (Fin.cases (pad same (by decide)) (fun _ => self y))⟩
  have sm : depth (entry (0:Fin 3) 1 2) ≤ 140 := by decide +kernel
  exact pad (ap (eq.transfer C.A vp (by decide) sm) l) (by unfold k; omega)

set_option maxHeartbeats 700000 in
/-- Decode an observed row in order to compare two proposed outputs at
a checked index below the ground length. -/
theorem Allocated.single (tab : Allocated Γ w t η q Y B F S T)
    (C : Short.Rules Γ w) (vq : Pf Γ (Force.valid w q) 512)
    (h : UniqueLegal Γ w q η Y B F S) (u : UniquePick Γ w q Y B F S) :
    Single Γ w q T (2^248+2^246+2^245) := by
  intro m Δ f k p i x y vp pq left right
  let d := 2^248+2^246+2^244
  refine pad (Decide.regular (σ:=two x y) (d:=d+2200) (C.A.map k) vp (.eq 0 1)
    (by decide) ?_) (by decide)
  intro n₁ Γ₁ f₁ j₁ v vv low deny
  rw [SetArithmetic.two_map] at deny
  have k₁ := comp k j₁
  have L := C.map k₁
  have vp₁ := carryValid j₁ vp
  have left₁ := Short.carryLink j₁ left
  have l := Short.belowLink L.O vp₁ vv (pad low (by decide)) left₁
  refine pad (Short.openLink (e:=d+1900) L vv l ?_) (by decide)
  intro n₂ Γ₂ f₂ j₂ r z vr rv act pair
  have k₂ := comp k₁ j₂
  refine pad ((tab.map k₂).inspect (d:=d+750) (Q:=.bot) (C.E.map k₂) (C.O.map k₂)
    vr act (of_decide_eq_true rfl) ?_) (by decide)
  intro n₃ Γ₃ f₃ j₃ a j b lt ck o mv
  have k₃ := comp k₂ j₃
  have obs := carry j₃ pair
  rw [Short.Inject.pairRename] at obs
  have vr' := carryValid j₃ vr
  refine pad (Short.Inject.inject (e:=d+50) (C.A.map k₃) (C.O.map k₃)
    vr' o obs ?_) (by decide)
  intro n₄ Γ₄ f₄ j₄ r' live rr eqI eqB
  have all := comp k₃ j₄
  have back := comp (comp j₂ j₃) j₄
  have path := comp j₁ back
  have D := C.map all
  have prev := carryValid j₄ vr'
  have v₁ := carryValid back vv
  have v₂ := carryValid path vp
  have v₃ := carryValid all vq
  have rv' := chainJoin D.O v₁ prev live rr (carryEdge (comp j₃ j₄) rv)
  have rp := chainJoin D.O v₂ v₁ live rv' (carryEdge back low)
  have rq := chainJoin D.O v₃ v₂ live rp (carryEdge path pq)
  have m₁ := carry j₄ mv
  rw [nextMap] at m₁
  have m₂ := descend (a:=nextF) D.O .arrow (nextDepth.trans (by decide))
    prev live (pad rr (by decide)) m₁
  have e := ap (D.A.here.refl r' (f₄ j)) live
  have own := congrNext D.A live (pad e (by decide)) eqB (pad m₂ (by have := nextDepth; omega))
  have right₁ := Short.carryLink path right
  have other := Short.belowLink D.O v₂ live (pad rp (by decide)) right₁
  have idx := linkIndex D live eqI (pad other (by decide))
  have other' := (tab.map all).ofLink D live idx
  have agree := uniqueNext D (h.map all) (u.map all) v₃ live (pad rq (by decide))
    (pad (carry j₄ lt) (by decide)) (pad (carryCheck j₄ ck) (by decide))
    (pad own (by decide)) other'
  have no := Decide.carryNotEq (w:=((w.map f).map f₁)) (p:=v) (x:=f₁ x) (y:=f₁ y) back deny
  exact pad (Decide.denyEq live rv' no agree) (by decide)

open Order.Compose.Joint.Ordinals (Inputs outer inner claimDepth)
open GroundRules (Ready Rule)

/-- The two ordinary inductions which compare the checked indices. -/
def comparisonRules : List Rule :=
  [GroundRules.left, GroundRules.right]

theorem comparisonInputs {c b κ : Fin n} (A : SiteAt Γ c b κ)
    (h : Ready Γ rules) (r : Ready Γ comparisonRules) : Inputs Γ :=
  ⟨Short.Projected.siteGround A,h extRule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))),
    r GroundRules.left (.head _),r GroundRules.right (.tail _ (.head _))⟩

theorem Allocated.functional (tab : Allocated Γ w t η q Y B F S T)
    (C : Short.Rules Γ w) (vq : Pf Γ (Force.valid w q) 512)
    (K : Inputs Γ) (ck : Pf Γ (checkAt S σ) 512) (ol : Pf Γ (ordinalFormula σ) 512)
    (listed : Pf Γ (tr q w.carrier w.order (three F S Y) (functional 0)) (2^247))
    (h : UniqueLegal Γ w q η Y B F S) :
    Pf Γ (tr q w.carrier w.order (three T t Y) (functional 0)) (2^248+2^247) :=
  pad (Single.force (tab.single C vq h (Least.uniquePick C vq K ck ol listed)) C.O vq t Y) (by decide)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryFunctional
