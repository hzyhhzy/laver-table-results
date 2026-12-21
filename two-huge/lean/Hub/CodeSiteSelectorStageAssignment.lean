import Hub.CodeSiteRankChoiceSpec
import Hub.CodeSiteRankUnionProjectionRow
import Hub.CodeJointGraphCheck
import Hub.CodeSiteRankPairLive
import Q5Bounds.Q5.Lower.Frontend.ForcingHeadSiteDC
import Hub.CodeInitialExclusionTablesScope
import Hub.CodeSiteRankPowerComparison

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteSelectorStageAssignment
section




/-! # Compress the assignment witnessing a hit

The successful condition h may lie above the rank bound on the
selector. If h refines a head u with an unconditional assignment,
its cut r refines the cut of u. The new head still contains that
literal assignment, including its original empty guard. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Transversal
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (inLevelF)
open Order.Compose (Hit Goal done level raw depthRaw small inOfMem renHas)
open Force (Pf Site get ap pad carry comp edge carryEdge carryValid)
open Decide
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
open private LowTag.Cut.fromHas from Hub.CodeJointLowCut
open private Union.single from Hub.CodeSiteRankPowerEntry
open Measure.Pinned (targetSite)
open Source.Forcing.Realize.Selector (hitF possibleF)
open Q5Bounds.Choice.SetForcing.Term (hasF)
open Atoms.EqLogic (memAt)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {B U W M δ K σ c J S : Fin n} {f : Fin n → Fin m} {w : Site n}
    {h u v r i y z X : Fin n} {α : Fin 19 → Fin n}

def assigned (w : Site n) (σ h i y : Fin n) :=
  ex (andF (.mem 0 w.carrier.succ) (andF (entry w.order.succ h.succ 0)
    (ex (andF (empty 0) (hasF 1 σ.succ.succ i.succ.succ y.succ.succ 0)))))

theorem assignedSize (w : Site n) (σ h i y : Fin n) : depth (assigned w σ h i y) ≤ 96 :=
  of_decide_eq_true rfl

theorem assignedMap (f : Fin n → Fin m) :
    rename f (assigned w σ h i y) = assigned (w.map f) (f σ) (f h) (f i) (f y) := rfl

theorem assignedIntro (vu : Pf Γ (Force.valid w u) 512) (hu : Pf Γ (edge w h u) d)
    (emptyZ : Pf Γ (empty z) 512) (row : Pf Γ (hasF u σ i y z) d) :
    Pf Γ (assigned w σ h i y) (max d 512 + 96) := by
  have b : Goal Γ (assigned w σ h i y) (max d 512 + 96) := by
    unfold assigned
    refine Goal.witness (d:=max d 512 + 84) u ?_
    rw [Line.rename_and,Line.rename_and,Line.rename_ex]
    refine Goal.raise (d:=max 512 (max d (max 512 d + 36) + 24) + 24) ?_ (by omega)
    refine (done vu).leftRight ((done hu).leftRight ?_)
    exact Goal.witness (d:=max 512 d + 24) z ((done emptyZ).leftRight (done row))
  exact b (small (assignedSize ..))

theorem Window.coordinateLow (a : Window Γ α B δ K σ c J S) :
    Pf Γ (inLevelF σ c) (2^102) := by
  have j : Pf Γ (.mem σ J) (2^100+33) :=
    ap (a.stage.low.values.left.atSlot σ).pf a.upper
  exact pad (inOfMem a.stage.low.lev j) (by decide)

theorem Window.retain (a : Window Γ α B δ K σ c J S)
    (cut : LowTag.Cut Γ u c J v) (vu : Pf Γ (Force.valid (targetSite α) u) 512)
    (src : Pf Γ (hasF u σ i y z) 512) :
    Pf Γ (hasF v σ i y z) (2^126) := by
  let P := Force.valid (targetSite α) u
  have k := Force.addContext Γ P
  have b := Greatest.Permutation.Carrier.rawOfValid (a.stage.order.map k)
    (x:=u) (get List.mem_cons_self)
  let Q := Order.Compose.raw u
  let R := hasF u σ i y z
  let Θ := R :: Q :: Γ
  have t : Force.extend id Γ Θ := Atoms.EqLogic.keep fun _ h => .tail _ (.tail _ h)
  have l : Hit Θ Q 72 := ⟨get (.tail _ List.mem_cons_self),small (depthRaw ..)⟩
  have r : Hit Θ R 24 := ⟨get List.mem_cons_self,of_decide_eq_true rfl⟩
  have e := LowTag.Cut.fromHas (j:=i) (y:=y) (a:=z) (cut.map t) l (a.map t).coordinateLow r
  exact pad ((e.inlineProof (Order.extra Q src)).inlineProof (b.inlineProof vu)) (by decide)

private theorem compressOne (a : Window Γ α B δ K σ c J S)
    (hi : CheckRank.Frame Γ (α 11) M) (o : Force.Preorder Γ (targetSite α))
    (cut : LowTag.Cut Γ h c J r) (vh : Pf Γ (Force.valid (targetSite α) h) 512)
    (vu : Pf Γ (Force.valid (targetSite α) u) 512) (hu : Pf Γ (edge (targetSite α) h u) 512)
    (emptyZ : Pf Γ (empty z) 512) (src : Pf Γ (hasF u σ i y z) 512) :
    Pf Γ (assigned (targetSite α) σ r i y) (2^241) := by
  have s := a.stage
  refine pad (LowTag.withProjection (d:=2^240+2^111) (X:=assigned (targetSite α) σ r i y)
    (w:=targetSite α) s.low hi s.below s.order s.pair s.law vu (small (assignedSize ..)) ?_)
    (by decide)
  intro m Δ f e v cutU low vv uv
  have b := a.map e
  let w := targetSite (f ∘ α)
  have source : Pf Δ (hasF (f u) (f σ) (f i) (f y) (f z)) 512 := carry e src
  have saved := b.retain cutU (carryValid e vu) source
  have hv : Pf Δ (edge w (f h) v) (2^239+1) :=
    ap (ap (ap (ap (ap ((o.map e).trans v (f u) (f h)) vv)
      (carryValid e vu)) (carryValid e vh)) (carryEdge e hu)) uv
  have rel : Activity.Compare Δ w (f J) (f h) (f r) :=
    (cut.map e).compare (w:=w) (hi.map e) b.stage.below b.stage.order b.stage.pair
  let P := edge w (f h) v
  let Q := HF.Formula.mem v (f J)
  let Θ := P :: Q :: Δ
  have t : Force.extend id Δ Θ := Atoms.EqLogic.keep fun _ h => .tail _ (.tail _ h)
  have rv := rel t v (carryValid t vv) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have link : Pf Δ (edge w (f r) v) (2^240+2^110) :=
    pad ((rv.inlineProof (Order.extra Q hv)).inlineProof low) (by decide)
  rw [assignedMap]
  exact pad (assignedIntro (w:=w) (σ:=f σ) (y:=f y) (i:=f i) (z:=f z)
    vv link (carry e emptyZ) (pad saved (by decide))) (by decide)

theorem Window.compressAssignment (a : Window Γ α B δ K σ c J S)
    (hi : CheckRank.Frame Γ (α 11) M) (o : Force.Preorder Γ (targetSite α))
    (cut : LowTag.Cut Γ h c J r) (vh : Pf Γ (Force.valid (targetSite α) h) 512)
    (post : Pf Γ (assigned (targetSite α) σ h i y) 512) :
    Pf Γ (assigned (targetSite α) σ r i y) (2^242) := by
  have t := Hit.mk post (small (assignedSize ..))
  unfold assigned at t
  refine pad (Union.single (Q:=assigned (targetSite α) σ r i y) (d:=2^241+96) t
    (Order.room (small (assignedSize ..))) ?_) (by decide)
  intro Θ e1 u sz
  refine pad (Union.single (d:=2^241) u.right.right sz ?_) (by decide)
  intro Ξ e2 v _
  have e := comp e1 e2
  simp only [assignedMap]
  exact compressOne (h:=h.succ.succ) (r:=r.succ.succ) (u:=1) (z:=0)
    (i:=i.succ.succ) (y:=y.succ.succ) (a.map e) (hi.map e) (o.map e)
    (cut.map e) (carryValid e vh) (pad (carry e2 u.left.pf) (by decide))
    (pad (carry e2 u.right.left.pf) (by decide)) (pad v.left.pf (by decide))
    (pad v.right.pf (by decide))

theorem hitParts (h : Hit Γ (hitF w.carrier w.order σ u i y X) 72) :
    Pf Γ (memAt w u y X) 96 ∧ Pf Γ (assigned w σ u i y) 96 :=
  ⟨h.left.pf,h.right.pf⟩

theorem Window.compressHit (a : Window Γ α B δ K σ c J S)
    (hi : CheckRank.Frame Γ (α 11) M) (o : Force.Preorder Γ (targetSite α))
    (cut : LowTag.Cut Γ h c J r) (vh : Pf Γ (Force.valid (targetSite α) h) 512)
    (post : Pf Γ (assigned (targetSite α) σ h i y) 512)
    (mem : Pf Γ (memAt (targetSite α) r y X) (2^245)) :
    Pf Γ (hitF (α 14) (α 15) σ r i y X) (2^245+24) := by
  have p := a.compressAssignment hi o cut vh post
  have t : Goal Γ (hitF (α 14) (α 15) σ r i y X) (2^245+24) :=
    (done mem).leftRight (done p)
  have bound : depth (memAt (targetSite α) r y X) ≤ 86 :=
    Atoms.Mem.memDepth (targetSite α) r y X
  have s := assignedSize (targetSite α) σ r i y
  apply t
  change depth (andF (memAt (targetSite α) r y X) (assigned (targetSite α) σ r i y)) ≤ 430
  rw [depth_and]
  omega

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Transversal
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteSelectorStageAssignment

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonIndex
section



/-! # Index the required decisions by one ordinal

An index pays for a ground row only once a stronger condition can
assign it to that row and decide the row. The resulting requirement
is dense even at an index that can never be assigned.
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

def success (w : Site n) (u σ y i s : Fin n) : HF.Formula n :=
  ex (andF (.mem 0 u.succ)
    (andF (assigned (w.map Fin.succ) σ.succ s.succ i.succ 0)
      (settled (w.map Fin.succ) 0 y.succ s.succ)))

def ready (w : Site n) (u σ y i s : Fin n) : HF.Formula n :=
  let W := w.map Fin.succ
  .all ((Force.valid W 0).imp ((edge W 0 s.succ).imp
    ((success W u.succ σ.succ y.succ i.succ 0).imp
      (success W u.succ σ.succ y.succ i.succ s.succ))))

theorem successMap (f : Fin n → Fin m) :
    rename f (success w u σ y i s) =
      success (w.map f) (f u) (f σ) (f y) (f i) (f s) := by
  simp only [success,Line.rename_ex,Line.rename_and,settledMap,assignedMap]
  rfl

theorem readyMap (f : Fin n → Fin m) :
    rename f (ready w u σ y i s) =
      ready (w.map f) (f u) (f σ) (f y) (f i) (f s) := by
  simp only [ready,rename,successMap]
  rfl

theorem successSize (w : Site n) (u σ y i s : Fin n) :
    depth (success w u σ y i s) ≤ 116 := by
  have x := assignedSize (w.map Fin.succ) σ.succ s.succ i.succ 0
  have b := settledSize (w.map Fin.succ) 0 y.succ s.succ
  simp only [success,depth_ex,depth_and,depth]
  omega

theorem readySize (w : Site n) (u σ y i s : Fin n) :
    depth (ready w u σ y i s) ≤ 128 := by
  have x := successSize (w.map Fin.succ) u.succ σ.succ y.succ i.succ 0
  have b := successSize (w.map Fin.succ) u.succ σ.succ y.succ i.succ s.succ
  simp only [ready,depth,Force.valid,Atoms.EqLogic.edgeDepth]
  omega

theorem successAt (j₀ : Pf Γ (.mem j u) 48)
    (mark : Pf Γ (assigned w σ s i j) d) (yes : Pf Γ (settled w j y s) e) :
    Pf Γ (success w u σ y i s) (max 48 (max d e+24)+36) := by
  have h : Goal Γ (success w u σ y i s) (max 48 (max d e+24)+36) := by
    unfold success
    refine Goal.witness (d:=max 48 (max d e+24)+24) j ?_
    simp only [Line.rename_and,settledMap,assignedMap]
    exact (done j₀).leftRight ((done mark).leftRight (done yes))
  exact h (small (successSize ..))

theorem succeeds (ok : Pf Γ (ready w u σ y i s) 512)
    (vr : Pf Γ (Force.valid w r) 512) (rs : Pf Γ (edge w r s) d)
    (test : Pf Γ (success w u σ y i r) e) :
    Hit Γ (success w u σ y i s) (max (max 515 d + 1) e + 1) := by
  have z := Hit.mk ok (small (readySize ..))
  unfold ready at z
  have v := z.atSlot r
  simp only [rename,successMap] at v
  have k : Hit Γ ((Force.valid w r).imp ((edge w r s).imp
    ((success w u σ y i r).imp (success w u σ y i s)))) 514 := v
  exact ((k.ap vr).ap rs).ap test

private theorem writeReady
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ t, Pf Δ (Force.valid (w.map f) t) 512 →
      Pf Δ (edge (w.map f) t (f s)) 512 →
      Pf Δ (success (w.map f) (f u) (f σ) (f y) (f i) t) 0 →
      Pf Δ (success (w.map f) (f u) (f σ) (f y) (f i) (f s)) d) :
    Pf Γ (ready w u σ y i s) (d+10) := by
  let W := w.map Fin.succ
  let P := Force.valid W 0
  let Q := edge W 0 s.succ
  let R := success W u.succ σ.succ y.succ i.succ 0
  let Δ := R :: Q :: P :: Γ.map (rename Fin.succ)
  have k : Force.extend Fin.succ Γ Δ :=
    fun _ t => .tail _ (.tail _ (.tail _ (List.mem_map_of_mem t)))
  have h := body k 0 (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact (done h).imp.imp.imp.all (small (readySize ..))

private theorem rightAway (yes : Pf Γ (success w u σ y i s) 0) :
    Pf Γ (ready w u σ y i s) 10 := by
  refine writeReady (d:=0) ?_
  intro m Δ f k _ _ _ _
  have h := carry k yes
  rw [successMap] at h
  exact h

theorem denseIndex (O : Force.Preorder Γ w) (vr : Pf Γ (Force.valid w r) 512)
    (u σ y i : Fin n)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ s, Pf Δ (Force.valid (w.map f) s) 512 → Pf Δ (edge (w.map f) s (f r)) (2^239) →
      Pf Δ (ready (w.map f) (f u) (f σ) (f y) (f i) s) 10 → Pf Δ .bot d) :
    Pf Γ .bot (d+32) := by
  let P := ready w u σ y i r
  have a := Force.addContext Γ P
  have k := go a r (carryValid a vr) (pad (ap ((O.map a).refl r) (carryValid a vr)) (by decide))
    (get List.mem_cons_self)
  have yes : Pf Γ P (d+10+10) := by
    refine writeReady (d:=d+10) ?_
    intro m Δ f e t vt tr h
    have bad := go e t vt (pad tr (by decide)) (rightAway h)
    have size := successSize (w.map f) (f u) (f σ) (f y) (f i) (f r)
    apply (Order.extra ((success (w.map f) (f u) (f σ) (f y) (f i) (f r)).imp .bot)
      bad).impI.classical.enlarge _ (by omega)
    simp only [price,depth,K]
    omega
  apply (yes.cut k).enlarge _ (by omega)
  have := readySize w u σ y i r
  unfold P Force.K price
  rw [depth,depth]
  omega

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonIndex

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonRelease
section


/-! # Decode a single simulated index

The head assigned the desired label at i. Compare it with the label
returned by readiness after descending to one common extension. No
downward closure of the original dense predicate is required.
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

/-- Two assignments at the same valid condition and index agree. -/
def Agreement (Γ : List (HF.Formula n)) (w : Site n) (σ : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ {r i j k}, Pf Δ (Force.valid (w.map f) r) 512 → Pf Δ (.mem i (f σ)) 48 →
    Pf Δ (assigned (w.map f) (f σ) r i j) (2^245+512) →
    Pf Δ (assigned (w.map f) (f σ) r i k) (2^245+512) → Pf Δ (.eq j k) (2^246)

theorem Agreement.map (a : Agreement Γ w σ) (k : Force.extend f Γ Δ) :
    Agreement Δ (w.map f) (f σ) := fun l => a (comp k l)

/-- Descending keeps the very same row and empty guard. -/
theorem downIndex (O : Force.Preorder Γ w)
    (vs : Pf Γ (Force.valid w s) 512) (vr : Pf Γ (Force.valid w r) 512)
    (rs : Pf Γ (edge w r s) (2^245+8)) (a : Pf Γ (assigned w σ s i j) 512) :
    Pf Γ (assigned w σ r i j) (2^245+512) := by
  have h := Hit.mk a (small (assignedSize ..))
  have size := small (assignedSize w σ r i j)
  unfold assigned at h size ⊢
  have k := Union.opening h
  have v := h.opened
  have b := ap (ap (ap (ap (ap ((O.map k).trans 0 s.succ r.succ)
    v.left.pf) (carryValid k vs)) (carryValid k vr)) (carryEdge k rs)) v.right.left.pf
  unfold edge at b
  have m := (done v.left.pf).leftRight ((done b).leftRight (done v.right.right.pf))
  have z := m (by rw [depth_ex] at size; exact (Nat.le_add_right _ 3).trans size)
  have z' := z.exFresh (Order.fits size)
  exact pad (h.elim (p:=assigned w σ r i j) (e:=2^245+200) (done (pad z' (by decide))) size)
    (by decide)

private theorem changeLabel (E : Order.EqEnv Γ) (a : Pf Γ (.eq j' j) (2^246))
    (h : Pf Γ (settled w j' y s) 72) :
    Pf Γ (settled w j y s) (2^246+2048) := by
  let P := settled (w.map Fin.succ) 0 y.succ s.succ
  let ρ : Fin (n+1) → Fin n := Fin.cases j' id
  let τ : Fin (n+1) → Fin n := Fin.cases j id
  have sz : depth P ≤ 100 := settledSize ..
  have k : ∀ i, Pf Γ (.eq (ρ i) (τ i)) (2^246) := Fin.cases a fun p => pad (E.refl p) (by decide)
  have t := E.substitute P (sz.trans (by decide)) ρ τ k
  simp only [P,settledMap] at t
  have c : Pf Γ ((settled w j' y s).imp (settled w j y s)) (2^246+69+12*depth P) := t
  exact pad (ap c h) (by omega)

private theorem identify (E : Order.EqEnv Γ) (O : Force.Preorder Γ w)
    (A : Agreement Γ w σ) (ii : Pf Γ (.mem i σ) 48)
    (vs : Pf Γ (Force.valid w s) 512) (vr : Pf Γ (Force.valid w r) 512)
    (rs : Pf Γ (edge w r s) (2^245+8))
    (actual : Pf Γ (assigned w σ r i j) (2^245+512))
    (h : Hit Γ (success w u σ y i s) (2^246+62)) :
    Pf Γ (settled w j y s) (2^246+2096) := by
  unfold success at h
  have k := Union.opening h
  have v := h.opened
  have saved := downIndex (w:=w.map Fin.succ) (σ:=σ.succ) (j:=0) (i:=i.succ)
    (O.map k) (carryValid k vs) (carryValid k vr) (carryEdge k rs)
    (pad v.right.left.pf (by decide))
  have eq := A k (i:=i.succ) (j:=0) (k:=j.succ) (carryValid k vr)
    (carry k ii) saved (carry k actual)
  refine h.elim (p:=settled w j y s) (e:=2^246+2048) ?_ (small (settledSize ..))
  rw [settledMap]
  exact done (changeLabel (E.map k) eq (pad v.right.right.pf (by decide)))

private theorem atCommon (E : Order.EqEnv Γ) (O : Force.Preorder Γ w)
    (A : Agreement Γ w σ) (ii : Pf Γ (.mem i σ) 48) (ju : Pf Γ (.mem j u) 48)
    (vh : Pf Γ (Force.valid w h) 512) (mark : Pf Γ (assigned w σ h i j) 512)
    (vs : Pf Γ (Force.valid w s) 512) (ok : Pf Γ (ready w u σ y i s) 512)
    (vr : Pf Γ (Force.valid w r) 512) (rh : Pf Γ (edge w r h) (2^245+8))
    (rs : Pf Γ (edge w r s) (2^245+8)) (yes : Pf Γ (settled w j y r) 2068) :
    Pf Γ (settled w j y s) (2^246+2096) := by
  have a := downIndex O vh vr rh mark
  have b := successAt ju a yes
  have z := succeeds ok vr rs b
  exact identify E O A ii vs vr rs a (z.pad (by decide))

attribute [local irreducible] ready assigned settled success

theorem release (E : Order.EqEnv Γ) (O : Force.Preorder Γ w)
    (A : Agreement Γ w σ) (D : Dense Γ w y)
    (ii : Pf Γ (.mem i σ) 48) (ju : Pf Γ (.mem j u) 48)
    (vh : Pf Γ (Force.valid w h) 512) (mark : Pf Γ (assigned w σ h i j) 512)
    (vs : Pf Γ (Force.valid w s) 512) (ok : Pf Γ (ready w u σ y i s) 512)
    (vv : Pf Γ (Force.valid w v) 512) (vh' : Pf Γ (edge w v h) (2^245))
    (vs' : Pf Γ (edge w v s) (2^245+4)) :
    Pf Γ (settled w j y s) (2^247) := by
  let P := settled w j y s
  have e := Force.addContext Γ (P.imp .bot)
  have z := D (d:=2^246+2097) e (carryValid e vv) j (by
    intro m Δ f l r vr rv yes
    have k : Force.extend f Γ Δ := comp e l
    have base := O.map k
    have rh := ap (ap (ap (ap (ap (base.trans (f h) (f v) r) (carryValid k vh))
      (carryValid k vv)) vr) rv) (carryEdge k vh')
    have rs := ap (ap (ap (ap (ap (base.trans (f s) (f v) r) (carryValid k vs))
      (carryValid k vv)) vr) rv) (carryEdge k vs')
    have mk := carry k mark
    have test := carry k ok
    rw [assignedMap] at mk
    rw [readyMap] at test
    have read := atCommon (w:=w.map f) (σ:=f σ) (u:=f u) (j:=f j) (i:=f i)
      (h:=f h) (r:=r) (y:=f y) (s:=f s)
      (E.map k) base (Agreement.map A k) (carry k ii) (carry k ju)
      (carryValid k vh) mk (carryValid k vs) test vr
      (pad rh (by decide)) (pad rs (by decide)) yes
    have neg : Pf Δ (rename f (P.imp .bot)) 0 := get (l _ List.mem_cons_self)
    simp only [P,rename,settledMap] at neg
    exact ap neg read)
  apply z.impI.classical.enlarge _ (by decide)
  have := settledSize w j y s
  simp only [P,price,depth,K]
  omega

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonRelease

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonIssue
section


/-! # From a hit for the ordinal index to the requested ground packet

The same joint extension is used for the two assignment histories.
Its existence is derived from the actual small edge in the hit.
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

open Greatest.Permutation.Mixed (carryLaw)
open Measure.Pinned (joint)
open GraphKit.Orders (cutF)

theorem Dense.map (D : Dense Γ w y) (i : Force.extend f Γ Δ) :
    Dense Δ (w.map f) (f y) := fun k => D (comp i k)

attribute [local irreducible] settled covers ready assigned cutF

private theorem settledAt (E : Order.EqEnv Γ) (O : Force.Preorder Γ w)
    (A : Agreement Γ w σ) (D : Dense Γ w y)
    (ii : Pf Γ (.mem i σ) 48) (ju : Pf Γ (.mem j u) 48)
    (vq : Pf Γ (Force.valid w q) 512) (vr : Pf Γ (Force.valid w r) 512)
    (rq : Pf Γ (edge w r q) 512)
    (vh : Pf Γ (Force.valid w h) 512) (mark : Pf Γ (assigned w σ h i j) 512)
    (va : Pf Γ (Force.valid w a) 512) (ah : Pf Γ (edge w a h) 512)
    (vs : Pf Γ (Force.valid w s) 512) (ok : Pf Γ (ready w u σ y i s) 512)
    (cv : Pf Γ (covers w q a s) 512)
    (u₀ : Pf Γ (joint w r a) (2^226+48)) :
    Pf Γ (settled w j y s) (2^247+48) := by
  have z := Hit.mk u₀ (show depth (joint w r a) ≤ 430 from of_decide_eq_true rfl)
  unfold joint at z
  have k := Union.opening z
  have t := z.opened
  unfold Measure.Pinned.together at t
  have vv := t.left.pf
  have base := O.map k
  have vq' := ap (ap (ap (ap (ap (base.trans q.succ r.succ 0)
    (carryValid k vq)) (carryValid k vr)) vv) t.right.left.pf) (carryEdge k rq)
  have vh' := ap (ap (ap (ap (ap (base.trans h.succ a.succ 0)
    (carryValid k vh)) (carryValid k va)) vv) t.right.right.pf) (carryEdge k ah)
  have cm := carry k mark
  have ct := carry k ok
  have cb := carry k cv
  rw [assignedMap] at cm
  rw [readyMap] at ct
  rw [coversMap] at cb
  have vs' := useCover cb (pad vv (by decide)) vq' t.right.right.pf
  refine z.elim (p:=settled w j y s) (e:=2^247) ?_ (small (settledSize ..))
  rw [settledMap]
  exact done (release (E.map k) base (Agreement.map A k) (Dense.map D k)
    (carry k ii) (carry k ju) (carryValid k vh) cm (carryValid k vs) ct
    (pad vv (by decide)) (pad vh' (by decide)) (pad vs' (by decide)))

private theorem issuePacket (aa : Pf Γ (.mem a H) 48)
    (va : Pf Γ (Force.valid w a) 512) (ea : Pf Γ (edge w a p) 512)
    (vs : Pf Γ (Force.valid w s) 512) (ok : Pf Γ (settled w j y s) (2^247+48))
    (cv : Pf Γ (covers w q a s) 512) :
    Pf Γ (choose w q y H j p) (2^247+160) := by
  have z : Goal Γ (choose w q y H j p) (2^247+160) := by
    unfold choose
    refine Goal.witness (d:=2^247+148) a ?_
    rw [Line.rename_ex]
    refine Goal.witness (d:=2^247+136) s ?_
    rw [packetMap,packetMap]
    exact (((done aa).leftRight (done va)).leftRight
      (((done ea).leftRight (done vs)).leftRight
        ((done ok).leftRight (done cv)))).raise (by decide)
  exact z (small (chooseSize ..))

theorem issue (Z : Region Γ w θ H b M) (law : Order.closed n Order.Change.law ∈ Γ)
    (O : Force.Preorder Γ w) (A : Agreement Γ w σ) (D : Dense Γ w y)
    (ii : Pf Γ (.mem i σ) 48) (ju : Pf Γ (.mem j u) 48)
    (vq : Pf Γ (Force.valid w q) 512) (vr : Pf Γ (Force.valid w r) 512)
    (rq : Pf Γ (edge w r q) 512) (cut : Hit Γ (cutF r θ p) 24)
    (vp : Pf Γ (Force.valid w p) 512) (vh : Pf Γ (Force.valid w h) 512)
    (hp : Pf Γ (edge w h p) 512) (mark : Pf Γ (assigned w σ h i j) 512)
    (aa : Pf Γ (.mem a H) 48) (va : Pf Γ (Force.valid w a) 512)
    (ah : Pf Γ (edge w a h) 512) (vs : Pf Γ (Force.valid w s) 512)
    (ok : Pf Γ (ready w u σ y i s) 512) (cv : Pf Γ (covers w q a s) 512) :
    Pf Γ (choose w q y H j p) (2^247+2^239) := by
  let Q := edge w a p
  have k := Force.addContext Γ Q
  have low : Pf (Q :: Γ) Q 512 := get List.mem_cons_self
  have l := (Z.map k).lift (carryLaw k law) (carryValid k vr) (cut.shiftCut k)
    (carry k aa) low
  have yes := settledAt (Z.env.ground.equality.map k) (O.map k)
    (Agreement.map A k) (Dense.map D k) (carry k ii) (carry k ju)
    (carryValid k vq) (carryValid k vr) (carryEdge k rq)
    (carryValid k vh) (Order.extra Q mark) (carryValid k va) (carryEdge k ah)
    (carryValid k vs) (Order.extra Q ok) (Order.extra Q cv) l
  have v := issuePacket (w:=w) (carry k aa) (carryValid k va) low
    (carryValid k vs) yes (Order.extra Q cv)
  have tr := ap (ap (ap (ap (ap (O.trans p h a) vp) vh) va) ah) hp
  exact pad (v.inlineProof tr) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonIssue

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonReturn
section


/-! # The two local obligations at the return from head forcing

The first supplies a label assignment at a small extension. The second
uses the index in that assignment to request a hit in the table of
ordinal-indexed requirements. The second extension stays below the head
chosen by the first, so the packet can be delivered immediately.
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

open Greatest.Permutation.Mixed (carryLaw)
open GraphKit.Orders (cutF)

/-- Each row has an assignment below every small condition. -/
def Roster (Γ : List (HF.Formula n)) (w : Site n) (u H σ : Fin n) : Prop :=
  ∀ {m d} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ j p, Pf Δ (.mem j (f u)) 48 → Pf Δ (.mem p (f H)) (2^108) →
    Pf Δ (Force.valid (w.map f) p) 512 →
    (∀ {k} {Ξ : List (HF.Formula k)} {g : Fin m → Fin k}, Force.extend g Δ Ξ →
      ∀ h i, Pf Ξ (.mem i (g (f σ))) 48 → Pf Ξ (.mem h (g (f H))) 48 →
      Pf Ξ (Force.valid (w.map (g ∘ f)) h) 512 → Pf Ξ (edge (w.map (g ∘ f)) h (g p)) 512 →
      Pf Ξ (assigned (w.map (g ∘ f)) (g (f σ)) h i (g j)) 512 → Pf Ξ .bot d) →
    Pf Δ .bot (max d (2^246)+2^241)

/-- Below the chosen head z, the ordinal-indexed dense sets are
predense over q. The index is supplied after the head has been chosen. -/
def Indexed (Γ : List (HF.Formula n)) (w : Site n) (u H σ y q z : Fin n) : Prop :=
  ∀ {m d} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ h i, Pf Δ (.mem i (f σ)) 48 → Pf Δ (.mem h (f H)) 48 →
    Pf Δ (Force.valid (w.map f) h) 512 → Pf Δ (edge (w.map f) h (f z)) (2^241+1) →
    (∀ {k} {Ξ : List (HF.Formula k)} {g : Fin m → Fin k}, Force.extend g Δ Ξ →
      ∀ a s, Pf Ξ (.mem a (g (f H))) 48 → Pf Ξ (Force.valid (w.map (g ∘ f)) a) 512 →
      Pf Ξ (edge (w.map (g ∘ f)) a (g h)) 512 → Pf Ξ (Force.valid (w.map (g ∘ f)) s) 512 →
      Pf Ξ (ready (w.map (g ∘ f)) (g (f u)) (g (f σ)) (g (f y)) (g i) s) 512 →
      Pf Ξ (covers (w.map (g ∘ f)) (g (f q)) a s) 512 → Pf Ξ .bot d) →
    Pf Δ .bot (max d (2^248-2^244)+2^243+2^241)

structure Result (Γ : List (HF.Formula n)) (w : Site n) (u H σ y q z : Fin n) : Prop where
  vq : Pf Γ (Force.valid w q) 512
  vz : Pf Γ (Force.valid w z) 512
  low : Pf Γ (.mem z H) 512
  link : Pf Γ (edge w q z) 512
  agree : Agreement Γ w σ
  pick : Roster Γ w u H σ
  meet : Indexed Γ w u H σ y q z

theorem Result.map (R : Result Γ w u H σ y q z) (k : Force.extend f Γ Δ) :
    Result Δ (w.map f) (f u) (f H) (f σ) (f y) (f q) (f z) :=
  ⟨carryValid k R.vq,carryValid k R.vz,carry k R.low,carryEdge k R.link,
   Agreement.map R.agree k,fun l => R.pick (comp k l),fun l => R.meet (comp k l)⟩

attribute [local irreducible] ready covers assigned settled choose cutF

private theorem fromIndex
    (Z : Region Γ w θ H b M) (law : Order.closed n Order.Change.law ∈ Γ)
    (O : Force.Preorder Γ w) (D : Dense Γ w y) (R : Result Γ w u H σ y q z)
    (vr : Pf Γ (Force.valid w r) 512) (rq : Pf Γ (edge w r q) 512)
    (ju : Pf Γ (.mem j u) 48) (cut : Hit Γ (cutF r θ p) 24)
    (vp : Pf Γ (Force.valid w p) 512) (pz : Pf Γ (edge w p z) (2^241))
    (ii : Pf Γ (.mem i σ) 48) (hh : Pf Γ (.mem h H) 48)
    (vh : Pf Γ (Force.valid w h) 512) (hp : Pf Γ (edge w h p) 512)
    (mk : Pf Γ (assigned w σ h i j) 512)
    (no : Pf Γ ((choose w q y H j p).imp .bot) 0) :
    Pf Γ .bot (2^248-3*2^241) := by
  have hz := ap (ap (ap (ap (ap (O.trans z p h) R.vz) vp) vh) hp) pz
  refine pad (R.meet (d:=2^247+2^239+1) (Force.sameContext Γ)
    h i ii hh vh (pad hz (by decide)) ?_) (by decide)
  intro m Δ f k a s aa va ah vs ok cv
  have neg := carry k no
  have m₀ := carry k mk
  simp only [rename,chooseMap] at neg
  rw [assignedMap] at m₀
  have ans := issue (Z.map k) (carryLaw k law) (O.map k)
    (Agreement.map R.agree k) (Dense.map D k) (carry k ii) (carry k ju)
    (carryValid k R.vq) (carryValid k vr) (carryEdge k rq) (cut.shiftCut k)
    (carryValid k vp) (carryValid k vh) (carryEdge k hp) m₀ aa va ah vs ok cv
  exact ap neg ans

theorem atSmall
    (Z : Region Γ w θ H b M) (law : Order.closed n Order.Change.law ∈ Γ)
    (O : Force.Preorder Γ w) (D : Dense Γ w y) (R : Result Γ w u H σ y q z)
    (vr : Pf Γ (Force.valid w r) 512) (rq : Pf Γ (edge w r q) 512)
    (ju : Pf Γ (.mem j u) 48) (cut : Hit Γ (cutF r θ p) 24)
    (low : Pf Γ (.mem p H) (2^108)) (vp : Pf Γ (Force.valid w p) 512)
    (pz : Pf Γ (edge w p z) (2^241)) :
    Pf Γ (choose w q y H j p) (2^248-2^241) := by
  let P := choose w q y H j p
  have k := Force.addContext Γ (P.imp .bot)
  have t := R.pick (d:=2^248-3*2^241) k j p (carry k ju) (carry k low) (carryValid k vp) (by
    intro m Δ f i h ii lowI lowH vh hp mk
    have l : Force.extend f Γ Δ := comp k i
    have no : Pf Δ (rename f (P.imp .bot)) 0 := get (i _ List.mem_cons_self)
    simp only [P,rename,chooseMap] at no
    exact fromIndex (Z.map l) (carryLaw l law) (O.map l) (Dense.map D l) (R.map l)
      (carryValid l vr) (carryEdge l rq) (carry l ju) (cut.shiftCut l)
      (carryValid l vp) (carryEdge l pz) lowI lowH vh hp mk no)
  apply t.impI.classical.enlarge _ (by decide)
  have := chooseSize w q y H j p
  simp only [P,price,K,depth]
  omega

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonReturn

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonArrive
section


/-! # Return from an indexed meeting to a single deciding refinement

The base z need only be a small condition above q. Projection takes
every r below q to a small p below z. This allows the row assignment
and the indexed meeting to be used successively in the actual order.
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

open Greatest.Permutation.Mixed (carryLaw)
open GraphKit.Orders (cutF dep_cut)

attribute [local irreducible] ready covers assigned settled choose cutF

private theorem atCutPoint (Z : Region Γ w θ H b M)
    (law : Order.closed n Order.Change.law ∈ Γ) (low : Order.closed n LowTag.law ∈ Γ)
    (O : Force.Preorder Γ w) (D : Dense Γ w y) (R : Result Γ w u H σ y q z)
    (vr : Pf Γ (Force.valid w r) 512) (rq : Pf Γ (edge w r q) 512)
    (ju : Pf Γ (.mem j u) 48) (cut : Hit Γ (cutF r θ p) 24) :
    Pf Γ (choose w q y H j p) (2^248-2^240) := by
  have c : LowTag.Cut Γ r θ H p := ⟨Z.lo,cut,LowTag.proveAll Z.lo.ground low⟩
  obtain ⟨mem,vp,_⟩ := c.projects (w:=w) Z.hi Z.lt Z.table Z.pair vr
  have cmp : Activity.Compare Γ w H r p := c.compare (w:=w) Z.hi Z.lt Z.table Z.pair
  have rz := ap (ap (ap (ap (ap (O.trans z q r) R.vz) R.vq) vr) rq) R.link
  let A := Force.valid w p
  let B := edge w r z
  have i := Force.addContext Γ B
  have pz := cmp i z (carryValid i R.vz) (carry i R.low) (get List.mem_cons_self)
  have uv : Pf Γ (edge w p z) (2^241) := pad (pz.inlineProof rz) (by decide)
  have k := Force.addContext Γ A
  have ack := atSmall (Z.map k) (carryLaw k law) (O.map k) (Dense.map D k) (R.map k)
    (carryValid k vr) (carryEdge k rq) (carry k ju) (cut.shiftCut k)
    (carry k mem) (get List.mem_cons_self) (carryEdge k uv)
  exact pad (ack.inlineProof vp) (by decide)

private theorem asRow (Z : Region Γ w θ H b M)
    (law : Order.closed n Order.Change.law ∈ Γ) (low : Order.closed n LowTag.law ∈ Γ)
    (O : Force.Preorder Γ w) (D : Dense Γ w y) (R : Result Γ w u H σ y q z)
    (r j p : Fin n) :
    Goal Γ ((Force.valid w r).imp ((edge w r q).imp ((HF.Formula.mem j u).imp
      ((cutF r θ p).imp (choose w q y H j p))))) (2^248-2^240+8) := by
  let X := Force.valid w r
  let Y := edge w r q
  let U := HF.Formula.mem j u
  let C := cutF r θ p
  have k : Force.extend id Γ (C :: U :: Y :: X :: Γ) :=
    Atoms.EqLogic.keep fun _ l => .tail _ (.tail _ (.tail _ (.tail _ l)))
  have h := atCutPoint (r:=r) (j:=j) (p:=p) (Z.map k) (carryLaw k law)
    (DecoderArithmetic.Values.closedMap k low) (O.map k) (Dense.map D k) (R.map k)
    (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    ⟨get List.mem_cons_self,small (dep_cut ..)⟩
  exact (done h).imp.imp.imp.imp

theorem Result.arrive (R : Result Γ w u H σ y q z)
    (Z : Region Γ w θ H b M)
    (law : Order.closed n Order.Change.law ∈ Γ) (low : Order.closed n LowTag.law ∈ Γ)
    (O : Force.Preorder Γ w) (D : Dense Γ w y) (qt : Pf Γ (edge w q t) 512) :
    Pf Γ (predense w u θ H t y) (2^248) := by
  have k := comp (Order.Compose.up Γ) (comp (Order.Compose.up _) (Order.Compose.up _))
  have a := asRow (Z.map k) (carryLaw k law) (DecoderArithmetic.Values.closedMap k low)
    (O.map k) (Dense.map D k) (R.map k) 2 1 0
  have b : Goal Γ (rows w q y u θ H) (2^248-2^240+20) := a.all.all.all
  have c : Goal Γ (predense w u θ H t y) (2^248) := by
    unfold predense
    refine Goal.witness (d:=2^248-12) q ?_
    simp only [Line.rename_and,rowsMap]
    exact ((done R.vq).leftRight ((done qt).leftRight b)).raise (by decide)
  exact c (small (predenseSize ..))

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonArrive

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonReduction
section


/-! # The remaining indexed return problem

The caller chooses the starting condition and the actual name y.
The history construction chooses a coordinate and returns a single
condition meeting the corresponding ordinal-indexed dense predicates.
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

open Greatest.Permutation.Mixed (carryLaw)

def DenseIndices (Γ : List (HF.Formula n)) (w : Site n) (u y : Fin n) : Prop :=
  ∀ {m d} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ {r}, Pf Δ (Force.valid (w.map f) r) 512 → ∀ σ i,
    (∀ {k} {Ξ : List (HF.Formula k)} {g : Fin m → Fin k}, Force.extend g Δ Ξ →
      ∀ s, Pf Ξ (Force.valid (w.map (g ∘ f)) s) 512 →
      Pf Ξ (edge (w.map (g ∘ f)) s (g r)) (2^239) →
      Pf Ξ (ready (w.map (g ∘ f)) (g (f u)) (g σ) (g (f y)) (g i) s) 10 →
      Pf Ξ .bot d) → Pf Δ .bot (d+32)

theorem indices (O : Force.Preorder Γ w) : DenseIndices Γ w u y :=
  by
    intro m d Δ f k r v σ i go
    exact denseIndex (O.map k) v (f u) σ (f y) i go

/-- The refinement, the head above it, and the index length are provided
together before the consumer asks about a particular ground row. -/
def Answer (Γ : List (HF.Formula n)) (w : Site n) (u H t y : Fin n) (d : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ σ q z, Pf Δ (edge (w.map f) q (f t)) 512 →
    Result Δ (w.map f) (f u) (f H) σ (f y) q z → Pf Δ .bot d

theorem Answer.map (A : Answer Γ w u H t y d) (j : Force.extend f Γ Δ) :
    Answer Δ (w.map f) (f u) (f H) (f t) (f y) d :=
  by
    intro o Ξ g k σ q z qt R
    exact A (comp j k) σ q z qt R

def IndexedReturn (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n},
    Force.extend α (expanded (target (site Ω))) Γ →
    ∀ {θ H u β M t y}, Region Γ (targetSite α) θ H (α 11) M →
    Order.closed n Order.Change.law ∈ Γ → Order.closed n LowTag.law ∈ Γ →
    Pf Γ (.mem β θ) 24 → Pf Γ (bounded u β) 24 → Pf Γ (good θ) 48 →
    Pf Γ (Force.valid (targetSite α) t) 512 → Pf Γ (Force.named (targetSite α) y) 512 →
    DenseIndices Γ (targetSite α) u y →
    Answer Γ (targetSite α) u H t y (2^248+1) → Pf Γ .bot (2^248+2^247)

theorem predensity (run : IndexedReturn Ω) : Predensity Ω := by
  intro n Γ α e θ H u β M t y lo hi o lt b bd gh vt ly D
  obtain ⟨Z,law⟩ := registered e lo hi o lt
  have pj := Union.projectionLaw e
  have O := Union.preorderAt e
  let P := predense (targetSite α) u θ H t y
  have k := Force.addContext Γ (P.imp .bot)
  have bound := carry k bd
  rw [Order.Compose.renBounded] at bound
  have z := run (comp e k) (Z.map k) (carryLaw k law)
    (DecoderArithmetic.Values.closedMap k pj) (carry k b) bound (carryGood k gh)
    (carryValid k vt) (Order.extra (P.imp .bot) ly) (indices (O.map k)) (by
      intro m Δ f l σ q z qt R
      have i : Force.extend f Γ Δ := comp k l
      have no : Pf Δ (rename f (P.imp .bot)) 0 := get (l _ List.mem_cons_self)
      simp only [P,rename,predenseMap] at no
      have h := R.arrive (Z.map i) (carryLaw i law) (DecoderArithmetic.Values.closedMap i pj)
        (O.map i) (Dense.map D i) qt
      exact ap no h)
  apply z.impI.classical.enlarge _ (by decide)
  have := predenseSize (targetSite α) u θ H t y
  simp only [P,price,K,depth]
  omega

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonReduction

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonDC
section



/-! The forcing order at a given good head and the DC instance at
one coordinate. Both witnesses of the order remain in scope while
opening the check name for that index. -/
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
open private Source.Forcing.Realize.Critical.allOrder
  from Q5Bounds.Q5.Lower.Frontend.GenericZFDCDepth
open private Prepared.Bearing.HeadSite.bounds
  from Q5Bounds.Q5.Lower.Frontend.ForcingHeadSiteDC

structure ChoiceAt (Γ : List (HF.Formula n)) (θ σ C R κ : Fin n) : Prop where
  carrier : Pf Γ (Order.describes carrierF C θ) 24
  edges : Pf Γ (Order.describes edgeF R θ) 48
  input : Pf Γ (Force.checkAt κ σ) 24
  law : Pf Γ (rename (three C R κ) allForceDC) 24

theorem ChoiceAt.map (p : ChoiceAt Γ θ σ C R κ) (k : Force.extend f Γ Δ) :
    ChoiceAt Δ (f θ) (f σ) (f C) (f R) (f κ) := by
  have a := carry k p.carrier
  have b := carry k p.edges
  have c := carry k p.input
  have d := carry k p.law
  rw [Order.describes,Line.rename_comp,SetArithmetic.two_map] at a b
  rw [Force.checkAt,Line.rename_comp,SetArithmetic.three_map] at c
  rw [Line.rename_comp,SetArithmetic.three_map] at d
  exact ⟨a,b,c,d⟩

private theorem inside {P : HF.Formula (n+1)} (h : Pf Γ (ex P) d)
    (size : depth (ex P) ≤ 710)
    (go : ∀ {Ξ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Ξ →
      Pf Ξ P 0 → Pf Ξ .bot e) : Pf Γ .bot (max d e + 64) := by
  have k := go (Order.added P Γ) (get List.mem_cons_self)
  exact pad (h.exE (q:=.bot) k (Order.space size) (of_decide_eq_true rfl)) (by omega)

private theorem withName (ob : Pf Γ (rename (three C R θ) orderBody) 0)
    (lo : Pf Γ (.mem σ θ) 0) (co : Pf Γ (coordinateF σ) 0)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ κ, ChoiceAt Δ (f θ) (f σ) (f C) (f R) κ → Pf Δ .bot d) :
    Pf Γ .bot (d+256) := by
  have size : depth (rename (three C R θ) orderBody) ≤ 710 :=
    (depth_rename _ _).le.trans (Prepared.Bearing.HeadSite.bounds.1.trans (by decide))
  have data : Order.Given Γ (rename (three C R θ) orderBody) 0 := Order.Given.mk ob size
  unfold orderBody at data
  have outer := Order.Given.split data
  have inner := Order.Given.split (Order.Given.right outer)
  have car := Order.Given.pf (Order.Given.left outer)
  have ed := Order.Given.pf (Order.Given.left inner)
  have dc := Order.Given.pf (Order.Given.right inner)
  rw [Line.rename_comp,SetArithmetic.two_map] at car ed
  have inst := atCoordinate dc lo co
  have sz : depth (ex (andF (Prepared.inputAt 0 σ.succ)
      (rename (three C.succ R.succ 0) allForceDC))) ≤ 710 := by
    rw [depth_ex,depth_and,Prepared.inputAt,depth_rename,depth_rename]
    have := GraphKit.Checks.small
    have := Source.Forcing.Realize.Critical.allOrder
    omega
  refine pad (inside (e:=d) inst sz ?_) (by omega)
  intro Ξ k h
  have un : Order.Given Ξ (andF (Prepared.inputAt 0 σ.succ)
      (rename (three C.succ R.succ 0) allForceDC)) 0 := by
    rw [depth_ex] at sz
    exact Order.Given.mk h ((Nat.le_add_right _ 3).trans sz)
  have a := carry k car
  have b := carry k ed
  rw [Line.rename_comp,SetArithmetic.two_map] at a b
  exact go k 0 ⟨a,b,Order.Given.pf (Order.Given.left un),Order.Given.pf (Order.Given.right un)⟩

theorem readGood (gh : Pf Γ (good θ) 48) :
    Pf Γ (Head.limitAt θ) 72 ∧
    Pf Γ (ex (ex (rename (three 0 1 θ.succ.succ) orderBody))) 72 := by
  let f := fun _ : Fin 1 => θ
  have sm := (depth_rename f goodHead).le.trans Source.Forcing.Realize.Critical.goodHeadDepth
  have h : Order.Given Γ (rename f (andF GraphKit.Orders.limitStage
      (ex (ex orderBody)))) 48 := Order.Given.mk gh (sm.trans (by decide))
  have k := Order.Given.pf (Order.Given.right (Order.Given.split h))
  rw [Line.rename_ex,Line.rename_ex] at k
  have eq : Fin.cases (0 : Fin (n+2)) (Fin.succ ∘ Fin.cases 0 (Fin.succ ∘ f)) =
      three 0 1 θ.succ.succ := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun x => x.elim0))) i
  rw [eq] at k
  exact ⟨Order.Given.pf (Order.Given.left (Order.Given.split h)),k⟩

theorem withOrder (gh : Pf Γ (good θ) 48) (lo : Pf Γ (.mem σ θ) 0)
    (co : Pf Γ (coordinateF σ) 0)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ C R κ, ChoiceAt Δ (f θ) (f σ) C R κ → Pf Δ .bot d) :
    Pf Γ .bot (d+1024) := by
  have sz : depth (ex (ex (rename (three 0 1 θ.succ.succ) orderBody))) ≤ 710 := by
    rw [depth_ex,depth_ex,depth_rename]
    have := Prepared.Bearing.HeadSite.bounds.1
    omega
  refine pad (inside (e:=d+512) (readGood gh).2 sz ?_) (by omega)
  intro Ξ i t
  rw [depth_ex] at sz
  refine pad (inside (e:=d+256) t ((Nat.le_add_right _ 3).trans sz) ?_) (by omega)
  intro Φ j ob
  have k := comp i j
  have a := carry k co
  rw [Order.Compose.renCoord] at a
  refine withName ob (carry k lo) a ?_
  intro m Δ f l κ name
  exact go (comp k l) (f 0) (f 1) κ name

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonDC

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonApply
section



/-! # The head order and length for the decision history

We use a coordinate strictly above the support bound for u and strictly
below the already fixed regular head θ. This is the same head at which
the resulting refinement is to be lifted back to the full order.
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

open Greatest.Permutation.Mixed (carryLaw)

structure Slice (Γ : List (HF.Formula n)) (θ β σ C R κ : Fin n) : Prop where
  limit : Pf Γ (Head.limitAt θ) 0
  above : Pf Γ (.mem β σ) 0
  below : Pf Γ (.mem σ θ) 0
  coord : Pf Γ (coordinateF σ) 0
  choice : ChoiceAt Γ θ σ C R κ

theorem Slice.map (p : Slice Γ θ β σ C R κ) (k : Force.extend f Γ Δ) :
    Slice Δ (f θ) (f β) (f σ) (f C) (f R) (f κ) := by
  have a := carry k p.limit
  have b := carry k p.coord
  rw [Head.limitAt,Line.rename_comp] at a
  rw [Order.Compose.renCoord] at b
  exact ⟨a,carry k p.above,carry k p.below,b,p.choice.map k⟩

theorem withLength (paid : GroundRules.Ready Γ [Transversal.coordinateRule])
    (reg : Pf Γ (regularF θ) 24) (sm : Pf Γ (.mem β θ) 24) (gh : Pf Γ (good θ) 48)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ σ C R κ, Slice Δ (f θ) (f β) σ C R κ → Pf Δ .bot d) :
    Pf Γ .bot (d+2048) := by
  let L := Head.limitAt θ
  have k := Force.addContext Γ L
  have limit : Pf (L :: Γ) L 0 := get List.mem_cons_self
  have h := Transversal.withCoordinate (paid.map k)
    (Order.extra L (Order.Compose.ordOfReg reg)) limit (Order.extra L sm) (d:=d+1024) (by
      intro m Δ f l σ lo hi co
      refine withOrder (carryGood (comp k l) gh) hi co ?_
      intro o Ξ g j C R κ choice
      have a := carry (comp l j) limit
      have b := carry j co
      unfold L at a
      rw [Head.limitAt,Line.rename_comp] at a
      rw [Order.Compose.renCoord] at b
      exact go (comp k (comp l j)) (g σ) C R κ ⟨a,carry j lo,carry j hi,b,choice⟩)
  exact pad (h.inlineProof (readGood gh).1) (by omega)

theorem DenseIndices.map (a : DenseIndices Γ w u y) (j : Force.extend f Γ Δ) :
    DenseIndices Δ (w.map f) (f u) (f y) := by
  intro o d Ξ g k r vr σ i go
  exact a (comp j k) vr σ i go

/-- The history must return the indexed refinement for the actual
coordinate at which dependent choice was just specialized. -/
def AtLength (Γ : List (HF.Formula n)) (w : Site n) (u H σ t y : Fin n) (d : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ q z, Pf Δ (edge (w.map f) q (f t)) 512 →
    Result Δ (w.map f) (f u) (f H) (f σ) (f y) q z → Pf Δ .bot d

theorem AtLength.map (a : AtLength Γ w u H σ t y d) (j : Force.extend f Γ Δ) :
    AtLength Δ (w.map f) (f u) (f H) (f σ) (f t) (f y) d := by
  intro o Ξ g k q z qt h
  exact a (comp j k) q z qt h

def RunDC (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n},
    Force.extend α (expanded (target (site Ω))) Γ →
    ∀ {θ H u β M t y σ C R κ}, Region Γ (targetSite α) θ H (α 11) M →
    Order.closed n Order.Change.law ∈ Γ → Order.closed n LowTag.law ∈ Γ →
    Slice Γ θ β σ C R κ → Pf Γ (bounded u β) 24 →
    Pf Γ (Force.valid (targetSite α) t) 512 → Pf Γ (Force.named (targetSite α) y) 512 →
    DenseIndices Γ (targetSite α) u y →
    AtLength Γ (targetSite α) u H σ t y (2^248+1) → Pf Γ .bot (2^248+2^246)

theorem indexedReturn (paid : closedAtInput Transversal.coordinateRule.sentence ∈ Ω)
    (run : RunDC Ω) : IndexedReturn Ω := by
  intro n Γ α e θ H u β M t y Z law low sm bd gh vt ly D A
  have k := BoundedName.receipt e paid
  refine pad (withLength k Z.lo.reg sm gh (d:=2^248+2^246) ?_) (by decide)
  intro m Δ f i σ C R κ S
  have b := carry i bd
  rw [Order.Compose.renBounded] at b
  refine run (comp e i) (Z.map i) (carryLaw i law) (DecoderArithmetic.Values.closedMap i low)
    S b (carryValid i vt) (carry i ly) (DenseIndices.map D i) ?_
  intro o Ξ g j q z qt h
  exact A (comp i j) (g σ) q z qt h

theorem atDC (paid : closedAtInput Transversal.coordinateRule.sentence ∈ Ω)
    (run : RunDC Ω) : Predensity Ω := predensity (indexedReturn paid run)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonApply

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonSite
section



/-! # Using the forced atomic laws at the smaller order

The two equality inductions in setupTheory were closed with sixteen
variables. Instantiate them at the head order, reusing the very same
collection and separation instances. No last-height axiom at the
smaller order is used.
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
open GraphCollect.Assemble.Gap.Early.Index.DC
open Order.Compose.Joint.Ordinals (headClosed)
open Atoms.Equation (Closed)
open Foundation.AtomicInduction (Predicate instanceFor reflexivity transitivity
  reflexiveTest transitiveTest)
open Foundation.Chain (ordinaryInput atomic atomicProof twice box atomicSize)
open Line.Ground (inductionF progressiveF beforeF)
variable {Λ : List (HF.Formula 1)} {N : Fin n}

private theorem siteOrder (c : Closed Γ (setupTheory Λ)) (x : Fin n) :
    Force.extend (fun _ : Fin 7 => x) Exclusion.orderTheory Γ := by
  intro a ha
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
  rw [Order.closed,Line.rename_comp,show (fun _ : Fin 7 => x) ∘
    (Fin.elim0 : Fin 0 → Fin 7) = Fin.elim0 from funext fun i => i.elim0]
  apply c
  have b := orderInputs Λ
  simp only [First.ordList,RawSeparate.laws,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact b.meet
  · exact inputKept (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  · exact b.levels
  · exact b.steps
  · exact inputPairing _
  · exact b.equality.refl
  · exact b.equality.symm
  · exact b.equality.trans
  · exact b.equality.mem

private theorem atHead (A : Predicate) (c : Closed Γ (setupTheory Λ))
    (paid : ordinaryInput (atomic A Atoms.site) ∈ setupTheory Λ)
    (w : Site n) : Pf Γ (instanceFor A w) (2^243) := by
  have e := (orderInputs Λ).equality
  have env : Order.EqEnv Γ := ⟨c _ e.refl,c _ e.symm,c _ e.trans,c _ e.mem⟩
  apply atomicProof A env
  let f : Fin 16 → Fin n := fun i => if i = 5 then w.carrier else
    if i = 6 then w.order else w.names
  have le : depth (inductionF (box (box (atomic A Atoms.site)))) + 16 ≤ 2^252 + 32 := by
    rw [Line.Ground.depth_induction]
    have := twice (atomicSize A)
    omega
  have h := Foundation.reopenAt f le (c _ paid)
  simp only [inductionF,progressiveF,beforeF,box,Line.rename_and,rename,atomic,A.move] at h ⊢
  exact pad h (by decide)

theorem dataAt (e : Force.extend α (expanded (target (site Ω))) Γ)
    (O : Force.Preorder Γ w) : Foundation.Data Γ w := by
  let Λ := Prepared.Bearing.HeadSite.Five.initial (site Ω)
  have c := (headClosed (setupTheory Λ)).map e
  have g : GraphInputs (setupTheory Λ) :=
    graphInputs (collectionInputs (Operation.base (full (Joint.augment (baseList (site Ω))))))
  have sets : Atoms.Equation.Sets (setupTheory Λ) :=
    ⟨inputEquality _,inputPairing _,g.union,g.filter⟩
  have u : Atoms.EqLogic.Expansion Γ w := sets.expansionAt g.instances c w
  refine ⟨Atoms.Equation.lawsAt O u,u,?_⟩
  intro m Δ f i
  have r := atHead reflexiveTest (c.map i) (inputKept List.mem_cons_self) (w.map f)
  have t := atHead transitiveTest (c.map i) (inputKept (.tail _ List.mem_cons_self)) (w.map f)
  exact ⟨reflexivity (O.map i) (u.map i) r,transitivity (O.map i) (u.map i) t⟩

theorem withLaws (e : Force.extend α (expanded (target (site Ω))) Γ)
    (S : Slice Γ θ β σ C R κ) (N : Fin n)
    (go : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      Force.Preorder Δ ⟨C,R,N⟩ → Foundation.Data Δ ⟨C,R,N⟩ → Pf Δ .bot d) :
    Pf Γ .bot (d+72) := by
  let P := Order.describes carrierF C θ
  let Q := Order.describes edgeF R θ
  let Ξ := Q :: P :: Γ
  have i : Force.extend id Γ Ξ :=
    Atoms.EqLogic.keep fun _ h => .tail _ (.tail _ h)
  have c := (headClosed (setupTheory (Prepared.Bearing.HeadSite.Five.initial (site Ω)))).map e
  have O := Exclusion.preorder (Force.comp (siteOrder c θ) i)
    (C:=C) (D:=R) (κ:=θ) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
    (Order.extra Q (Order.extra P S.limit)) N
  have h := go i O (dataAt (comp e i) O)
  exact pad ((h.inlineProof (Order.extra P S.choice.edges)).inlineProof S.choice.carrier)
    (by omega)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonSite

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonStart
section



/-! # Projecting a live query into the head order

The working head starts at t restricted to θ. We retain that cut,
membership in the stage, and validity at both the small and large
orders. The ground check names are for the full carrier and t.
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
open Greatest.Permutation.Mixed (carryLaw)
variable {N X D : Fin n}
open private Order.spec from Hub.CodeSetOrderPairs

structure Start (Γ : List (HF.Formula n)) (w : Site n) (θ H t p C X D : Fin n) : Prop where
  cut : LowTag.Cut Γ t θ H p
  small : Pf Γ (.mem p H) (2^108)
  valid : Pf Γ (Force.valid w p) 512
  tag : Pf Γ (edge w t p) (2^239)
  low : Pf Γ (.mem p C) 512
  space : Pf Γ (checkAt X w.carrier) 0
  point : Pf Γ (checkAt D t) 0

theorem Start.map (a : Start Γ w θ H t p C X D) (i : Force.extend f Γ Δ) :
    Start Δ (w.map f) (f θ) (f H) (f t) (f p) (f C) (f X) (f D) :=
  ⟨a.cut.map i,carry i a.small,carryValid i a.valid,carryEdge i a.tag,
    carry i a.low,carryCheck i a.space,carryCheck i a.point⟩

private theorem validLow (Z : Region Γ w θ H b M) (S : Slice Γ θ β σ C R κ)
    (vt : Pf Γ (Force.valid w t) 512) (l : LowTag.Cut Γ t θ H p) :
    Pf Γ (.mem p C) (2^101) := by
  let P := relationF b t t
  let Q := cutF t θ p
  let J := HF.Formula.mem θ b
  let Ξ := J :: Q :: P :: Γ
  have i : Force.extend id Γ Ξ := Atoms.EqLogic.keep fun _ a => .tail _ (.tail _ (.tail _ a))
  have a := diagonalCut (Z.map i).env.ground (pad (Z.map i).lo.reg (by decide))
    (pad (Z.map i).hi.reg (by decide)) (get List.mem_cons_self)
    (x:=t) (a:=p) (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
  have bound : depth carrierF ≤ 420 := (GraphKit.Orders.dep_relation 1 0 0).trans (by decide)
  have access := (Order.spec Z.table.carrier t bound).1
  rw [Order.renameCarrier] at access
  have diag : Pf Γ P 513 := ap access vt
  have d := ((a.inlineProof (Order.extra Q (Order.extra P Z.lt))).inlineProof
    (Order.extra P l.desc.pf)).inlineProof diag
  exact pad (ap (readCarrier (B:=C) (s:=θ) (pad S.choice.carrier (by decide)) p).2 d) (by decide)

theorem withStart (Z : Region Γ w θ H b M) (S : Slice Γ θ β σ C R κ)
    (low : Order.closed n LowTag.law ∈ Γ) (checks : Checks Γ)
    (vt : Pf Γ (Force.valid w t) 512)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ p X D, Start Δ (w.map f) (f θ) (f H) (f t) p (f C) X D → Pf Δ .bot d) :
    Pf Γ .bot (d+2^109) := by
  refine pad (LowTag.withProjection (w:=w) (d:=d+2^102) Z.lo Z.hi Z.lt Z.table Z.pair low vt
    (of_decide_eq_true rfl) ?_) (by omega)
  intro m Δ f i p l small valid tag
  have v := validLow (Z.map i) (S.map i) (carryValid i vt) l
  let P := HF.Formula.mem p (f C)
  have j := Force.addContext Δ P
  have k := comp i j
  have r : Pf (P :: Δ) .bot (d+200) := by
    refine pad (withCheck (Q:=.bot) (d:=d+100) (checks.map k) (f w.carrier)
      (of_decide_eq_true rfl) ?_) (by omega)
    intro o Ξ g a X cx
    refine pad (withCheck (Q:=.bot) (d:=d) (checks.map (comp k a)) (g (f t))
      (of_decide_eq_true rfl) ?_) (by omega)
    intro s Φ h u D cd
    have z := comp j (comp a u)
    have live := carry (comp a u) (get (u:=P) (d:=512) List.mem_cons_self)
    have v₁ := carryValid (w:=w.map f) z valid
    have v₂ := carryEdge (w:=w.map f) (p:=p) (q:=f t) z tag
    have v₃ := carryCheck u cx
    exact go (comp i z) (h (g p)) (h X) D
      ⟨l.map z,carry z small,v₁,v₂,live,v₃,cd⟩
  exact pad (r.inlineProof v) (by omega)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonStart

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHeadRows
section



/-! # Single-condition tags for unrestricted forced subsets -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (active eqAt memAt carryActive carryEq)
open Foundation (carryMem)
open Order.Compose (Hit Goal done)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {C D p q r t B s y x h a v b U J H z : Fin n} {Q : HF.Formula n}
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Power.Recode (positive positiveMap positiveSize consequence consequenceMap consequenceSize)
open Decide
open Atoms.EqLogic (activeDepth included carryIncl)
open Order.Compose (sub)
variable {u c q0 : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

namespace Normal
def dataAt (w : Site n) (q y u r x c s : Fin n) : HF.Formula n :=
  andF (andF (op x c r) (doubleton s s c))
    (andF (andF (Force.valid w s) (edge w s q))
      (andF (Atoms.EqLogic.active w s x u) (positive w q s x y)))

def test (w : Site n) (q y u r : Fin n) : HF.Formula n :=
  ex (ex (ex (dataAt (((w.map Fin.succ).map Fin.succ).map Fin.succ)
    q.succ.succ.succ y.succ.succ.succ u.succ.succ.succ r.succ.succ.succ 2 1 0)))

theorem dataMap (f : Fin n → Fin m) :
    rename f (dataAt w q0 y u r x c s) =
      dataAt (w.map f) (f q0) (f y) (f u) (f r) (f x) (f c) (f s) := by
  simp only [dataAt,Line.rename_and,positiveMap]
  rfl

theorem testMap (f : Fin n → Fin m) :
    rename f (test w q0 y u r) = test (w.map f) (f q0) (f y) (f u) (f r) := by
  simp only [test,Line.rename_ex,dataMap]
  rfl

theorem dataSize (w : Site n) (q y u r x c s : Fin n) :
    depth (dataAt w q y u r x c s) ≤ 110 := by
  have a := activeDepth w s x u
  have b := positiveSize w q s x y
  have o := Graph.ordDepth x c r
  have j : depth (doubleton s s c) ≤ 30 := of_decide_eq_true rfl
  simp only [dataAt,depth_and,Atoms.EqLogic.edgeDepth,Force.valid,depth]
  omega

theorem testSize (w : Site n) (q y u r : Fin n) :
    depth (test w q y u r) ≤ 120 := by
  unfold test
  rw [depth_ex,depth_ex,depth_ex]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (dataSize ..) 3) 3) 3) (by decide)

def rows : BoundedName.Test 5 :=
  ⟨test (n:=6) ⟨4,5,4⟩ 1 2 3 0,by decide,(testSize ..).trans (by decide)⟩

def args (w : Site n) (q y u : Fin n) : Fin 5 → Fin n :=
  Fin.cases q (Fin.cases y (three u w.carrier w.order))

theorem evalRow (w : Site n) (q y u r : Fin n) :
    rows.atRow (args w q y u) r = test w q y u r := by
  unfold BoundedName.Test.atRow rows
  dsimp only
  rw [testMap]
  rfl

structure Sheet (Γ : List (HF.Formula n)) (w : Site n) (q y u H z : Fin n) : Prop where
  table : BoundedName.Table Γ rows (args w q y u) H z

theorem Sheet.map (h : Sheet Γ w q0 y u H z) (i : Force.extend f Γ Δ) :
    Sheet Δ (w.map f) (f q0) (f y) (f u) (f H) (f z) := by
  have v := h.table.map i
  have e : f ∘ args w q0 y u = args (w.map f) (f q0) (f y) (f u) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))))))
  rw [e] at v
  exact ⟨v⟩

theorem Sheet.selected (h : Sheet Γ w q0 y u H z) (l : Pf Γ (.mem r z) 24) :
    Hit Γ (test w q0 y u r) 51 := by
  rw [← evalRow]
  exact h.table.selected l

theorem Sheet.put (h : Sheet Γ w q0 y u H z) (l : Pf Γ (.mem r H) d)
    (o : Pf Γ (op x c r) d) (tag : Pf Γ (doubleton s s c) d) (vs : Pf Γ (Force.valid w s) d)
    (below : Pf Γ (edge w s q0) d) (act : Pf Γ (Atoms.EqLogic.active w s x u) d)
    (p : Pf Γ (positive w q0 s x y) d) : Pf Γ (.mem r z) (d+160) := by
  have b : Goal Γ (dataAt w q0 y u r x c s) (d+72) := by
    unfold dataAt
    exact (((done o).leftRight (done tag)).leftRight
      (((done vs).leftRight (done below)).leftRight ((done act).leftRight (done p)))).raise
      (by omega)
  have a : Goal Γ (test w q0 y u r) (d+108) := by
    unfold test
    refine Goal.witness (d:=d+96) x ?_
    rw [Line.rename_ex]
    refine Goal.witness (d:=d+84) c ?_
    simp only [Line.rename_ex]
    refine Goal.witness (d:=d+72) s ?_
    simp only [dataMap]
    exact b
  exact pad (h.table.put (e:=d+108) l (by rw [evalRow]; exact a ((testSize ..).trans (by decide)))) (by omega)

private theorem fields (h : Hit Γ (dataAt w q0 y u r x c s) 0)
    (body : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      Pf Δ (op x c r) 24 → Pf Δ (doubleton s s c) 24 →
      Pf Δ (Force.valid w s) 24 → Pf Δ (edge w s q0) 24 →
      Pf Δ (Atoms.EqLogic.active w s x u) 24 →
      Pf Δ (positive w q0 s x y) 24 → Pf Δ Q d) : Pf Γ Q (72+d) := by
  let P := andF (op x c r) (doubleton s s c)
  let A := andF (Force.valid w s) (edge w s q0)
  let R := andF (Atoms.EqLogic.active w s x u) (positive w q0 s x y)
  let Δ := P :: A :: R :: Γ
  have i : Force.extend id Γ Δ := Atoms.EqLogic.keep fun _ j => .tail _ (.tail _ (.tail _ j))
  unfold dataAt at h
  have a : Hit Δ P 0 := ⟨get List.mem_cons_self,h.left.size⟩
  have b : Hit Δ A 0 := ⟨get (.tail _ List.mem_cons_self),h.right.left.size⟩
  have c' : Hit Δ R 0 := ⟨get (.tail _ (.tail _ List.mem_cons_self)),h.right.right.size⟩
  unfold P at a
  unfold A at b
  unfold R at c'
  apply (body i a.left.pf a.right.pf b.left.pf b.right.pf c'.left.pf c'.right.pf).supplyAll le_rfl
  intro p hp
  rcases List.mem_cons.mp hp with rfl|hp
  · exact pad h.left.pf (by decide)
  rcases List.mem_cons.mp hp with rfl|hp
  · exact pad h.right.left.pf (by decide)
  rcases List.mem_cons.mp hp with rfl|hp
  · exact pad h.right.right.pf (by decide)
  exact get hp

open private Union.single from Hub.CodeSiteRankPowerEntry

theorem read (a : Hit Γ (test w q0 y u r) 51) (size : price Q+64 ≤ K)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ x c s, Pf Δ (op x c (f r)) 24 → Pf Δ (doubleton s s c) 24 →
      Pf Δ (Force.valid (w.map f) s) 24 → Pf Δ (edge (w.map f) s (f q0)) 24 →
      Pf Δ (Atoms.EqLogic.active (w.map f) s x (f u)) 24 →
      Pf Δ (positive (w.map f) (f q0) s x (f y)) 24 → Pf Δ (rename f Q) d) :
    Pf Γ Q (d+512) := by
  unfold test at a
  refine pad (Union.single (d:=d+288) a size ?_) (by omega)
  intro Δ i g size₁
  refine pad (Union.single (d:=d+192) g size₁ ?_) (by omega)
  intro Θ j h₁ size₂
  refine pad (Union.single (d:=d+96) h₁ size₂ ?_) (by omega)
  intro Ψ k h₂ _
  refine pad (fields (d:=d) h₂ ?_) (by omega)
  intro Λ u₁ o jc va nz l₁ l₂
  rw [Line.rename_comp,Line.rename_comp]
  exact body (comp i (comp j (comp k u₁))) 2 1 0 o jc va nz l₁ l₂

end Normal

end Q5Bounds.Frontend.SetProof.HeadForcing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHeadRows

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHeadActivation
section


/-! # Introducing and eliminating a tagged row at its actual condition -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (active eqAt memAt carryActive carryEq)
open Foundation (carryMem)
open Order.Compose (Hit Goal done)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {C D p q r t B s y x h a v b U J H z : Fin n} {Q : HF.Formula n}
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Power.Recode (positive positiveMap positiveSize consequence consequenceMap consequenceSize)
open Decide
open Atoms.EqLogic (activeDepth included carryIncl)
open Order.Compose (sub)
variable {u c q0 : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

open Search.Reflection.Operation.Forward.Joint
namespace Normal
open private Power.Recode.descend from Hub.CodeSiteRankPowerEntry
open private lower from Hub.CodeSiteBuildRows

theorem Sheet.sound (h : Sheet Γ w q0 y u H z) (E : Order.EqEnv Γ) (O : Force.Preorder Γ w)
    (vt : Pf Γ (Force.valid w t) 512) (a : Pf Γ (Atoms.EqLogic.active w t b z) 512) :
    Pf Γ (consequence w q0 y u t b) (2^240+700) := by
  have sz := (consequenceSize w q0 y u t b).trans (by decide : 100 ≤ 430)
  refine pad (h.table.readAt (d:=2^240+537) a sz ?_) (by decide)
  intro m Δ f i c r ord mark _ row
  rw [consequenceMap]
  have test' : Hit Δ (test (w.map f) (f q0) (f y) (f u) r) 51 := by
    unfold BoundedName.Test.atRow rows at row
    dsimp only at row
    rw [testMap] at row
    exact row
  have cost := Order.room ((consequenceSize (w.map f) (f q0) (f y) (f u) (f t) (f b)).trans (by decide))
  refine read (d:=2^240+25) test' cost ?_
  intro j Ξ g k x a s o tag vs _ act pos
  rw [consequenceMap]
  have v' := carryValid (comp i k) vt
  exact Power.Recode.descend (r:=g r) (x:=x) (a:=g c) (c:=a)
    (E.map (comp i k)) (O.map (comp i k)) v'
    (carry k mark) o (carry k ord) tag vs act pos

/-- The row bound depends on the ambient name and the forcing carrier.
It is chosen before the name of the subset to be represented. -/
def Space (Γ : List (HF.Formula n)) (w : Site n) (u H : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ x s c r, Pf Δ (Force.valid (w.map f) s) 512 →
    Pf Δ (Atoms.EqLogic.active (w.map f) s x (f u)) 512 →
    Pf Δ (doubleton s s c) 0 → Pf Δ (op x c r) 0 → Pf Δ (.mem r (f H)) (2^240)

theorem Space.map (h : Space Γ w u H) (i : Force.extend f Γ Δ) :
    Space Δ (w.map f) (f u) (f H) := fun j => h (comp i j)

private theorem persist (A : Foundation.Data Γ w) (h : Fin n)
    (vs : Pf Γ (Force.valid w s) 512) (p : Pf Γ (memAt w s x y) Decide.H) :
    Pf Γ (positive w h s x y) (Decide.H+16) := by
  let W := w.map Fin.succ
  let V := Force.valid W 0
  let R := edge W 0 h.succ
  let L := edge W 0 s.succ
  let Δ := L :: R :: V :: Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ Δ :=
    fun _ a => .tail _ (.tail _ (.tail _ (List.mem_map_of_mem a)))
  have v : Pf Δ V 512 := get (.tail _ (.tail _ List.mem_cons_self))
  have l : Pf Δ L 512 := get List.mem_cons_self
  have u := lower (A.map i) (carryValid i vs) v l (carryMem i p)
  apply u.impI.impI.impI.allI.enlarge _ (by decide)
  have r := positiveSize w h s x y
  simp only [Power.Recode.positive,V,L,R,W,price,depth,K] at r ⊢
  omega

theorem Sheet.write (h : Sheet Γ w q0 y u H z) (O : Force.Preorder Γ w)
    (A : Foundation.Data Γ w) (pair : Order.pairLaw n ∈ Γ) (R : Space Γ w u H)
    (vs : Pf Γ (Force.valid w s) 512) (sq : Pf Γ (edge w s q0) Decide.H)
    (act : Pf Γ (Atoms.EqLogic.active w s x u) 512)
    (p : Pf Γ (memAt w s x y) Decide.H) :
    Pf Γ (Atoms.EqLogic.active w s x z) (Decide.H+512) := by
  let C := doubleton s.succ s.succ 0
  let P := op x.succ.succ 1 0
  let Δ := C :: Γ.map (rename Fin.succ)
  let Ξ := P :: Δ.map (rename Fin.succ)
  have i := Order.added C Γ
  have j := Order.added P Δ
  have g := comp i j
  have b : Pf Ξ (doubleton s.succ.succ s.succ.succ 1) 0 :=
    carry j (get (u:=C) List.mem_cons_self)
  have o : Pf Ξ P 0 := get List.mem_cons_self
  have v := carryValid g vs
  have a := carryActive g act
  have l := R g _ _ 1 0 v a b o
  have po := carry g (persist A q0 vs p)
  rw [positiveMap] at po
  have ok := (h.map g).put (d:=Decide.H+16) (r:=0) (c:=1)
    (pad l (by decide)) (pad o (by decide)) (pad b (by decide))
    (pad v (by decide)) (pad (carryEdge g sq) (by decide)) (pad a (by decide)) po
  have e := Graph.entryIntro o ok
  have r := Filter.activateAt v v (pad (ap ((O.map g).refl _) v) (by decide))
    b e (by decide)
  have sz := (activeDepth w s x z).trans (by decide : _ ≤ 430)
  have a' := (Order.makePairs (Graph.carryPair i pair) x.succ 0).exE
    (q:=rename Fin.succ (Atoms.EqLogic.active w s x z)) (e:=Decide.H+256)
    (by rw [Line.rename_comp]; exact pad r (by decide))
    (of_decide_eq_true rfl) (Order.room (by rw [depth_rename]; exact sz))
  exact pad ((Atoms.Equation.makeSet pair s s).exE a' (of_decide_eq_true rfl)
    (Order.room sz)) (by decide)
end Normal

end Q5Bounds.Frontend.SetProof.HeadForcing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHeadActivation

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHeadEquality
section


/-! # Forced equality for the normal form without a name-domain premise -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (active eqAt memAt carryActive carryEq)
open Foundation (carryMem)
open Order.Compose (Hit Goal done)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {C D p q r t B s y x h a v b U J H z : Fin n} {Q : HF.Formula n}
open Search.Reflection.Operation.Forward.Joint
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Power.Recode (positive positiveMap positiveSize consequence consequenceMap consequenceSize)
open Decide
open Atoms.EqLogic (activeDepth included carryIncl)
open Order.Compose (sub)
variable {u c q0 : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

namespace Normal
open Atoms.EqLogic (liftLower introLower selectChild liftChild introChild)
open private lower from Hub.CodeSiteBuildRows
open private Power.Recode.equality from Hub.CodeSiteRankPowerComparison

theorem includeVia {cost : Nat}
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ t x, Pf Δ (Force.valid (w.map f) t) 512 →
      Pf Δ (edge (w.map f) t (f q0)) 512 → Pf Δ (Atoms.EqLogic.active (w.map f) t x (f y)) 512 →
      Pf Δ (memAt (w.map f) t x (f z)) cost) :
    Pf Γ (included w q0 y z) (cost+14) := by
  have i := liftLower Γ w q0
  have j := liftChild (Atoms.EqLogic.lower Γ w q0) (w.map Fin.succ) 0 y.succ
  have v : Pf (Atoms.EqLogic.lower Γ w q0) (Force.valid (w.map Fin.succ) 0) 512 :=
    get (.tail _ List.mem_cons_self)
  have r : Pf (Atoms.EqLogic.lower Γ w q0) (edge (w.map Fin.succ) 0 q0.succ) 512 :=
    get List.mem_cons_self
  have k := comp i j
  have v' := carryValid j v
  have act : Pf (selectChild (Atoms.EqLogic.lower Γ w q0) (w.map Fin.succ) 0 y.succ)
      (Atoms.EqLogic.active ((w.map Fin.succ).map Fin.succ) (Fin.succ 0) 0 y.succ.succ) 512 :=
    get List.mem_cons_self
  have b := body k (Fin.succ 0) 0 v' (carryEdge j r) act
  have ch := introChild (Γ:=Atoms.EqLogic.lower Γ w q0) (w:=w.map Fin.succ)
    (q:=0) (x:=y.succ) (y:=z.succ) b
  exact introLower (Γ:=Γ) (w:=w) (p:=q0) (x:=y) (y:=z) ch

attribute [local irreducible] memAt Atoms.EqLogic.active Force.valid edge

theorem Sheet.reverse (h : Sheet Γ w q0 y u H z) (E : Order.EqEnv Γ)
    (O : Force.Preorder Γ w) : Pf Γ (included w q0 z y) (2^247+14) := by
  apply includeVia
  intro m Δ f i t x vt tq act
  have k := (h.map i).sound (E.map i) (O.map i) vt act
  have k := Hit.mk k ((consequenceSize ..).trans (by decide))
  unfold consequence at k
  exact pad (ap k.right.pf tq) (by decide)

private theorem hit (h : Sheet Γ w q0 y u H z)
    (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (pair : Order.pairLaw n ∈ Γ) (R : Space Γ w u H)
    (vq : Pf Γ (Force.valid w q0) 512)
    (vt : Pf Γ (Force.valid w t) 512)
    (vr : Pf Γ (Force.valid w r) 512)
    (tq : Pf Γ (edge w t q0) 512)
    (rt : Pf Γ (edge w r t) 512)
    (no : Pf Γ (notMem w r x z) 512)
    (xy : Pf Γ (memAt w t x y) (2^245))
    (xu : Pf Γ (memAt w t x u) (2^247+2^245)) :
    Pf Γ .bot (2^247+2^245+256) := by
  have rq := Foundation.chain A (pad vq (by decide)) (pad vt (by decide))
    (pad vr (by decide)) rt tq
  refine pad (Foundation.witness (k:=2^247+2^244) xu vr rt ?_) (by decide)
  intro k Δ f i p b vp pr act eq
  have D := A.map i
  have vt' := carryValid i vt
  have vr' := carryValid i vr
  have pt := Foundation.chain D (pad vt' (by decide)) (pad vr' (by decide))
    (pad vp (by decide)) pr (carryEdge i rt)
  have pq := Foundation.chain D (pad (carryValid i vq) (by decide)) (pad vr' (by decide))
    (pad vp (by decide)) pr (carryEdge i rq)
  have by' := Decide.transport D vp eq (ap (D.here.refl p (f y)) vp)
    (lower D vt' vp pt (carryMem i xy))

  have b' := (h.map i).write (O.map i) D (Graph.carryPair i pair) (R.map i) vp
    (pad pq (by decide)) act (pad by' (by decide))
  have e := Force.addContext Δ (Atoms.EqLogic.active (w.map f) p b (f z))
  have v := carryValid e vp
  have m := assignChild (z:=f z) (D.map e) v (get List.mem_cons_self) (carryEq e eq)
  have no' := carryNotMem (comp i e) no
  have bad := denyMem v (carryEdge e pr) no' m
  exact pad (bad.inlineProof b') (by decide)

/-- Extensional equality is forced already at the given head.
The input name need not be in a bounded hierarchy of names. -/
theorem Sheet.equal (h : Sheet Γ w q0 y u H z) (E : Order.EqEnv Γ)
    (O : Force.Preorder Γ w) (A : Foundation.Data Γ w)
    (pair : Order.pairLaw n ∈ Γ) (R : Space Γ w u H)
    (vq : Pf Γ (Force.valid w q0) 512)
    (inc : Pf Γ (included w q0 y u) Atoms.EqLogic.H) :
    Pf Γ (eqAt w q0 y z) (2^247+2^246+24) := by
  refine Power.Recode.equality A vq (includeVia ?_) (h.reverse E O)
  intro m Δ f i t x vt tq act
  have D := A.map i
  have xu := Atoms.EqLogic.atChild
    (Atoms.EqLogic.atLower (carryIncl i inc) vt (pad tq (by decide))) (pad act (by decide))
  have xy := childMember D vt act
  unfold memAt
  refine pad (Decide.regular (d:=2^247+2^245+256)
    (σ:=two x (f z)) D vt (.mem 0 1) (by decide) ?_) (by decide)
  intro k Ξ g j r vr rt no
  rw [SetArithmetic.two_map] at no
  have l := comp i j
  exact hit (q0:=g (f q0)) (x:=g x) (t:=g t) (r:=r) (h.map l) (A.map l) (O.map l)
    (Graph.carryPair l pair) (R.map l) (carryValid l vq) (carryValid j vt) vr
    (carryEdge j tq) rt no (pad (carryMem j xy) (by decide)) (pad (carryMem j xu) (by decide))
end Normal
end Q5Bounds.Frontend.SetProof.HeadForcing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHeadEquality
