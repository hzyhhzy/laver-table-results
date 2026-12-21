import Hub.CodeInitialHistoryDecisionRun
import Hub.CodeInitialHistoryDecisionLookup
import Hub.CodeSitePowerShortEarlier
import Hub.CodeInitialExclusionLocal
import Hub.CodeInitialHistoryStage
import Hub.CodeSitePowerShortRecords
import Hub.CodeSitePowerCommonRead
import Hub.CodeInitialHistoryGroundRead

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryReflect
section



/-! # Reflecting equality of two old readings

A counterexample below the old head would force negative equality.
Move this single formula along the two edges and lift that refinement
below the later condition. Equality at the lift gives the contradiction
needed for regularity in the earlier order. -/
set_option pp.maxSteps 1200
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

open Atoms.EqLogic (eqAt)
open SetArithmetic (two)
open HeadForcing.Dependent.Transition
open GraphKit.Orders (cutF)
open Force (ap carryValid carryEdge)

variable {z : Fin n}

private theorem deny (deny : Pf Γ (Decide.notEq v q x y) (2^246+200))
    (vr : Pf Γ (Force.valid v r) 512) (rq : Pf Γ (edge v r q) (2^245))
    (eq : Pf Γ (eqAt v r x y) (2^248+2^246)) :
    Pf Γ .bot (2^248+2^246+5) := by
  have a := DC.First.applyAt (σ:=two x y) (a:=.eq 0 1) (b:=.bot)
    (p:=q) (q:=r) (C:=v.carrier) (D:=v.order) (d:=2^246+200) (j:=512)
    (k:=2^245) (e:=2^248+2^246) (by decide) deny vr rq eq
  exact a

private theorem installEdge (h : Pf Γ (edge v p q) d)
    (go : ∀ {Δ}, Force.extend id Γ Δ → Pf Δ (edge v p q) (2^245) → Pf Δ .bot k) :
    Pf Γ .bot (max d k + 3) := by
  exact (h.cut (go (Force.addContext Γ (edge v p q)) (get List.mem_cons_self))).enlarge
    (of_decide_eq_true rfl) (by omega)

private theorem joinLater (ramps : Ramps Γ w v κ) (O : Force.Preorder Γ v)
    (vp : Pf Γ (Force.valid w p) 512) (vq : Pf Γ (Force.valid w q) 512)
    (vr : Pf Γ (Force.valid v r) 512) (rq : Pf Γ (edge v r q) (2^245))
    (qp : Pf Γ (edge w q p) 512) : Pf Γ (edge v r p) (2^246+12) :=
  pad (ap (ap (ap (ap (ap (O.trans p q r) (ramps.up vp)) (ramps.up vq)) vr) rq)
    (ramps.edgeUp vq vp (pad qp (by decide)))) (by decide)

theorem Transport.reflect (h : Transport Γ w v E κ) (ramps : Ramps Γ w v κ)
    (cw : Short.Rules Γ w) (cv : Short.Rules Γ v)
    (vz : Pf Γ (Force.valid v z) 512) (va : Pf Γ (Force.valid w a) 512)
    (cut : Pf Γ (cutF z κ a) 512) (vp : Pf Γ (Force.valid w p) 512)
    (pa : Pf Γ (edge w p a) (2^245))
    (ex : Pf Γ (entry E x x') (2^246)) (ey : Pf Γ (entry E y y') (2^246))
    (yes : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ r, Pf Δ (Force.valid (v.map f) r) 512 → Pf Δ (edge (v.map f) r (f z)) (2^245) →
      Pf Δ (edge (v.map f) r (f p)) (2^245) →
      Pf Δ (eqAt (v.map f) r (f x') (f y')) (2^248+2^246)) :
    Pf Γ (eqAt w p x y) (2^248+2^246+2^245) := by
  refine pad (Decide.regular (d:=2^248+2^246+2^244) (σ:=two x y)
    cw.A vp (.eq 0 1) (by decide) ?_) (by decide)
  intro m Δ f i q vq qp no
  rw [SetArithmetic.two_map] at no
  have denial : Pf Δ (Decide.notEq (v.map f) q (f x') (f y')) (2^246+200) :=
    (h.map i).notEqual vq (carry i ex) (carry i ey) (pad no (by decide))
  have qa := DC.First.chainJoin (w:=w.map f) (p:=f a) (q:=f p) (u:=q)
    (a:=512) (b:=2^245) (cw.O.map i) (carryValid i va) (carryValid i vp) vq qp (carryEdge i pa)
  refine pad (installEdge (v:=w.map f) (p:=q) (q:=f a) (k:=2^248+2^246+2^243+80) qa ?_) (by decide)
  intro Ξ j qa'
  have ij := comp i j
  have ca := carry ij cut
  rw [Order.Compose.renCut] at ca
  have vq' := carryValid j vq
  refine pad ((ramps.map ij).lift (d:=2^248+2^246+60) (h:=q) (z:=f z) (a:=f a)
    (carryValid ij vz) (carryValid ij va) ca vq' qa' ?_) (by decide)
  intro l Θ g k r vr rz rq
  have ik := comp ij k
  have jk := comp j k
  have hi := carryValid jk vq
  have e := carryEdge jk qp
  have rp := joinLater (p:=g (f p)) (q:=g q) (r:=r) (ramps.map ik)
    (cv.O.map ik) (carryValid ik vp) hi vr rq e
  refine pad (installEdge (k:=2^248+2^246+5) rp ?_) (by decide)
  intro Ψ b rp'
  have t := comp ik b
  have u := comp jk b
  have vr' := carryValid b vr
  have rz' := carryEdge b rz
  have rq' := carryEdge b rq
  have eq := yes t r vr' rz' rp'
  have ng := Decide.carryNotEq u denial
  exact deny ng vr' rq' eq

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryReflect

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryMarkWindow
section








/-! # Agreement of two later readings of earlier marks -/
set_option pp.maxSteps 1800
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration.Readback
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
open Decide (carryCheck)
open Decide.Graph (carryPair)
open Atoms.EqLogic (active memAt eqAt)
open GroundRules (Ready Rule)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w V : Site n} {X T Z : Fin n} {f : Fin n → Fin m}
  {S Y F E σ p q r z c a i b u x y j H t v : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

open GraphKit.Orders (cutF)
open Atoms.EqLogic (carryActive carryEq)
open Q5Bounds.Theory (ordinalFormula)
open Q5Bounds.Choice (seqFormula)
open Short.Inject (flipEq)
variable {κ h h₀ o k J I s A P L u' b' : Fin n}

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

theorem cutAt {a b : HF.Formula n} (t : Pf Γ a d) (u : Pf (a::Γ) b e)
    (small : depth a ≤ 600) (little : depth b ≤ 600) :
    Pf Γ b (max d e + 4) := by
  refine (t.cut u).enlarge ?_ (by omega)
  simp only [price,depth,K]
  omega

theorem edgeSize (V : Site n) (v o : Fin n) : depth (edge V v o) ≤ 600 :=
  (Atoms.EqLogic.edgeDepth ..).le.trans (by decide)

theorem linkBound (V : Site n) (v o i b : Fin n) : depth (Link V v o i b) ≤ 600 :=
  (Source.Forcing.Realize.Critical.forceDepth (entry (0:Fin 3) 1 2)
    v V.carrier V.order (three o i b)).trans (by decide +kernel)

theorem historySize (V : Site n) (v o i b : Fin n) : depth (History V v i b o) ≤ 600 :=
  (Source.Forcing.Realize.Critical.forceDepth (seqFormula (0:Fin 3) 1 2)
    v V.carrier V.order (three o i b)).trans (by decide +kernel)

theorem eqSize (V : Site n) (v o i : Fin n) : depth (eqAt V v o i) ≤ 600 :=
  (Atoms.EqLogic.eqDepth ..).trans (by decide)

theorem graphSize (E x y : Fin n) : depth (entry E x y) ≤ 600 := of_decide_eq_true rfl

theorem entries {a : Nat} (C : Short.Rules Γ V) (vp : Pf Γ (Force.valid V p) 512)
    (hist : Pf Γ (History V p S Y T) a)
    (one : Pf Γ (Link V p T i x) d) (two : Pf Γ (Link V p T i y) e) :
    Pf Γ (eqAt V p x y) (max (max a d) (max e (2^248))+20) := by
  let H := History V p S Y T
  let L := Link V p T i x
  let R := Link V p T i y
  have j : Force.extend id Γ (R::L::H::Γ) :=
    Atoms.EqLogic.keep fun _ u => .tail _ (.tail _ (.tail _ u))
  have same : Pf (R::L::H::Γ) (eqAt V p x y) (2^247+3000) :=
    Coordinates.entryEquality (i:=S) (Y:=Y) (s:=T) (j:=i)
      (C.map j) (carryValid j vp) (get (.tail _ (.tail _ List.mem_cons_self)))
      (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact pad (cutAt hist (cutAt (Order.extra H one)
    (cutAt (Order.extra L (Order.extra H two)) same (linkBound ..) (eqSize ..))
    (linkBound ..) (eqSize ..)) (historySize ..) (eqSize ..)) (by omega)

theorem adjustFirst (C : Short.Rules Γ V) (vp : Pf Γ (Force.valid V p) 512)
    (same : Pf Γ (eqAt V p i I) d) (h : Pf Γ (Link V p T i b) e) :
    Pf Γ (Link V p T I b) (max d (max e (2^246))+12) := by
  let P := eqAt V p i I
  have R := C.A.map (Force.addContext Γ P)
  have refl := pad (ap (C.A.here.refl p b) vp) (show _ ≤ 2^245 by decide)
  have si : Pf (P::Γ) P (2^245) := get List.mem_cons_self
  have so := Power.Recode.Common.MixedHistory.replace R (Order.extra P vp) si
    (Order.extra P refl) (Order.extra P h)
  exact pad (cutAt same so (eqSize ..) (linkBound ..)) (by omega)

theorem belowSequence {a : Nat} (C : Short.Rules Γ V) (vp : Pf Γ (Force.valid V p) a)
    (vr : Pf Γ (Force.valid V r) 512) (rp : Pf Γ (edge V r p) d)
    (seq : Pf Γ (History V p S Y T) e) :
    Pf Γ (History V r S Y T) (max (max a d) (max e (2^239))+1600) := by
  let A := Force.valid V p
  let B := edge V r p
  have j : Force.extend id Γ (B::A::Γ) := Atoms.EqLogic.keep fun _ u => .tail _ (.tail _ u)
  have v : Pf (B::A::Γ) (Force.valid V p) 512 := get (.tail _ List.mem_cons_self)
  have h : Pf (B::A::Γ) (History V r S Y T) (max e (2^239)+1500) :=
    refineHistory (C.O.map j) v (carryValid j vr) (get List.mem_cons_self)
      (carryHistory j seq)
  exact pad (cutAt vp (cutAt (Order.extra A rp) h (edgeSize ..) (historySize ..))
    (of_decide_eq_true rfl) (historySize ..)) (by omega)

theorem belowEntry {a : Nat} (C : Short.Rules Γ V) (vp : Pf Γ (Force.valid V p) a)
    (vr : Pf Γ (Force.valid V r) 512) (rp : Pf Γ (edge V r p) d)
    (l : Pf Γ (Link V p T i b) e) :
    Pf Γ (Link V r T i b) (max (max a d) (max e (2^239))+1600) := by
  let A := Force.valid V p
  let B := edge V r p
  have j : Force.extend id Γ (B::A::Γ) := Atoms.EqLogic.keep fun _ u => .tail _ (.tail _ u)
  have v : Pf (B::A::Γ) (Force.valid V p) 512 := get (.tail _ List.mem_cons_self)
  have h : Pf (B::A::Γ) (Link V r T i b) (max e (2^239)+1500) :=
    Short.belowLink (C.O.map j) v (carryValid j vr) (get List.mem_cons_self)
      (Short.carryLink j l)
  exact pad (cutAt vp (cutAt (Order.extra A rp) h (edgeSize ..) (linkBound ..))
    (of_decide_eq_true rfl) (linkBound ..)) (by omega)

structure Window (Γ : List (HF.Formula n)) (w V : Site n)
    (E κ Z h₀ σ S Y T : Fin n) : Prop extends Base Γ w V κ Z h₀ where
  trn : Transport Γ w V E κ
  ord : Pf Γ (ordinalFormula κ) (2^241)
  short : Pf Γ (.mem σ κ) (2^241)
  hist : Pf Γ (History V Z S Y T) (2^248+2^241)

theorem Window.map (s : Window Γ w V E κ Z h₀ σ S Y T) (k : Force.extend f Γ Δ) :
    Window Δ (w.map f) (V.map f) (f E) (f κ) (f Z) (f h₀) (f σ) (f S) (f Y) (f T) := by
  have a := carry k s.ord
  rw [Order.Compose.renOrd] at a
  exact ⟨s.toBase.map k,s.trn.map k,a,carry k s.short,carryHistory k s.hist⟩

theorem Window.check (s : Window Γ w V E κ Z h₀ σ S Y T)
    (lt : Pf Γ (.mem j σ) 512) (ci : Pf Γ (checkAt i j) 512) :
    Pf Γ (entry E i i) (2^248+2^242) := by
  have low := Order.Compose.trans s.ord s.short lt
  let A := HF.Formula.mem j κ
  let B := checkAt i j
  have k : Force.extend id Γ (B::A::Γ) := Atoms.EqLogic.keep fun _ u => .tail _ (.tail _ u)
  have b : Pf (B::A::Γ) (entry E i i) (2^248) :=
    (s.trn.map k).check (a:=j) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact pad ((b.inlineProof (Order.extra A ci)).inlineProof low) (by decide)

theorem Window.adjust (s : Window Γ w V E κ Z h₀ σ S Y T)
    (vr : Pf Γ (Force.valid w r) 512) (first : Pf Γ (entry E i i) (2^248+2^242))
    (last : Pf Γ (entry E I I) (2^248+2^242))
    (same : Pf Γ (eqAt w r i I) (2^248+2^242)) :
    Pf Γ (eqAt V r i I) (2^248+2^243) := by
  let A := entry E i i
  let B := entry E I I
  let D := eqAt w r i I
  have j : Force.extend id Γ (D::B::A::Γ) :=
    Atoms.EqLogic.keep fun _ u => .tail _ (.tail _ (.tail _ u))
  have e : Pf (D::B::A::Γ) (eqAt V r i I) (2^246+200) :=
    (s.trn.map j).equal (x:=i) (y:=I) (carryValid j vr)
      (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
      (get List.mem_cons_self)
  exact pad (cutAt first (cutAt (Order.extra A last)
    (cutAt (Order.extra B (Order.extra A same)) e (eqSize ..) (eqSize ..))
    (graphSize ..) (eqSize ..)) (graphSize ..) (eqSize ..)) (by decide)

theorem Window.hits (s : Window Γ w V E κ Z h₀ σ S Y T)
    (M : Mark Γ w V Z T X σ E p a i b u)
    (vh : Pf Γ (Force.valid w h) 512) (hp : Pf Γ (edge w h p) (2^245))
    (vr : Pf Γ (Force.valid V r) 512) (rz : Pf Γ (edge V r Z) (2^245))
    (rh : Pf Γ (edge V r h) (2^245)) :
    Pf Γ (Link V r T i u) (2^247) := by
  have rp := ap (ap (ap (ap (ap (s.later.O.trans p h r) (s.ramps.up M.valid))
    (s.ramps.up vh)) vr) rh) (s.ramps.edgeUp vh M.valid hp)
  exact pad (usePromise M.row vr rz rp) (by decide)

theorem lowerEquality {a : Nat} (C : Short.Rules Γ V) (vp : Pf Γ (Force.valid V p) a)
    (vr : Pf Γ (Force.valid V r) 512) (rp : Pf Γ (edge V r p) d)
    (eq : Pf Γ (eqAt V p x y) e) :
    Pf Γ (eqAt V r x y) (max (max a d) (max e (2^245))+16) := by
  let A := Force.valid V p
  have j := Force.addContext Γ A
  have v : Pf (A::Γ) (Force.valid V p) 512 := get List.mem_cons_self
  have out := (C.A.map j).lowerEq v (Order.extra A vr) (Order.extra A rp) (Order.extra A eq)
  exact pad (cutAt vp out (of_decide_eq_true rfl) (eqSize ..)) (by unfold Force.T; omega)

theorem Window.laterMatch (s : Window Γ w V E κ Z h₀ σ S Y T)
    (M : Mark Γ w V Z T X σ E p a i b u)
    (N : Mark Γ w V Z T X σ E P A I b' u')
    (vh : Pf Γ (Force.valid w h) 512)
    (hp : Pf Γ (edge w h p) (2^245)) (hP : Pf Γ (edge w h P) (2^245))
    (same : Pf Γ (eqAt w h i I) (2^248+2^242))
    (vr : Pf Γ (Force.valid V r) 512) (rz : Pf Γ (edge V r Z) (2^245))
    (rh : Pf Γ (edge V r h) (2^245)) :
    Pf Γ (eqAt V r u u') (2^248+2^246) := by
  have first := s.check (pad M.lt (by decide)) (pad M.check (by decide))
  have last := s.check (pad N.lt (by decide)) (pad N.check (by decide))
  have eq := s.adjust vh first last same
  have old := lowerEquality s.later (s.ramps.up vh) vr rh eq
  have l := s.hits M vh hp vr rz rh
  have u' := s.hits N vh hP vr rz rh
  have a := belowSequence s.later s.live vr rz s.hist
  exact pad (entries s.later vr a (adjustFirst s.later vr old l) u') (by decide)

local notation "indexCost" => (2^248+30000)
local notation "matchCost" => (2^248+2^246+2^245+3000)

theorem Window.matching (s : Window Γ w V E κ Z h₀ σ S Y T)
    (M : Mark Γ w V Z T X σ E p a i b u)
    (N : Mark Γ w V Z T X σ E P A I b' u')
    (vh : Pf Γ (Force.valid w h) 512) (low : Pf Γ (edge w h h₀) (2^245))
    (hp : Pf Γ (edge w h p) (2^245)) (hP : Pf Γ (edge w h P) (2^245))
    (same : Pf Γ (eqAt w h i I) (2^248+2^242)) :
    Pf Γ (eqAt w h b b') (2^248+2^246+2^245) := by
  refine s.trn.reflect s.ramps s.early s.later s.live s.low s.cut vh low
    (pad M.name (by decide)) (pad N.name (by decide)) ?_
  intro m Δ f j r vr rz rh
  exact (s.map j).laterMatch (M.map j) (N.map j) (carryValid j vh)
    (carryEdge j hp) (carryEdge j hP) (carryEq j same) vr rz rh

theorem Window.paired (s : Window Γ w V E κ Z h₀ σ S Y T)
    (vq : Pf Γ (Force.valid w q) 512) (vr : Pf Γ (Force.valid w r) 512)
    (low : Pf Γ (edge w r h₀) (2^245)) (rq : Pf Γ (edge w r q) (2^239))
    (one : Observed Γ w V Z T X σ E q x y indexCost)
    (two : Observed Γ w V Z T X σ E r x z indexCost) :
    Pf Γ (eqAt w r y z) matchCost := by
  obtain ⟨p,a,i,b,u,M,qp,ix,by'⟩ := one.row
  obtain ⟨p',a',i',b',u',N,rp,jx,bz⟩ := two.row
  have ra := chainJoin s.early.O M.valid vq vr rq qp
  have ix' := s.early.A.lowerEq vq vr rq ix
  have by₁ := s.early.A.lowerEq vq vr rq by'
  have mid := ap (ap (ap (s.early.A.here.trans r i x i') vr) ix') (flipEq s.early.A vr jx)
  have join := s.matching M N vr low (pad ra (by decide)) (pad rp (by decide))
    (pad mid (by decide))
  have yb := flipEq s.early.A vr by₁
  have yb' := ap (ap (ap (s.early.A.here.trans r y b b') vr) yb) join
  exact pad (ap (ap (ap (s.early.A.here.trans r y b' z) vr) yb') bz) (by decide)

private theorem singleAt (tab : Table Γ w V Z T S σ X E F)
    (s : Window Γ w V E κ Z h₀ σ S Y T) :
    Single Γ w h₀ F (matchCost+10000) := by
  have C := s.early
  intro m Δ f k p i x y vp base left right
  refine pad (Decide.regular (σ:=two x y) (d:=matchCost+8100) (C.A.map k) vp (.eq 0 1)
    (by decide) ?_) (by decide)
  intro n₁ Γ₁ f₁ j₁ v vv low deny
  rw [SetArithmetic.two_map] at deny
  have k₁ := comp k j₁
  have L := C.map k₁
  have vp₁ := carryValid j₁ vp
  have l := Short.belowLink L.O vp₁ vv (pad low (by decide)) (Short.carryLink j₁ left)
  have r := Short.belowLink L.O vp₁ vv (pad low (by decide)) (Short.carryLink j₁ right)
  refine pad ((tab.map k₁).observe (d:=matchCost+4500) L vv (pad l (by decide)) ?_) (by decide)
  intro n₂ Γ₂ f₂ j₂ s₂ vs sv o₁
  have k₂ := comp k₁ j₂
  have M := C.map k₂
  have vv₂ := carryValid j₂ vv
  have r₂ := Short.belowLink M.O vv₂ vs sv (Short.carryLink j₂ r)
  refine pad ((tab.map k₂).observe (d:=matchCost+200) M vs (pad r₂ (by decide)) ?_) (by decide)
  intro n₃ Γ₃ f₃ j₃ t vt ts o₂
  have all := comp k₂ j₃
  have back := comp j₂ j₃
  have vs' := carryValid j₃ vs
  have vv₃ := carryValid j₃ vv₂
  have tv := chainJoin (C.O.map all) vv₃ vs' vt ts (carryEdge j₃ sv)
  have vp₃ := carryValid (comp j₁ back) vp
  have last := carryEdge back low
  have first := carryEdge (comp j₁ back) base
  have bp := chainJoin (C.O.map all) (carryValid all s.low) vp₃ vt
    (chainJoin (C.O.map all) vp₃ vv₃ vt tv last) first
  have e := (s.map all).paired vs' vt (pad bp (by decide)) ts (o₁.map j₃) o₂
  have no := Decide.carryNotEq (w:=((w.map f).map f₁)) (p:=v) (x:=f₁ x) (y:=f₁ y) back deny
  exact pad (Decide.denyEq vt tv no e) (by decide)

theorem Table.single (tab : Table Γ w V Z T S σ X E F)
    (s : Window Γ w V E κ Z h₀ σ S Y T) :
    Pf Γ (tr h₀ w.carrier w.order (three F S X) (functional 0)) (2^248+2^247) := by
  exact pad (Single.force (singleAt tab s) s.early.O s.low S X) (by decide)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration.Readback
end

/-! # Comparing the marked sequence with the given history

After the earlier rule returns a move, the marked history has a graph
representative U with image L. To compare L with T at a later condition
below Z and h, first project and find a mark, then lift back. -/
set_option pp.maxSteps 1800
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration.Readback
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
open Decide (carryCheck)
open Decide.Graph (carryPair)
open Atoms.EqLogic (active memAt eqAt)
open GroundRules (Ready Rule)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w V : Site n} {X T Z : Fin n} {f : Fin n → Fin m}
  {S Y F E σ p q r z c a i b u x y j H t v : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

open Atoms.EqLogic (carryEq)
open GraphKit.Orders (cutF)
open private Exclusion.cut from Hub.CodeInitialExclusionTablesScope
open private lower from Hub.CodeSiteBuildRows
open Short.Inject (flipEq)
variable {κ h h₀ o k J I s A P L U X' : Fin n}
attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

theorem changeTable (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (eq : Pf Γ (eqAt w p F U) d) (link : Pf Γ (Link w p F i b) e) :
    Pf Γ (Link w p U i b) (max (max d e) (2^246)+16) := by
  let A := eqAt w p F U
  have h := Force.addContext Γ A
  have R := C.A.map h
  have v := carryValid h vp
  have e₀ : Pf (A::Γ) (eqAt w p F U) 512 := get List.mem_cons_self
  have self (j : Fin n) : Pf (A::Γ) (eqAt w p j j) (2^245) :=
    pad (ap (R.here.refl p j) v) (by decide)
  have now : EqualAt (A::Γ) w p (three F i b) (three U i b) (2^245) :=
    ⟨Fin.cases (pad e₀ (by decide)) (Fin.cases (self i) (fun _ => self b)),
      Fin.cases (pad (R.symmetry v e₀) (by decide)) (Fin.cases (self i) (fun _ => self b))⟩
  have sm : depth (entry (0:Fin 3) 1 2) ≤ 140 := by decide +kernel
  have out := ap (now.transfer R v (by decide) sm) (Order.extra A link)
  exact pad (cutAt eq out (eqSize ..) (linkBound ..)) (by omega)

structure Bridge (Γ : List (HF.Formula n)) (w V : Site n)
    (E κ Z h₀ σ S Y T X F h U L : Fin n) : Prop where
  window : Window Γ w V E κ Z h₀ σ S Y T
  par : Pf Γ (checkAt S σ) 512
  marks : Dense Γ w V Z T h₀ σ X E F
  high : Pf Γ (Force.valid w h) 512
  start : Pf Γ (edge w h h₀) (2^239)
  pair : Pf Γ (entry E U L) 0
  eq : Pf Γ (eqAt w h F U) (2^246)

theorem Bridge.map (s : Bridge Γ w V E κ Z h₀ σ S Y T X F h U L) (k : Force.extend f Γ Δ) :
    Bridge Δ (w.map f) (V.map f) (f E) (f κ) (f Z) (f h₀) (f σ) (f S)
      (f Y) (f T) (f X) (f F) (f h) (f U) (f L) :=
  ⟨s.window.map k,carryCheck k s.par,Dense.map s.marks k,carryValid k s.high,
    carryEdge k s.start,carry k s.pair,carryEq k s.eq⟩

theorem Bridge.represented (s : Bridge Γ w V E κ Z h₀ σ S Y T X F h U L)
    (vp : Pf Γ (Force.valid w p) 512) (ph : Pf Γ (edge w p h) (2^246))
    (lt : Pf Γ (.mem j σ) 24) (ci : Pf Γ (checkAt i j) 24)
    (name : Pf Γ (entry E b u) 2048) (row : Pf Γ (Link w p F i b) (2^248+9100)) :
    Pf Γ (Link V p L i u) (2^248+2^243) := by
  have eq := s.window.early.A.lowerEq s.high vp ph s.eq
  have hit := changeTable s.window.early vp eq row
  have fixed := s.window.check (pad lt (by decide)) (pad ci (by decide))
  let A := entry E i i
  let B := Link w p U i b
  have k : Force.extend id Γ (B::A::Γ) := Atoms.EqLogic.keep fun _ t => .tail _ (.tail _ t)
  have out : Pf (B::A::Γ) (Link V p L i u) (2^248+200) :=
    (s.window.trn.map k).link (x:=i) (carryValid k vp) (pad (carry k s.pair) (by decide))
      (get (.tail _ List.mem_cons_self)) (pad (carry k name) (by decide)) (get List.mem_cons_self)
  exact pad (cutAt fixed (cutAt (Order.extra A hit) out (linkBound ..) (linkBound ..))
    (graphSize ..) (linkBound ..)) (by unfold Force.T; decide)

theorem Bridge.twoReadings (s : Bridge Γ w V E κ Z h₀ σ S Y T X F h U L)
    (vp : Pf Γ (Force.valid w p) 512) (ph : Pf Γ (edge w p h) (2^246))
    (lt : Pf Γ (.mem j σ) 24) (ci : Pf Γ (checkAt i j) 24)
    (name : Pf Γ (entry E b u) 2048) (row : Pf Γ (Link w p F i b) (2^248+9100))
    (pr : Pf Γ (promised V Z T p i u) 512)
    (vr : Pf Γ (Force.valid V r) 512) (rz : Pf Γ (edge V r Z) (2^246))
    (rp : Pf Γ (edge V r p) (2^245)) (same : Pf Γ (eqAt V r I i) (2^247))
    (hist : Pf Γ (History V r S X' L) (2^247))
    (one : Pf Γ (Link V r L I x) (2^247)) (two : Pf Γ (Link V r T I y) (2^247)) :
    Pf Γ (eqAt V r x y) (2^248+2^244) := by
  have D := s.window.later
  have known := s.represented vp ph lt ci name row
  have left := belowEntry D (s.window.ramps.up vp) vr rp known
  have right := usePromise pr vr rz rp
  have later := belowSequence D s.window.live vr rz s.window.hist
  have first := entries D vr hist (adjustFirst D vr same one) left
  have last := entries D vr later right (adjustFirst D vr same two)
  exact pad (ap (ap (ap (D.A.here.trans r x u y) vr) first) last) (by decide)

theorem Bridge.agreeCheck (s : Bridge Γ w V E κ Z h₀ σ S Y T X F h U L)
    (vr : Pf Γ (Force.valid V r) 512) (rz : Pf Γ (edge V r Z) (2^244))
    (rh : Pf Γ (edge V r h) (2^244))
    (lt : Pf Γ (.mem j σ) 24) (ci : Pf Γ (checkAt i j) 24)
    (same : Pf Γ (eqAt V r I i) 512)
    (hist : Pf Γ (History V r S X' L) (2^245))
    (one : Pf Γ (Link V r L I x) (2^246+4096))
    (two : Pf Γ (Link V r T I y) (2^246+4096))
    (vo : Pf Γ (Force.valid V o) 512) (ro : Pf Γ (edge V r o) (2^239))
    (no : Pf Γ (Decide.notEq V o x y) 512) : Pf Γ .bot (2^249+2^246+2^244) := by
  have D := s.window
  refine pad (D.ramps.project (d:=2^249+2^246+1024) vr s.high (pad rh (by decide)) ?_)
    (by decide)
  intro n₁ Δ f k a va cut ah
  have R := s.map k
  have vh := carryValid k s.high
  have ah₀ := chainJoin R.window.early.O R.window.low vh va ah (carryEdge k s.start)
  let P := edge (w.map f) a (f h₀)
  have l := Force.addContext Δ P
  have kl := comp k l
  refine pad (Exclusion.cut ah₀ (edgeSize ..)
    (s.marks (d:=2^248+2^247) kl (f j) (f i) a (carry kl lt) (carryCheck kl ci)
      (Order.extra P va) (get List.mem_cons_self) ?_)) (by decide)
  intro n₂ Θ g m p b u vp pa name _ row pr
  have path := comp kl m
  have lm := comp l m
  have N := s.map path
  have va' := carryValid lm va
  have vr' := carryValid path vr
  have c := shiftCut lm cut
  refine pad (N.window.ramps.lift (d:=2^248+2^245) vr' va' c vp pa ?_) (by decide)
  intro n₃ Ξ d t v vv vt vp'
  have all := comp path t
  have B := s.map all
  have C := B.window.later
  have back := comp lm t
  have va₂ := carryValid back va
  have vh₂ := carryValid all s.high
  have vp₂ := carryValid t vp
  have vr₂ := carryValid all vr
  have pa₂ := carryEdge t pa
  have ah₂ := carryEdge back ah
  have ph := chainJoin B.window.early.O vh₂ va₂ vp₂ pa₂ ah₂
  have vz := chainJoin C.O B.window.live vr₂ vv vt (carryEdge all rz)
  have same₂ := carryEq all same
  have e := C.A.lowerEq vr₂ vv vt same₂
  have seq := belowSequence C vr₂ vv vt (carryHistory all hist)
  have l₁ := belowEntry C vr₂ vv vt (Short.carryLink all one)
  have l₂ := belowEntry C vr₂ vv vt (Short.carryLink all two)
  have ok := carry t pr
  rw [promisedMap] at ok
  have row₂ := Short.carryLink t row
  have image := carry t name
  have eq := B.twoReadings vp₂ (pad ph (by decide)) (carry all lt) (carryCheck all ci)
    image row₂ ok vv (pad vz (by decide)) vp' (pad e (by unfold Force.T; decide))
    (pad seq (by decide)) (pad l₁ (by decide)) (pad l₂ (by decide))
  have vo₂ := carryValid all vo
  have t₀ := chainJoin C.O vo₂ vr₂ vv vt (carryEdge all ro)
  have no₂ := Decide.carryNotEq (w:=V) (p:=o) (x:=x) (y:=y) all no
  exact pad (Decide.denyEq vv t₀ no₂ eq) (by decide)

theorem Bridge.agrees (s : Bridge Γ w V E κ Z h₀ σ S Y T X F h U L)
    (vh : Pf Γ (Force.valid V h) 512)
    (vp : Pf Γ (Force.valid V p) 512) (pz : Pf Γ (edge V p Z) 512)
    (ph : Pf Γ (edge V p h) 512) (hist : Pf Γ (History V p S X' L) (2^241)) :
    Coordinates.Agrees Γ V p S L T (2^249+2^247) := by
  intro m Δ f k r I x y vr rp inside one two
  have R := s.map k
  have D := R.window.later
  refine pad (Decide.regular (σ:=SetArithmetic.two x y) (d:=2^249+2^247-1000)
    D.A vr (.eq 0 1) (by decide) ?_) (by decide)
  intro m₁ Θ g j v vv rv no
  rw [SetArithmetic.two_map] at no
  have path := comp k j
  have C := s.window.later.map path
  have vr' := carryValid j vr
  have old := Foundation.carryMem j inside
  have idx := lower C.A vr' vv rv old
  refine pad (Normal.readMember (e:=2^249+2^246+2^244+128)
    C.E C.O vv (carryCheck path s.par) idx ?_) (by decide)
  intro m₂ Ξ l t o a i vo ov lt ck ei
  have all := comp path t
  have jt := comp j t
  have N := s.map all
  have A := N.window
  have Q := A.later
  have vv₁ := carryValid t vv
  have vr₁ := carryValid jt vr
  have vp₁ := carryValid all vp
  have rv₁ := carryEdge t rv
  have rp₁ := carryEdge jt rp
  have oy := chainJoin Q.O vr₁ vv₁ vo ov rv₁
  have op' := chainJoin Q.O vp₁ vr₁ vo oy rp₁
  have oz := chainJoin Q.O A.live vp₁ vo op' (carryEdge all pz)
  have oh := chainJoin Q.O (carryValid all vh) vp₁ vo op' (carryEdge all ph)
  have l₁ := Short.carryLink jt one
  have l₂ := Short.carryLink jt two
  have l₃ := belowEntry Q vr₁ vo oy l₁
  have l₄ := belowEntry Q vr₁ vo oy l₂
  have seq := belowSequence Q vp₁ vo op' (carryHistory all hist)
  have deny := Decide.carryNotEq (w:=((V.map f).map g)) (p:=v) (x:=g x) (y:=g y) t no
  exact pad (N.agreeCheck vo (pad oz (by decide)) (pad oh (by decide)) lt ck ei
    (pad seq (by decide)) (pad l₃ (by decide)) (pad l₄ (by decide))
    vv₁ (pad ov (by decide)) deny) (by decide)

theorem Bridge.equalAt (s : Bridge Γ w V E κ Z h₀ σ S Y T X F h U L)
    (vp : Pf Γ (Force.valid V p) 512)
    (pz : Pf Γ (edge V p Z) (2^245)) (ph : Pf Γ (edge V p h) (2^245))
    (hist : Pf Γ (History V h S X' L) (2^248+200)) :
    Pf Γ (eqAt V p L T) (2^249+2^247+2^242) := by
  have D := s.window
  have vh := D.ramps.up s.high
  have seq := belowSequence D.later vh vp ph hist
  have src := belowSequence D.later D.live vp pz D.hist
  let A := History V p S X' L
  let B := History V p S Y T
  let C := edge V p Z
  let Q := edge V p h
  let H := Force.valid V h
  let Δ := H::Q::C::B::A::Γ
  have k : Force.extend id Γ Δ :=
    Atoms.EqLogic.keep fun _ u => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ u))))
  have first : Pf Δ A (2^241) := get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
  have last : Pf Δ B (2^241) := get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  have v : Pf Δ (Force.valid V p) 512 := carryValid k vp
  have read : Coordinates.Agrees Δ V p S L T (2^249+2^247) :=
    (s.map k).agrees (X':=X') (get List.mem_cons_self) v
      (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self)) first
  have e : Pf Δ (eqAt V p L T) (2^249+2^247+2^241) :=
    Coordinates.sameHistory' (D.later.map k) v read first last
  have u := cutAt (Order.extra Q (Order.extra C (Order.extra B (Order.extra A vh))))
    e (of_decide_eq_true rfl) (eqSize ..)
  have q := cutAt (Order.extra C (Order.extra B (Order.extra A ph))) u (edgeSize ..) (eqSize ..)
  have c := cutAt (Order.extra B (Order.extra A pz)) q (edgeSize ..) (eqSize ..)
  have b := cutAt (Order.extra A src) c (historySize ..) (eqSize ..)
  exact pad (cutAt seq b (historySize ..) (eqSize ..)) (by decide)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration.Readback
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryMarkWindow

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryRecoverValue
section




/-! # Using the old totality at the condition where the history was obtained

The check of the selected predecessor is active at that very condition.
Its membership and the supplied history discharge the two implications
before either existential or conjunction needs a refinement. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open Force (Pf Site K pad get ap carry comp checkAt edge carryEdge carryValid)
open DC.First
open GraphKit (depth depth_ex depth_rename)
open HeadForcing.Dependent (Link History openEx)
open HeadForcing.Dependent.Transition
open Atoms.EqLogic (memAt eqAt carryEq carryActive)
open Foundation (carryMem)
open private lower from Hub.CodeSiteBuildRows
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {α : Fin 7 → Fin n}
  {w : Site n} {p q η B T t x a i u r h C C' B' r' x' : Fin n}
  {U E W R L Y κ l z v y X V : Fin n}

open Q5Bounds.Choice (seqFormula)
open private Q5Bounds.Choice.total from Q5Bounds.Choice.Dependent

theorem Scope.nextValue (s : Scope Γ α p t η r x C B T C' B' r' x' q)
    (vh : Pf Γ (.mem h C) 512) (hq : Pf Γ (entry B h q) (2^239))
    (lt : Pf Γ (.mem a η) 0) (ci : Pf Γ (checkAt i a) 0)
    (seq : Pf Γ (History ⟨C,B,q⟩ h i x u) (2^248))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ h' y, Pf Δ (.mem h' (f C)) 512 → Pf Δ (entry (f B) h' (f h)) (2^239) →
        Pf Δ (memAt ⟨f C,f B,f q⟩ h' y (f x)) (2^244+4) →
        Pf Δ (Link ⟨f C,f B,f q⟩ h' (f r) (f u) y) 0 → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^248)+1000) := by
  let w : Site n := ⟨C,B,q⟩
  have valid : Pf Γ (Force.valid w h) 512 := vh
  have k := s.early
  have ct : Pf Γ (checkAt t η) 512 := pad s.old.check (by decide)
  have live := Decide.Graph.realiseAt w h k.E k.pair k.zero k.uniq ct (pad lt (by decide))
    (pad ci (by decide))
  let ρ : Fin 4 → Fin n := Fin.cases i (three r x t)
  have mem : Pf Γ (tr h C B ρ (.mem 0 3)) (2^245) :=
    pad (Decide.childMember k.A valid live) (by decide)
  have tot := s.pieces.total
  unfold Q5Bounds.Choice.total at tot
  have first := applyAt (by decide +kernel) (everyAt (by decide +kernel) tot i) vh hq mem
  have hist : Pf Γ (tr h C B (Fin.cases u ρ) (seqFormula 0 1 3)) (2^248) := by
    rw [show seqFormula (0:Fin 5) 1 3 = rename (three 0 1 3) (seqFormula 0 1 2) by rfl,
      reindex,SetArithmetic.three_map]
    exact seq
  have last := applyAt (by decide +kernel) (everyAt (by decide +kernel) first u)
    vh (ap (k.O.refl h) valid) hist
  refine pad (openEx (e:=max d (2^248)+300) k.O valid (by decide +kernel) last ?_) (by omega)
  intro m Δ f j b y vb bh row
  have vb' := pad vb (by decide : 0 ≤ 512)
  refine pad (HeadForcing.Normal.takeMember (e:=max d (2^239)+100)
    (j:=(0:Fin 6)) (u:=4) (b:=entry 3 1 0)
    (k.A.map j) (k.O.map j) vb' (by decide +kernel) row ?_) (by omega)
  intro m' Ξ g l c vc cb m₀ link
  have jl := comp j l
  have vc' := pad vc (by decide : 0 ≤ 512)
  have ch := chainJoin (k.O.map jl) (carryValid jl valid) (carryValid (f:=g) (w:=w.map f) l vb')
    vc' cb (carryEdge (f:=g) (w:=w.map f) l bh)
  rw [show entry (3:Fin 6) 1 0 = rename (three 3 1 0) (entry 0 1 2) by rfl,
    reindex,SetArithmetic.three_map] at link
  let P := entry (g (f B)) c (g (f h))
  have inc := comp jl (Force.addContext Ξ P)
  have out := go inc c (g y) (Order.extra P vc')
    (get List.mem_cons_self) (Order.extra P m₀) (Order.extra P link)
  apply (ch.cut out).enlarge _ (by omega)
  exact of_decide_eq_true rfl

/-! A graph output for each literal child follows from the three
ordinary membership edges of a stored row. -/
open Order.Compose (Hit done)
open Measure.Pinned (image)
namespace Recover

private theorem fromPair (c : Initial.Context Γ E W R L Y κ l)
    (g : Order.EqEnv Γ) (base : Pf Γ (image E z) 80)
    (row : Hit Γ (ordered x a z) 24) :
    Pf Γ (image E x) 300 := by
  let P := andF (doubleton x.succ.succ x.succ.succ 1)
    (andF (doubleton x.succ.succ a.succ.succ 0) (doubleton 1 0 z.succ.succ))
  have hit : Hit Γ (ex (ex P)) 24 := row
  have f := comp (Order.added (ex P) Γ) (Order.added P _)
  have k := g.map f
  have outer := k.leftMem hit.opened.opened.right.right.pf
  have inner := k.leftMem (pad hit.opened.opened.left.pf (by decide))
  refine pad (hit.elim (e:=248) ?_ (of_decide_eq_true rfl)) (by decide)
  refine hit.opened.elim (e:=200) ?_
  apply done
  refine pad (openImage (p:=image E.succ.succ x.succ.succ) (h:=129) (E:=E.succ.succ) (x:=z.succ.succ)
    (carry f base) (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ j i b edge
  have t := childImage ((c.map f).map i) edge (carry i outer)
  refine openImage (h:=81) (p:=image (j E.succ.succ) (j x.succ.succ)) t
    (of_decide_eq_true rfl) ?_
  intro m' Ξ k l d pr
  exact childImage (((c.map f).map i).map l) pr (carry (comp i l) inner)

private theorem fromRow (c : Initial.Context Γ E W R L Y κ l)
    (g : Order.EqEnv Γ) (base : Pf Γ (entry E u v) 0)
    (row : Pf Γ (entry u x a) 24) :
    Pf Γ (image E x) 350 := by
  let P := andF (ordered x.succ a.succ 0) (.mem 0 u.succ)
  have hit : Hit Γ (ex P) 24 := ⟨row,of_decide_eq_true rfl⟩
  have f := Order.added P Γ
  have t := childImage (u:=u.succ) (v:=v.succ) (c.map f) (carry f base) hit.opened.right.pf
  refine pad (hit.elim (e:=300) ?_ (of_decide_eq_true rfl)) (by decide)
  exact done (fromPair (z:=0) (x:=x.succ) (a:=a.succ) (c.map f) (g.map f) (pad t (by decide)) hit.opened.left)

private theorem liftTag {P : HF.Formula (n+1)} (_ : Hit Γ (ex P) d) :
    Force.extend Fin.succ Γ (P :: Γ.map (rename Fin.succ)) := Order.added P Γ

theorem fromActive (c : Initial.Context Γ E W R L Y κ l)
    (g : Order.EqEnv Γ) (base : Pf Γ (entry E u v) 0)
    (act : Pf Γ (Atoms.EqLogic.active w h x u) 512) :
    Pf Γ (image E x) 560 := by
  have hit := Hit.mk act (Order.Compose.small (Atoms.EqLogic.activeDepth ..))
  have i := liftTag hit
  refine hit.elim (e:=350) ?_ (of_decide_eq_true rfl)
  exact done (fromRow (u:=u.succ) (v:=v.succ) (x:=x.succ) (a:=0) (c.map i) (g.map i) (carry i base) hit.opened.left.pf)

end Recover

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryRecoverValue

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryRecover
section




/-! # Recover the input of a successful old move

The constructed history need not itself be a literal child of any name in the
old graph. Instead read the ordered pair of the forced entry. At one common
refinement the argument is equal to an active child of the pair's singleton.
Each literal child receives a graph output before the next read. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open Force (Pf Site K pad get ap carry comp checkAt edge carryEdge carryValid)
open DC.First
open GraphKit (depth depth_ex depth_rename)
open HeadForcing.Dependent (Link History openEx)
open HeadForcing.Dependent.Transition
open Atoms.EqLogic (memAt eqAt carryEq carryActive)
open Foundation (carryMem)
open private lower from Hub.CodeSiteBuildRows
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {α : Fin 7 → Fin n}
  {w : Site n} {p q η B T t x a i u r h C C' B' r' x' : Fin n}
  {U E W R L Y κ l z v y X V : Fin n}
attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

open Measure.Pinned (image)
open private First.member from Hub.ForcingGraphFirstFrame

namespace Recover

private theorem child (c : Initial.Context Γ E W R L Y κ l) (k : Short.Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (base : Pf Γ (image E z) 560)
    (mem : Pf Γ (memAt w p a z) (2^246))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q y, Pf Δ (Force.valid (w.map f) q) 512 → Pf Δ (edge (w.map f) q (f p)) 512 →
        Pf Δ (image (f E) y) 560 → Pf Δ (eqAt (w.map f) q (f a) y) 512 →
        Pf Δ .bot d) :
    Pf Γ .bot (max d (2^246)+300) := by
  have pp : Pf Γ (edge w p p) (2^239) := pad (ap (k.O.refl p) vp) (by decide)
  refine pad (Foundation.witness (q:=p) (k:=max 560 d+48) (e:=2^239) mem
    (pad vp (by decide)) pp ?_) (by omega)
  intro m Δ f j q y vq qp act eq
  have b : Pf Δ (image (f E) (f z)) 560 := carry j base
  refine openImage (h:=d) (p:=.bot) b (of_decide_eq_true rfl) ?_
  intro m' Ξ g i t t'
  have ji := comp j i
  have h := fromActive (c.map ji) (k.E.map ji) t' (carryActive i act)
  exact go ji (g q) (g y) (carryValid (f:=g) (w:=w.map f) i vq)
    (carryEdge (f:=g) (w:=w.map f) i qp) h (carryEq (f:=g) (w:=w.map f) i eq)

private theorem first (c : Initial.Context Γ E W R L Y κ l) (k : Short.Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (base : Pf Γ (image E z) 560)
    (pr : Pf Γ (pairAt w p u y z) (2^246))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q U, Pf Δ (Force.valid (w.map f) q) 512 → Pf Δ (edge (w.map f) q (f p)) (2^238+12) →
        Pf Δ (image (f E) U) 560 → Pf Δ (eqAt (w.map f) q (f u) U) 512 →
        Pf Δ .bot d) :
    Pf Γ .bot (max d (2^246)+1000) := by
  let b := max d (2^246)
  refine pad (Short.Inject.Low.unpack (e:=b+800) k.O vp pr ?_) (by unfold b; omega)
  intro m Δ f j q l' z' vq qp singleton _ outer
  have k' := k.map j
  have out := Short.Inject.hasMember k'.A k'.O vq outer (.inl rfl)
  have inn := Short.Inject.hasMember k'.A k'.O vq singleton (.inl rfl)
  refine pad (child (d:=b+400) (z:=f z) (a:=l') (c.map j) k' vq (carry j base)
    (pad out (by decide)) ?_) (by unfold b; omega)
  intro m' Ξ g i r l₀ vr rq slot eq
  have ji := comp j i
  have t := k.map ji
  have vq' := carryValid i vq
  have rp := chainJoin t.O (carryValid ji vp) vq' vr rq (carryEdge (f:=g) (w:=w.map f) i qp)
  have mem := lower t.A vq' vr rq (carryMem (f:=g) (w:=w.map f) i inn)
  have move := First.member t.A vr (g (f u)) (g (f u)) (g l') l₀
  have here := ap (t.A.here.refl r (g (f u))) vr
  have now := ap (ap (ap move here) eq) mem
  refine pad (child (d:=d) (a:=g (f u)) (c.map ji) t vr slot (pad now (by decide)) ?_)
    (by unfold b; omega)
  intro m'' Ω h e v U vv rv hit same
  have all := comp ji e
  have val := chainJoin (k.O.map all) (carryValid all vp) (carryValid (f:=h) (w:=w.map (g ∘ f)) e vr)
    vv rv (carryEdge (f:=h) (w:=w.map (g ∘ f)) e rp)
  exact go all v U vv (pad val (by decide)) hit same

theorem argument (c : Initial.Context Γ E W R L Y κ l) (k : Short.Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (rr : Pf Γ (entry E r r') 0)
    (link : Pf Γ (Link w p r u y) 0)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q U U', Pf Δ (Force.valid (w.map f) q) 512 →
        Pf Δ (edge (w.map f) q (f p)) (2^239) →
        Pf Δ (entry (f E) U U') 0 → Pf Δ (eqAt (w.map f) q (f u) U) 512 →
        Pf Δ .bot d) :
    Pf Γ .bot (max d (2^246)+1500) := by
  refine pad (Short.openLink (e:=max d (2^246)+1200) k vp link ?_) (by omega)
  intro m Δ f j b z vb bp act pr
  have k' := k.map j
  have base := fromActive (u:=f r) (v:=f r') (c.map j) k'.E (carry j rr) act
  refine pad (first (d:=max 560 d+48) (c.map j) k' vb base pr ?_) (by omega)
  intro m' Ξ g i v U vv vb' hit same
  have ji := comp j i
  have val := chainJoin (k.O.map ji) (carryValid ji vp) (carryValid (f:=g) (w:=w.map f) i vb)
    vv vb' (carryEdge (f:=g) (w:=w.map f) i bp)
  refine openImage (h:=d) (p:=.bot) hit (of_decide_eq_true rfl) ?_
  intro m'' Ω h e U' edge'
  have low : Pf Ξ (edge (w.map (g ∘ f)) v (g (f p))) (2^239) := pad val (by decide)
  have all := comp ji e
  exact go all (h v) (h U) U' (carryValid (f:=h) (w:=w.map (g ∘ f)) e vv)
    (carryEdge (f:=h) (w:=w.map (g ∘ f)) e low)
    edge' (carryEq (f:=h) (w:=w.map (g ∘ f)) e same)

end Recover

/-! At the last refinement, use the very same active output for the graph
entry and for the movement of the old range. -/
private theorem moveBoth (k : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (left : Pf Γ (eqAt w p u U) (2^244+4))
    (right : Pf Γ (eqAt w p v V) 512)
    (row : Pf Γ (Link w p r u v) (2^241)) :
    Pf Γ (Link w p r U V) (2^246) := by
  have self : Pf Γ (eqAt w p r r) (2^245) :=
    pad (ap (k.A.here.refl p r) vp) (by decide)
  have back := Short.Inject.flipEq k.A vp left
  have same : EqualAt Γ w p (three r u v) (three r U V) (2^245) :=
    ⟨Fin.cases self (Fin.cases (pad left (by decide))
       (Fin.cases (pad right (by decide)) fun i => i.elim0)),
     Fin.cases self (Fin.cases (pad back (by decide))
       (Fin.cases (pad (k.A.symmetry vp right) (by decide)) fun i => i.elim0))⟩
  have sm : depth (entry (0:Fin 3) 1 2) ≤ 140 := by decide +kernel
  exact pad (ap (same.transfer k.A vp (by decide) sm) row) (by decide +kernel)

namespace Recover

private def Send (Γ : List (HF.Formula n)) (w : Site n) (E h x r u : Fin n) (d : Nat) : Prop :=
  ∀ {o} {Δ : List (HF.Formula o)} {f : Fin n → Fin o}, Force.extend f Γ Δ →
    ∀ p U U' y Y', Pf Δ (Force.valid (w.map f) p) 512 →
      Pf Δ (edge (w.map f) p (f h)) (2^239) →
      Pf Δ (entry (f E) U U') 0 → Pf Δ (entry (f E) y Y') 0 →
      Pf Δ (Atoms.EqLogic.active (w.map f) p y (f x)) (2^246) →
      Pf Δ (eqAt (w.map f) p (f u) U) (2^246) →
      Pf Δ (Link (w.map f) p (f r) U y) (2^246) → Pf Δ .bot d

private theorem Send.map (b : Send Γ w E h x r u d) (i : Force.extend f Γ Δ) :
    Send Δ (w.map f) (f E) (f h) (f x) (f r) (f u) d := fun j => b (comp i j)

private theorem Send.finish (b : Send Γ w E h x r u d)
    (live : Pf Γ (Force.valid w p) 512) (below : Pf Γ (edge w p h) (2^240))
    (ee : Pf Γ (entry E U V) 0) (hit : Pf Γ (image E y) 560)
    (act : Pf Γ (Atoms.EqLogic.active w p y x) 512)
    (left : Pf Γ (eqAt w p u U) (2^244+4))
    (row : Pf Γ (Link w p r U y) (2^246)) :
    Pf Γ .bot (max d (2^240)+100) := by
  refine pad (openImage (p:=.bot) (h:=max d (2^240)+30) hit (of_decide_eq_true rfl) ?_)
    (by omega)
  intro m Δ f j Y' edge'
  let P := edge (w.map f) (f p) (f h)
  have z := comp j (Force.addContext Δ P)
  have hi : Pf (P :: Δ) (entry (f E) (f U) (f V)) 0 := carry z ee
  have out := b z (f p) (f U) (f V) (f y) Y' (carryValid z live)
    (get List.mem_cons_self) hi (Order.extra P edge') (pad (carryActive z act) (by decide))
    (pad (carryEq z left) (by decide)) (Short.carryLink z row)
  apply ((carryEdge j below).cut out).enlarge _ (by omega)
  exact of_decide_eq_true rfl

private theorem Send.reply (b : Send Γ w E h x r u d)
    (c : Initial.Context Γ E W R L Y κ l) (k : Short.Rules Γ w)
    (xx : Pf Γ (entry E x X) 0) (vh : Pf Γ (Force.valid w h) 512)
    (vv : Pf Γ (Force.valid w v) 512) (vp : Pf Γ (edge w v p) (2^239))
    (below : Pf Γ (edge w v h) (2^239+6)) (ee : Pf Γ (entry E U V) 0)
    (eq : Pf Γ (eqAt w v u U) 512) (mem : Pf Γ (memAt w p y x) (2^244+4))
    (via : Pf Γ (Link w v r u y) (2^240)) :
    Pf Γ .bot (max d (2^245)+500) := by
  refine pad (Foundation.witness (k:=max d (2^240)+100) (q:=v) (e:=2^239) mem
    (pad vv (by decide)) vp ?_) (by omega)
  intro m Δ f j z y' live step act yeq
  have k' := k.map j
  have old := carryValid j vv
  have left := k'.A.lowerEq old live step (carryEq j eq)
  have row := Short.belowLink k'.O old live (pad step (by decide)) (Short.carryLink j via)
  have ans := moveBoth k' live left yeq (pad row (by decide))
  have hit := fromActive (u:=f x) (v:=f X) (c.map j) k'.E (carry j xx) act
  have zh := chainJoin k'.O (carryValid j vh) old live step (carryEdge j below)
  exact Send.finish (U:=f U) (V:=f V) (b.map j) live (pad zh (by decide))
    (carry j ee) hit act left ans

private theorem Send.accept (b : Send Γ w E h x r u d)
    (c : Initial.Context Γ E W R L Y κ l) (k : Short.Rules Γ w)
    (xx : Pf Γ (entry E x X) 0) (rr : Pf Γ (entry E r r') 0)
    (vh : Pf Γ (Force.valid w h) 512) (vp : Pf Γ (Force.valid w p) 512)
    (ph : Pf Γ (edge w p h) (2^239)) (mem : Pf Γ (memAt w p y x) (2^244+4))
    (link : Pf Γ (Link w p r u y) 0) :
    Pf Γ .bot (max d (2^246)+2400) := by
  refine pad (argument (d:=max d (2^245)+500) c k vp rr link ?_) (by omega)
  intro m Δ f i v U V vv step ee eq
  have old := carryValid i vp
  have op := k.O.map i
  have via := Short.belowLink op old vv step (Short.carryLink i link)
  have below := chainJoin op (carryValid i vh) old vv step (carryEdge i ph)
  exact Send.reply (U:=U) (V:=V) (y:=f y) (p:=f p) (X:=f X) (b.map i)
    (c.map i) (k.map i) (carry i xx) (carryValid i vh)
    vv step below ee eq (carryMem i mem) (pad via (by decide))

end Recover

theorem Scope.represent (s : Scope Γ α p t η r x C B T C' B' r' x' q)
    (vh : Pf Γ (.mem h C) 512) (hq : Pf Γ (entry B h q) (2^239))
    (lt : Pf Γ (.mem a η) 0) (ci : Pf Γ (checkAt i a) 0)
    (seq : Pf Γ (History ⟨C,B,q⟩ h i x u) (2^248))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ h' U U' y Y', Pf Δ (.mem h' (f C)) 512 → Pf Δ (entry (f B) h' (f h)) (2^239) →
        Pf Δ (entry (f (α 0)) U U') 0 → Pf Δ (entry (f (α 0)) y Y') 0 →
        Pf Δ (Atoms.EqLogic.active ⟨f C,f B,f q⟩ h' y (f x)) (2^246) →
        Pf Δ (eqAt ⟨f C,f B,f q⟩ h' (f u) U) (2^246) →
        Pf Δ (Link ⟨f C,f B,f q⟩ h' (f r) U y) (2^246) → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^248) + 2^243) := by
  have send : Recover.Send Γ ⟨C,B,q⟩ (α 0) h x r u d := go
  refine pad (s.nextValue (d:=max d (2^246)+2400) vh hq lt ci seq ?_) (by omega)
  intro m Δ f j p₁ y vp₁ ph mem link
  have a' := s.map j
  exact Recover.Send.accept (p:=p₁) (y:=y) (send.map j)
    a'.graph a'.early a'.images.range a'.images.rule
    (carry j vh) vp₁ ph mem link

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryRecover

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryOldInsert
section


/-! # Inserting old children in the later name

For an edge E(a,b), the double union of E contains b. The singleton
of an early condition belongs to the power set of the early carrier.
The fixed product bound therefore contains the required tagged row. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration.Old
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three two)
open Force (Pf K Site pad get ap carry comp checkAt edge carryEdge carryValid)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done)
open HeadForcing
open HeadForcing.Dependent.Transition
open Search.Reflection.Operation.Forward.Joint
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Decide.Graph (carryPair)
open Atoms.EqLogic (carryActive)
open Atoms.Equation (join joinIntro Unions openOne)
open GroundRules (Ready Rule)
open Hierarchy.FirstHead (pow powerLaw)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w v : Site n} {f : Fin n → Fin m} {x E Y H P R S p r z c a b u t : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

open private Union.single from Hub.CodeSiteRankPowerEntry
open private Hierarchy.FirstHead.doubleMem from Hub.ForcingHierarchyTable

private theorem output (D : Order.EqEnv Γ) (j : Pf Γ (join E S) 0) (k : Pf Γ (join S R) 0)
    (ab : Pf Γ (entry E a b) (2^246)) :
    Pf Γ (.mem b R) (2^246+256) := by
  have h := Hit.mk ab (of_decide_eq_true rfl)
  refine pad (Union.single (Q:=.mem b R) (d:=1000) h (of_decide_eq_true rfl) ?_) (by decide)
  intro Ξ i row small
  have o := row.left
  refine pad (Union.single (d:=800) o small ?_) (by decide)
  intro Θ l single small'
  refine pad (Union.single (d:=600) single small' ?_) (by decide)
  intro Λ m both _
  have lm := comp l m
  have full := comp i lm
  have D' := D.map full
  have into := joinIntro (S:=E.succ.succ.succ) (T:=S.succ.succ.succ) (carry full j)
    (carry lm row.right.pf) (D'.rightMem both.right.right.pf)
  exact pad (joinIntro (S:=S.succ.succ.succ) (T:=R.succ.succ.succ) (carry full k) into
    (D'.rightMem both.right.left.pf)) (by decide)

private theorem room (D : Order.EqEnv Γ) (j : Pf Γ (join E S) 0) (k : Pf Γ (join S R) 0)
    (pw : Pf Γ (pow w.carrier P) 0) (pr : Normal.ProductBound Γ R P H)
    (vp : Pf Γ (Force.valid w p) 512) (ab : Pf Γ (entry E a b) (2^246))
    (c₀ : Pf Γ (doubleton p p c) 0) (o : Pf Γ (op b c z) 0) :
    Pf Γ (.mem z H) (2^246+2000) := by
  have range := output D j k ab
  have tag := Hierarchy.FirstHead.doubleMem D pw (pad c₀ (by decide)) vp vp
  let A := HF.Formula.mem b R
  let B := HF.Formula.mem c P
  have i : Force.extend id Γ (B::A::Γ) :=
    Atoms.EqLogic.keep fun _ h => .tail _ (.tail _ h)
  have res := pr i b c z (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
    (pad (carry i o) (by decide))
  exact pad ((res.inlineProof (Order.extra A tag)).inlineProof range) (by decide)

private theorem put (tab : BoundedName.Table Γ test (params w x E) H Y)
    (mem : Pf Γ (.mem z H) (2^246+2000)) (o : Pf Γ (op b c z) 0)
    (c₀ : Pf Γ (doubleton p p c) 0) (vp : Pf Γ (Force.valid w p) 512)
    (act : Pf Γ (Atoms.EqLogic.active w p a x) (2^246))
    (ab : Pf Γ (entry E a b) (2^246)) :
    Pf Γ (.mem z Y) (2^246+2200) := by
  have h : Order.Compose.Goal Γ (fields w x E z b c p a) (2^246+120) := by
    unfold fields
    exact ((done o).leftRight ((done c₀).leftRight ((done vp).leftRight
      ((done act).leftRight (done ab))))).raise (by decide)
  have row : Order.Compose.Goal Γ (clause w x E z) (2^246+168) := by
    unfold clause
    refine Order.Compose.Goal.witness (d:=2^246+156) b ?_
    simp only [Line.rename_ex,fieldsMap]
    refine Order.Compose.Goal.witness (d:=2^246+144) c ?_
    simp only [Line.rename_ex,fieldsMap]
    refine Order.Compose.Goal.witness (d:=2^246+132) p ?_
    simp only [Line.rename_ex,fieldsMap]
    refine Order.Compose.Goal.witness (d:=2^246+120) a ?_
    rw [fieldsMap]
    exact h
  rw [←evalRow] at row
  exact pad (tab.put (e:=2^246+168) mem (row ((depth_rename ..).le.trans
    (test.size.trans (by decide))))) (by decide)

private theorem mark (s : Name Γ w x E Y) (D : Order.EqEnv Γ)
    (vr : Pf Γ (Force.valid v r) 512) (vp : Pf Γ (Force.valid v p) 512)
    (rp : Pf Γ (edge v r p) (2^239)) (early : Pf Γ (Force.valid w p) 512)
    (act : Pf Γ (Atoms.EqLogic.active w p a x) (2^246))
    (ab : Pf Γ (entry E a b) (2^246)) (c₀ : Pf Γ (doubleton p p c) 0)
    (o : Pf Γ (op b c z) 0) :
    Pf Γ (Atoms.EqLogic.active v r b Y) (2^246+2400) := by
  obtain ⟨_,_,_,_,j,k,pw,pr,tab⟩ := s.bound
  have mem := room D j k pw pr early ab c₀ o
  have m := put tab mem o c₀ early act ab
  have ent := Decide.Graph.entryIntro o m
  exact pad (Filter.activateAt vr vp rp c₀ ent (by decide)) (by decide)

theorem Name.insert (s : Name Γ w x E Y) (C : Short.Rules Γ v)
    (vr : Pf Γ (Force.valid v r) 512) (vp : Pf Γ (Force.valid v p) 512)
    (rp : Pf Γ (edge v r p) (2^239)) (early : Pf Γ (Force.valid w p) 512)
    (act : Pf Γ (Atoms.EqLogic.active w p a x) (2^246))
    (ab : Pf Γ (entry E a b) (2^246)) :
    Pf Γ (Atoms.EqLogic.active v r b Y) (2^247) := by
  have small := (Atoms.EqLogic.activeDepth v r b Y).trans (show _ ≤ 256 by decide)
  refine pad (openOne (q:=Atoms.EqLogic.active v r b Y) (e:=2^246+2600)
    (Atoms.Equation.makeSet C.pair p p) (of_decide_eq_true rfl) small ?_) (by decide)
  intro Ξ i tag
  refine pad (openOne (q:=rename Fin.succ (Atoms.EqLogic.active v r b Y))
    (e:=2^246+2400) (Order.makePairs (carryPair i C.pair) b.succ 0)
    (of_decide_eq_true rfl) ((depth_rename ..).le.trans small) ?_) (by decide)
  intro Θ j o
  have ij := comp i j
  rw [Line.rename_comp]
  exact mark (c:=1) (z:=0) (b:=b.succ.succ) (a:=a.succ.succ) (s.map ij) (C.E.map ij)
    (carryValid ij vr) (carryValid ij vp) (carryEdge ij rp) (carryValid ij early)
    (carryActive ij act) (carry ij ab) (carry j tag) o

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration.Old
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryOldInsert

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryOldPost
section


/-! # A later answer from an old choice

Inclusion of an early condition in the later carrier and the lifted
edge may have long proofs. Discharge those two hypotheses by cuts
before passing from an actual active tag to forced membership. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration.Old
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three two)
open Force (Pf K Site pad get ap carry comp checkAt edge carryEdge carryValid)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done)
open HeadForcing
open HeadForcing.Dependent.Transition
open Search.Reflection.Operation.Forward.Joint
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Decide.Graph (carryPair)
open Atoms.EqLogic (carryActive)
open Atoms.Equation (join joinIntro Unions openOne)
open GroundRules (Ready Rule)
open Hierarchy.FirstHead (pow powerLaw)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w v : Site n} {f : Fin n → Fin m} {x E Y H P R S p r z c a b u t : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

theorem Name.post (s : Name Γ w x E Y) (C : Short.Rules Γ v)
    (vr : Pf Γ (Force.valid v r) 512) (vp : Pf Γ (Force.valid v p) (2^246))
    (rp : Pf Γ (edge v r p) (2^245)) (early : Pf Γ (Force.valid w p) 512)
    (act : Pf Γ (Atoms.EqLogic.active w p a x) (2^246))
    (ab : Pf Γ (entry E a b) (2^246)) :
    Pf Γ (Atoms.EqLogic.memAt v r b Y) (2^247+64) := by
  let P := Force.valid v p
  let Q := edge v r p
  have i : Force.extend id Γ (Q::P::Γ) := Atoms.EqLogic.keep fun _ h => .tail _ (.tail _ h)
  have tag : Pf (Q::P::Γ) (Atoms.EqLogic.active v r b Y) (2^247) :=
    (s.map i).insert (C.map i) (carryValid i vr) (get (.tail _ List.mem_cons_self))
      (get List.mem_cons_self) (carryValid i early) (carryActive i act) (carry i ab)
  have out : Pf Γ (Atoms.EqLogic.active v r b Y) (2^247+12) := by
    apply (vp.cut ((Order.extra P rp).cut tag)).enlarge _ (by decide)
    have h := Atoms.EqLogic.activeDepth v r b Y
    have small : depth (edge v r p) ≤ 64 := of_decide_eq_true rfl
    simp only [Force.valid,price,depth,K]
    omega
  exact pad (Decide.childMember C.A vr out) (by unfold Force.T; decide)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration.Old
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryOldPost

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryEmit
section



/-! # Replacing a history by an equal one

An equality of histories suffices for both the sequence formula and
the input slot of the next move. Keep all the other slots unchanged.
The actual successor already belongs to the target name. -/
set_option pp.maxSteps 1600
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open Force (Pf Site pad ap)
open DC.First
open GraphKit (depth)
open Q5Bounds.Choice (seqFormula)
open HeadForcing.Dependent (History Link)
open HeadForcing.Dependent.Transition
open Atoms.EqLogic (memAt eqAt)

variable {n : Nat} {Γ : List (HF.Formula n)} {w : Site n} {p x i X Y T U B : Fin n}

private theorem leaf {σ : Fin 4 → Fin n} {d : Nat} (h : Pf Γ (memAt w p (σ 0) (σ 3)) d) :
    Pf Γ (tr p w.carrier w.order σ (.mem 0 3)) d := h

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

theorem transferHistory (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (hist : Pf Γ (History w p i X T) (2^241)) (eq : Pf Γ (eqAt w p T U) (2^246)) :
    Pf Γ (History w p i X U) (2^248) := by
  have b := pad (ap (C.A.here.refl p i) vp) (show _ ≤ 2^246+4 by decide)
  have c := pad (ap (C.A.here.refl p X) vp) (show _ ≤ 2^246+4 by decide)
  have same : EqualAt Γ w p (three T i X) (three U i X) (2^246+4) :=
    ⟨Fin.cases (pad eq (by decide)) (Fin.cases b (Fin.cases c fun j => j.elim0)),
     Fin.cases (Short.Inject.flipEq C.A vp eq) (Fin.cases b (Fin.cases c fun j => j.elim0))⟩
  have sz : depth (seqFormula (0:Fin 3) 1 2) ≤ 140 := by decide +kernel
  exact pad (ap (same.transfer C.A vp (by decide) sz) hist) (by omega)

local notation "H" => (2^249+2^247+2^241)

theorem emitNext (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (mem : Pf Γ (memAt w p x Y) (2^247+64)) (l : Pf Γ (Link w p B U x) (2^248+2^245))
    (eq : Pf Γ (eqAt w p U T) H) :
    Pf Γ (tr p w.carrier w.order (three B T Y) Coverage.nextF) (2^249+2^247+2^242) := by
  have b := pad (ap (C.A.here.refl p B) vp) (show _ ≤ H+4 by decide)
  have c := pad (ap (C.A.here.refl p x) vp) (show _ ≤ H+4 by decide)
  have same : EqualAt Γ w p (three B U x) (three B T x) (H+4) :=
    ⟨Fin.cases b (Fin.cases (pad eq (by decide)) (Fin.cases c fun j => j.elim0)),
     Fin.cases b (Fin.cases (Short.Inject.flipEq C.A vp eq) (Fin.cases c fun j => j.elim0))⟩
  have sz : depth (entry (0:Fin 3) 1 2) ≤ 140 := by decide +kernel
  have yes : Pf Γ (Link w p B T x) (H+9000) :=
    pad (ap (same.transfer C.A vp (by decide) sz) l) (by omega)
  let σ : Fin 4 → Fin n := Fin.cases x (three B T Y)
  unfold Coverage.nextF
  refine pad (forceEx (φ:=andF (.mem 0 3) (entry 1 2 0)) (d:=H+10600)
    (i:=x) C.O vp .arrow (by decide +kernel) ?_) (by decide)
  refine forceBoth (σ:=σ) (P:=.mem 0 3) (S:=entry 1 2 0) (d:=2^247+64) (e:=H+9000)
    C.A C.O vp (.inr ⟨0,3,rfl⟩) .arrow (by decide +kernel) (leaf (σ:=σ) mem) ?_
  rw [show entry (1:Fin 4) 2 0 = rename (three 1 2 0) (entry 0 1 2) by rfl,
    reindex,SetArithmetic.three_map]
  exact yes

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryEmit

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryMarkReply
section






/-! # Recovering an answer from the earlier totality clause

The history argument obtains a representative only after applying the
earlier rule. Its image agrees densely with the original later history,
so the forced rule entry also holds for that history. -/
set_option pp.maxSteps 1800
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration.Readback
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
open Decide (carryCheck)
open Decide.Graph (carryPair)
open Atoms.EqLogic (active memAt eqAt)
open GroundRules (Ready Rule)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w V : Site n} {X T Z : Fin n} {f : Fin n → Fin m}
  {S Y F E σ p q r z c a i b u x y j H t v : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

open Atoms.EqLogic (carryEq carryActive)
open GraphKit.Orders (cutF)
open Q5Bounds.Theory (ordinalFormula)
open private Exclusion.cut from Hub.CodeInitialExclusionTablesScope
variable {κ h h₀ o k J I s A P L U X' R B : Fin n}
attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

local notation "height" => (2^249+2^247+2^243)

def Next (Γ : List (HF.Formula n)) (V : Site n) (o B T Y : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ r, Pf Δ (Force.valid (V.map f) r) 512 → Pf Δ (edge (V.map f) r (f o)) (2^239) →
      Pf Δ (tr r (f V.carrier) (f V.order) (three (f B) (f T) (f Y)) Coverage.nextF) height →
      Pf Δ .bot (height+10)

theorem Next.map (u : Next Γ V o B T Y) (j : Force.extend f Γ Δ) :
    Next Δ (V.map f) (f o) (f B) (f T) (f Y) := fun k => u (comp j k)

theorem Bridge.move (s : Bridge Γ w V E κ Z h₀ σ S Y T X F h U L)
    (old : Old.Name Γ w X E Y)
    (image : Pf Γ (entry E R B) 0) (range : Pf Γ (entry E X X') 0)
    (fixed : Pf Γ (entry E S S) (2^248+2^242))
    (seq : Pf Γ (History w h₀ S X F) (2^240))
    (link : Pf Γ (Link w h R U x) (2^246))
    (g : Pf Γ (entry E x y) 0)
    (act : Pf Γ (Atoms.EqLogic.active w h x X) (2^246))
    (vp : Pf Γ (Force.valid V p) 512)
    (pz : Pf Γ (edge V p Z) (2^245)) (ph : Pf Γ (edge V p h) (2^245)) :
    Pf Γ (tr p V.carrier V.order (three B T Y) Coverage.nextF) height := by
  have D := s.window
  have live := D.ramps.up s.high
  have hist := refineHistory D.early.O D.low s.high s.start seq
  have yes := transferHistory D.early s.high (pad hist (by decide)) s.eq
  let P := entry E S S
  have k := Force.addContext Γ P
  have sig : Pf (P::Γ) (History V h S X' L) (2^248+200) :=
    (D.trn.map k).history (r:=S) (carryValid k s.high)
      (pad (carry k s.pair) (by decide)) (get List.mem_cons_self)
      (pad (carry k range) (by decide)) (Order.extra P yes)
  have e := (s.map k).equalAt (Order.extra P vp) (Order.extra P pz) (Order.extra P ph) sig
  have eq := cutAt fixed e (graphSize ..) (eqSize ..)
  have move := D.trn.link s.high (pad image (by decide)) (pad s.pair (by decide))
    (pad g (by decide)) (pad link (by decide))
  have m := old.post D.later vp live ph s.high act (pad g (by decide))
  have below := belowEntry D.later live vp ph move
  let A := eqAt V p L T
  have j := Force.addContext Γ A
  have out : Pf (A::Γ) (tr p V.carrier V.order (three B T Y) Coverage.nextF)
      (2^249+2^247+2^242) :=
    emitNext (T:=T) (D.later.map j) (Order.extra A vp) (Order.extra A m)
      (pad (Order.extra A below) (by decide)) (get List.mem_cons_self)
  have sm : depth (tr p V.carrier V.order (three B T Y) Coverage.nextF) ≤ 600 :=
    (Source.Forcing.Realize.Critical.forceDepth Coverage.nextF p V.carrier V.order
      (three B T Y)).trans (by decide +kernel)
  exact pad (cutAt eq out (eqSize ..) sm) (by decide)

theorem Bridge.close (s : Bridge Γ w V E κ Z h₀ σ S Y T X F h U L)
    (old : Old.Name Γ w X E Y)
    (image : Pf Γ (entry E R B) 0) (range : Pf Γ (entry E X X') 0)
    (fixed : Pf Γ (entry E S S) (2^248+2^242))
    (seq : Pf Γ (History w h₀ S X F) (2^240))
    (link : Pf Γ (Link w h R U x) (2^246))
    (g : Pf Γ (entry E x y) 0)
    (act : Pf Γ (Atoms.EqLogic.active w h x X) (2^246))
    (vo : Pf Γ (Force.valid V o) 512) (zo : Pf Γ (edge V Z o) (2^245))
    (next : Next Γ V o B T Y) : Pf Γ .bot (height+2^244) := by
  have D := s.window
  refine pad (D.ramps.lift (d:=height+24) D.live D.low D.cut s.high
    (pad s.start (by decide)) ?_) (by decide)
  intro m Δ f j p vp pz ph
  have r := s.map j
  have y := r.move (old.map j) (carry j image) (carry j range) (carry j fixed)
    (carryHistory j seq) (Short.carryLink j link) (carry j g) (carryActive j act) vp pz ph
  have po := chainJoin r.window.later.O (carryValid j vo) r.window.live vp pz (carryEdge j zo)
  let A := edge (V.map f) p (f o)
  exact pad (Exclusion.cut po (edgeSize ..)
    (next (comp j (Force.addContext Δ A)) p (Order.extra A vp) (get List.mem_cons_self)
      (Order.extra A y))) (by decide)

variable {α : Fin 7 → Fin n} {η C C' B' r' x' : Fin n}

private theorem fromHistory (s : Scope Γ α p t η r x C B A C' B' r' x' q)
    (R : Window Γ (⟨C,B,q⟩ : Site n) (⟨C',B',q⟩ : Site n) (α 0) (α 5) Z h₀ σ S Y T)
    (old : Old.Name Γ (⟨C,B,q⟩ : Site n) x (α 0) Y)
    (lt : Pf Γ (.mem σ η) 0) (par : Pf Γ (checkAt S σ) 0)
    (seq : Pf Γ (History (⟨C,B,q⟩ : Site n) h₀ S x F) 0)
    (marks : Dense Γ (⟨C,B,q⟩ : Site n) (⟨C',B',q⟩ : Site n) Z T h₀ σ x (α 0) F)
    (low : Pf Γ (edge (⟨C,B,q⟩ : Site n) h₀ q) 0)
    (fixed : Pf Γ (entry (α 0) S S) (2^248+2^242))
    (vo : Pf Γ (Force.valid (⟨C',B',q⟩ : Site n) o) 512) (zo : Pf Γ (edge (⟨C',B',q⟩ : Site n) Z o) (2^245))
    (next : Next Γ (⟨C',B',q⟩ : Site n) o r' T Y) : Pf Γ .bot (height+2^245) := by
  refine pad (s.represent (d:=height+2^244) R.low (pad low (by decide)) lt par
    (pad seq (by decide)) ?_) (by decide)
  intro m Δ f j h U L y y' vh start pair name act eq link
  have z : Bridge Δ ((⟨C,B,q⟩ : Site n).map f) ((⟨C',B',q⟩ : Site n).map f) (f (α 0)) (f (α 5))
      (f Z) (f h₀) (f σ) (f S) (f Y) (f T) (f x) (f F) h U L :=
    ⟨R.map j,pad (carryCheck j par) (by decide),Dense.map marks j,vh,start,pair,eq⟩
  exact z.close (old.map j) (carry j s.images.rule) (carry j s.images.range)
    (carry j fixed) (pad (carryHistory j seq) (by decide)) link name act
    (carryValid j vo) (carryEdge j zo) (Next.map next j)

private theorem fromWindow (s : Scope Γ α p t η r x C B A C' B' r' x' q)
    (R : Window Γ (⟨C,B,q⟩ : Site n) (⟨C',B',q⟩ : Site n) (α 0) (α 5) Z h₀ σ S Y T)
    (paid : Ready Γ [test.rule]) (old : Old.Name Γ (⟨C,B,q⟩ : Site n) x (α 0) Y)
    (lt : Pf Γ (.mem σ η) 0) (par : Pf Γ (checkAt S σ) 0)
    (low : Pf Γ (edge (⟨C,B,q⟩ : Site n) h₀ q) 0)
    (vo : Pf Γ (Force.valid (⟨C',B',q⟩ : Site n) o) 512) (zo : Pf Γ (edge (⟨C',B',q⟩ : Site n) Z o) (2^245))
    (m : Marks Γ (⟨C,B,q⟩ : Site n) (⟨C',B',q⟩ : Site n) Z h₀ σ Y T)
    (next : Next Γ (⟨C',B',q⟩ : Site n) o r' T Y) : Pf Γ .bot (height+2^245+2048) := by
  let D := HF.Formula.mem σ (α 5)
  have j := Force.addContext Γ D
  have z : Pf (D::Γ) (entry (α 0) S S) (2^248) :=
    (R.trn.map j).check (a:=σ) (get List.mem_cons_self) (pad (Order.extra D par) (by decide))
  have fixed := pad (z.inlineProof R.short) (show _ ≤ 2^248+2^242 by decide)
  refine pad (Readback.withTable (d:=height+2^245+4) s.early s.laws paid
    (⟨C',B',q⟩ : Site n) Z T S σ x (α 0) ?_) (by decide)
  intro n₁ Δ f k F tab
  have L := R.map k
  have ck := carryCheck k par
  have dense : Dense Δ ((⟨C,B,q⟩ : Site n).map f) ((⟨C',B',q⟩ : Site n).map f) (f Z) (f T) (f h₀)
      (f σ) (f x) (f (α 0)) F :=
    tab.dense L.toBase (pad ck (by decide)) (old.map k) (Marks.map m k)
  have seq := tab.history L.early L.low (pad ck (by decide)) dense (tab.single L)
  let P := History ((⟨C,B,q⟩ : Site n).map f) (f h₀) (f S) (f x) F
  have h := Force.addContext Δ P
  have kh := comp k h
  exact pad (Exclusion.cut seq (historySize ..)
    (fromHistory (F:=F) (s.map kh) (R.map kh) (old.map kh)
      (carry kh lt) (carryCheck kh par) (get List.mem_cons_self)
      (Dense.map dense h) (carryEdge kh low) (carry kh fixed)
      (carryValid kh vo) (carryEdge kh zo) (Next.map next kh))) (by decide)

private theorem startWindow (s : Scope Γ α p t η r x C B A C' B' r' x' q)
    (paid : Ready Γ [test.rule]) (R : Base Γ (⟨C,B,q⟩ : Site n) (⟨C',B',q⟩ : Site n) (α 5) Z h₀)
    (tx : Transport Γ (⟨C,B,q⟩ : Site n) (⟨C',B',q⟩ : Site n) (α 0) (α 5))
    (old : Old.Name Γ (⟨C,B,q⟩ : Site n) x (α 0) Y)
    (lt : Pf Γ (.mem σ η) 0) (par : Pf Γ (checkAt S σ) 0)
    (lo : Pf Γ (edge (⟨C,B,q⟩ : Site n) h₀ q) 0)
    (seq : Pf Γ (History (⟨C',B',q⟩ : Site n) Z S Y T) 0)
    (vo : Pf Γ (Force.valid (⟨C',B',q⟩ : Site n) o) 512) (zo : Pf Γ (edge (⟨C',B',q⟩ : Site n) Z o) (2^245))
    (m : Marks Γ (⟨C,B,q⟩ : Site n) (⟨C',B',q⟩ : Site n) Z h₀ σ Y T)
    (next : Next Γ (⟨C',B',q⟩ : Site n) o r' T Y) : Pf Γ .bot (height+2^245+2048) := by
  have ord := s.graph.toCore.ord s.graph.first
  have short := Order.Compose.trans ord s.old.shorter lt
  have D : Window Γ (⟨C,B,q⟩ : Site n) (⟨C',B',q⟩ : Site n) (α 0) (α 5) Z h₀ σ S Y T :=
    ⟨R,tx,pad ord (by decide),pad short (by decide),pad seq (by decide)⟩
  exact fromWindow s D paid old lt par lo vo zo m next

private theorem projectAll (s : Scope Γ α p t η r x C B A C' B' r' x' q) :
    Projects Γ (⟨C,B,q⟩ : Site n) (⟨C',B',q⟩ : Site n) (α 5) := by
  intro n₁ Δ f j u v h vu vv va a e
  exact (s.map j).edgeDown (z:=u) (y:=v) (h:=h) vu vv va a e

theorem start (s : Scope Γ α p t η r x C B A C' B' r' x' q)
    (paid : Ready Γ [test.rule])
    (tx : Transport Γ (⟨C,B,q⟩ : Site n) (⟨C',B',q⟩ : Site n) (α 0) (α 5))
    (ramps : Ramps Γ (⟨C,B,q⟩ : Site n) (⟨C',B',q⟩ : Site n) (α 5))
    (old : Old.Name Γ (⟨C,B,q⟩ : Site n) x (α 0) Y)
    (lt : Pf Γ (.mem σ η) 0) (par : Pf Γ (checkAt S σ) 0)
    (hist : Pf Γ (History (⟨C',B',q⟩ : Site n) q S Y T) (2^248+2^247+10214))
    (vo : Pf Γ (Force.valid (⟨C',B',q⟩ : Site n) o) 512) (oq : Pf Γ (edge (⟨C',B',q⟩ : Site n) o q) 512)
    (vz : Pf Γ (Force.valid (⟨C',B',q⟩ : Site n) Z) 512) (zo : Pf Γ (edge (⟨C',B',q⟩ : Site n) Z o) (2^245))
    (vh : Pf Γ (Force.valid (⟨C,B,q⟩ : Site n) h₀) 512) (cut : Pf Γ (cutF Z (α 5) h₀) 512)
    (m : Marks Γ (⟨C,B,q⟩ : Site n) (⟨C',B',q⟩ : Site n) Z h₀ σ Y T)
    (next : Next Γ (⟨C',B',q⟩ : Site n) o r' T Y) : Pf Γ .bot (2^249+2^248) := by
  have W : Base Γ (⟨C,B,q⟩ : Site n) (⟨C',B',q⟩ : Site n) (α 5) Z h₀ :=
    ⟨s.early,s.later,ramps,projectAll s,vz,vh,cut⟩
  have vq : Pf Γ (Force.valid (⟨C',B',q⟩ : Site n) q) 512 := pad s.there (by decide)
  have vq₀ : Pf Γ (Force.valid (⟨C,B,q⟩ : Site n) q) 512 := pad s.here (by decide)
  have zq := chainJoin s.later.O vq vo vz zo oq
  have seq := belowSequence s.later vq vz zq hist
  let P := edge (⟨C',B',q⟩ : Site n) Z q
  have k := Force.addContext Γ P
  have low : Pf (P::Γ) (edge (⟨C,B,q⟩ : Site n) h₀ q) (2^246) :=
    projectAll s k Z q h₀ (Order.extra P vz) (Order.extra P vq₀) (Order.extra P vh)
      (Order.extra P cut) (get List.mem_cons_self)
  let Q := edge (⟨C,B,q⟩ : Site n) h₀ q
  let H := History (⟨C',B',q⟩ : Site n) Z S Y T
  have hq := low.inlineProof zq
  have l : Force.extend id Γ (H::Q::Γ) :=
    Atoms.EqLogic.keep fun _ u => .tail _ (.tail _ u)
  have result := startWindow (Z:=Z) (o:=o) (S:=S) (σ:=σ) (T:=T)
    (s.map l) (paid.map l) (W.map l) (tx.map l) (old.map l)
    (Order.extra H (Order.extra Q lt)) (Order.extra H (Order.extra Q par))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
    (Order.extra H (Order.extra Q vo)) (Order.extra H (Order.extra Q zo))
    (Marks.map m l) (Next.map next l)
  have step := Exclusion.cut (Order.extra Q seq) (historySize ..) result
  exact pad (Exclusion.cut hq (edgeSize ..) step) (by decide)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration.Readback
end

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
open Decide (carryCheck)
open Decide.Graph (carryPair)
open Atoms.EqLogic (active memAt eqAt)
open GroundRules (Ready Rule)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w V : Site n} {X T Z : Fin n} {f : Fin n → Fin m}
  {S Y F E σ p q r z c a i b u x y j H t v : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

open Readback (Next)
variable {α : Fin 7 → Fin n} {η C C' B B' r' x' A : Fin n}
attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

theorem Scope.replies (s : Scope Γ α p t η r x C B A C' B' r' x' q)
    (paid : Ready Γ [Readback.test.rule])
    (tx : Transport Γ (⟨C,B,q⟩ : Site n) (⟨C',B',q⟩ : Site n) (α 0) (α 5))
    (ramps : Ramps Γ (⟨C,B,q⟩ : Site n) (⟨C',B',q⟩ : Site n) (α 5))
    (dc : Decision Γ (⟨C,B,q⟩ : Site n) (⟨C',B',q⟩ : Site n) (α 5) q η)
    (old : Old.Name Γ (⟨C,B,q⟩ : Site n) x (α 0) Y) :
    Replies Γ (⟨C',B',q⟩ : Site n) q η Y r' := by
  intro m Δ f j a i T lt ci hist
  let ξ := three (f r') T (f Y)
  have C₀ := s.later.map j
  refine pad (regularEx (P:=andF (.mem 0 3) (entry 1 2 0)) (σ:=ξ)
    (d:=2^249+2^247+2^243) (e:=2^250+2^246+2^245)
    C₀.O (by decide +kernel) ?_) (by decide)
  intro k Θ g z o vo oq use
  have path := comp j z
  have h := carryHistory z hist
  have ck := carryCheck z ci
  have m := carry z lt
  have ask : Next Θ ((⟨C',B',q⟩ : Site n).map (g ∘ f)) o (g (f r')) (g T) (g (f Y)) := by
    intro l Λ b w u vu uo y
    refine pad (use w u vu uo ?_) (by decide)
    unfold ξ
    rw [SetArithmetic.three_map]
    exact y
  have ov := pad oq (show 0 ≤ 512 by decide)
  refine dc path o (g a) (g i) (g (f Y)) (g T) vo ov m ck h ?_
  intro n₁ Ξ b u Z h₀ vz zo vh cut marks
  have all := comp path u
  have v := carryValid u vo
  have link := carryEdge u ov
  have a₁ := carry u m
  have c₁ := carryCheck u ck
  have h₁ := carryHistory u h
  exact Readback.start (s.map all) (paid.map all) (tx.map all) (ramps.map all)
    (old.map all) a₁ c₁ h₁
    v link vz zo vh cut marks (Next.map ask u)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryMarkReply

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryExclusion
section








/-! # Excluding a forced failure of dependent choice at a shorter ordinal

The old name is available in the graph context. We split the ground rules
between readback from this name, the general mixing lemma, and the short
decision on the target site. -/
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration

theorem mixed : Mixed fullRules := by
  intro n Γ α i h p t η r x C B T C' B' r' x' q Y s old
  obtain ⟨base,general,decision⟩ := splitFees h
  exact s.replies base (s.transport i) s.ramps
    (s.decision decision (s.general general decision)) old

theorem exclusion : DC.Exclusion :=
  ofMixed fullLength inclusion mixed

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryExclusion
