import Hub.CodeHeadShortDecisionRead
import Hub.CodeSitePowerShortEarlier
import Hub.CodeInitialHistoryDecisionRun
import Hub.CodeInitialHistoryGroundRead
import Hub.CodeInitialExclusionPathMember
import Hub.CodeInitialListingGraphRows
import Hub.CodeInitialHistoryStage

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryDecisionLookup
section


/-! # Projected decision rows still expose their original ground entry -/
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

open HeadForcing.Dependent.Transition.Short
open DC.First (chainJoin)
open HeadForcing (withCheck)
open Decide (carryCheck)
open Atoms.EqLogic (eqAt carryEq)
open Search.Reflection
attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

namespace Resolve

theorem decode (u : Projected.Lookup Γ w I F R κ T) (C : Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (v : Pf Γ (Link w p T x y) d)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q i j a b, Pf Δ (Force.valid (w.map f) q) 512 → Pf Δ (edge (w.map f) q (f p)) (2^239) →
        Pf Δ (checkAt a i) 512 → Pf Δ (checkAt b j) 512 →
        Pf Δ (eqAt (w.map f) q (f x) a) (2^248+30000) →
        Pf Δ (eqAt (w.map f) q (f y) b) (2^248+30000) →
        Pf Δ (.mem j (f F)) 512 → Pf Δ (entry (f R) i j) 512 → Pf Δ .bot e) :
    Pf Γ .bot (max d (max e (2^248))+2^242) := by
  let bnd := max e (2^248+100000)
  refine pad (openLink (e:=bnd+2^241+700) C vp v ?_) (by unfold bnd; omega)
  intro m Δ f k q c vq qp act pr
  refine pad (u (e:=bnd+650) k q c act ?_) (by unfold bnd; omega)
  intro l Ξ g j _ i t r ord check _ fact
  have kj := comp k j
  refine pad (withCheck (Q:=.bot) (d:=bnd+600) (C.checks.map kj) i
    (of_decide_eq_true rfl) ?_) (by unfold bnd; omega)
  intro o Θ h z a ca
  have kjz := comp kj z
  refine pad (withCheck (Q:=.bot) (d:=bnd+550) (C.checks.map kjz) (h t)
    (of_decide_eq_true rfl) ?_) (by unfold bnd; omega)
  intro o' Λ α z' b cb
  have all := comp kjz z'
  have both := comp z z'
  have jboth := comp j both
  have D := C.map all
  have v₁ := carryValid jboth vq
  have c₁ := carryCheck z' ca
  have c₂ := carryCheck both check
  have ord' : Pf Λ (ordered (α (h i)) (α (h t)) (α (h r))) 24 := carry both ord
  have yes := Inject.checkPair D.A D.E D.O D.pair D.zero D.uniq v₁
    (pad c₁ (by decide)) (pad cb (by decide)) c₂ ord'
  have actual := carry jboth pr
  rw [Inject.pairRename] at actual
  refine pad (Inject.inject (e:=e) D.A D.O v₁ actual yes ?_) (by unfold bnd; omega)
  intro o'' Υ β z'' s vs sq left right
  have full := comp all z''
  have rest := comp jboth z''
  have O := C.O.map full
  have vq' := carryValid rest vq
  have pq := carryEdge rest qp
  have sp := chainJoin O (carryValid full vp) vq' vs sq pq
  have live := fact.map (comp both z'')
  exact go full s (β (α (h i))) (β (α (h t))) (β (α a)) (β b)
    vs (pad sp (by decide)) (pad (carryCheck z'' c₁) (by decide))
    (pad (carryCheck z'' cb) (by decide)) left right live.member live.row

end Resolve

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryDecisionLookup

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryDecisionFinish
section


/-! # Returning an actual decision

Only the ground index and the compared condition are identified.
The name of the value comes directly from the original decision row.
Thus the forced equalities used to read the two checks never have to
become equalities of names. -/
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

open HeadForcing.Dependent.Transition.Short
open DC.First (chainJoin)
open HeadForcing (withCheck)
open Decide (carryCheck)
open Atoms.EqLogic (eqAt carryEq)
open Search.Reflection
attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

open SetArithmetic (three)
open private Short.changeRight
  from Hub.CodeSitePowerCommonRead
open private Short.recover
  from Hub.CodeInitialExclusionPick

namespace Resolve
variable {Z M H o i' o' a' b' : Fin n}

def Ask (Γ : List (HF.Formula n)) (w v : Site n) (z h j Y U : Fin n) (d : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ k o J b, Pf Δ (Force.valid (w.map f) k) 512 →
      Pf Δ (edge (w.map f) k (f h)) (2^245) →
      Pf Δ (Force.valid (v.map f) o) 512 →
      Pf Δ (checkAt J (f j)) 512 →
      Pf Δ (Atoms.EqLogic.active (v.map f) o b (f Y)) 512 →
      Pf Δ (Link (v.map f) o (f U) J b) 512 →
      Covers Δ (v.map f) (f z) k o → Pf Δ .bot d

theorem Ask.map (u : Ask Γ w v z h j Y U d) (i : Force.extend f Γ Δ) :
    Ask Δ (w.map f) (v.map f) (f z) (f h) (f j) (f Y) (f U) d :=
  fun k => u (comp i k)

private theorem covered (E : Order.EqEnv Γ) (a : Arc Γ w v F κ p i o (2^244+12))
    (u : Pf Γ (.eq z i) 0) : Covers Γ v z p o := by
  intro m Δ f j r vr rz rp
  have ri := Short.changeRight (W:=v.map f) (x:=f z) (y:=f i) (E.map j) (carry j u) rz
  let P := edge (v.map f) r (f i)
  have h : Force.extend f Γ (P :: Δ) := fun _ l => .tail _ (j _ l)
  have end' := a.below h r (Order.extra P vr) (get List.mem_cons_self) (Order.extra P rp)
  apply (ri.cut end').enlarge _ (by decide)
  have dep (s t : Fin m) : depth (edge (v.map f) s t) = 24 := rfl
  simp only [price,depth,K,dep]
  omega

private theorem changeRow (E : Order.EqEnv Γ) (ix : Pf Γ (.eq j i) (2^248+100000))
    (oy : Pf Γ (.eq x o) (2^248+100000)) (hi : Pf Γ (entry R i x) 512) :
    Pf Γ (entry R j o) (2^248+102000) := by
  have same : ∀ k, Pf Γ (.eq (three R i x k) (three R j o k)) (2^248+100010) :=
    Fin.cases (pad (E.refl _) (by decide))
      (Fin.cases (pad (E.symm ix) (by decide))
        (Fin.cases (pad oy (by decide)) fun i => i.elim0))
  have sm : depth (entry (0:Fin 3) 1 2) ≤ 32 := by decide +kernel
  have mp := E.substitute (entry (0:Fin 3) 1 2) (sm.trans (by decide)) _ _ same
  exact pad (ap mp hi) (by decide)

theorem finish (C : Rules Γ w) (agree : Pf Γ (Same.allChecks w) (2^246+31))
    (cone : Cone Γ v s F) (table : Origin.Table Γ v Y U I F H R)
    (vp : Pf Γ (Force.valid w p) 512) (ph : Pf Γ (edge w p h) (2^245))
    (cz : Pf Γ (checkAt Z z) 512) (cj : Pf Γ (checkAt J j) 512)
    (ci : Pf Γ (checkAt a i) 512) (cx : Pf Γ (checkAt b x) 512)
    (ix : Pf Γ (eqAt w p J a) (2^248+30004))
    (ox : Pf Γ (eqAt w p y b) (2^248+30004))
    (row : Pf Γ (entry R i x) 512) (u : Row Γ w v F κ p Z y i' o a' b')
    (end' : Ask Γ w v z h j Y U d) : Pf Γ .bot (max d (2^249)+480) := by
  have gz := Same.toGround agree (pad vp (by decide)) (pad cz (by decide)) (pad u.ca (by decide))
  have gj := Same.toGround agree (pad vp (by decide)) (pad cj (by decide)) (pad ci (by decide))
  have right := Short.recover C.A agree vp cx u.cb ox u.right
  have fact := changeRow C.E (pad (ap gj ix) (by decide)) right row
  let P := HF.Formula.eq z i'
  let Q := Force.valid v o
  have a₁ := Force.addContext Γ P
  have a₂ := Force.addContext (P :: Γ) Q
  have ab := comp a₁ a₂
  have next := (table.map ab).read (e:=d) (C.E.map ab)
    (x:=j) (y:=o) (Order.extra Q (Order.extra P fact))
  have finish : Pf (Q :: P :: Γ) .bot (max (max (2^248+102000) 13000) d + 400) := by
    apply next
    intro m Δ f k l t cl active hit
    have all := comp ab k
    have cov : Covers (Q :: P :: Γ) v z p o := covered (C.E.map ab) (u.laws.map ab) (z:=z)
      (get (.tail _ List.mem_cons_self))
    exact end' all (f p) (f o) l t (carryValid all vp) (carryEdge all ph)
      (carry k (get (u:=Q) List.mem_cons_self)) cl active hit (cov.map k)
  have un := (Order.extra P (cone.valid u.laws.right)).cut finish
  apply ((ap gz u.left).cut un).enlarge _ (by omega)
  exact of_decide_eq_true rfl

end Resolve

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryDecisionFinish

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryDecisionLinks
section



/-! # Two links at the chosen earlier coordinate

Read the value of the checked coordinate in the good sequence.
Its step supplies the label. Using the comparison hypothesis only
after that last refinement keeps both links at the same condition. -/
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

open Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
open DC.First (chainJoin)
open Atoms.EqLogic (memAt)
open Foundation (carryMem)
open Decide (carryCheck)
open private lower from Hub.CodeSiteBuildRows
variable {Z : Fin n}

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

private theorem tagOfStep (O : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (yes : Pf Γ (StepAt w p i s b X B T t) (2^248))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q, Pf Δ (Force.valid (w.map f) q) 512 → Pf Δ (edge (w.map f) q (f p)) 512 →
        Pf Δ (Link (w.map f) q (f T) (f i) (f b)) (2^240) → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^248)+240) := by
  unfold StepAt validStep HeadForcing.Dependent.Transition.next at yes
  let l := max d (2^248)
  refine pad (HeadForcing.Normal.takeRight (e:=l+180) O vp (by decide +kernel) yes ?_)
    (by unfold l; omega)
  intro m Δ f k r vr rp body
  have vr' := pad vr (by decide : 0 ≤ 512)
  refine pad (HeadForcing.Normal.takeRight (e:=l+130)
    (O.map k) vr' (by decide +kernel) body ?_) (by unfold l; omega)
  intro o Ξ g j q vq qr tail
  have kj := comp k j
  have vq' := pad vq (by decide : 0 ≤ 512)
  have qp := chainJoin (O.map kj) (carryValid kj vp) (carry j vr') vq' qr (carry j rp)
  refine pad (HeadForcing.Dependent.openBoth (a:=entry (5:Fin 7) 1 0)
    (e:=l+80) (O.map kj) vq' .arrow (by decide +kernel) tail ?_) (by unfold l; omega)
  intro b' Θ h i a va aq link _
  have all := comp kj i
  erw [Short.linkSlots (w:=w.map (h ∘ g ∘ f))] at link
  have va' := pad va (by decide : 0 ≤ 512)
  have ap' := chainJoin (O.map all) (carryValid all vp) (carry i vq') va' aq (carry i qp)
  let P := edge (w.map (h ∘ g ∘ f)) a (h (g (f p)))
  have inc := comp all (Force.addContext Θ P)
  have out := go inc a (Order.extra P va') (get List.mem_cons_self) (Order.extra P link)
  apply (ap'.cut out).enlarge _ (by unfold l; omega)
  exact of_decide_eq_true rfl

private theorem joinTags (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (vk : Pf Γ (Force.valid w k) 512) (kp : Pf Γ (edge w k p) (2^238+6))
    (good : Pf Γ (GoodAt w p J y X B T t) (2^247))
    (past : Short.Earlier Γ w p J y B Z (2^249) (2^238+12))
    (idx : Pf Γ (memAt w k a J) (2^244+3000))
    (row : Pf Γ (Link w k y a b) 0)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
       ∀ u, Pf Δ (Force.valid (w.map f) u) 512 → Pf Δ (edge (w.map f) u (f k)) 512 →
         Pf Δ (Link (w.map f) u (f T) (f a) (f b)) (2^249) →
         Pf Δ (Link (w.map f) u (f B) (f Z) (f b)) (2^249) → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^249)+1000) := by
  let l := max d (2^249)
  have near := refinePrefix C.O vp vk (pad kp (by decide)) good
  have s := MixedHistory.step C.O vk near (pad idx (by decide)) (pad row (by decide))
  refine pad (tagOfStep (d:=l+500) C.O vk (pad s (by decide)) ?_) (by unfold l; omega)
  intro m Δ f j u vu uk tag
  have op := C.O.map j
  have old := carryValid j vk
  have before := chainJoin op (carryValid j vp) old vu uk (carryEdge j kp)
  have m' := lower (C.A.map j) old vu uk (carryMem j idx)
  have link := Short.belowLink op old vu (pad uk (by decide)) (Short.carryLink j row)
  let L := Link (w.map f) u (f y) (f a) (f b)
  have inc := comp j (Force.addContext Δ L)
  have e := past inc u (f a) (f b) (Order.extra L vu) (Order.extra L before)
    (pad (Order.extra L m') (by decide)) (get List.mem_cons_self)
  have result := go inc u (Order.extra L vu) (Order.extra L uk)
    (pad (Order.extra L tag) (by decide)) e
  apply (link.cut result).enlarge _ (by unfold l; omega)
  have size : depth L ≤ 640 :=
    (Source.Forcing.Realize.Critical.forceDepth (entry (0:Fin 3) 1 2) u
      (f w.carrier) (f w.order) (SetArithmetic.three (f y) (f a) (f b))).trans (by decide +kernel)
  simp only [price,depth,K,show Link (w.map f) u (f y) (f a) (f b) = L from rfl]; omega

theorem decisionLinks (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (ci : Pf Γ (checkAt J I) 512) (seq : Pf Γ (History w p J X y) (2^247))
    (good : Pf Γ (GoodAt w p J y X B T t) (2^247))
    (past : Short.Earlier Γ w p J y B Z (2^249) (2^238+12))
    (lt : Pf Γ (.mem j I) 24) (vh : Pf Γ (Force.valid w h) 512)
    (hp : Pf Γ (edge w h p) (2^245))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ k a b, Pf Δ (Force.valid (w.map f) k) 512 →
        Pf Δ (edge (w.map f) k (f h)) (2^240) → Pf Δ (checkAt a (f j)) 512 →
        Pf Δ (Link (w.map f) k (f T) a b) (2^249) →
        Pf Δ (Link (w.map f) k (f B) (f Z) b) (2^249) → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^249)+2^241) := by
  let l := max d (2^249)
  refine pad (HeadForcing.withCheck (Q:=.bot) (d:=l+5000) C.checks j
    (of_decide_eq_true rfl) ?_) (by unfold l; omega)
  intro m Δ f i a ca
  let E := edge (w.map f) (f h) (f p)
  have j₁ := comp i (Force.addContext Δ E)
  have D := C.map j₁
  have parent := carryValid j₁ vp
  have here := carryValid j₁ vh
  have edge₁ : Pf (E :: Δ) E 0 := get List.mem_cons_self
  have pivot := refineHistory D.O parent here (pad edge₁ (by decide)) (carryHistory j₁ seq)
  have ck := Order.extra E ca
  have act := Decide.Graph.realiseAt (w.map f) (f h) D.E D.pair D.zero D.uniq
    (carryCheck j₁ ci) (pad (carry j₁ lt) (by decide)) (pad ck (by decide))
  have m₀ := Decide.childMember D.A here act
  have out : Pf (E :: Δ) .bot (l+4000) := by
    refine pad (Short.Origin.obtainValue (e:=l+3500) D here (pad m₀ (by decide)) pivot ?_)
      (by unfold l; omega)
    intro m' Ξ g t' k b vk kh _ row
    let P := edge ((w.map f).map g) k (g (f h))
    have j₂ := comp t' (Force.addContext Ξ P)
    have all := comp j₁ j₂
    have O := C.O.map all
    have base := carryValid all vp
    have last := carryValid j₂ here
    have val := Order.extra P vk
    have edge₂ : Pf (P :: Ξ) P 0 := get List.mem_cons_self
    have kp := chainJoin O base last val edge₂ (carry j₂ edge₁)
    have oldMem := carryMem j₂ m₀
    have idx := lower (C.A.map all) last val edge₂ oldMem
    have later : Short.Earlier (P :: Ξ) ((w.map f).map g) (g (f p)) (g (f J))
        (g (f y)) (g (f B)) (g (f Z)) (2^249) (2^238+12) := fun j => past (comp all j)
    have next : Pf (P :: Ξ) .bot (l+2500) := by
      refine pad (joinTags (d:=d) (C.map all) base val kp (carryPrefix all good)
        later (pad idx (by decide)) (Order.extra P row) ?_) (by unfold l; omega)
      intro o Θ r s z vz zk tag read
      have all' := comp all s
      have mid := carryValid s val
      have zh := chainJoin (C.O.map all') (carryValid all' vh) mid vz zk (carry s edge₂)
      have ck' := carryCheck (comp j₂ s) ck
      exact go all' z (r (g a)) (r b) vz (pad zh (by decide))
        (pad ck' (by decide)) tag read
    apply (kh.cut next).enlarge _ (by omega)
    exact of_decide_eq_true rfl
  apply ((carryEdge i hp).cut out).enlarge _ (by unfold l; omega)
  exact of_decide_eq_true rfl

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryDecisionLinks

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryDecisionRows
section






/-! # The last mix is at the entire prescribed length
The same checked ordinal is used as the length of the run and as
the final index passed to the mixing operation.
-/
set_option pp.maxSteps 900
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

open HeadForcing.Dependent.Transition.Short
open DC.First (chainJoin)
open HeadForcing (withCheck)
open Decide (carryCheck)
open Atoms.EqLogic (eqAt carryEq)
open Search.Reflection
attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

open private Exclusion.cut from Hub.CodeInitialExclusionTablesScope
open Decide.Graph (carryPair)
open Atoms.EqLogic (memAt)
namespace Resolve

variable {Z H : Fin n}

private theorem fromFact (C : Rules Γ w) (agree : Pf Γ (Same.allChecks w) (2^246+31))
    (route : Preserves Γ w v)
    (cone : Cone Γ v s F) (table : Origin.Table Γ v Y U I F H R)
    (read : Read Γ w v F κ B)
    (cz : Pf Γ (checkAt Z z) 512) (vh : Pf Γ (Force.valid w h) 512)
    (vk : Pf Γ (Force.valid w k) 512) (kh : Pf Γ (edge w k h) (2^240+6))
    (cj : Pf Γ (checkAt J j) 512)
    (ci : Pf Γ (checkAt a i) 512) (cx : Pf Γ (checkAt b x) 512)
    (ix : Pf Γ (eqAt w k J a) (2^248+30000))
    (ox : Pf Γ (eqAt w k y b) (2^248+30000))
    (row : Pf Γ (entry R i x) 512)
    (linkB : Pf Γ (Link w k B Z y) (2^249+1500))
    (end' : Ask Γ w v z h j Y U d) : Pf Γ .bot (max d (2^249)+2^243+5000) := by
  refine pad (Read.decode (e:=max d (2^249)+5000) read C route vk linkB ?_) (by omega)
  intro m Δ f t p i' o a' b' vp pq pair
  have D := C.map t
  have v₁ := carryValid t vk
  have ph := chainJoin D.O (carryValid t vh) v₁ vp pq (carryEdge t kh)
  have eq₁ := D.A.lowerEq v₁ vp pq (carryEq t ix)
  have eq₂ := D.A.lowerEq v₁ vp pq (carryEq t ox)
  exact pad (finish (d:=d) D (sameMap t agree) (cone.map t) (table.map t) vp
    (pad ph (by decide)) (carryCheck t cz) (carryCheck t cj)
    (carryCheck t ci) (carryCheck t cx) eq₁ eq₂ (carry t row) pair (end'.map t)) (by omega)

theorem links (C : Rules Γ w) (agree : Pf Γ (Same.allChecks w) (2^246+31))
    (route : Preserves Γ w v)
    (cone : Cone Γ v s F) (table : Origin.Table Γ v Y U I F H R)
    (lookup : Projected.Lookup Γ w I F R κ T) (read : Read Γ w v F κ B)
    (cz : Pf Γ (checkAt Z z) 512) (vh : Pf Γ (Force.valid w h) 512)
    (vk : Pf Γ (Force.valid w k) 512) (kh : Pf Γ (edge w k h) (2^240))
    (cj : Pf Γ (checkAt J j) 512)
    (linkT : Pf Γ (Link w k T J y) (2^249)) (linkB : Pf Γ (Link w k B Z y) (2^249))
    (end' : Ask Γ w v z h j Y U d) : Pf Γ .bot (max d (2^249)+2^244) := by
  refine pad (decode (e:=max d (2^249)+2^243+5000) lookup C vk linkT ?_) (by omega)
  intro m Δ f l q i x a b vq qk ci cx left right _ row
  have C' := C.map l
  have qh := chainJoin C'.O (carryValid l vh) (carryValid l vk) vq qk (carryEdge l kh)
  exact fromFact C' (sameMap l agree) (route.map l) (cone.map l) (table.map l) (read.map l)
    (carryCheck l cz) (carryValid l vh) vq qh (carryCheck l cj) ci cx left right row
    (belowLink C'.O (carryValid l vk) vq qk (carryLink l linkB)) (end'.map l)

variable {δ : Fin n}

/-- Only one ground row table is separated. Its projection and
the comparison table use exactly the same carrier. -/
theorem allocate (ready : Ready Γ decisionRules) (laws : Ready Γ PathName.rules)
    (cw : Rules Γ w) (cv : Rules Γ v) (route : Preserves Γ w v)
    (low : SiteAt Γ w.carrier w.order κ) (high : SiteAt Γ v.carrier v.order δ)
    (lt : Pf Γ (.mem κ δ) (2^249)) (vs : Pf Γ (Force.valid v s) 512)
    (ci : Pf Γ (checkAt J I) 512) (hist : Pf Γ (History v s J Y U) (2^248+2^247+10214))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ F X t H R T B, Cone Δ (v.map f) (f s) F → Pf Δ (.mem (f s) F) 0 →
      Pf Δ (checkAt X F) 512 → Pf Δ (checkAt t (f s)) 512 →
      Origin.Table Δ (v.map f) (f Y) (f U) (f I) F H R →
      Projected.Lookup Δ (w.map f) (f I) F R (f κ) T →
      Density Δ (w.map f) (v.map f) (f I) F T (f κ) →
      Read Δ (w.map f) (v.map f) F (f κ) B → Write Δ (w.map f) (v.map f) F (f κ) B →
      Pf Δ .bot d) : Pf Γ .bot (max d (2^239)+2200) := by
  refine pad (Cone.withCone (w:=w) (W:=v) (d:=max d 626+2000) ready
    (.tail _ (.tail _ (.tail _ List.mem_cons_self))) low high lt vs ?_) (by omega)
  intro m Δ f i F cone first proj
  refine pad (withCheck (Q:=.bot) (d:=max d 626+1940) ((cw.map i).checks) F
    (of_decide_eq_true rfl) ?_) (by omega)
  intro l Ξ g j X cx
  have ij := comp i j
  refine pad (withCheck (Q:=.bot) (d:=max d 626+1880) ((cw.map ij).checks) (g (f s))
    (of_decide_eq_true rfl) ?_) (by omega)
  intro k Θ a b t ct
  have k₁ := comp j b
  have k₂ := comp i k₁
  have r := ready.map k₂
  have l₁ := laws.map k₂
  refine pad (Origin.withRows (d:=max d 626+1600) r
    (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))) (cv.map k₂)
    (PathName.unions l₁) (PathName.pwr l₁) (cone.map k₁) (carryValid k₂ vs)
    (carryCheck k₂ ci) (carryHistory k₂ hist) ?_) (by omega)
  intro o Λ c p H R tab rows
  have k₃ := comp k₁ p
  have k₄ := comp i k₃
  have l₂ := laws.map k₄
  refine pad (Projected.withName (d:=max d 626+900) (ready.map k₄)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))) (cw.map k₄)
    (PathName.unions l₂) (PathName.pwr l₂) rows (fun k => proj (comp k₃ k)) ?_) (by omega)
  intro l' Υ e u T look dense
  have k₅ := comp k₄ u
  have l₃ := laws.map k₅
  refine pad (Comparison.withName (d:=d) (ready.map k₅)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))
    (e (c (a (g F)))) (e (c (a (g (f κ))))) (cw.map k₅)
    (PathName.unions l₃) (PathName.pwr l₃) (route.map k₅) ?_) (by omega)
  intro n' Θ₂ β z B read write
  have u' := comp u z
  have p' := comp p u'
  have b' := comp b p'
  have j' := comp j b'
  have cx' := carryCheck b' cx
  have ct' := carryCheck p' ct
  exact go (comp i j') (β (e (c (a (g F))))) (β (e (c (a X)))) (β (e (c t)))
    (β (e H)) (β (e R)) (β T) B (cone.map j') (carry j' first)
    (pad cx' (by decide)) (pad ct' (by decide))
    (tab.map u') (fun k => look (comp z k)) (fun k => dense (comp z k)) read write

end Resolve

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryDecisionRows

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryDecisionBody
section

/-! # The last mix is at the entire prescribed length
The same checked ordinal is used as the length of the run and as
the final index passed to the mixing operation.
-/
set_option pp.maxSteps 900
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

open HeadForcing.Dependent.Transition.Short
open DC.First (chainJoin)
open HeadForcing (withCheck)
open Decide (carryCheck)
open Atoms.EqLogic (eqAt carryEq)
open Search.Reflection
attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

open private Exclusion.cut from Hub.CodeInitialExclusionTablesScope
open Decide.Graph (carryPair)
open Atoms.EqLogic (memAt)
namespace Resolve

private def ScopedMoves (Γ : List (HF.Formula n)) (w : Site n) (p I X B T t : Fin n) (d : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ x a s v, Pf Δ (.mem x (f I)) 24 → Pf Δ (checkAt a x) 24 →
      Pf Δ (Force.valid (w.map f) v) 512 → Pf Δ (edge (w.map f) v (f p)) (2^239+18) →
      Pf Δ (History (w.map f) v a (f X) s) (2^247) →
      Pf Δ (GoodAt (w.map f) v a s (f X) (f B) (f T) (f t)) (2^247) →
      ∀ {e : Nat},
      (∀ {l} {Ξ : List (HF.Formula l)} {g : Fin m → Fin l}, Force.extend g Δ Ξ →
        ∀ q y, Pf Ξ (Force.valid (w.map (g ∘ f)) q) 512 →
          Pf Ξ (edge (w.map (g ∘ f)) q (g v)) 512 →
          Pf Ξ (memAt (w.map (g ∘ f)) q y (g (f X))) d →
          Pf Ξ (StepAt (w.map (g ∘ f)) q (g a) (g s) y
            (g (f X)) (g (f B)) (g (f T)) (g (f t))) d → Pf Ξ .bot e) →
      Pf Δ .bot (max d e + 2^245 + 3)

private theorem toGood (u : ScopedMoves Γ w p I X B T t d)
    (A : Foundation.Data Γ w) (O : Force.Preorder Γ w) (E : Order.EqEnv Γ)
    (vp : Pf Γ (Force.valid w p) 512) (ci : Pf Γ (checkAt κ I) 512) :
    GoodMoves Γ w p κ X X B T t (max d (2^246)+1) := by
  intro m Δ f j i s v vv pv idx hist ok e go
  have vv' := pad vv (by decide : 0 ≤ 512)
  refine pad (HeadForcing.Normal.readMember (e:=max d e + 2^245 + 3) (E.map j) (O.map j) vv'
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

private theorem restricted (ord : Pf Γ (ordinalFormula κ) 512) (bound : Pf Γ (.mem I κ) 24)
    (u : Mix Γ w p κ X F B T t κ d)
    (meet : Meets Γ w I F B T κ d) (trans : Composes Γ w B d)
    (A : Foundation.Data Γ w) (O : Force.Preorder Γ w) (E : Order.EqEnv Γ)
    (pair : Order.pairLaw n ∈ Γ) (zero : Pf Γ (ex (empty 0)) 512)
    (uniq : Decide.CheckUnique.Small Γ) (cy : Pf Γ (checkAt X F) 512) :
    ScopedMoves Γ w p I X B T t (max d (2^244)+2^246+4900) := by
  intro m Δ f j x a s v hx ca vv pv sq pre e go
  have high := carry j ord
  rw [Order.Compose.renOrd] at high
  have up := Order.Compose.trans high (carry j bound) hx
  let P := HF.Formula.mem x (f κ)
  have inc := Force.addContext Δ P
  refine pad (Exclusion.cut up (of_decide_eq_true rfl) (u (e:=max d e + 2^244) (comp j inc)
    x a s v (get List.mem_cons_self) (Order.extra P ca) (Order.extra P vv)
    (Order.extra P pv) (Order.extra P sq) (Order.extra P pre) ?_)) (by omega)
  intro l Ξ g k₀ z Z hz cut ck floor past
  have k : Force.extend g Δ Ξ := comp inc k₀
  have jk := comp j k
  have hv := carryValid k vv
  have ch := carryCheck k ca
  refine meet (e:=e) jk (g x) (g a) (g v) z Z (carry k hx) ch hv hz cut ck ?_
  intro o Θ α r q y b vq qp hy cb lt hit
  have jkr := comp jk r
  have kr := comp k r
  have b' := A.map jkr
  have act := Decide.Graph.realiseAt (w.map (α ∘ (g ∘ f))) q (E.map jkr)
    (carryPair jkr pair) (carry jkr zero) (uniq.map jkr) (carryCheck jkr cy) hy cb
  have value := pad (Decide.childMember b' vq act) (by decide : _ ≤ 2^245)
  have below := carryLink r floor
  have prev : Earlier Θ (w.map (α ∘ (g ∘ f))) (α (g v)) (α (g a)) (α (g s)) (α (g (f B)))
      (α Z) d (2^238+12) := by
    intro v Λ β i
    exact past (comp r i)
  have actv := carryValid r hv
  have step := Composes.step (p:=α (g v)) (q:=q) (s:=α (g s)) (i:=α (g a)) (t:=α (g (f t)))
    (X:=α (g (f X))) (T:=α (g (f T))) (z:=α Z) (y:=b)
    (trans.map jkr) b' (O.map jkr) actv vq qp
    value below hit lt prev
  exact go kr q b vq qp (pad value (by omega)) step

theorem moves (C : Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (ord : Pf Γ (ordinalFormula κ) 512) (bound : Pf Γ (.mem I κ) 24)
    (ci : Pf Γ (checkAt J I) 512) (cx : Pf Γ (checkAt X F) 512)
    (mix : Mix Γ w p κ X F B T t κ (2^249))
    (meet : Meets Γ w I F B T κ (2^249)) (compose : Composes Γ w B (2^249)) :
    GoodMoves Γ w p J X X B T t (2^249+2^246+4901) :=
  toGood (restricted ord bound mix meet compose C.A C.O C.E C.pair C.zero C.uniq cx)
    C.A C.O C.E vp ci

end Resolve

namespace Resolve
variable {Z H : Fin n}

/-- The ground witnesses, the two names and the action taking the
comparison back to the larger order are retained together. -/
structure Installed (Γ : List (HF.Formula n)) (w v : Site n)
    (κ s I F Y U H R T B : Fin n) : Prop where
  early : Rules Γ w
  same : Pf Γ (Same.allChecks w) (2^246+31)
  route : Preserves Γ w v
  cone : Cone Γ v s F
  table : Origin.Table Γ v Y U I F H R
  lookup : Projected.Lookup Γ w I F R κ T
  read : Read Γ w v F κ B

theorem Installed.map (r : Installed Γ w v κ s I F Y U H R T B) (i : Force.extend f Γ Δ) :
    Installed Δ (w.map f) (v.map f) (f κ) (f s) (f I) (f F) (f Y) (f U)
      (f H) (f R) (f T) (f B) :=
  ⟨r.early.map i,sameMap i r.same,fun k => r.route (comp i k),r.cone.map i,r.table.map i,
    fun k => r.lookup (comp i k),fun k => r.read (comp i k)⟩

theorem Installed.marks (r : Installed Γ w v κ s I F Y U H R T B)
    (vp : Pf Γ (Force.valid w p) 512) (ci : Pf Γ (checkAt J I) 512)
    (seq : Pf Γ (History w p J X y) (2^247))
    (good : Pf Γ (GoodAt w p J y X B T t) (2^247))
    (past : Earlier Γ w p J y B Z (2^249) (2^238+12))
    (cz : Pf Γ (checkAt Z z) 512) : Marks Γ w v z p I Y U := by
  intro m Δ f i j h lt vh hp d go
  have ask : Ask Δ (w.map f) (v.map f) (f z) h j (f Y) (f U) d := fun k => go k
  refine pad (decisionLinks (d:=max d (2^249)+2^244) (r.early.map i)
    (carryValid i vp) (carryCheck i ci) (carryHistory i seq) (carryPrefix i good)
    (Z:=f Z) (fun k => past (comp i k)) lt vh hp ?_) (by omega)
  intro l Ξ g k u a b vu uh ca lt₂ compare
  have next := r.map (comp i k)
  have vh' := carryValid k vh
  have ch := carryCheck (comp i k) cz
  exact links (d:=d) (k:=u) (j:=g j) (h:=g h) (J:=a) (y:=b) next.early next.same next.route next.cone next.table next.lookup next.read
    ch vh' vu uh ca lt₂ compare (ask.map k)

variable {W t₀ T₀ : Fin n}

theorem Installed.dc (L : Installed Γ w v κ s I F Y U H R T B)
    (ready : Ready Γ decisionRules) (laws : Ready Γ PathName.rules)
    (vp : Pf Γ (Force.valid w p) 512)
    (fail : LocalFailure Γ W κ c t₀ η r x w.carrier w.order T₀)
    (pieces : Pieces Γ q w.carrier w.order r x t₀)
    (pq : Pf Γ (edge w p q) (2^245)) (short : Pf Γ (.mem I η) 512)
    (ord : Pf Γ (ordinalFormula I) 24)
    (large : Pf Γ (ordinalFormula κ) 512) (bound : Pf Γ (.mem I κ) 24)
    (ci : Pf Γ (checkAt J I) 24) (cx : Pf Γ (checkAt X F) 512)
    (start : Pf Γ (.mem s F) 512) (ct : Pf Γ (checkAt t s) 512)
    (mix : Mix Γ w p κ X F B T t κ (2^249))
    (meet : Meets Γ w I F B T κ (2^249)) (compose : Composes Γ w B (2^249))
    (go : TakeMarks Γ w v κ s I Y U) :
    Pf Γ .bot (2^250+2^246+24000) := by
  have C := L.early
  have act := Decide.Graph.realiseAt w p C.E C.pair C.zero C.uniq cx start ct
  have first := Decide.childMember C.A vp act
  have ci' := pad ci (by decide : 24 ≤ 512)
  have u : GoodMoves Γ w p J X X B T t (2^249+2^246+4901) := moves C vp large bound ci' cx mix meet compose
  refine pad (GoodMoves.shortRun (k:=2^249+2^248+2^246) u ready
    (.tail _ List.mem_cons_self) (.tail _ (.tail _ List.mem_cons_self))
    C.E C.O C.A C.pair (PathName.unions laws) (PathName.pwr laws) C.zero C.checks C.uniq
    vp fail pieces pq short ord ci' cx first ?_) (by unfold Force.T; decide)
  intro m Δ f i q' d' R' y vq qp tbl run
  have o := carry i ord
  rw [Order.Compose.renOrd] at o
  refine pad (decisionRun (d:=2^249+2^248+2^245) (C.map i) (ready.map i)
    (carryValid i vp) o (carryCheck i ci') vq qp tbl run ?_) (by decide)
  intro l Ξ g j h vh hp seq good
  have ij := comp i j
  refine pad (mix (e:=2^249+2^248+2048) ij (g (f I)) (g (f J)) (g y) h
    (carry (f:=g ∘ f) ij bound) (carryCheck (f:=g ∘ f) ij ci) vh hp seq good ?_) (by decide)
  intro o Θ β k z Z hz cut cz _ past
  have all := comp ij k
  have b := L.map all
  have ccheck := carryCheck all ci'
  have hv := carryValid k vh
  have his := carryHistory k seq
  have gd := carryPrefix k good
  have mk : Marks Θ (w.map (β ∘ g ∘ f)) (v.map (β ∘ g ∘ f)) z (β h) (β (g (f I)))
      (β (g (f Y))) (β (g (f U))) := b.marks hv ccheck his gd (Z:=Z) past cz
  let P := Force.valid (v.map (β ∘ g ∘ f)) z
  have inc := Force.addContext Θ P
  have c := go (comp all inc) z (β h) (get List.mem_cons_self)
    (Order.extra P (pad (b.cone.below hz) (by decide))) (Order.extra P hv)
    (Order.extra P cut) (mk.map inc)
  exact pad (c.inlineProof (b.cone.valid hz)) (by decide)

end Resolve

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryDecisionBody

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryDecisionDC
section

/-! # The last mix is at the entire prescribed length
The same checked ordinal is used as the length of the run and as
the final index passed to the mixing operation.
-/
set_option pp.maxSteps 900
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

open HeadForcing.Dependent.Transition.Short
open DC.First (chainJoin)
open HeadForcing (withCheck)
open Decide (carryCheck)
open Atoms.EqLogic (eqAt carryEq)
open Search.Reflection
attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

open private Exclusion.cut from Hub.CodeInitialExclusionTablesScope
open Decide.Graph (carryPair)
open Atoms.EqLogic (memAt)
open Source.Forcing.Realize.Critical (forceDepth)
open SetArithmetic (three)
open Q5Bounds.Choice (seqFormula)
namespace Scope
variable {H W t₀ D : Fin n}

private theorem allocated (S : Scope Γ α p t η r x C B T C' B' r' x' q)
    (paid : Ready Γ decisionRules) (mix : General Γ ⟨C,B,q⟩ ⟨C',B',q⟩ (α 5))
    (vs : Pf Γ (.mem s C') 512) (vb : Pf Γ (.mem b C) 512)
    (h : Pf Γ (cutF s (α 5) b) 512) (bq : Pf Γ (entry B b q) (2^245))
    (short : Pf Γ (.mem I η) 0)
    (ord : Pf Γ (ordinalFormula I) 24) (bound : Pf Γ (.mem I (α 5)) 24)
    (ci : Pf Γ (checkAt J I) 0)
    (history : Pf Γ (History ⟨C',B',q⟩ s J Y U) (2^248+2^247+10214))
    (go : TakeMarks Γ ⟨C,B,q⟩ ⟨C',B',q⟩ (α 5) s I Y U) :
    Pf Γ .bot (2^250+2^246+27000) := by
  refine pad (Resolve.allocate (d:=2^250+2^246+24000) paid S.laws S.early S.later S.route
    S.low S.high (pad S.graph.toCore.critical (by decide)) vs (pad ci (by decide))
    history ?_) (by decide)
  intro m Δ f i F X t₀ H R V D cone start cx ct tab look dense read write
  have S' := S.map i
  have paid' := paid.map i
  have agree := decisionSame S'.early S'.laws paid'
  have route : Preserves Δ ⟨f C,f B,f q⟩ ⟨f C',f B',f q⟩ := S'.route
  have plan : Resolve.Installed Δ ⟨f C,f B,f q⟩ ⟨f C',f B',f q⟩ (f (α 5)) (f s)
      (f I) F (f Y) (f U) H R V D :=
    ⟨S'.early,agree,route,cone,tab,look,read⟩
  have h' := carry i h
  rw [Order.Compose.renCut] at h'
  have o := carry i ord
  rw [Order.Compose.renOrd] at o
  have a := S'.graph.toCore.ord S'.graph.first
  exact plan.dc paid' S'.laws (carry i vb) S'.old S'.pieces (carry i bq)
    (pad (carry i short) (by decide)) o (pad a (by decide)) (carry i bound)
    (pad (carryCheck i ci) (by decide)) cx (pad start (by decide)) ct
    (mix i (f s) (f b) X F D V t₀ (carry i vs) (carry i vb) h' cone cx ct read write)
    (Density.meets dense S'.early S'.later.O write)
    (Read.composes read S'.early agree route write) (go.map i)

private theorem atProjection (S : Scope Γ α p t η r x C B T C' B' r' x' q)
    (paid : Ready Γ decisionRules) (mix : General Γ ⟨C,B,q⟩ ⟨C',B',q⟩ (α 5))
    (vs : Pf Γ (.mem s C') 512) (sq : Pf Γ (entry B' s q) 512)
    (vb : Pf Γ (.mem b C) 512)
    (h : Pf Γ (cutF s (α 5) b) 512) (bq : Pf Γ (entry B b q) (2^245))
    (short : Pf Γ (.mem I η) 0) (ci : Pf Γ (checkAt J I) 0)
    (history : Pf Γ (History ⟨C',B',q⟩ q J Y U) (2^248+2^247+10214))
    (go : TakeMarks Γ ⟨C,B,q⟩ ⟨C',B',q⟩ (α 5) s I Y U) :
    Pf Γ .bot (2^250+2^246+28000) := by
  have a := S.graph.toCore.ord S.graph.first
  have ord := Order.Compose.ordinalDown (Order.Compose.ordinalDown a S.old.shorter) short
  have bound := Order.Compose.trans a S.old.shorter short
  have seq := refineHistory S.later.O (pad S.there (by decide)) vs (pad sq (by decide)) history
  let P := ordinalFormula I
  let Q := HF.Formula.mem I (α 5)
  let R := History (⟨C',B',q⟩ : Site n) s J Y U
  have i := Force.addContext Γ P
  have j := Force.addContext (P :: Γ) Q
  have k := Force.addContext (Q :: P :: Γ) R
  let Θ := R :: Q :: P :: Γ
  have all : Force.extend id Γ Θ := comp i (comp j k)
  have lift : ∀ {u : HF.Formula n} {cost : Nat}, Pf Γ u cost → Pf Θ u cost :=
    fun a => Order.extra R (Order.extra Q (Order.extra P a))
  have later : Scope Θ α p t η r x C B T C' B' r' x' q := S.map all
  have z := later.allocated (I:=I) (J:=J) (s:=s) (b:=b) (Y:=Y) (U:=U)
    (paid.map all) (mix.map all) (lift vs) (lift vb) (lift h) (lift bq)
    (lift short) (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (lift ci) (get List.mem_cons_self) (go.map all)
  have small : depth R ≤ 640 :=
    (forceDepth (seqFormula (0:Fin 3) 1 2) s C' B' (three U J Y)).trans (by decide +kernel)
  have u : Pf (Q :: P :: Γ) .bot (2^250+2^246+27010) := by
    apply ((Order.extra Q (Order.extra P seq)).cut z).enlarge _ (by decide)
    unfold R at small
    simp only [price,K,depth]
    omega
  exact pad (Exclusion.cut ord ((Order.Compose.ordDepth ..).trans (by decide))
    (Exclusion.cut (Order.extra P bound) (of_decide_eq_true rfl) u)) (by decide)

/-- For any prescribed shorter ordinal, all demanded indices can be read
after one extension in the larger order. The linked value at each index
is a literal active child of the given name. -/
theorem decision (S : Scope Γ α p t η r x C B T C' B' r' x' q)
    (paid : Ready Γ decisionRules) (mix : General Γ ⟨C,B,q⟩ ⟨C',B',q⟩ (α 5)) :
    Decision Γ ⟨C,B,q⟩ ⟨C',B',q⟩ (α 5) q η := by
  intro m Δ f i z a A Y U vz zq short ci hist go
  have S' := S.map i
  refine pad (S'.project (d:=2^250+2^246+28000) vz (pad S'.here (by decide))
    (pad zq (by decide)) ?_) (by decide)
  intro l Ξ g j b vb cut bq
  exact (S'.map j).atProjection (paid.map (comp i j)) (mix.map (comp i j))
    (carry j vz) (carry j zq) vb cut bq (carry j short)
    (carryCheck j ci) (carryHistory j hist) (go.map j)

end Scope

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryDecisionDC

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryMixed
section


/-! # Equality for histories with distinct ranges

Only the common checked domain is used when locating the matching
row in the other history. The equality of the row values can have a
larger derivation than the pair comparison itself. Discharge it by a
cut so that the price of the comparison is governed by their maximum. -/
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
open HeadForcing
open HeadForcing.Dependent (History Link openEx openBoth)
open HeadForcing.Dependent.Transition
open Atoms.EqLogic (eqAt memAt carryEq)
open Q5Bounds.Theory (ordinalFormula)
open Q5Bounds.Choice (seqFormula)
open Decide (carryCheck)
open Foundation (carryMem)
open Order.Compose (Hit Goal done small)

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {q p r s t x y z a b i j u v Y B F S σ T η : Fin n}

namespace Coordinates
open private carryPair fromLink from Hub.CodeInitialExclusionPathMember
open private lower from Hub.CodeSiteBuildRows
open Decide (notMem carryNotMem denyMem)
open Atoms.EqLogic (included carryActive)
variable {c l h J : Fin n}
variable {X : Fin n}
local notation "B₁" => (2^249+2^247+128)

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

private theorem throughOther (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (vq : Pf Γ (Force.valid w q) 512) (qp : Pf Γ (edge w q p) (2^239))
    (h : Agrees Γ w p J s t B₁)
    (left : Pf Γ (History w q J X s) (2^245)) (right : Pf Γ (History w q J Y t) (2^245))
    (zs : Pf Γ (memAt w q z s) (2^245)) (no : Pf Γ (notMem w q z t) 512) :
    Pf Γ .bot (B₁+2400) := by
  refine pad (Normal.readHistory (e:=B₁+2100) C.A C.O vq left zs ?_) (by decide)
  intro m Δ f k u i x vu uq inJ _ pair
  have D := C.map k
  have vq' := carryValid k vq
  let P := edge (w.map f) u (f q)
  have O : Force.Preorder (P :: Δ) (w.map f) := D.O.map (Force.addContext Δ P)
  have hist := refineHistory O (Order.extra P vq') (Order.extra P vu)
    (get List.mem_cons_self) (Order.extra P (carryHistory k right))
  refine pad (Short.Origin.obtainValue (e:=B₁+1800) D vu inJ (hist.inlineProof uq) ?_)
    (by decide)
  intro n₁ Θ g j v y vv vu' _ ty
  have all := comp k j
  have R := C.map all
  have vq₂ := carryValid all vq
  have vu₂ := carryValid j vu
  have uq' := carryEdge j uq
  have vq₁ := chainJoin R.O vq₂ vu₂ vv vu' uq'
  have vp₁ := chainJoin R.O (carryValid all vp) vq₂ vv vq₁ (carryEdge all qp)
  have pair'₁ := carryPair (w:=w.map f) (p:=u) (i:=i) (x:=x) (z:=f z) j pair
  have pair' := lowerPair R vu₂ vv vu' pair'₁
  have zi := lower R.A vq₂ vv vq₁ (carryMem all zs)
  have sx := link R.A R.O vv pair' zi
  have inJ' := carryMem j inJ
  have idx := lower R.A vu₂ vv vu' inJ'
  have xy := h all v (g i) (g x) y vv (pad vp₁ (by decide))
    (pad idx (by decide)) (pad sx (by decide)) (pad ty (by decide))
  have bad := carryNotMem all no
  have ty' : Pf Θ (Link (w.map (g ∘ f)) v (g (f t)) (g i) y) 0 := ty
  let P := eqAt (w.map (g ∘ f)) v (g x) y
  have iP := Force.addContext Θ P
  have contradiction := fromLink (t:=g (f t)) (i:=g i) (x:=g x) (y:=y) (z:=g (f z))
    (R.map iP) (Order.extra P vv) (Order.extra P pair') (get List.mem_cons_self)
    (Order.extra P ty') (Order.extra P bad) (pad (Order.extra P vq₁) (by decide))
    (Order.extra P vq₂)
  apply (xy.cut contradiction).enlarge _ (by decide)
  have bound := Atoms.EqLogic.eqDepth (w.map (g ∘ f)) v (g x) y
  simp only [price,depth,Force.K]
  omega

private theorem includeAcross (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (h : Agrees Γ w p J s t B₁)
    (left : Pf Γ (History w p J X s) (2^241)) (right : Pf Γ (History w p J Y t) (2^241)) :
    Pf Γ (included w p s t) (B₁+2514) := by
  apply Normal.includeVia
  intro m Δ f k r z vr rp obs
  refine pad (Decide.regular (d:=B₁+2400) (σ:=two z (f t)) (C.A.map k) vr
    (.mem 0 1) (by decide) ?_) (by decide)
  intro m₁ Ξ g j q vq qr no
  rw [SetArithmetic.two_map] at no
  have all := comp k j
  have D := C.map all
  have v := carryValid all vp
  have u := carryValid j vr
  have qp := chainJoin D.O v u vq qr (carryEdge j rp)
  have l := refineHistory D.O v vq (pad qp (by decide)) (carryHistory all left)
  have a := refineHistory D.O v vq (pad qp (by decide)) (carryHistory all right)
  have live := Force.active_down (x:=g z) (y:=g (f s)) D.O u vq
    (pad qr (by decide)) (carryActive j obs)
  have yes := Decide.childMember (x:=g z) (y:=g (f s)) D.A vq live
  exact throughOther D v vq (pad qp (by decide)) (h.map all) (pad l (by decide))
    (pad a (by decide)) (pad yes (by decide)) no

theorem sameHistory' (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (h : Agrees Γ w p J s t (2^249+2^247))
    (left : Pf Γ (History w p J X s) (2^241)) (right : Pf Γ (History w p J Y t) (2^241)) :
    Pf Γ (eqAt w p s t) (2^249+2^247+2^241) := by
  have l : Agrees Γ w p J s t B₁ := by
    intro m Δ f k r i x y vr rp hi sx ty
    exact pad (h k r i x y vr rp hi sx ty) (by decide)
  have rev : Agrees Γ w p J t s B₁ := by
    intro m Δ f k r i y x vr rp hi ty sx
    have e := h k r i x y vr rp hi sx ty
    let P := eqAt (w.map f) r x y
    have D := (C.map k).map (Force.addContext Δ P)
    have g : Pf (P :: Δ) (eqAt (w.map f) r y x) Force.T :=
      D.A.symmetry (x:=x) (y:=y) (Order.extra P vr) (get List.mem_cons_self)
    apply (e.cut g).enlarge _ (by decide)
    have a := Atoms.EqLogic.eqDepth (w.map f) r x y
    have b := Atoms.EqLogic.eqDepth (w.map f) r y x
    simp only [price,depth,Force.K]
    omega
  have first := includeAcross C vp l left right
  have last := includeAcross C vp rev right left
  let Δ := included w p t s :: included w p s t :: Γ
  have k : Force.extend id Γ Δ := Atoms.EqLogic.keep (fun _ h => .tail _ (.tail _ h))
  have g : Pf Δ (eqAt w p s t) (2^241+30) := Atoms.EqLogic.merge
    (p:=p) (x:=s) (y:=t) (w:=w) (C.A.map k).expand (carryValid k vp)
      (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  apply ((g.impI.impI.mp first).mp last).enlarge _ (by decide)
  have h := Atoms.EqLogic.inclDepth w p s t
  have k := Atoms.EqLogic.inclDepth w p t s
  have l := Atoms.EqLogic.eqDepth w p s t
  simp only [price,depth,Force.K]
  omega

end Coordinates
end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryMixed

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryMarkBase
section





/-! # Refining a decision into an earlier active mark

The tag which activates a later member of the old image names an earlier
condition. Projecting a common refinement to both earlier conditions
makes the old child active while preserving the later decision. -/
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
open Atoms.EqLogic (carryActive)
open Hierarchy.FirstHead (renameAtomic)
variable {κ h h₀ o k : Fin n}

def Projects (Γ : List (HF.Formula n)) (w V : Site n) (κ : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ r p h, Pf Δ (Force.valid (V.map f) r) 512 → Pf Δ (Force.valid (w.map f) p) 512 →
      Pf Δ (Force.valid (w.map f) h) 512 → Pf Δ (cutF r (f κ) h) 512 →
      Pf Δ (edge (V.map f) r p) (2^245) → Pf Δ (edge (w.map f) h p) (2^246)

theorem Projects.map (a : Projects Γ w V κ) (k : Force.extend f Γ Δ) :
    Projects Δ (w.map f) (V.map f) (f κ) := fun j => a (comp k j)

theorem shiftCut (j : Force.extend f Γ Δ) (a : Pf Γ (cutF Z κ h₀) d) :
    Pf Δ (cutF (f Z) (f κ) (f h₀)) d := by
  have r := carry j a
  rw [Order.Compose.renCut] at r
  exact r

structure Base (Γ : List (HF.Formula n)) (w V : Site n) (κ Z h₀ : Fin n) : Prop where
  early : Short.Rules Γ w
  later : Short.Rules Γ V
  ramps : Ramps Γ w V κ
  projects : Projects Γ w V κ
  live : Pf Γ (Force.valid V Z) 512
  low : Pf Γ (Force.valid w h₀) 512
  cut : Pf Γ (cutF Z κ h₀) 512

theorem Base.map (u : Base Γ w V κ Z h₀) (j : Force.extend f Γ Δ) :
    Base Δ (w.map f) (V.map f) (f κ) (f Z) (f h₀) :=
  ⟨u.early.map j,u.later.map j,u.ramps.map j,Projects.map u.projects j,carryValid j u.live,
    carryValid j u.low,shiftCut j u.cut⟩

theorem promisedSize (V : Site n) (Z T p i u : Fin n) :
    depth (promised V Z T p i u) ≤ 240 := by
  have sm := Source.Forcing.Realize.Critical.forceDepth (entry (0:Fin 3) 1 2)
    (0:Fin (n+1)) V.carrier.succ V.order.succ (three T.succ i.succ u.succ)
  rw [show depth (entry (0:Fin 3) 1 2) = 24 by decide +kernel] at sm
  change depth (Link (V.map Fin.succ) 0 T.succ i.succ u.succ) ≤ 86+4*24 at sm
  simp only [promised,depth,Force.valid,Atoms.EqLogic.edgeDepth]
  omega

theorem usePromise (o : Pf Γ (promised V Z T p i u) 512)
    (vr : Pf Γ (Force.valid V r) 512) (rz : Pf Γ (edge V r Z) d) (rp : Pf Γ (edge V r p) e) :
    Pf Γ (Link V r T i u) (max 1024 (max d e)+3) := by
  have hit := Hit.mk o ((promisedSize ..).trans (by decide))
  unfold promised at hit
  have f := (hit.atSlot r).pf
  simp only [rename,Link,tr,renameAtomic,SetArithmetic.three_map] at f
  have a : Pf Γ ((Force.valid V r).imp ((edge V r Z).imp
      ((edge V r p).imp (Link V r T i u)))) 514 := f
  exact pad (ap (ap (ap a vr) rz) rp) (by omega)

theorem Covers' (cov : Covers Γ V Z k o) (vr : Pf Γ (Force.valid V r) 512)
    (rz : Pf Γ (edge V r Z) d) (rk : Pf Γ (edge V r k) e) :
    Pf Γ (edge V r o) (d+e+2^245) := by
  let A := edge V r Z
  let B := edge V r k
  have j : Force.extend id Γ (B::A::Γ) := Atoms.EqLogic.keep fun _ t => .tail _ (.tail _ t)
  have a := cov j r (carryValid j vr) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact pad ((a.inlineProof (Order.extra A rk)).inlineProof rz) (by omega)

theorem Base.promise (s : Base Γ w V κ Z h₀) (cov : Covers Γ V Z k o)
    (vo : Pf Γ (Force.valid V o) 512) (vk : Pf Γ (Force.valid w k) 512)
    (vp : Pf Γ (Force.valid w p) 512) (pk : Pf Γ (edge w p k) (2^245))
    (held : Pf Γ (Link V o T i u) 512) : Pf Γ (promised V Z T p i u) (2^247) := by
  let W := V.map Fin.succ
  let Δ := edge W 0 p.succ :: edge W 0 Z.succ :: Force.valid W 0 :: Γ.map (rename Fin.succ)
  have j : Force.extend Fin.succ Γ Δ := fun _ a =>
    .tail _ (.tail _ (.tail _ (List.mem_map_of_mem a)))
  have vr : Pf Δ (Force.valid W 0) 512 := get (.tail _ (.tail _ List.mem_cons_self))
  have rz : Pf Δ (edge W 0 Z.succ) 512 := get (.tail _ List.mem_cons_self)
  have rp : Pf Δ (edge W 0 p.succ) 512 := get List.mem_cons_self
  have O := s.later.O.map j
  have rk := ap (ap (ap (ap (ap (O.trans k.succ p.succ 0) (carryValid j (s.ramps.up vk)))
    (carryValid j (s.ramps.up vp))) vr) rp) (carryEdge j (s.ramps.edgeUp vp vk pk))
  have ro := Covers' (cov.map j) vr rz rk
  let A := edge W 0 o.succ
  have vo₂ := carryValid j vo
  have held₂ := Short.carryLink j held
  have trf : Pf (A::Δ) (Link W 0 T.succ i.succ u.succ) (max 512 (2^239) + 1500) := Short.belowLink (O.map (Force.addContext Δ A))
    (Order.extra A vo₂) (Order.extra A vr) (get List.mem_cons_self)
    (Order.extra A held₂)
  exact pad ((done (trf.inlineProof ro)).imp.imp.imp.all ((promisedSize ..).trans (by decide)))
    (by decide)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration.Readback
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryMarkBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryMarkRows
section



/-! # Registering and recognizing marked entries -/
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
open Atoms.EqLogic (active memAt eqAt)
open GroundRules (Ready Rule)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w V : Site n} {X T Z : Fin n} {f : Fin n → Fin m}
  {S Y F E σ p q r z c a i b u x y j H t v : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

open private Line.rename_ex from Hub.ClassCost
open private PathName.replace from Hub.CodeInitialExclusionPick

structure Mark (Γ : List (HF.Formula n)) (w V : Site n) (Z T X σ E p a i b u : Fin n) : Prop where
  valid : Pf Γ (Force.valid w p) 512
  lt : Pf Γ (.mem a σ) 168
  check : Pf Γ (checkAt i a) 168
  name : Pf Γ (entry E b u) 512
  enabled : Pf Γ (Atoms.EqLogic.active w p b X) 512
  row : Pf Γ (promised V Z T p i u) 512

theorem Mark.map (h : Mark Γ w V Z T X σ E p a i b u) (k : Force.extend f Γ Δ) :
    Mark Δ (w.map f) (V.map f) (f Z) (f T) (f X) (f σ) (f E) (f p) (f a) (f i) (f b) (f u) := by
  have r := carry k h.row
  rw [promisedMap] at r
  exact ⟨carryValid k h.valid,carry k h.lt,carryCheck k h.check,carry k h.name,Atoms.EqLogic.carryActive k h.enabled,r⟩

private theorem read (row : Hit Γ (test.atRow (params w V Z T X σ E) r) 51)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ z c p a i b u, Hit Δ (fields (w.map f) (V.map f) (f Z) (f T) (f X) (f σ) (f E) (f r) z c p a i b u) 0 →
      Pf Δ .bot d) : Pf Γ .bot (d+600) := by
  rw [evalRow] at row
  unfold clause at row
  exact readSeven row fun h v => go h 6 5 4 3 2 1 0 v

theorem put (h : Name Γ w V Z T X σ E H F) (l : Pf Γ (.mem r H) d)
    (o : Pf Γ (op z c r) d) (tag : Pf Γ (doubleton p p c) d)
    (v : Pf Γ (Force.valid w p) d) (low : Pf Γ (entry E b u) d)
    (lt : Pf Γ (.mem a σ) d) (chk : Pf Γ (checkAt i a) d)
    (pr : Pf Γ (pairAt w p i b z) d) (go : Pf Γ (point w V Z T X p i b u) d) :
    Pf Γ (.mem r F) (d+292) := by
  have row : Order.Compose.Goal Γ (fields w V Z T X σ E r z c p a i b u) (d+168) := by
    unfold fields
    exact ((done go).leftRight ((done pr).leftRight ((done o).leftRight ((done tag).leftRight
      ((done v).leftRight ((done lt).leftRight ((done chk).leftRight (done low)))))))).raise
      (by omega)
  have ok : Order.Compose.Goal Γ (clause w V Z T X σ E r) (d+252) := by
    unfold clause
    refine Order.Compose.Goal.witness (d:=d+240) z ?_
    simp only [Line.rename_ex,fieldsMap]
    refine Order.Compose.Goal.witness (d:=d+228) c ?_
    simp only [Line.rename_ex,fieldsMap]
    refine Order.Compose.Goal.witness (d:=d+216) p ?_
    simp only [Line.rename_ex,fieldsMap]
    refine Order.Compose.Goal.witness (d:=d+204) a ?_
    simp only [Line.rename_ex,fieldsMap]
    refine Order.Compose.Goal.witness (d:=d+192) i ?_
    simp only [Line.rename_ex,fieldsMap]
    refine Order.Compose.Goal.witness (d:=d+180) b ?_
    simp only [Line.rename_ex,fieldsMap]
    refine Order.Compose.Goal.witness (d:=d+168) u ?_
    rw [fieldsMap]
    exact row
  rw [←evalRow] at ok
  exact pad (h.put (e:=d+252) l (ok ((depth_rename ..).le.trans
    (test.size.trans (by decide))))) (by omega)

theorem Table.insert (tab : Table Γ w V Z T S σ X E F) (C : Short.Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (edge : Pf Γ (entry E b u) (2^246))
    (parent : Pf Γ (checkAt S σ) 512) (lt : Pf Γ (.mem a σ) 512) (ck : Pf Γ (checkAt i a) 512)
    (y : Pf Γ (Atoms.EqLogic.active w p b X) 512) (go : Pf Γ (point w V Z T X p i b u) (2^246)) :
    Pf Γ (Link w p F i b) (2^248+9000) := by
  obtain ⟨I,H,bi,gr,db⟩ := tab.witnesses
  refine publishIndexTag C bi gr vp parent lt ck y ?_
  intro _ _ f j z c r pr tag o room
  have moved := carry j go
  rw [pointMap] at moved
  exact put (d:=2^248+6200) (carryName db j) (pad room (by decide))
    (pad o (by decide)) (pad tag (by decide)) (pad (carryValid j vp) (by decide))
    (pad (carry j edge) (by decide)) (pad (carry j lt) (by decide))
    (pad (carryCheck j ck) (by decide)) pr (pad moved (by decide))

theorem Table.inspect (tab : Table Γ w V Z T S σ X E F) (C : Short.Rules Γ w)
    (vq : Pf Γ (Force.valid w q) 512) (obs : Pf Γ (Atoms.EqLogic.active w q z F) 512)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ p a i b u, Mark Δ (w.map f) (V.map f) (f Z) (f T) (f X) (f σ) (f E) p a i b u →
      Pf Δ (edge (w.map f) (f q) p) (2^239) →
      Pf Δ (pairAt (w.map f) (f q) i b (f z)) (2^240) → Pf Δ .bot d) :
    Pf Γ .bot (d+1200) := by
  obtain ⟨_,_,_,_,h⟩ := tab.witnesses
  refine pad (h.readActive (q:=.bot) (d:=d+600) obs (of_decide_eq_true rfl) ?_) (by omega)
  intro m Δ f l tag r o stamp _ row
  rw [paramsMap] at row
  refine read (d:=d) row ?_
  intro k Ξ g j z' c p a i b u hit
  unfold fields at hit
  have e := comp l j
  have sub := hit.right.right
  obtain ⟨eq,lo⟩ := unpackLabel (w:=w.map (g ∘ f)) (q:=g (f q)) (C.E.map e)
    sub.left.pf sub.right.left.pf
    (show Pf Ξ (op (g (f z)) (g tag) (g r)) 24 from carry j o) (carry j stamp)
  have pos := sub.right.right
  have M : Mark Ξ (w.map (g ∘ f)) (V.map (g ∘ f)) (g (f Z)) (g (f T)) (g (f X)) (g (f σ)) (g (f E)) p a i b u :=
    ⟨pad pos.left.pf (by decide),pad pos.right.left.pf (by decide),
      pad pos.right.right.left.pf (by decide),pad pos.right.right.right.pf (by decide),
      pad hit.left.left.pf (by decide),pad hit.left.right.pf (by decide)⟩
  have low := pad lo (by decide : 4400 ≤ 2^239)
  have pa := pairBelow (C.O.map e) M.valid (carryValid e vq) low
    (PathName.replace (C.E.map e) eq hit.right.left.pf)
  exact go e p a i b u M low (pad pa (by decide))

open HeadForcing.Normal (noStrays)
open private lower from Hub.CodeSiteBuildRows
local notation "ordinaryRow" => HeadForcing.Normal.row
variable {η : Fin n}

private theorem readMem {σ : Fin 4 → Fin n}
    (h : Pf Γ (tr p w.carrier w.order σ (.mem 0 1)) 0) :
    Pf Γ (memAt w p (σ 0) (σ 1)) 0 := h

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

private theorem coded (tab : Table Γ w V Z T t η Y E F)
    (C : Short.Rules Γ w) (_vp : Pf Γ (Force.valid w p) 512)
    (parent : Pf Γ (checkAt t η) 512) (mem : Pf Γ (memAt w p x F) 0) :
    Pf Γ (tr p w.carrier w.order (Fin.cases x (three F t Y)) (ex (ex ordinaryRow))) (2^248) := by
  let σ : Fin 4 → Fin n := Fin.cases x (three F t Y)
  refine pad (regularEx (P:=ex ordinaryRow) (σ:=σ) (d:=2^247+6200) (e:=2^247+9000)
    C.O (by decide +kernel) ?_) (by decide)
  intro m Δ f j u vu up take
  refine pad (Foundation.witness (k:=2^247+8700) (Foundation.carryMem j mem)
    vu (pad up (by decide)) ?_) (by decide)
  intro l Ξ g k v z vv vu' act eq
  have a := comp j k
  refine pad ((tab.map a).inspect (d:=2^247+7200) (C.map a) vv act ?_) (by decide)
  intro r Λ h l' p d i b u M hp pr
  have all := comp a l'
  have back := comp k l'
  have live := carryValid l' vv
  have range := lower (C.A.map all) M.valid live hp (Decide.childMember (C.A.map all) M.valid M.enabled)
  have eq' := Atoms.EqLogic.carryEq l' eq
  have c := closeRow (C.map all) live (Decide.carryCheck all parent) M.lt M.check
    (pad range (by unfold Force.T; decide)) eq' pr (h (g (f F)))
  refine pad (take back (h v) live (pad (carryEdge l' vu') (by decide)) ?_) (by decide)
  have arg : ((h ∘ g) ∘ f) ∘ σ = Fin.cases (h (g (f x)))
      (three (h (g (f F))) (h (g (f t))) (h (g (f Y)))) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))))
  rw [arg]
  exact c

theorem Table.noStray (tab : Table Γ w V Z T t η Y E F)
    (C : Short.Rules Γ w) (parent : Pf Γ (checkAt t η) 512) (p : Fin n) :
    Pf Γ (tr p w.carrier w.order (three F t Y) noStrays) (2^248+14) := by
  refine introEvery (φ:=.imp (.mem 0 1) (ex (ex ordinaryRow))) (d:=2^248+10) (by decide +kernel) ?_
  intro m Δ f j x
  rw [SetArithmetic.three_map]
  let σ : Fin 4 → Fin m := Fin.cases x (three (f F) (f t) (f Y))
  refine introAt (σ:=σ) (a:=.mem 0 1) (b:=ex (ex ordinaryRow)) (d:=2^248) (f p)
    (by decide +kernel) ?_
  intro b Θ g k v vv _ h
  have a := comp j k
  have mem := readMem (w:=w.map (g ∘ f)) (σ:=g ∘ σ) h
  have arg : g ∘ σ = Fin.cases (g x) (three (g (f F)) (g (f t)) (g (f Y))) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))))
  rw [arg]
  exact coded (x:=g x) (tab.map a) (C.map a) (pad vv (by decide))
    (Decide.carryCheck a parent) mem

open Atoms.EqLogic (carryEq)
local notation "J₀" => (2^248+30000)

/-- A decoded row remembers the condition that originally registered
the mark. It can therefore be compared with another row later. -/
structure Observed (Γ : List (HF.Formula n)) (w V : Site n) (Z T X σ E r x y : Fin n)
    (d : Nat) : Prop where
  row : ∃ p a i b u, Mark Γ w V Z T X σ E p a i b u ∧ Pf Γ (edge w r p) (2^243) ∧
    Pf Γ (eqAt w r i x) d ∧ Pf Γ (eqAt w r b y) d

theorem Table.observe (tab : Table Γ w V Z T S σ X E F) (C : Short.Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (src : Pf Γ (Link w p F x y) (2^241))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ r, Pf Δ (Force.valid (w.map f) r) 512 →
        Pf Δ (edge (w.map f) r (f p)) (2^239) →
        Observed Δ (w.map f) (V.map f) (f Z) (f T) (f X) (f σ) (f E) r (f x) (f y) J₀ → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^247)+2500) := by
  refine pad (Short.openLink (e:=max d (2^247)+2200) C vp src ?_) (by omega)
  intro m Δ f k v z vv vp' act pair
  refine pad ((tab.map k).inspect (d:=max d (2^247)+750) (C.map k) vv act ?_) (by omega)
  intro l Ξ g j s a i b u h vs o
  have kj := comp k j
  have obs := carry j pair
  rw [Short.Inject.pairRename] at obs
  have vv₁ := carryValid j vv
  refine pad (Short.Inject.inject (e:=d) (C.A.map kj) (C.O.map kj) vv₁ o obs ?_) (by omega)
  intro m' Θ v' e r vr rv eqI eqB
  have all := comp kj e
  have M := h.map e
  have O := C.O.map all
  have vv₂ := carryValid e vv₁
  have rs := chainJoin O M.valid vv₂ vr rv (carryEdge e vs)
  have rp := chainJoin O (carryValid all vp) vv₂ vr rv (carryEdge (comp j e) vp')
  exact go all r vr (pad rp (by decide)) ⟨_,_,_,_,_,M,pad rs (by decide),eqI,eqB⟩

theorem Observed.map (h : Observed Γ w V Z T X σ E q x y d) (k : Force.extend f Γ Δ) :
    Observed Δ (w.map f) (V.map f) (f Z) (f T) (f X) (f σ) (f E) (f q) (f x) (f y) d := by
  obtain ⟨p,a,i,b,u,M,pr,v,t⟩ := h.row
  exact ⟨f p,f a,f i,f b,f u,M.map k,carryEdge k pr,carryEq k v,carryEq k t⟩

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration.Readback
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryMarkRows

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryMarkDense
section




/-! # Each earlier index can be marked below any starting head -/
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
open Power.Recode.Common.MixedHistory (replace)
open private Exclusion.cut from Hub.CodeInitialExclusionTablesScope
variable {κ h h₀ o k J : Fin n}

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

theorem activeSize (w : Site n) (p b X : Fin n) :
    depth (Atoms.EqLogic.active w p b X) ≤ 200 :=
  (Atoms.EqLogic.activeDepth ..).trans (by decide)

theorem linkSize (w : Site n) (p T i u : Fin n) :
    depth (Link w p T i u) ≤ 240 :=
  (Source.Forcing.Realize.Critical.forceDepth (entry (0:Fin 3) 1 2)
    p w.carrier w.order (three T i u)).trans (by decide +kernel)

theorem recast (C : Short.Rules Γ V) (vo : Pf Γ (Force.valid V o) 512)
    (cj : Pf Γ (checkAt J j) 512) (ci : Pf Γ (checkAt i j) 512)
    (a : Pf Γ (Link V o T J u) 512) : Pf Γ (Link V o T i u) (2^247) := by
  have gt := C.uniq (Force.sameContext Γ) j J i cj ci
  have eq := Decide.toForced C.E C.A vo (pad gt (by decide))
  let A := eqAt V o J i
  have R := C.A.map (Force.addContext Γ A)
  have same : Pf (A::Γ) (eqAt V o J i) (2^245) := get List.mem_cons_self
  have refl := pad (ap (C.A.here.refl o u) vo) (show _ ≤ 2^245 by decide)
  exact pad ((Power.Recode.Common.MixedHistory.replace R (Order.extra A vo)
    same (Order.extra A refl) (Order.extra A a)).inlineProof eq) (by decide)

theorem moveActive (O : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (vh : Pf Γ (Force.valid w h) 512) (hp : Pf Γ (edge w h p) (2^246))
    (a : Pf Γ (Atoms.EqLogic.active w p b X) 512) :
    Pf Γ (Atoms.EqLogic.active w h b X) (2^246+2^240) := by
  let A := edge w h p
  have live := Force.active_down (x:=b) (y:=X) (O.map (Force.addContext Γ A))
    (Order.extra A vp) (Order.extra A vh) (get List.mem_cons_self) (Order.extra A a)
  exact pad (live.inlineProof hp) (by decide)

theorem Table.publish (tab : Table Γ w V Z T S σ X E F) (C : Short.Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (g : Pf Γ (entry E b u) 2048)
    (par : Pf Γ (checkAt S σ) 512) (lt : Pf Γ (.mem j σ) 24) (ci : Pf Γ (checkAt i j) 512)
    (ac : Pf Γ (Atoms.EqLogic.active w p b X) (2^247))
    (yes : Pf Γ (promised V Z T p i u) (2^247)) :
    Pf Γ (Link w p F i b) (2^248+9100) := by
  let A := Atoms.EqLogic.active w p b X
  let B := promised V Z T p i u
  have z : Force.extend id Γ (B::A::Γ) := Atoms.EqLogic.keep fun _ t => .tail _ (.tail _ t)
  have a : Pf (B::A::Γ) A 512 := get (.tail _ List.mem_cons_self)
  have y : Pf (B::A::Γ) B 512 := get List.mem_cons_self
  have sp : depth (point w V Z T X p i b u) ≤ 430 := by
    rw [point,depth_and]
    have r := activeSize w p b X
    have t := promisedSize V Z T p i u
    omega
  have mark := (done a).leftRight (done y) sp
  have posted := (tab.map z).insert (C.map z) (carryValid z vp) (pad (carry z g) (by decide))
    (carryCheck z par) (pad (carry z lt) (by decide)) (carryCheck z ci) a (pad mark (by decide))
  apply (ac.cut ((Order.extra A yes).cut posted)).enlarge _ (by decide)
  have l := linkSize (w.map id) (id p) (id F) (id i) b
  have m := activeSize w p b X
  have h := promisedSize V Z T p i u
  simp only [price,depth,K]
  omega

def Dense (Γ : List (HF.Formula n)) (w V : Site n) (Z T h₀ σ X E F : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ j i h, Pf Δ (.mem j (f σ)) 24 → Pf Δ (checkAt i j) 24 →
      Pf Δ (Force.valid (w.map f) h) 512 → Pf Δ (edge (w.map f) h (f h₀)) (2^245) →
    ∀ {d : Nat}, (∀ {l} {Ξ : List (HF.Formula l)} {g : Fin m → Fin l}, Force.extend g Δ Ξ →
      ∀ p b u, Pf Ξ (Force.valid (w.map (g ∘ f)) p) 512 →
        Pf Ξ (edge (w.map (g ∘ f)) p (g h)) (2^245) →
        Pf Ξ (entry (g (f E)) b u) 2048 →
        Pf Ξ (memAt (w.map (g ∘ f)) p b (g (f X))) (2^247) →
        Pf Ξ (Link (w.map (g ∘ f)) p (g (f F)) (g i) b) (2^248+9100) →
        Pf Ξ (promised (V.map (g ∘ f)) (g (f Z)) (g (f T)) p (g i) u) 512 →
        Pf Ξ .bot d) → Pf Δ .bot (max d (2^249)+2^246)

theorem Dense.map (a : Dense Γ w V Z T h₀ σ X E F) (k : Force.extend f Γ Δ) :
    Dense Δ (w.map f) (V.map f) (f Z) (f T) (f h₀) (f σ) (f X) (f E) (f F) :=
  fun j => a (comp k j)

theorem Base.below (s : Base Γ w V κ Z h₀) (vo : Pf Γ (Force.valid V o) 512)
    (cov : Covers Γ V Z k o)
    (va : Pf Γ (Force.valid w a) 512) (oa : Pf Γ (edge V o a) (2^239))
    (vr : Pf Γ (Force.valid V r) 512) (rz : Pf Γ (edge V r Z) (2^245))
    (rk : Pf Γ (edge V r k) (2^245)) (vp : Pf Γ (Force.valid w p) 512)
    (c : Pf Γ (cutF r κ p) 512) : Pf Γ (edge w p a) (2^247+2^246) := by
  have ro := Covers' cov vr rz rk
  have ra := ap (ap (ap (ap (ap (s.later.O.trans a o r) (s.ramps.up va)) vo) vr) ro) oa
  let P := edge V r a
  have j := Force.addContext Γ P
  have e := s.projects j r a p (carryValid j vr) (carryValid j va) (carryValid j vp)
    (shiftCut j c) (get List.mem_cons_self)
  exact pad (e.inlineProof ra) (by decide)

private theorem presentMarked (s : Base Γ w V κ Z h₀) (tab : Table Γ w V Z T S σ X E F)
    (par : Pf Γ (checkAt S σ) 512) (lt : Pf Γ (.mem j σ) 24)
    (ci : Pf Γ (checkAt i j) 512) (cj : Pf Γ (checkAt J j) 512)
    (vo : Pf Γ (Force.valid V o) 512) (vk : Pf Γ (Force.valid w k) 512)
    (cov : Covers Γ V Z k o) (held : Pf Γ (Link V o T J u) 512)
    (vp : Pf Γ (Force.valid w p) 512) (pk : Pf Γ (edge w p k) (2^245))
    (vh : Pf Γ (Force.valid w h) 512) (kh : Pf Γ (edge w k h) (2^245))
    (va : Pf Γ (Force.valid w a) 512) (pa : Pf Γ (edge w p a) (2^247+2^246))
    (ac : Pf Γ (Atoms.EqLogic.active w a b X) 512) (g : Pf Γ (entry E b u) 2048)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
        Pf Δ (edge (w.map f) (f p) (f h)) (2^245) →
        Pf Δ (memAt (w.map f) (f p) (f b) (f X)) (2^247) →
        Pf Δ (Link (w.map f) (f p) (f F) (f i) (f b)) (2^248+9100) →
        Pf Δ (promised (V.map f) (f Z) (f T) (f p) (f i) (f u)) 512 →
        Pf Δ .bot d) : Pf Γ .bot (max d (2^249)+128) := by
  have ph := chainJoin s.early.O vh vk vp pk kh
  have indexed := recast s.later vo cj ci held
  let A := edge w p a
  let B := Link V o T i u
  let D := edge w p h
  let P := promised V Z T p i u
  have j : Force.extend id Γ (D :: B :: A :: Γ) :=
    Atoms.EqLogic.keep fun _ t => .tail _ (.tail _ (.tail _ t))
  have sj := s.map j
  have vp' := carryValid j vp
  have low : Pf (D :: B :: A :: Γ) A (2^246) := get (.tail _ (.tail _ List.mem_cons_self))
  have here := moveActive sj.early.O (carryValid j va) vp' low (carryActive j ac)
  have yes := sj.promise (Covers.map cov j) (carryValid j vo) (carryValid j vk)
    vp' (carryEdge j pk) (i:=i) (get (.tail _ List.mem_cons_self))
  have out := (tab.map j).publish sj.early vp' (carry j g) (carryCheck j par)
    (carry j lt) (carryCheck j ci) (pad here (by decide)) yes
  have mem := Decide.childMember sj.early.A vp' here
  have ok := go (comp j (Force.addContext _ P)) (get (.tail _ List.mem_cons_self))
    (pad (Order.extra P mem) (by unfold Force.T; decide)) (Order.extra P out)
    (get List.mem_cons_self)
  refine pad (Exclusion.cut pa (by exact (Atoms.EqLogic.edgeDepth ..).le.trans (by decide))
    (Exclusion.cut (Order.extra A indexed) ((linkSize ..).trans (by decide))
      (Exclusion.cut (Order.extra B (Order.extra A ph)) ?_
        (Exclusion.cut yes ((promisedSize ..).trans (by decide)) ok)))) (by omega)
  exact (Atoms.EqLogic.edgeDepth ..).le.trans (by decide)

theorem Table.dense (tab : Table Γ w V Z T S σ X E F) (s : Base Γ w V κ Z h₀)
    (par : Pf Γ (checkAt S σ) 512) (old : Old.Name Γ w X E Y)
    (m : Marks Γ w V Z h₀ σ Y T) : Dense Γ w V Z T h₀ σ X E F := by
  intro n₁ Δ f j a i h lt ci vh low d go
  let D := max d (2^249)
  refine pad (m (d:=D+3*2^243) j a h lt vh low ?_) (by unfold D; omega)
  intro n₂ Ξ g l k o J u vk kh vo cj obs link cov
  have jl := comp j l
  have R := s.map jl
  refine pad ((old.map jl).inspect (d:=D+2*2^243+5000) R.later obs ?_) (by unfold D; omega)
  intro n₃ Λ z t r b vr or' live image
  have path := comp jl t
  have L := s.map path
  have vh₁ := carryValid (comp l t) vh
  have vk₁ := carryValid t vk
  have kh₁ := carryEdge t kh
  have kh₀ := chainJoin L.early.O L.low vh₁ vk₁ kh₁ (carryEdge (comp l t) low)
  let A := edge (w.map (z ∘ (g ∘ f))) (z k) (z (g (f h₀)))
  have w₁ := Force.addContext Λ A
  have L₁ := L.map w₁
  refine pad (Exclusion.cut kh₀ ((Atoms.EqLogic.edgeDepth ..).le.trans (by decide))
    (L₁.ramps.lift (d:=D+2^243+1000) L₁.live L₁.low L₁.cut (Order.extra A vk₁)
      (get List.mem_cons_self) ?_)) (by unfold D; omega)
  intro n₄ Θ c y r' vr' rz rk
  have t₁ := comp w₁ y
  have t₂ := comp t t₁
  have L₂ := s.map (comp jl t₂)
  have vk₂ := carryValid t₂ vk
  refine pad (L₂.ramps.project (d:=D+128) vr' vk₂ rk ?_) (by unfold D; omega)
  intro n₅ Λ₀ b' x p vp cut pk
  have t₃ := comp t₁ x
  have t₄ := comp t t₃
  have back := comp l t₄
  have all := comp j back
  have L₃ := s.map all
  have vo' := carryValid t₄ vo
  have va' := carryValid t₃ vr
  have rE := carryEdge t₃ or'
  have vr₁ := carryValid x vr'
  have rz₁ := carryEdge x rz
  have rk₁ := carryEdge x rk
  have pa := L₃.below vo' (Covers.map cov t₄) va' rE vr₁ rz₁ rk₁ vp cut
  have name : Pf Λ₀ (entry (b' (c (z (g (f E))))) (b' (c b)) (b' (c (z u)))) 2048 :=
    carry t₃ image
  have par₁ := carryCheck all par
  have lt₁ := carry back lt
  have ci₁ := carryCheck back ci
  have cj₁ := carryCheck t₄ cj
  have vk₁' := carryValid t₄ vk
  have yes₁ := Short.carryLink t₄ link
  have vh₂ := carryValid back vh
  have kh₂ := carryEdge t₄ kh
  have ac := carryActive t₃ live
  refine presentMarked (d:=d) (i:=b' (c (z (g i)))) (j:=b' (c (z (g a)))) L₃
    (tab.map all) par₁ lt₁ (pad ci₁ (by decide)) cj₁ vo' vk₁'
    (Covers.map cov t₄) yes₁ vp pk vh₂ kh₂ va' pa ac name ?_
  intro m' Υ f' e ph mem row promise
  exact go (comp back e) (f' p) (f' (b' (c b))) (f' (b' (c (z u))))
    (carryValid e vp) ph (carry e name) mem row promise

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration.Readback
end

/-! # Totality of the marked table on the earlier order -/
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

open private lower from Hub.CodeSiteBuildRows
open private PathName.offered from Hub.CodeInitialExclusionPathMember
open private Exclusion.cut from Hub.CodeInitialExclusionTablesScope
variable {η : Fin n}
local notation "cost" => (2^249+2^246)

private theorem extract {σ : Fin 4 → Fin n}
    (h : Pf Γ (tr p w.carrier w.order σ (.mem 0 2)) 0) :
    Pf Γ (memAt w p (σ 0) (σ 2)) 0 := h

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

theorem answerAt (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (mem : Pf Γ (memAt w p b Y) (2^247)) (l : Pf Γ (Link w p F i b) (2^248+9100))
    (eq : Pf Γ (eqAt w p x i) (2^246)) (t : Fin n) :
    Pf Γ (found w p F t Y x) (2^248+2^247) := by
  let σ : Fin 4 → Fin n := Fin.cases i (three F t Y)
  let ρ : Fin 5 → Fin n := Fin.cases b σ
  let P := eqAt w p x i
  have a := PathName.offered (σ:=ρ) C vp mem (pad l (by decide))
  have y := forceEx (φ:=foundF) (σ:=σ) (i:=b) C.O vp .arrow (by decide +kernel) a
  have R : Short.Rules (P::Γ) w := C.map (Force.addContext Γ P)
  have ans := transportFound (i:=i) (x:=x) (T:=F) (t:=t) (Y:=Y) R.A
    (Order.extra P vp) (get List.mem_cons_self) (Order.extra P y)
  exact pad (ans.inlineProof eq) (by decide +kernel)

theorem answer (C : Short.Rules Γ w)
    (vq : Pf Γ (Force.valid w q) 512) (vp : Pf Γ (Force.valid w p) 512)
    (pq : Pf Γ (edge w p q) 0)
    (parent : Pf Γ (checkAt t η) 512) (mem : Pf Γ (memAt w p x t) 0)
    (cov : Dense Γ w V Z T q η Y E F) :
    Pf Γ (found w p F t Y x) (cost+7000) := by
  let σ : Fin 4 → Fin n := Fin.cases x (three F t Y)
  refine pad (regularEx (P:=foundF) (σ:=σ) (d:=2^248+2^247+5600) (e:=cost+6400)
    C.O (by decide +kernel) ?_) (by decide)
  intro m Δ f j u vu up take
  have old := lower (C.A.map j) (carryValid j vp) vu up (Foundation.carryMem j mem)
  refine pad (HeadForcing.Normal.readMember (e:=cost+5700)
    (C.E.map j) (C.O.map j) vu (Decide.carryCheck j parent) old ?_) (by decide)
  intro l Ξ g k v a i vv vu' lt ck eq
  have all := comp j k
  have o := C.O.map all
  have vp₁ := carryValid all vp
  have vq₁ := carryValid all vq
  have lu := carryValid k vu
  have toP := carryEdge k up
  have v₁ := chainJoin o vp₁ lu vv vu' toP
  have vq' := chainJoin o vq₁ vp₁ vv v₁ (carryEdge all pq)
  refine pad (cov (d:=2^248+2^247+5700) all a i v lt ck vv (pad vq' (by decide)) ?_) (by decide)
  intro o Θ h l r b _ vr rv _ hb hit _
  have full := comp all l
  have kv := comp k l
  have vv' := carryValid l vv
  have vu₃ := carryValid kv vu
  have vu₄ := carryEdge l vu'
  have ru := chainJoin (C.O.map full) vu₃ vv' vr rv vu₄
  have oldEq := Atoms.EqLogic.carryEq l eq
  have eq' := (C.A.map full).lowerEq vv' vr rv oldEq
  have y := answerAt (i:=h i) (x:=h (g (f x))) (C.map full) vr hb hit (pad eq' (by unfold Force.T; decide)) (h (g (f t)))
  let P := edge (w.map (h ∘ (g ∘ f))) r (h (g u))
  have step := Force.addContext Θ P
  refine pad (Exclusion.cut ru ((Atoms.EqLogic.edgeDepth ..).le.trans (by decide))
    (take (comp kv step) r (Order.extra P vr) (get List.mem_cons_self) ?_)) (by decide)
  unfold σ
  rw [vectorMap]
  exact pad (Order.extra P y) (by decide)

open HeadForcing.Normal (noStrays)

theorem supplies
    (C : Short.Rules Γ w) (vq : Pf Γ (Force.valid w q) 512)
    (parent : Pf Γ (checkAt t η) 512) (cov : Dense Γ w V Z T q η Y E F) :
    Pf Γ (tr q w.carrier w.order (three F t Y) supply) (cost+7014) := by
  refine introEvery (φ:=.imp (.mem 0 2) (ex foundF)) (d:=cost+7010) (by decide +kernel) ?_
  intro m Δ f j x
  rw [SetArithmetic.three_map]
  let σ : Fin 4 → Fin m := Fin.cases x (three (f F) (f t) (f Y))
  refine introAt (σ:=σ) (a:=.mem 0 2) (b:=ex foundF) (d:=cost+7000) (f q)
    (by decide +kernel) ?_
  intro b Θ g k v vv vq' h
  have a := comp j k
  have mem := extract (w:=w.map (g ∘ f)) (σ:=g ∘ σ) h
  unfold σ
  rw [vectorMap]
  have par' := Decide.carryCheck a parent
  exact Readback.answer (V:=V.map (g ∘ f)) (x:=g x) (C.map a) (carryValid a vq) (pad vv (by decide))
    vq' par' mem (Dense.map cov a)

/-- A functional marked table with dense decisions is a history. -/
theorem Table.history (tab : Table Γ w V Z T t η Y E F)
    (C : Short.Rules Γ w) (vq : Pf Γ (Force.valid w q) 512)
    (parent : Pf Γ (checkAt t η) 512) (cov : Dense Γ w V Z T q η Y E F)
    (fn : Pf Γ (tr q w.carrier w.order (three F t Y) (functional 0)) (2^248+2^247)) :
    Pf Γ (History w q t Y F) (cost+10214) := by
  have rest := forceBoth (P:=supply) (S:=noStrays) C.A C.O vq
    (.inl (.every .arrow)) (.every .arrow) (by decide +kernel)
    (supplies C vq parent cov) (tab.noStray C parent q)
  exact forceBoth (P:=functional 0) (S:=andF supply noStrays)
    C.A C.O vq (.inl (.every (.every (.every .arrow)))) .arrow (by decide +kernel) fn rest

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration.Readback
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryMarkDense
