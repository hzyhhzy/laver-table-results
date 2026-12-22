import Hub.CodeSiteRankPowerFilter
import Hub.CodeSiteRankUnionProjectionRow
import Hub.CodeGroundReflection
import Hub.CodeJointMember

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPowerEntry
section



/-! # Reading the coverage property of an observed child

First identify the child of the activated entry with the child named
by Separation. Transport the entire coverage property along that
ground equality, before specializing to a further active entry. -/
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
open CodeInduction.ForcedFinish
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {W κ L b M U x y c p : Fin n} {q : HF.Formula n}
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open Atoms.EqLogic (activeDepth)
variable {α : Fin 19 → Fin n} {s r t z u v a j : Fin n}

open Force (tr valid edge carryValid carryEdge carryTr N)
open Atoms.EqLogic (eqAt memAt active carryEq)
open Foundation (carryMem)
namespace Power
variable {b : Fin n}

open SetArithmetic (three)
open Order.Compose (sub iffF)
open private Family.readTag from Hub.CodeFamilyCleanValue
variable {J : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

private theorem moveCover (E : Order.EqEnv Γ)
    (h : Pf Γ (.eq x y) 600) (c : Pf Γ (coverAt w x u) 48) :
    Pf Γ (coverAt w y u) 2000 := by
  let P := coverAt (w.map Fin.succ) 0 u.succ
  let ρ : Fin (n+1) → Fin n := Fin.cases x id
  let σ : Fin (n+1) → Fin n := Fin.cases y id
  have sz : depth P ≤ 90 := coverSize ..
  have a : ∀ i, Pf Γ (.eq (ρ i) (σ i)) 600 :=
    Fin.cases h fun j => pad (E.refl j) (by decide)
  have r : Pf Γ ((coverAt w x u).imp (coverAt w y u)) (600+69+12*depth P) :=
    E.substitute P (sz.trans (by decide)) ρ σ a
  exact pad (ap r c) (by omega)

private theorem opening {P : HF.Formula (n+1)} (_ : Hit Γ (ex P) d) :
    Force.extend Fin.succ Γ (P :: Γ.map (rename Fin.succ)) := Order.added P Γ

private theorem entryCover (E : Order.EqEnv Γ)
    (o : Pf Γ (op y c r) 24) (g : Hit Γ (test w u r) 51) :
    Pf Γ (coverAt w y u) 2096 := by
  unfold test at g
  have b := g.opened.left
  unfold Graph.tag at b
  have i := comp (opening g) (opening b)
  have o' := carry i o
  rw [Graph.orderedEq] at o'
  have a := (Union.Read.matchRow (E.map i) b.opened.right.pf o').1
  have d := carry (opening b) g.opened.right.right.pf
  rw [coverMap] at d
  have m := moveCover (E.map i) a d
  have q := b.elim (e:=2000) (p:=coverAt (w.map Fin.succ) y.succ u.succ)
    (done m) ((coverSize ..).trans (by decide))
  exact g.elim (e:=2048) (done q) ((coverSize ..).trans (by decide))

theorem Filtered.use (h : Filtered Γ w u J z) (E : Order.EqEnv Γ)
    (a : Pf Γ (Atoms.EqLogic.active w t y z) 512) :
    Pf Γ (coverAt w y u) 2192 := by
  refine h.table.readActive (d:=2096) a ((coverSize ..).trans (by decide)) ?_
  intro m Δ f i c r o _ _ ok
  rw [coverMap]
  simp only [BoundedName.Test.atRow,plan,filterTest,testMap] at ok
  exact entryCover (w:=w.map f) (u:=f u) (E.map i) o ok

theorem Filtered.compress (h : Filtered Γ w u J z) (E : Order.EqEnv Γ) :
    Union.Compress Γ w z u := by
  intro m Δ f i t y a vt p q
  have b := Hit.mk ((h.map i).use (E.map i) p) ((coverSize ..).trans (by decide))
  unfold coverAt at b
  have c : Hit Δ ((Force.valid (w.map f) t).imp
      ((Atoms.EqLogic.active (w.map f) t a y).imp (Atoms.EqLogic.active (w.map f) t a (f u)))) 2196 :=
    (b.atSlot t).atSlot a
  exact pad ((c.ap vt).ap q).pf (by decide)

end Power
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPowerEntry

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPowerActivate
section


/-! # Every live covered name in the stage contributes its empty tags

Both the stage and the power name are fixed. A candidate may arrive
after arbitrary further extensions of the ground context. -/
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
open CodeInduction.ForcedFinish
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {W κ L b M U x y c p : Fin n} {q : HF.Formula n}
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open Atoms.EqLogic (activeDepth)
variable {α : Fin 19 → Fin n} {s r t z u v a j : Fin n}

open Force (tr valid edge carryValid carryEdge carryTr N)
open Atoms.EqLogic (eqAt memAt active carryEq)
open Foundation (carryMem)
namespace Power
variable {b : Fin n}

open SetArithmetic (three)
open Order.Compose (sub iffF)
open private Family.readTag from Hub.CodeFamilyCleanValue
variable {J : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

variable {θ : Fin n}
open private Graph.activate from Hub.CodeFamilyCheckFirst

theorem Filtered.put (h : Filtered Γ w u J z)
    (l : Pf Γ (.mem r J) d) (tag : Pf Γ (Graph.tag b r) d) (live : Pf Γ (named w b) d)
    (c : Pf Γ (coverAt w b u) d) : Pf Γ (.mem r z) (d+128) := by
  have p : Goal Γ (test w u r) (d+60) := by
    unfold test
    refine Goal.witness (d:=d+48) b ?_
    simp only [Line.rename_and,Graph.tagMap,coverMap]
    exact ((done tag).leftRight ((done live).leftRight (done c))).raise (by omega)
  have g : Pf Γ (plan.atRow (powerSlots w u) r) (d+60) := by
    simp only [BoundedName.Test.atRow,plan,filterTest,testMap]
    exact p ((testSize ..).trans (by decide))
  exact pad (h.table.put l g) (by omega)

theorem Filtered.contributes (h : Filtered Γ w u J z) (F : CheckRank.Frame Γ θ J)
    (l : Pf Γ (.mem b J) (2^244)) (live : Pf Γ (named w b) (2^244))
    (c : Pf Γ (coverAt w b u) (2^244)) : Pf Γ (Graph.contributes b z) (2^244+1414) := by
  let P := Graph.tag b.succ 0
  have i := Order.added P Γ
  have t : Pf (P :: Γ.map (rename Fin.succ)) P (2^244) := get List.mem_cons_self
  have a := F.map i
  have low := CheckRank.tagIn (d:=2^244) a.ground (pad a.reg (by decide))
    (pad a.lev (by decide)) (carry i l) t
  have k := (h.map i).put (d:=2^244+1280) (b:=b.succ) (r:=0) low
    (pad t (by decide)) (pad (carry i live) (by decide)) (pad (carry i c) (by decide))
  exact (done k).imp.all (of_decide_eq_true rfl)

theorem Filtered.activate (h : Filtered Γ w u J z) (F : CheckRank.Frame Γ θ J)
    (pair : Order.pairLaw n ∈ Γ) (zero : Pf Γ (ex (empty 0)) 512)
    (l : Pf Γ (.mem b J) (2^244)) (live : Pf Γ (named w b) (2^244))
    (c : Pf Γ (coverAt w b u) (2^244)) (t : Fin n) :
    Pf Γ (Atoms.EqLogic.active w t b z) (2^246) := by
  let C := Graph.contributes b z
  have E := F.ground.equality.push C
  have k := Graph.activate (u:=b) (y:=b) (z:=z) w t E (.tail _ pair)
    (Order.extra _ zero) (pad (E.refl b) (by decide)) (get List.mem_cons_self)
  exact pad (k.inlineProof (h.contributes F l live c)) (by decide)

end Power
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPowerActivate

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionIntro
section


/-! # Union at the listed universe

Under the hypothesis x ∈ U at p, suppose t ≤ p forces a denial of
every proposed union. Open that membership at t. This provides a
single q ≤ t and a low name a equal to x at q. Construct the union
name Z for a, retaining the equation with x. The denial is still
universal in Z, so it applies to the new name and yields a contradiction
at q, with both the guard and the defining law established there.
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
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open Atoms.EqLogic (memAt eqAt)
open Force (carryValid carryEdge tr)
open Foundation (carryMem)
open Prepared.Tag (closedAt)
variable {α : Fin 19 → Fin n} {s r t z : Fin n}

open private atomicAt targetMap from Hub.CodeSiteBuildRows
open private basis from Hub.CodeSiteBuildRows

namespace Union

private theorem botAt {l : Nat} (w : Site n) (p : Fin n) (σ : Fin l → Fin n) :
    tr w p σ .bot = .bot := rfl

attribute [local irreducible] tr memAt eqAt

private theorem useUnion {e j : Nat} {q : Fin n}
    (A : Foundation.Data Γ w)
    (no : Pf Γ (tr w p (two x U) (.all (.imp (.mem 0 2) (.imp claim .bot)))) 512)
    (v : Pf Γ (Force.valid w q) 512) (link : Pf Γ (Force.edge w q p) h)
    (name : Pf Γ (named w z) d) (mem : Pf Γ (memAt w q z U) e)
    (law : Pf Γ (tr w q (Fin.cases z (two x U)) claim) j) :
    Pf Γ .bot (max (max d e) (max (max h j) T) + 16) := by
  let r := max (max d e) (max (max h j) T)
  have lo : 512 ≤ r := by unfold r T; omega
  have all := Force.allE (of_decide_eq_true rfl) no name
  have m : Pf Γ (tr w q (Fin.cases z (two x U)) (.mem 0 2)) r := by
    rw [atomicAt]
    exact pad mem (by unfold r; omega)
  have test := Force.mp (of_decide_eq_true rfl) all (pad v lo)
    (pad link (by unfold r; omega)) m
  have self := Force.self A.order (pad v (by decide))
  have done := Force.mp (of_decide_eq_true rfl) test
    (pad v (by omega : 512 ≤ r + 1)) (pad self (by unfold r; omega))
    (pad law (by unfold r; omega))
  rw [botAt] at done
  exact pad done (by unfold r; omega)

private theorem unionBody (req : Produce Ω)
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    (u : Universe Γ α U W M)
    (hx : Pf Γ (memAt (targetSite α) p x U) 512) :
    Pf Γ (tr (targetSite α) p (two x U) (Core.inside 1 claim))
      (2^249+2^248+200) := by
  unfold Core.inside
  refine pad (Decide.belowI (d:=2^249+2^248+160) (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f i t vt tp no
  rw [botAt]
  rw [targetMap,SetArithmetic.two_map] at no
  refine pad (Foundation.witness (k:=2^249+2^248) (carryMem i hx) vt tp ?_) (by decide)
  intro l Λ g j q a vq qt active eq
  rw [targetMap,targetMap] at vq qt active eq
  have e' := comp (comp e i) j
  have u' := (u.map i).map j
  refine req e' u' q (g (f x)) a vq eq (u'.read active) ?_
  intro b Θ h k z low law
  have D := basis (comp e' k)
  have r := Force.carryTr (comp j k) no
  rw [targetMap,SetArithmetic.two_map] at r
  have v := carryValid k vq
  have w := carryEdge k qt
  rw [targetMap] at v w
  have mem := (u'.map k).force (comp e' k) low v
  exact pad (useUnion D r v w low.live mem law) (by decide)

private theorem unionAssignment (U : Fin 1 → Fin n) (x : Fin n) (g : Fin n → Fin m) :
    g ∘ Fin.cases x U = two (g x) (g (U 0)) :=
  funext (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))

theorem unionOf (req : Produce Ω) : Short Ω (closedAt (PureZFCore.sentence .union)) := by
  intro n Γ α e U W M u
  rw [←Common.unionAt]
  change Pf Γ (tr (targetSite α) (α 13) (fun _ => U)
    (.all (.imp (.mem 0 1) (Core.inside 1 claim)))) (2^250)
  refine pad (Decide.forallI (d:=2^249+2^248+210) (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f i x _
  refine Decide.belowI (d:=2^249+2^248+200) (of_decide_eq_true rfl) ?_
  intro l Λ g j p _ _ hx
  rw [atomicAt,targetMap,targetMap] at hx
  rw [targetMap,targetMap,unionAssignment]
  exact unionBody (x:=g x) req (comp (comp e i) j) ((u.map i).map j) hx

end Union

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionIntro

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPowerLaw
section



/-! # One equivalence for all ambient names -/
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
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open Atoms.EqLogic (memAt active)
variable {α : Fin 19 → Fin n} {s r t z u v a j : Fin n}

open Force (tr valid edge carryValid carryEdge carryTr N)
open Atoms.EqLogic (eqAt memAt active carryEq)
open Foundation (carryMem)
open private Line.powersF from Hub.ClassCost
open private basis lower from Hub.CodeSiteBuildRows
open private atomicAt targetMap from Hub.CodeSiteBuildRows
namespace Power
variable {b : Fin n}

open private Force.trRename from Hub.CodeSiteTagRank

def claim : HF.Formula 3 :=
  .all (Superhuge.both (.mem 0 1) (Superhuge.subset 0 2))

private theorem subAt (w : Site n) (p : Fin n) (σ : Fin 4 → Fin n) :
    tr w p σ (Superhuge.subset 0 2) = tr w p (two (σ 0) (σ 2)) query := by
  change tr w p σ (rename (two 0 2) query) = _
  rw [Force.trRename,SetArithmetic.two_map]

attribute [local irreducible] tr memAt eqAt

private theorem atName (σ : Fin 4 → Fin n) (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (rows : Rows Γ w u (σ 1)) (vp : Pf Γ (Force.valid w p) 512)
    (xu : Pf Γ (eqAt w p (σ 2) u) 512) (live : Pf Γ (named w (σ 0)) 512) :
    Pf Γ (tr w p σ (Superhuge.both (.mem 0 1) (Superhuge.subset 0 2)))
      (2^249+2^248+10000) := by
  unfold Superhuge.both
  refine pad (Decide.both (d:=2^249+2^248+26) A.order vp (by decide) (by decide) ?_ ?_) (by decide)
  · refine pad (belowI (d:=2^248) (by decide) ?_) (by decide)
    intro m Δ f i t vt tp yz
    rw [atomicAt] at yz
    rw [subAt]
    have r := (A.map i).lowerEq (carryValid i vp) vt tp (carryEq i (A.symmetry vp xu))
    exact forward (A.map i) (O.map i) (rows.map i) vt (pad r (by decide)) yz
  · refine belowI (d:=2^249+2^248+16) (by decide) ?_
    intro m Δ f i t vt tp h
    rw [subAt] at h
    rw [atomicAt]
    have r := (A.map i).lowerEq (carryValid i vp) vt tp (carryEq i xu)
    exact backward (A.map i) (rows.map i) vt (carry i live) (pad r (by decide)) h

theorem law (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (rows : Rows Γ w u z) (vp : Pf Γ (Force.valid w p) 512)
    (xu : Pf Γ (eqAt w p x u) 512) (U : Fin n) :
    Pf Γ (tr w p (Fin.cases z (two x U)) claim) (2^249+2^248+10006) := by
  unfold claim
  refine Decide.forallI (d:=2^249+2^248+10000) (by decide) ?_
  intro m Δ f i y live
  exact atName _ (A.map i) (O.map i) (rows.map i) (carryValid i vp) (carryEq i xu) live



private def body : HF.Formula 3 := andF (.mem 0 2) claim

private theorem powerBody (req : Produce Ω)
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    (u : Universe Γ α U W M)
    (hx : Pf Γ (memAt (targetSite α) p x U) 512) :
    Pf Γ (tr (targetSite α) p (two x U) (ex body)) (2^250+2^249+170) := by
  unfold ex
  refine Decide.belowI (d:=2^250+2^249+160) (by decide) ?_
  intro m Δ f i t vt tp no
  rw [Union.botAt]
  rw [targetMap,SetArithmetic.two_map] at no
  refine Foundation.witness (k:=2^250+2^249) (carryMem i hx) vt tp ?_
  intro l Λ g j q a vq qt active eq
  rw [targetMap,targetMap] at vq qt active eq
  have e' := comp (comp e i) j
  have u' := (u.map i).map j
  refine req e' u' a (u'.read active) ?_
  intro b Θ h k z low rows
  have E := comp e' k
  have D := basis E
  have r := carryTr (comp j k) no
  rw [targetMap,SetArithmetic.two_map] at r
  have v := carryValid k vq
  have w := carryEdge k qt
  rw [targetMap] at v w
  have mem := (u'.map k).force E low v
  let σ := two (h (g (f x))) (h (g (f U)))
  have yes : Pf Θ (tr (targetSite (h ∘ g ∘ f ∘ α)) (h q) (Fin.cases z σ) body)
      (2^249+2^248+20000) := by
    unfold body
    refine pad (Decide.both (d:=2^249+2^248+10006) D.order v (by decide) (by decide) ?_ ?_)
      (by decide)
    · rw [atomicAt]
      exact pad mem (by decide)
    · exact law D (Union.preorderAt E) rows v (carryEq k eq) (h (g (f U)))
  let P := named (targetSite (h ∘ g ∘ f ∘ α)) z
  have live : Pf (P :: Θ) P 512 := get List.mem_cons_self
  have denied := Decide.forbid (u:=body) (y:=z) (by decide) (Order.extra P r)
    live (Order.extra P v) (Order.extra P w) (Order.extra P yes)
  exact pad (denied.inlineProof low.live) (by decide)

theorem powersOf (req : Produce Ω) : Component Ω Line.powersF := by
  intro n Γ α e U W M u
  change Pf Γ (tr (targetSite α) (α 13) (fun _ => U)
    (.all (.imp (.mem 0 1) (ex body)))) (2^251)
  refine pad (Decide.forallI (d:=2^250+2^249+180) (by decide) ?_) (by decide)
  intro m Δ f i x _
  refine Decide.belowI (d:=2^250+2^249+170) (by decide) ?_
  intro l Λ g j p _ _ hx
  rw [atomicAt,targetMap,targetMap] at hx
  rw [targetMap,targetMap,Union.unionAssignment]
  exact powerBody (x:=g x) req (comp (comp e i) j) ((u.map i).map j) hx

end Power
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPowerLaw

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPowerCriterion
section




/-! # The remaining local recoding criterion for Power Set

Given one small name u, the recoder first selects a regular stage J.
After a subset y is presented it finds, densely, a live representative
in J covered by u. This file supplies the single set of all such names.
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
open CodeInduction.ForcedFinish
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {W κ L b M U x y c p : Fin n} {q : HF.Formula n}
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open Atoms.EqLogic (activeDepth)
variable {α : Fin 19 → Fin n} {s r t z u v a j : Fin n}

open Force (tr valid edge carryValid carryEdge carryTr N)
open Atoms.EqLogic (eqAt memAt active carryEq)
open Foundation (carryMem)
namespace Power
variable {b : Fin n}

open SetArithmetic (three)
open Order.Compose (sub iffF)
open private Family.readTag from Hub.CodeFamilyCleanValue
variable {J : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

open private Line.powersF from Hub.ClassCost
variable {θ : Fin n}

def Local (Γ : List (HF.Formula n)) (w : Site n) (u J : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ t y, Pf Δ (Force.valid (w.map f) t) 512 → Pf Δ (named (w.map f) y) 512 →
    InclusionTest Δ (w.map f) t y (f u) →
    (∀ {k} {Ξ : List (HF.Formula k)} {g : Fin m → Fin k}, Force.extend g Δ Ξ →
      ∀ q b, Pf Ξ (Force.valid (w.map (g ∘ f)) q) 512 →
        Pf Ξ (edge (w.map (g ∘ f)) q (g t)) (2^245) →
        Pf Ξ (.mem b (g (f J))) (2^244) →
        Pf Ξ (named (w.map (g ∘ f)) b) (2^244) →
        Pf Ξ (coverAt (w.map (g ∘ f)) b (g (f u))) (2^244) →
        Pf Ξ (eqAt (w.map (g ∘ f)) q (g y) b) (2^248) →
        Pf Ξ .bot (2^248+1024)) → Pf Δ .bot (2^249+2^248)

def Recode (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n},
    Force.extend α (expanded (target (site Ω))) Γ →
    ∀ {U W M}, Universe Γ α U W M → ∀ u,
    Inside Γ (targetSite α) (α 12) u (57+2^120) →
    (∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ → ∀ θ J,
      Union.Stage Δ (f ∘ α) (f u) θ J →
      Local Δ (targetSite (f ∘ α)) (f u) J → Pf Δ .bot (2^250+96)) →
    Pf Γ .bot (2^250+2^249)

theorem Local.map (r : Local Γ w u J) (i : Force.extend f Γ Δ) :
    Local Δ (w.map f) (f u) (f J) := fun j => r (comp i j)

theorem Filtered.rows (h : Filtered Γ w u J z) (F : CheckRank.Frame Γ θ J)
    (pair : Order.pairLaw n ∈ Γ) (zero : Pf Γ (ex (empty 0)) 512)
    (loc : Local Γ w u J) : Rows Γ w u z := by
  refine ⟨h.compress F.ground.equality,?_⟩
  intro m Δ f i t y vt live inc body
  refine loc i t y vt live inc ?_
  intro k Ξ g j q b vq qt low nb c eq
  have l := comp i j
  have a := (h.map l).activate (b:=b) (F.map l) (Graph.carryPair l pair) (carry l zero)
    low nb c q
  exact body j q b vq qt a eq

open Order.Compose.Joint.Ordinals (headClosed)

theorem produce (paid : closedAtInput rule.sentence ∈ Ω) (build : Recode Ω) :
    Produce Ω := by
  intro n Γ α e U W M h u low go
  refine build e h u low ?_
  intro m Δ f i θ J stage loc
  refine BoundedName.withName plan (powerSlots (targetSite (f ∘ α)) (f u))
    (comp e i) paid (h.map i) stage ?_ ?_
  · intro k Ξ g j z t
    exact (asFilter (targetSite (f ∘ α)) (f u) g t).live (stage.map j).low.ground.equality
  intro k Ξ g j z below t
  have F := stage.map j
  have table := asFilter (targetSite (f ∘ α)) (f u) g t
  exact go (comp i j) z below (table.rows F.low F.pair F.zero (Local.map loc j))

theorem powers (paid : closedAtInput rule.sentence ∈ Ω) (build : Recode Ω) :
    Component Ω Line.powersF :=
  powersOf (produce paid build)

end Power
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPowerCriterion

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPowerPositive
section


/-! # The filter for recoding one ambient subset
The positive assertion governs all common extensions below q and
a given low condition. It refers to the whole final site. -/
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
open CodeInduction.ForcedFinish
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {W κ L b M U x y c p : Fin n} {q : HF.Formula n}
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open Atoms.EqLogic (activeDepth)
variable {α : Fin 19 → Fin n} {s r t z u v a j : Fin n}

open Force (tr valid edge carryValid carryEdge carryTr N)
open Atoms.EqLogic (eqAt memAt active carryEq)
open Foundation (carryMem)
namespace Power
variable {b : Fin n}

open SetArithmetic (three)
open Order.Compose (sub iffF)
variable {J : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

variable {θ q0 H : Fin n}
namespace Recode

def positive (w : Site n) (q s x y : Fin n) :=
  let W := w.map Fin.succ
  HF.Formula.all ((Force.valid W 0).imp ((edge W 0 q.succ).imp
      ((edge W 0 s.succ).imp (memAt W 0 x.succ y.succ))))

theorem positiveMap (f : Fin n → Fin m) :
    rename f (positive w q0 s x y) = positive (w.map f) (f q0) (f s) (f x) (f y) := by
  unfold positive
  simp only [rename,Atoms.EqLogic.renMem]
  rfl

theorem positiveSize (w : Site n) (q s x y : Fin n) : depth (positive w q s x y) ≤ 90 := by
  have h : depth (memAt (w.map Fin.succ) 0 x.succ y.succ) ≤ 86 := Atoms.Mem.memDepth ..
  simp only [positive,depth,Force.valid,Atoms.EqLogic.edgeDepth]
  omega

def dataAt (w : Site n) (q y u r x c s : Fin n) : HF.Formula n :=
  andF (andF (op x c r) (doubleton s s c))
    (andF (andF (Force.valid w s) (named w x))
      (andF (Atoms.EqLogic.active w s x u) (positive w q s x y)))

def test (w : Site n) (q y u r : Fin n) : HF.Formula n :=
  ex (ex (ex (dataAt (((w.map Fin.succ).map Fin.succ).map Fin.succ)
    q.succ.succ.succ y.succ.succ.succ u.succ.succ.succ r.succ.succ.succ 2 1 0)))

def description (w : Site n) (q y u H z : Fin n) : HF.Formula n :=
  .all (iffF (.mem 0 z.succ) (andF (.mem 0 H.succ)
    (test (w.map Fin.succ) q.succ y.succ u.succ 0)))

theorem dataMap (f : Fin n → Fin m) :
    rename f (dataAt w q0 y u r x c s) =
      dataAt (w.map f) (f q0) (f y) (f u) (f r) (f x) (f c) (f s) := by
  simp only [dataAt,Line.rename_and,positiveMap]
  rfl

theorem testMap (f : Fin n → Fin m) :
    rename f (test w q0 y u r) = test (w.map f) (f q0) (f y) (f u) (f r) := by
  simp only [test,Line.rename_ex,dataMap]
  rfl

theorem descriptionMap (f : Fin n → Fin m) :
    rename f (description w q0 y u H z) =
      description (w.map f) (f q0) (f y) (f u) (f H) (f z) := by
  simp only [description,iffF,Line.rename_and,rename,testMap]
  rfl

theorem dataSize (w : Site n) (q y u r x c s : Fin n) :
    depth (dataAt w q y u r x c s) ≤ 110 := by
  have a := activeDepth w s x u
  have b := positiveSize w q s x y
  have o := Graph.ordDepth x c r
  have j : depth (doubleton s s c) ≤ 30 := of_decide_eq_true rfl
  simp only [dataAt,depth_and,named,Force.valid,depth]
  omega

theorem testSize (w : Site n) (q y u r : Fin n) :
    depth (test w q y u r) ≤ 120 := by
  unfold test
  rw [depth_ex,depth_ex,depth_ex]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (dataSize ..) 3) 3) 3) (by decide)

theorem descriptionSize (w : Site n) (q y u H z : Fin n) :
    depth (description w q y u H z) ≤ 150 := by
  have h := testSize (w.map Fin.succ) q.succ y.succ u.succ 0
  simp only [description,iffF,depth_and,depth]
  omega

def filterTest := test (n:=7) ⟨4,5,6⟩ 1 2 3 0
def rule := GroundRules.Rule.separate (n:=6) filterTest (by decide)
  ((testSize ..).trans (by decide))

structure Sheet (Γ : List (HF.Formula n)) (w : Site n) (q y u H z : Fin n) : Prop where
  law : Pf Γ (description w q y u H z) 0

theorem Sheet.map (h : Sheet Γ w q0 y u H z) (i : Force.extend f Γ Δ) :
    Sheet Δ (w.map f) (f q0) (f y) (f u) (f H) (f z) :=
  ⟨by rw [← descriptionMap]; exact carry i h.law⟩

theorem Sheet.atRow (h : Sheet Γ w q0 y u H z) (r : Fin n) :
    Hit Γ (iffF (.mem r z) (andF (.mem r H) (test w q0 y u r))) 2 := by
  have a := Hit.mk h.law ((descriptionSize ..).trans (by decide))
  unfold description at a
  have g := a.atSlot r
  simp only [iffF,Line.rename_and,rename,testMap] at g
  exact g

theorem Sheet.sub (h : Sheet Γ w q0 y u H z) : Pf Γ (sub z H) 512 := by
  have i := Order.added (.mem 0 z.succ) Γ
  have t := (((h.map i).atRow 0).left.ap (get (d:=0) List.mem_cons_self)).left
  exact pad ((done t.pf).imp.all (of_decide_eq_true rfl)) (by decide)

theorem Sheet.selected (h : Sheet Γ w q0 y u H z) (l : Pf Γ (.mem r z) 24) :
    Hit Γ (test w q0 y u r) 51 :=
  ((h.atRow r).left.ap l).right

theorem withSheet (ready : GroundRules.Ready Γ [rule]) (w : Site n) (q y u H : Fin n)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ z, Sheet Δ (w.map f) (f q) (f y) (f u) (f H) z → Pf Δ .bot d) :
    Pf Γ .bot (d+96) := by
  have i : GroundRules.Rule.separate (n:=6) filterTest (by decide)
      ((testSize ..).trans (by decide)) ∈ [rule] := List.mem_cons_self
  have h := ready.separate i H
    (Fin.cases q (Fin.cases y (Fin.cases u (three w.carrier w.order w.names))))
  simp only [PathSeparate.schema,Line.rename_ex,Line.rename_and,rename,filterTest,testMap] at h
  let P := description (w.map Fin.succ) q.succ y.succ u.succ H.succ 0
  have e : Pf Γ (ex P) 14 := h
  have sz : depth (ex P) ≤ 430 := by
    have l : depth P ≤ 150 := descriptionSize ..
    rw [depth_ex]; omega
  have bad := body (Order.added P Γ) 0 ⟨get List.mem_cons_self⟩
  exact pad (e.exE (q:=.bot) bad (Order.room sz) (of_decide_eq_true rfl)) (by omega)

theorem Sheet.put (h : Sheet Γ w q0 y u H z) (l : Pf Γ (.mem r H) d)
    (o : Pf Γ (op x c r) d) (tag : Pf Γ (doubleton s s c) d) (vs : Pf Γ (Force.valid w s) d)
    (live : Pf Γ (named w x) d) (act : Pf Γ (Atoms.EqLogic.active w s x u) d)
    (p : Pf Γ (positive w q0 s x y) d) : Pf Γ (.mem r z) (d+160) := by
  have b : Goal Γ (dataAt w q0 y u r x c s) (d+72) := by
    unfold dataAt
    exact (((done o).leftRight (done tag)).leftRight
      (((done vs).leftRight (done live)).leftRight ((done act).leftRight (done p)))).raise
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
  have step := (h.atRow r).right
  exact pad (ap step.pf (((done l).leftRight a) step.assume.size)) (by omega)

end Recode
end Power
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPowerPositive

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionFilterRead
section


/-! # Read the guard and two consecutive activations of a filtered row -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Union
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done sub iffF)
open Force (Pf K Site named valid get ap pad carry comp)
open Atoms.EqLogic (active activeDepth)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {r u z c s v A Z : Fin n} {Q : HF.Formula n}
local notation "op" => VonNeumannArithmetic.ordered

private theorem withParts (h : Hit Γ (parts w u r z c s v) 0)
    (body : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      Pf Δ (op z c r) 24 → Pf Δ (doubleton s s c) 24 →
      Pf Δ (Force.valid w s) 24 → Pf Δ (named w z) 24 →
      Pf Δ (Atoms.EqLogic.active w s v u) 24 → Pf Δ (Atoms.EqLogic.active w s z v) 24 →
      Pf Δ Q d) : Pf Γ Q (72+d) := by
  let P := andF (op z c r) (doubleton s s c)
  let H := andF (Force.valid w s) (named w z)
  let R := andF (Atoms.EqLogic.active w s v u) (Atoms.EqLogic.active w s z v)
  let Δ := P :: H :: R :: Γ
  have i : Force.extend id Γ Δ := Atoms.EqLogic.keep fun _ j => .tail _ (.tail _ (.tail _ j))
  unfold parts at h
  have a : Hit Δ P 0 := ⟨get List.mem_cons_self,h.left.size⟩
  have b : Hit Δ H 0 := ⟨get (.tail _ List.mem_cons_self),h.right.left.size⟩
  have c' : Hit Δ R 0 := ⟨get (.tail _ (.tail _ List.mem_cons_self)),h.right.right.size⟩
  unfold P at a
  unfold H at b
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

private theorem single {P : HF.Formula (n+1)} (h : Hit Γ (ex P) e)
    (size : price Q + 64 ≤ K)
    (body : ∀ {Δ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Δ →
      Hit Δ P 0 → price (rename Fin.succ Q) + 64 ≤ K → Pf Δ (rename Fin.succ Q) d) :
    Pf Γ Q (max e d + 48) := by
  have s : price (rename Fin.succ Q) + 64 ≤ K := by rw [price,depth_rename]; exact size
  exact h.pf.exE (body (Order.added P Γ) h.opened s) (Order.room h.size) size

theorem Rows.useRow (h : Rows Γ w u A Z) (l : Pf Γ (.mem r Z) e) (size : price Q+64 ≤ K)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ z c s v, Pf Δ (op z c (f r)) 24 → Pf Δ (doubleton s s c) 24 →
      Pf Δ (Force.valid (w.map f) s) 24 → Pf Δ (named (w.map f) z) 24 →
      Pf Δ (Atoms.EqLogic.active (w.map f) s v (f u)) 24 →
      Pf Δ (Atoms.EqLogic.active (w.map f) s z v) 24 → Pf Δ (rename f Q) d) :
    Pf Γ Q (max d e+1024) := by
  have a := h.selected l
  unfold test at a
  refine pad (single (d:=d+384) a size ?_) (by omega)
  intro Δ i g size₁
  refine pad (single (d:=d+288) g size₁ ?_) (by omega)
  intro Θ j h₁ size₂
  refine pad (single (d:=d+192) h₁ size₂ ?_) (by omega)
  intro Ψ k h₂ size₃
  refine pad (single (d:=d+96) h₂ size₃ ?_) (by omega)
  intro Ξ t h₃ _
  refine pad (withParts (d:=d) h₃ ?_) (by omega)
  intro Λ u₁ o jc va nz l₁ l₂
  rw [Line.rename_comp,Line.rename_comp,Line.rename_comp]
  exact body (comp i (comp j (comp k (comp t u₁)))) 3 2 1 0 o jc va nz l₁ l₂

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Union
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionFilterRead

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPowerRead
section



/-! # The row selected at the actual ambient subset
Exposing a selected row supplies both a literal activation and the
assertion about all future common extensions. -/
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
open CodeInduction.ForcedFinish
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {W κ L b M U x y c p : Fin n} {q : HF.Formula n}
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open Atoms.EqLogic (activeDepth)
variable {α : Fin 19 → Fin n} {s r t z u v a j : Fin n}

open Force (tr valid edge carryValid carryEdge carryTr N)
open Atoms.EqLogic (eqAt memAt active carryEq)
open Foundation (carryMem)
namespace Power
variable {b : Fin n}

open SetArithmetic (three)
open Order.Compose (sub iffF)
variable {J : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

variable {θ q0 H : Fin n}
namespace Recode

variable {Q : HF.Formula n}

private theorem fields (h : Hit Γ (dataAt w q0 y u r x c s) 0)
    (body : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      Pf Δ (op x c r) 24 → Pf Δ (doubleton s s c) 24 →
      Pf Δ (Force.valid w s) 24 → Pf Δ (named w x) 24 →
      Pf Δ (Atoms.EqLogic.active w s x u) 24 →
      Pf Δ (positive w q0 s x y) 24 → Pf Δ Q d) : Pf Γ Q (72+d) := by
  let P := andF (op x c r) (doubleton s s c)
  let A := andF (Force.valid w s) (named w x)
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



theorem Sheet.useRow (h : Sheet Γ w q0 y u H z) (l : Pf Γ (.mem r z) 24) (size : price Q+64 ≤ K)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ x c s, Pf Δ (op x c (f r)) 24 → Pf Δ (doubleton s s c) 24 →
      Pf Δ (Force.valid (w.map f) s) 24 → Pf Δ (named (w.map f) x) 24 →
      Pf Δ (Atoms.EqLogic.active (w.map f) s x (f u)) 24 →
      Pf Δ (positive (w.map f) (f q0) s x (f y)) 24 → Pf Δ (rename f Q) d) :
    Pf Γ Q (d+512) := by
  have a := h.selected l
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

theorem opening {P : HF.Formula (n+1)} (_ : Hit Γ (ex P) d) :
    Force.extend Fin.succ Γ (P :: Γ.map (rename Fin.succ)) := Order.added P Γ

private theorem Sheet.clean (h : Sheet Γ w q0 y u H z) (E : Order.EqEnv Γ)
    (o : Pf Γ (op b a r) 24) (l : Pf Γ (.mem r z) 24) :
    Pf Γ (Family.entryClauses w.carrier w.names b a) 4608 := by
  refine h.useRow (d:=4096) l (of_decide_eq_true rfl) ?_
  intro m Δ f i x c s k tag vs live _ _
  exact Union.Read.clean (w:=w.map f) (z:=f b) (c:=f a)
    (E.map i) k (carry i o) tag vs live

theorem Sheet.live (h : Sheet Γ w q0 y u H z) (E : Order.EqEnv Γ) : Live.Rows Γ w z := by
  intro m Δ f i x c e
  have k := Hit.mk e ((Graph.entDepth ..).trans (by decide))
  have j := comp i (opening k)
  have a := (h.map j).clean (r:=0) (b:=x.succ) (a:=c.succ) (E.map j)
    k.opened.left.pf k.opened.right.pf
  exact pad (k.elim (p:=Family.entryClauses (f w.carrier) (f w.names) x c)
    (e:=4608) (done a) (of_decide_eq_true rfl)) (by decide)

end Recode
end Power
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPowerRead

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionDecodeActive
section



/-! # Recovering both activations at the caller's condition
The same comparison t ≤ s is used twice. The path retains the common
middle witness and eliminates the tag and row parameters. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Union
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit done)
open Force (Pf K Site named valid get ap pad carry comp edge)
open Atoms.EqLogic (active activeDepth)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {r u z c s v A Z x y t : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

namespace Read

private theorem moveChild (E : Order.EqEnv Γ)
    (h : Pf Γ (.eq x z) 600) (v : Pf Γ (Atoms.EqLogic.active w t x u) (2^240)) :
    Pf Γ (Atoms.EqLogic.active w t z u) (2^240+1) := by
  let P := Atoms.EqLogic.active (w.map Fin.succ) t.succ 0 u.succ
  let ρ : Fin (n+1) → Fin n := Fin.cases x id
  let σ : Fin (n+1) → Fin n := Fin.cases z id
  have small : depth P ≤ 86 := Atoms.EqLogic.activeDepth ..
  have comp : ∀ i, Pf Γ (.eq (ρ i) (σ i)) 600 :=
    Fin.cases h fun j => pad (E.refl j) (by decide)
  have r : Pf Γ ((Atoms.EqLogic.active w t x u).imp (Atoms.EqLogic.active w t z u)) (600+69+12*depth P) :=
    E.substitute P (small.trans (by decide)) ρ σ comp
  exact pad (ap r v) (by omega)

def chain (w : Site n) (t z u : Fin n) : HF.Formula n :=
  ex (andF (Atoms.EqLogic.active (w.map Fin.succ) t.succ 0 u.succ)
    (Atoms.EqLogic.active (w.map Fin.succ) t.succ z.succ 0))

theorem chainSize (w : Site n) (t z u : Fin n) : depth (chain w t z u) ≤ 120 := by
  have l := Atoms.EqLogic.activeDepth (w.map Fin.succ) t.succ 0 u.succ
  have r := Atoms.EqLogic.activeDepth (w.map Fin.succ) t.succ z.succ 0
  rw [chain,depth_ex,depth_and]
  omega

theorem chainMap (g : Fin n → Fin m) (w : Site n) (t z u : Fin n) :
    rename g (chain w t z u) = chain (w.map g) (g t) (g z) (g u) := rfl

private theorem down (O : Force.Preorder Γ w) (vt : Pf Γ (Force.valid w t) 512)
    (a : Pf Γ (Force.valid w s) 24) (l : Pf Γ (edge w t s) 4096)
    (p : Pf Γ (Atoms.EqLogic.active w s x v) 24) :
    Pf Γ (Atoms.EqLogic.active w t x v) (2^240) := by
  unfold Atoms.EqLogic.active at p ⊢
  exact Force.active_down (q:=s) (r:=t) (x:=x) (y:=v) O (pad a (by decide)) vt
    (pad l (by decide)) (pad p (by decide))

private theorem packed (b : Pf Γ (Atoms.EqLogic.active w t v u) (2^240))
    (l : Pf Γ (Atoms.EqLogic.active w t z v) (2^240+1)) :
    Pf Γ (chain w t z u) (2^240+64) := by
  have cap := chainSize w t z u
  have q := b.andI l (by
    have m := Atoms.EqLogic.activeDepth w t v u
    have n := Atoms.EqLogic.activeDepth w t z v
    rw [price,depth_and]
    unfold K; omega)
  refine pad (d:=2^240+37) ?_ (by decide)
  have d : price (chain w t z u) ≤ K := by unfold price K; omega
  unfold chain
  exact Deriv.exI v q d

theorem descend (E : Order.EqEnv Γ) (O : Force.Preorder Γ w)
    (vt : Pf Γ (Force.valid w t) 512) (m : Pf Γ (Filter.mark w t c) 24)
    (k : Pf Γ (op x y r) 24) (o : Pf Γ (op z c r) 24)
    (h : Pf Γ (doubleton s s y) 24) (a : Pf Γ (Force.valid w s) 24)
    (left : Pf Γ (Atoms.EqLogic.active w s v u) 24) (right : Pf Γ (Atoms.EqLogic.active w s x v) 24) :
    Pf Γ (chain w t z u) (2^240+64) := by
  obtain ⟨i,j⟩ := matchRow E k o
  have l := below E m h j
  exact packed (down O vt a l left) (moveChild E i (down O vt a l right))

end Read
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Union
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionDecodeActive

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPowerSound
section





/-! # What a positive row guarantees at the current condition
Activation always passes to u. If the condition also strengthens q,
the actual child is a forced member of y there. -/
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
open CodeInduction.ForcedFinish
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {W κ L b M U x y c p : Fin n} {q : HF.Formula n}
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open Atoms.EqLogic (activeDepth)
variable {α : Fin 19 → Fin n} {s r t z u v a j : Fin n}

open Force (tr valid edge carryValid carryEdge carryTr N)
open Atoms.EqLogic (eqAt memAt active carryEq)
open Foundation (carryMem)
namespace Power
variable {b : Fin n}

open SetArithmetic (three)
open Order.Compose (sub iffF)
variable {J : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

variable {θ q0 H : Fin n}
namespace Recode



def consequence (w : Site n) (q y u t x : Fin n) :=
  andF (Atoms.EqLogic.active w t x u) ((edge w t q).imp (memAt w t x y))

theorem consequenceMap (f : Fin n → Fin m) :
    rename f (consequence w q0 y u t x) =
      consequence (w.map f) (f q0) (f y) (f u) (f t) (f x) := by
  simp only [consequence,Line.rename_and,rename,Atoms.EqLogic.renMem]
  rfl

theorem consequenceSize (w : Site n) (q y u t x : Fin n) :
    depth (consequence w q y u t x) ≤ 100 := by
  have m : depth (memAt w t x y) ≤ 86 := Atoms.Mem.memDepth ..
  have a := activeDepth w t x u
  simp only [consequence,depth_and,depth,Atoms.EqLogic.edgeDepth]
  omega

private theorem atCommon (v : Pf Γ (Force.valid w t) 512) (ts : Pf Γ (edge w t s) 4096)
    (h : Pf Γ (positive w q0 s x y) 24) :
    Pf Γ ((edge w t q0).imp (memAt w t x y)) 4099 := by
  have r := Hit.mk h ((positiveSize ..).trans (by decide))
  unfold positive at r
  have a := r.atSlot t
  simp only [rename,Atoms.EqLogic.renMem] at a
  have b : Hit Γ ((Force.valid w t).imp ((edge w t q0).imp
      ((edge w t s).imp (memAt w t x y)))) 26 := a
  have sz : depth ((edge w t q0).imp (memAt w t x y)) ≤ 430 := by
    have m : depth (memAt w t x y) ≤ 86 := Atoms.Mem.memDepth ..
    rw [depth,Atoms.EqLogic.edgeDepth]; omega
  exact (done (ap (b.ap v).start.pf (Order.extra _ ts))).imp sz

private theorem moveCommon (E : Order.EqEnv Γ) (e : Pf Γ (.eq x b) 600)
    (p : Pf Γ ((edge w t q0).imp (memAt w t x y)) 4099) :
    Pf Γ ((edge w t q0).imp (memAt w t b y)) 4100 := by
  let P := (edge (w.map Fin.succ) t.succ q0.succ).imp
    (memAt (w.map Fin.succ) t.succ 0 y.succ)
  let ρ : Fin (n+1) → Fin n := Fin.cases x id
  let σ : Fin (n+1) → Fin n := Fin.cases b id
  have sz : depth P ≤ 100 := by
    have m : depth (memAt (w.map Fin.succ) t.succ 0 y.succ) ≤ 86 := Atoms.Mem.memDepth ..
    unfold P
    rw [depth,Atoms.EqLogic.edgeDepth]; omega
  have c : ∀ i, Pf Γ (.eq (ρ i) (σ i)) 600 := Fin.cases e fun j => pad (E.refl j) (by decide)
  have m := E.substitute P (sz.trans (by decide)) ρ σ c
  simp only [P,rename,Atoms.EqLogic.renMem] at m
  have a : Pf Γ (((edge w t q0).imp (memAt w t x y)).imp
    ((edge w t q0).imp (memAt w t b y))) (600+69+12*depth P) := m
  exact pad (ap a p) (by omega)

attribute [local irreducible] memAt

private theorem descend (E : Order.EqEnv Γ) (O : Force.Preorder Γ w)
    (vt : Pf Γ (Force.valid w t) 512) (m : Pf Γ (Filter.mark w t a) 24)
    (k : Pf Γ (op x c r) 24) (o : Pf Γ (op b a r) 24)
    (j : Pf Γ (doubleton s s c) 24) (vs : Pf Γ (Force.valid w s) 24)
    (act : Pf Γ (Atoms.EqLogic.active w s x u) 24) (p : Pf Γ (positive w q0 s x y) 24) :
    Pf Γ (consequence w q0 y u t b) (2^240+25) := by
  obtain ⟨i,h⟩ := Union.Read.matchRow E k o
  have l := Union.Read.below E m j h
  have g := Union.Read.moveChild E i (Union.Read.down O vt vs l act)
  have z := moveCommon E i (atCommon vt l p)
  exact ((done g).leftRight (done z)) ((consequenceSize ..).trans (by decide))

attribute [local irreducible] Atoms.EqLogic.active

private theorem Sheet.decode (h : Sheet Γ w q0 y u H z) (E : Order.EqEnv Γ) (O : Force.Preorder Γ w)
    (vt : Pf Γ (Force.valid w t) 512) (m : Pf Γ (Filter.mark w t a) 24)
    (o : Pf Γ (op b a r) 24) (l : Pf Γ (.mem r z) 24) :
    Pf Γ (consequence w q0 y u t b) (2^240+537) := by
  have sz := Order.room ((consequenceSize w q0 y u t b).trans (by decide))
  refine h.useRow (Q:=consequence w q0 y u t b) (d:=2^240+25) l sz ?_
  intro k Δ f i x c s ord tag vs _ act p
  rw [consequenceMap]
  exact descend (r:=f r) (x:=x) (a:=f a) (c:=c)
    (E.map i) (O.map i) (carryValid i vt) (carry i m) ord (carry i o) tag vs act p

theorem Sheet.sound (h : Sheet Γ w q0 y u H z) (E : Order.EqEnv Γ) (O : Force.Preorder Γ w)
    (vt : Pf Γ (Force.valid w t) 512) (a : Pf Γ (Atoms.EqLogic.active w t b z) 512) :
    Hit Γ (consequence w q0 y u t b) (2^240+633) := by
  have v := Hit.mk a ((activeDepth ..).trans (by decide))
  unfold Atoms.EqLogic.active at v
  have j := v.opened.left
  have k := comp (opening v) (opening j)
  have r := (h.map k).decode (a:=Fin.succ 0) (b:=b.succ.succ) (r:=0)
    (E.map k) (O.map k) (carryValid k vt) (carry (opening j) v.opened.right.pf)
    j.opened.left.pf j.opened.right.pf
  have s := j.elim (p:=consequence (w.map Fin.succ) q0.succ y.succ u.succ t.succ b.succ)
    (e:=2^240+537) (by rw [consequenceMap]; exact done r) ((consequenceSize ..).trans (by decide))
  have sz := (consequenceSize w q0 y u t b).trans (by decide : 100 ≤ 430)
  refine ⟨v.elim (e:=2^240+585) ?_ sz,sz⟩
  rw [consequenceMap]
  exact done s

theorem Sheet.cover (h : Sheet Γ w q0 y u H z) (E : Order.EqEnv Γ) (O : Force.Preorder Γ w) :
    Pf Γ (coverAt w z u) (2^244) := by
  let W := (w.map Fin.succ).map Fin.succ
  let P := Force.valid W 1
  let A := Atoms.EqLogic.active W 1 0 z.succ.succ
  let Δ := A :: P :: (Γ.map (rename Fin.succ)).map (rename Fin.succ)
  have k : Force.extend (Fin.succ ∘ Fin.succ) Γ Δ := by
    intro e he
    rw [← Line.rename_comp]
    exact .tail _ (.tail _ (List.mem_map_of_mem (List.mem_map_of_mem he)))
  have v : Pf Δ P 512 := get (.tail _ List.mem_cons_self)
  have a : Pf Δ A 512 := get List.mem_cons_self
  have b := (h.map k).sound (t:=1) (b:=0) (E.map k) (O.map k) v a
  unfold consequence at b
  exact pad ((done b.left.pf).imp.imp.all.all ((coverSize ..).trans (by decide))) (by decide)

open Atoms.EqLogic (carryActive)

/-- A single q has to work at every stronger condition and for every
active child. The low deciding condition s may depend on both. -/
def Decision (Γ : List (HF.Formula n)) (w : Site n) (q y u H : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ r x, Pf Δ (Force.valid (w.map f) r) 512 →
      Pf Δ (edge (w.map f) r (f q)) (2^245) →
      Pf Δ (Atoms.EqLogic.active (w.map f) r x (f u)) 512 →
      Pf Δ (memAt (w.map f) r x (f y)) (2^246+1024) →
      (∀ {k} {Ξ : List (HF.Formula k)} {g : Fin m → Fin k}, Force.extend g Δ Ξ →
        ∀ v s, Pf Ξ (Force.valid (w.map (g ∘ f)) v) 512 →
          Pf Ξ (edge (w.map (g ∘ f)) v (g r)) (2^245) →
          Pf Ξ (.mem s (g (f H))) 0 → Pf Ξ (Force.valid (w.map (g ∘ f)) s) 512 →
          Pf Ξ (edge (w.map (g ∘ f)) v s) 512 →
          Pf Ξ (Atoms.EqLogic.active (w.map (g ∘ f)) s (g x) (g (f u))) 512 →
          Pf Ξ (positive (w.map (g ∘ f)) (g (f q)) s (g x) (g (f y))) 512 →
          Pf Ξ .bot (2^246+1024)) → Pf Δ .bot (2^246+2^245)

theorem Decision.map (a : Decision Γ w q0 y u H) (i : Force.extend f Γ Δ) :
    Decision Δ (w.map f) (f q0) (f y) (f u) (f H) := fun j => a (comp i j)

attribute [local semireducible] Atoms.EqLogic.active

theorem Sheet.activate (h : Sheet Γ (targetSite α) q0 y u H z)
    (st : Union.Stage Γ α u θ H) (un : Universe Γ α U W M)
    (vv : Pf Γ (Force.valid (targetSite α) v) 512)
    (lo : Pf Γ (.mem s H) 0) (vs : Pf Γ (Force.valid (targetSite α) s) 512)
    (link : Pf Γ (edge (targetSite α) v s) 512)
    (act : Pf Γ (Atoms.EqLogic.active (targetSite α) s x u) 512)
    (pos : Pf Γ (positive (targetSite α) q0 s x y) 512) :
    Pf Γ (Atoms.EqLogic.active (targetSite α) v x z) (2^243) := by
  let P := HF.Formula.mem x H
  have i := Force.addContext Γ P
  have low := Activity.child st.low st.inside act
  have live := NameChild.ofActive (w:=targetSite α) (x:=u) (p:=s) (y:=x)
    un.data.high.ground (Order.Compose.ordOfReg un.data.high.reg) un.data.names st.live act
  have sz : depth (Atoms.EqLogic.active (targetSite α) v x z) ≤ 430 :=
    (activeDepth ..).trans (by decide)
  refine pad (d:=2^102+(2^241+2^221)) (Deriv.inlineProof (d:=2^241+2^221) ?_ low) (by decide)
  refine Union.makeRow (d:=2^241) (st.map i) (z:=x) (get List.mem_cons_self)
    (Order.extra _ lo) sz ?_
  intro m Δ f j c r tag ord mem
  have k := comp i j
  have positive' := carry k pos
  rw [positiveMap] at positive'
  have ok := (h.map k).put (d:=2^225) (x:=f x) (r:=r) (s:=f s) (c:=c)
    (pad mem (by decide)) (pad ord (by decide)) (pad tag (by decide))
    (pad (carryValid k vs) (by decide)) (pad (carry k live) (by decide))
    (pad (carryActive k act) (by decide)) (pad positive' (by decide))
  have entry := Graph.entryIntro ord ok
  have res := Filter.activateAt (carryValid k vv) (carryValid k vs)
    (pad (carryEdge k link) (by decide)) tag (pad entry (by decide : _ ≤ 2^240+2)) le_rfl
  exact pad res (by decide)

end Recode
end Power
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPowerSound
