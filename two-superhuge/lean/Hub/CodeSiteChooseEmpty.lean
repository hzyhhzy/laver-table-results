import Hub.CodeSiteChooseRows
import Hub.CodeSiteChooseCollectVacant
import Hub.ForcingJointGuardedRowRank
import Hub.CodeSiteChooseFire

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseEmpty
section


/-! # The empty initial head is a raw condition -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit
open Force (Pf get carry pad ap)
open private Line.rename_comp Line.rename_and Line.rename_ex Line.rename_number
  from Hub.ClassCost
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Q5Bounds.Theory (ordinalFormula)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin 19 → Fin n} {b x c L N : Fin n}

open Q5Bounds.Choice.SetForcing.Term (rowF hasF unionF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open GraphKit.Orders (stepF dep_fire inLevelF cutF dep_cut)
open Q5Bounds.Frontend.SetProof.Decide
variable {M V H B D η e w τ i p y a δ T g t ρ U C : Fin n} {Q : HF.Formula n}

open GraphKit.Orders (coordinateF dep_coord dep_in)
open GraphKit.Orders (regularF)
variable {s r : Fin n}

private theorem impossible (no : Pf Γ .bot d) : Goal Γ Q (d+10) := by
  intro s
  apply (extra (Force.N Q) no).impI.classical.enlarge _ le_rfl
  simp only [price,Force.K,depth]; omega

private theorem firstBound (r : Pf Γ (regularF τ) 24) :
    Hit Γ (ex (.mem 0 τ.succ)) 72 := by
  have t := Hit.mk r (Order.Compose.small (regDepth ..))
  rw [regularF,GraphKit.Orders.regular,Line.rename_and] at t
  exact t.right.left

private theorem noRows (h : Pf Γ (empty H) 0) (τ β : Fin n) :
    Goal Γ (rank H τ β) 100 := by
  let P := HF.Formula.mem 0 H.succ
  let U := inLevelF 0 τ.succ
  have z : Hit Γ (.all (Force.N P)) 0 := ⟨h,of_decide_eq_true rfl⟩
  exact ((impossible (Q:=inLevelF 0 β.succ) (extra U z.fresh.start.pf)).imp.imp.all).raise
    (by decide)

private theorem noIndex (h : Pf Γ (empty H) 0) (r : Pf Γ (hasF H τ i x a) 0) (β : Fin n) :
    Pf Γ (.mem i β) 96 := by
  let P := andF (.mem 0 H.succ) (rowF 0 τ.succ i.succ x.succ a.succ)
  have u : Hit Γ (ex P) 0 := ⟨r,of_decide_eq_true rfl⟩
  have v : Hit Γ (.all (Force.N (.mem 0 H.succ))) 0 := ⟨h,of_decide_eq_true rfl⟩
  have bad := (v.fresh.under P).ap u.opened.left.pf
  exact pad (u.elim (p:=.mem i β) (impossible bad.pf) (of_decide_eq_true rfl)) (by decide)

private theorem noIndices (h : Pf Γ (empty H) 0) (τ β : Fin n) :
    Goal Γ (idx H τ β) 120 := by
  let P := hasF H.succ.succ.succ τ.succ.succ.succ 2 1 0
  let Γ₁ := Γ.map (rename Fin.succ)
  let Γ₂ := Γ₁.map (rename Fin.succ)
  let i := Force.comp (Force.comp (Order.Compose.up Γ) (Order.Compose.up Γ₁)) (added P Γ₂)
  have b := noIndex (H:=H.succ.succ.succ) (τ:=τ.succ.succ.succ) (i:=2) (x:=1) (a:=0)
    (carry i h) (get List.mem_cons_self) β.succ.succ.succ
  exact (done b).imp.all.all.all.raise (by decide)

private theorem emptyRanks (h : Pf Γ (empty H) 0) (r : Pf Γ (regularF τ) 24) :
    Goal Γ (ranks H τ) 184 := by
  have m := firstBound r
  refine m.elim (p:=ranks H τ) (e:=136) ?_
  rw [ranks,Line.rename_ex,Line.rename_and,renRank]
  apply Goal.witness 0
  rw [Line.rename_and,renRank]
  exact (done m.opened.pf).leftRight
    (noRows (H:=H.succ) (carry (added (.mem 0 τ.succ) Γ) h) τ.succ 0)

private theorem emptyIndices (h : Pf Γ (empty H) 0) (c : Pf Γ (coordinateF τ) 0) :
    Goal Γ (Order.Compose.indices H τ) 204 := by
  have m := firstBound (regularAt c)
  refine m.elim (p:=Order.Compose.indices H τ) (e:=156) ?_
  rw [Order.Compose.indices,Line.rename_ex,Line.rename_and,renIdx]
  apply Goal.witness 0
  rw [Line.rename_and,renIdx]
  exact (done m.opened.pf).leftRight
    (noIndices (H:=H.succ) (carry (added (.mem 0 τ.succ) Γ) h) τ.succ 0)

theorem emptyRaw (h : Pf Γ (empty H) 0) : Pf Γ (raw H) 360 := by
  have z : Hit Γ (.all (Force.N (.mem 0 H.succ))) 0 := ⟨h,of_decide_eq_true rfl⟩
  have emptyTypes : Goal Γ (allTyped H) 19 :=
    (impossible (Q:=hasType 0) z.fresh.start.pf).imp.all
  let r := added (regularF 0) Γ
  let c := added (coordinateF 0) Γ
  have a := emptyRanks (H:=H.succ) (τ:=0) (carry r h) (get List.mem_cons_self)
  have b := emptyIndices (H:=H.succ) (τ:=0) (carry c h) (get List.mem_cons_self)
  have small := Order.Compose.small (depthRaw H)
  rw [rawEq] at small ⊢
  exact pad (emptyTypes.leftRight (a.imp.all.leftRight b.imp.all) small) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseEmpty

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseSupport
section





/-! # Combining the three raw support clauses for a mixed condition -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit
open Force (Pf get carry pad ap)
open private Line.rename_comp Line.rename_and Line.rename_ex Line.rename_number
  from Hub.ClassCost
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Q5Bounds.Theory (ordinalFormula)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin 19 → Fin n} {b x c L N : Fin n}

open Q5Bounds.Choice.SetForcing.Term (rowF hasF unionF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open GraphKit.Orders (stepF dep_fire inLevelF cutF dep_cut)
open Q5Bounds.Frontend.SetProof.Decide
variable {M V H B D η e w τ i p y a δ T g t ρ U C : Fin n} {Q : HF.Formula n}

open GraphKit.Orders (coordinateF dep_coord dep_in)
open GraphKit.Orders (regularF)
variable {s r : Fin n}

theorem mixedRaw (k : SupportData Γ B D s η δ)
    (h : Pf Γ (spec M V H B D η e) 0)
    (old : Hit Γ (raw H) 72) (c : Common Γ B D η e) :
    Pf Γ (raw M) (2^241) := by
  let r := added (regularF 0) Γ
  let i := added (coordinateF 0) Γ
  have a := carry r h
  have b := carry i h
  rw [specMap] at a b
  have l := mixedRanks (θ:=0) (k.map r) (get List.mem_cons_self)
    old.fields.right.left.fresh.start a (c.map r)
  have u := mixedIndices (θ:=0) (k.laws.ground.equality.map i) (get List.mem_cons_self)
    old.fields.right.right.fresh.start b (c.map i)
  have z := (rowsTyped k h old).leftRight (l.imp.all.leftRight u.imp.all)
  have sz := Order.Compose.small (depthRaw M)
  rw [rawEq] at sz ⊢
  exact pad (z sz) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseSupport

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseSupported
section




/-! # The raw and rank clauses for the two actual mixed sets -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit
open Force (Pf get carry pad ap)
open private Line.rename_comp Line.rename_and Line.rename_ex Line.rename_number
  from Hub.ClassCost
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Q5Bounds.Theory (ordinalFormula)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin 19 → Fin n} {b x c L N : Fin n}

open Q5Bounds.Choice.SetForcing.Term (rowF hasF unionF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open GraphKit.Orders (stepF dep_fire inLevelF cutF dep_cut)
open Q5Bounds.Frontend.SetProof.Decide
variable {M V H B D η e w τ i p y a δ T g t ρ U C : Fin n} {Q : HF.Formula n}

open GraphKit.Orders (coordinateF dep_coord dep_in)
open GraphKit.Orders (regularF)
variable {s r : Fin n}

open GroundRules (Ready)
open private Five.currentPair from Hub.CodeSiteChooseFire
open private Five.gaps from Hub.CodeSiteChooseFire
variable {X h u q : Fin n}

private theorem rawFrom (i : Force.extend f (context (setupTheory Ω)) Γ)
    (k : SupportData Γ B D s η δ) (a : Ready Γ Collect.rules)
    (h : Pf Γ (spec M V H B D η (f 10)) 0) (old : Pf Γ (raw H) 360) :
    Hit Γ (raw M) (2^242) := by
  let P := raw H
  let r := Joint.push Γ P
  have c : Common Γ B D η (f 10) := common a k (Five.currentPair i) (functionAt i)
  have t := mixedRaw (k.map r) (extra P h)
    ⟨get List.mem_cons_self,Order.Compose.small (depthRaw ..)⟩ (c.map r)
  exact ⟨pad (t.inlineProof old) (by decide),Order.Compose.small (depthRaw ..)⟩

theorem First.support (z : First Γ f g X U V h u)
    (i : Force.extend f (context (setupTheory Ω)) Γ) (k : Joint.Ordinals.Inputs Γ)
    (r : Ready Γ Collect.rules) :
    Hit Γ (raw u) (2^242) ∧ Pf Γ (inLevelF u (f 15)) (2^243) := by
  have t := tables i
  have d : SupportData Γ (f 8) (f 2) (f 12) (f 13) (f 15) :=
    ⟨k,t.u.carrier,t.v.carrier,.inl (pad (Five.gaps (j:=graphMap f) (graphFacts i).1).1 (by decide))⟩
  have w := rawFrom i d r z.spec (emptyRaw z.vacant)
  have a := z.chain.middle
  exact ⟨w,pad (mixedRank k.ground a.regular a.layer z.spec w.pf) (by decide)⟩

theorem Second.support (z : Second Γ f g X U V h u q)
    (i : Force.extend f (context (setupTheory Ω)) Γ) (k : Joint.Ordinals.Inputs Γ)
    (r : Ready Γ Collect.rules) :
    Hit Γ (raw q) (2^242) ∧ Pf Γ (inLevelF q (f 16)) (2^243) := by
  have t := tables i
  have d : SupportData Γ (f 4) (f 0) (f 14) (f 15) (f 16) :=
    ⟨k,t.a.carrier,t.b.carrier,.inl (pad (Five.gaps (j:=graphMap f) (graphFacts i).1).2 (by decide))⟩
  have old := PinBuild.rawOfMember t.v.carrier z.valid
  have w := rawFrom i d r z.next (pad old.pf (by decide))
  have a := z.chain.top
  exact ⟨w,pad (mixedRank k.ground a.regular a.layer z.next w.pf) (by decide)⟩

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseSupported

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseOriginFirst
section



/-! The validity test for the first mix reduces to comparing the images
of two selectors at a common test. Rank, support, the empty head and
all row and guard decompositions are proved internally. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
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

open Q5Bounds.Choice.SetForcing.Term (rowF hasF unionF)
open GraphKit.Orders (regularF cutF inLevelF dep_in dep_cut)
variable {M V H B D η e w τ i p y a : Fin n}
open GraphKit.Orders (relationF stepF dep_relation dep_step dep_triple)
open Decide PinBuild
open GroundRules (Rule Ready)
open private renameId from Hub.CodeSetBlock
variable {s t X Y U v k g : Fin n} {Q : HF.Formula n}

open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Q5Bounds.Choice.SetForcing.Term (consistentF)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
open GraphKit.Orders (dep_fire dep_con coordinateF)
open Greatest.Permutation (Row openRow)
variable {δ r z τ' i' x' b' j k' l h : Fin n}
variable {u : Fin n}

open private Five.registeredClosed from Hub.CodeSiteSeedImage

def MeetsFirst (Ω : List (HF.Formula 1)) :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 19 → Fin n},
    Force.extend f (context (setupTheory Ω)) Γ →
    Order.Compose.Joint.Ordinals.Inputs Γ → Ready Γ rules → Ready Γ Collect.rules →
    ∀ g X U V h u, First Γ f g X U V h u → ∀ τ t,
      Pf Γ (.mem τ (f 15)) 0 → Pf Γ (coordinateF τ) 0 → Meeting Γ f g u τ t

theorem firstValidOfMeeting (paid : ∀ r ∈ Collect.rules, closedAtInput r.sentence ∈ Ω)
    (meet : MeetsFirst Ω) : FirstValid Ω := by
  intro n Γ f i l a g X U V h u z
  have c : Ready Γ Collect.rules := fun r hr =>
    Five.registeredClosed i (setupKept (paid r hr))
  obtain ⟨r,rank⟩ := z.support i l c
  apply pad (d:=2^248+86) _ (by decide)
  refine Order.Compose.build (d:=2^248) (pad rank (by decide))
    (pad rank (by decide)) (pad r.pf (by decide)) ?_
  intro m Δ j v τ t lt coord test
  have h : Meeting Δ (j ∘ f) (j g) (j u) τ t := meet (Force.comp i v) (l.map v) (a.map v) (c.map v) _ _ _ _ _ _
    (z.map v) τ t lt coord
  exact (z.map v).consistent lt coord test h

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseOriginFirst

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseSelector
section


/-! # Projection to the selector order

The selector already belongs to the lower level, so its own restriction
is itself. Restrict the comparison to that level and then package the
corresponding initial segment of the given history.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit
open Force (Pf get carry pad ap)
open private Line.rename_comp Line.rename_and Line.rename_ex Line.rename_number
  from Hub.ClassCost
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Q5Bounds.Theory (ordinalFormula)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin 19 → Fin n} {b x c L N : Fin n}

open Q5Bounds.Choice.SetForcing.Term (rowF hasF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open GraphKit.Orders (stepF dep_fire inLevelF cutF dep_cut)
open Q5Bounds.Frontend.SetProof.Decide
variable {M V H B D η e w τ i p y a δ T g t ρ U C : Fin n} {Q : HF.Formula n}

open GraphKit.Orders (coordinateF dep_coord dep_in)
open GraphKit.Orders (regularF)
variable {s r : Fin n}
variable {θ α β j x' a' b' : Fin n}

open GraphKit.Orders (relationF)
open PinBuild
open private Five.inRank Five.fixedLow from Hub.CodeSiteChooseFire
open private Order.recordFits from Hub.CodeEquationForward

theorem projectStep (k : Ground Γ) (reg : Pf Γ (regularF s) 512)
    (st : Pf Γ (.mem s τ) 0) (co : Pf Γ (coordinateF τ) 0)
    (src : Pf Γ (Pin.carrier B s) 48) (p0 : Pf Γ (.mem p B) 0)
    (u : Pf Γ (stepF g τ t p) 0) (v : Pf Γ (cutF t s j) 0) :
    Pf Γ (stepF g s j p) (2^157+2^101+123) := by
  let P := cutF p s p
  have low := Five.fixedLow k (ordinal reg) (pad (Five.inRank src p0) (by decide))
  have a := orderedStep (g:=g) (t:=s) (s:=τ) (x:=t) (y:=p) (a:=j) (b:=p)
    (k.push P) (extra P reg) (pad (extra P (regularAt co)) (by decide))
    (extra P st) (extra P u) ((rawOfMember src p0).under P)
    ⟨pad (extra P v) (by decide),Order.Compose.small (dep_cut ..)⟩
    ⟨get List.mem_cons_self,Order.Compose.small (dep_cut ..)⟩
  exact pad (a.inlineProof low) (by decide)

theorem projectSelector (k : Ground Γ) (reg : Pf Γ (regularF s) 512)
    (big : Pf Γ (regularF δ) 512) (hist : Pf Γ (Order.history g δ) 0)
    (st : Pf Γ (.mem s τ) 0) (td : Pf Γ (.mem τ δ) 0)
    (co : Pf Γ (coordinateF τ) 0) (src : Pf Γ (Pin.carrier B s) 48)
    (p0 : Pf Γ (.mem p B) 0) (u : Pf Γ (stepF g τ t p) 0) (v : Pf Γ (cutF t s j) 0) :
    Pf Γ (relationF s j p) (2^158) := by
  let P := HF.Formula.mem s δ
  have a := projectStep k reg st co src p0 u v
  have r := historyCut (t:=s) (extra P big) (get List.mem_cons_self)
    (pad (extra P hist) (by decide))
  have z := r.inlineProof (Order.Compose.trans (ordinal big) td st)
  exact pad (Order.introduce (z.andI a (Order.recordFits g s j p))) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseSelector

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseMeetMove
section



/-! # The common selector for a pair of active rows

For the first mix take s=u, η=λ and δ=v. Both rows come from
selectors p,p' since the old head is empty. At the test (τ,t),
the guard inclusions give η∈τ and t below both selectors.
Restrict to s. Each selector lies in V_s, so j=t|s is below
both of them in the source order, and in particular j∈B.

Transport the order *table* R using the graph edge s ↦ δ. Its
definition gives the table S at δ. A second use with the carriers
gives B ↦ D. Downward closure therefore supplies a single z=Y(j).
The registered move clause for entry sends each source order edge
(j,p) to (z,Y(p)) in S. Read both edges on the same history g.

For the first head take a=j|κ. Its rank puts it in the fixed
region. Moving this cut on the edges j ↦ z, κ ↦ η, a ↦ a gives
z|η=a. Since a ⊆ j ⊆ t, shrinking the step t≤t shows t≤j and t≤a.
These are exactly the extra two comparisons in the trigger rule:
from the lower test on M, the trigger at τ yields the lower test on z.
Applying the two transported order edges at this common test then
gives equality of the active values, by MeetTest.same. No upper
validity of M is assumed anywhere in this argument.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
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

open Q5Bounds.Choice.SetForcing.Term (rowF hasF unionF)
open GraphKit.Orders (regularF cutF inLevelF dep_in dep_cut)
variable {M V H B D η e w τ i p y a : Fin n}
open GraphKit.Orders (relationF stepF dep_relation dep_step dep_triple)
open Decide PinBuild
open GroundRules (Rule Ready)
open private renameId from Hub.CodeSetBlock
variable {s t X Y U v k g : Fin n} {Q : HF.Formula n}

open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Q5Bounds.Choice.SetForcing.Term (consistentF)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
open GraphKit.Orders (dep_fire dep_con coordinateF)
open Greatest.Permutation (Row openRow)
variable {δ r z τ' i' x' b' j k' l h : Fin n}
variable {R S y' p' u : Fin n}
open Source.Forcing.Realize (tests)
open Measure.Pinned (Registry)
open private Five.arrows Five.Arrows Five.Arrows.gr Five.Arrows.down
  Five.Arrows.first Five.Arrows.second Five.eqs Five.carrierImages
  from Hub.CodeSiteChooseFire

structure Winning (Γ : List (HF.Formula n)) (g B D e s δ η τ t y y' l z : Fin n) : Prop where
  source : Pf Γ (.mem l B) 0
  image : Pf Γ (.mem z D) 0
  linked : Pf Γ (entry e l z) 0
  later : Pf Γ (.mem η τ) 0
  cut : Pf Γ (cutF t s l) 0
  below : Pf Γ (stepF g τ t l) 0
  left : Pf Γ (stepF g δ z y) (2^245)
  right : Pf Γ (stepF g δ z y') (2^245)

theorem Winning.map {j : Fin n → Fin m} (u : Winning Γ g B D e s δ η τ t y y' l z)
    (v : Force.extend j Γ Δ) :
    Winning Δ (j g) (j B) (j D) (j e) (j s) (j δ) (j η) (j τ) (j t)
      (j y) (j y') (j l) (j z) := by
  have h := carry v u.cut
  rw [renCut] at h
  exact ⟨carry v u.source,carry v u.image,carry v u.linked,carry v u.later,h,
    stepCarry v u.below,stepCarry v u.left,stepCarry v u.right⟩

open private Measure.Pinned.Signed.sendTri Measure.Pinned.Signed.tri
  from Hub.ForcingJointCut

theorem transportOrder (i : Force.extend f (context (setupTheory Ω)) Γ)
    (src : Five.Table Γ B R s) (dst : Five.Table Γ D S δ)
    (sd : Pf Γ (entry (f 10) s δ) 512)
    (lz : Pf Γ (entry (f 10) l z) 0)
    (py : Pf Γ (entry (f 10) p y) 12500)
    (pr : Pf Γ (entry R l p) (2^160)) :
    Pf Γ (entry S z y) (2^160+98) := by
  let Φ := entry (0 : Fin 3) 1 2
  have m : Clause.move Φ ∈ tests.clauses := List.mem_append_left _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
  have r := Five.arrows (j:=graphMap f) (graphFacts i).2
  have H := Five.Arrows.gr r
  have im := H.maps (Five.eqs i) Measure.Pinned.orderDef (h:=1024) (by decide)
    (u:=s) (v:=δ) (z:=R) (j:=S)
    (pad sd (by decide)) (pad src.order (by decide)) (pad dst.order (by decide))
  exact Measure.Pinned.Signed.sendTri (h:=2^160) H m (of_decide_eq_true rfl)
    (by decide) (x:=R) (x':=S) (y:=l) (y':=z) (z:=p) (z':=y)
    (pad im (by decide)) (pad lz (by decide)) (pad py (by decide)) pr

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseMeetMove

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseMeetProject
section


/-! Projection to a common smaller selector, and transfer back to the
same history at the image stage. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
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

open Q5Bounds.Choice.SetForcing.Term (rowF hasF unionF)
open GraphKit.Orders (regularF cutF inLevelF dep_in dep_cut)
variable {M V H B D η e w τ i p y a : Fin n}
open GraphKit.Orders (relationF stepF dep_relation dep_step dep_triple)
open Decide PinBuild
open GroundRules (Rule Ready)
open private renameId from Hub.CodeSetBlock
variable {s t X Y U v k g : Fin n} {Q : HF.Formula n}

open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Q5Bounds.Choice.SetForcing.Term (consistentF)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
open GraphKit.Orders (dep_fire dep_con coordinateF)
open Greatest.Permutation (Row openRow)
variable {δ r z τ' i' x' b' j k' l h : Fin n}
variable {R S y' p' u : Fin n}
open Source.Forcing.Realize (tests)
open Measure.Pinned (Registry)
open private Five.arrows Five.Arrows Five.Arrows.gr Five.Arrows.down
  Five.Arrows.first Five.Arrows.second Five.eqs Five.carrierImages
  from Hub.CodeSiteChooseFire

open private Five.atHistory from Hub.ForcingCrossStep
open private Order.recordFits from Hub.CodeEquationForward

theorem moveTable {j : Fin n → Fin m} (v : Force.extend j Γ Δ) (T : Five.Table Γ B R s) :
    Five.Table Δ (j B) (j R) (j s) := by
  have a := carry v T.order
  rw [Pin.relation,Line.rename_comp,SetArithmetic.two_map] at a
  have u := carry v T.dc
  rw [Line.rename_comp,SetArithmetic.three_map] at u
  exact ⟨carryCarrier v T.carrier,a,u⟩

theorem Active.project (a : Active Γ g B D η e τ t i x p y) (top : Stage Γ g δ V)
    (reg : Pf Γ (regularF s) 512) (st : Pf Γ (.mem s τ) 0)
    (lt : Pf Γ (.mem τ δ) 0) (co : Pf Γ (coordinateF τ) 0)
    (src : Five.Table Γ B R s) (cut : Pf Γ (cutF t s l) 0) :
    Pf Γ (relationF s l p) (2^159) := by
  let P := HF.Formula.mem p B
  let A := stepF g τ t p
  have v := Force.comp (Joint.push Γ P) (Joint.push (P :: Γ) A)
  have K := top.map v
  have h := projectSelector K.ground (extra A (extra P reg)) (pad K.regular (by decide))
    K.history (carry v st) (carry v lt) (extra A (extra P co)) (extra A (extra P src.carrier))
    (p:=p) (t:=t) (j:=l) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
    (extra A (extra P cut))
  exact pad ((h.inlineProof (extra P a.below)).inlineProof a.selector) (by decide)

theorem firstMember (src : Five.Table Γ B R s) (h : Pf Γ (relationF s l p) (2^159)) :
    Pf Γ (.mem l B) (2^160) := by
  let P := Order.record 0 s.succ l.succ p.succ
  have v := added P Γ
  have e : Hit Γ (ex P) (2^159) := ⟨h,Order.Compose.small (dep_relation ..)⟩
  have a := stepSelf (g:=0) (s:=s.succ) (x:=l.succ) (y:=p.succ) e.opened.right.pf
  have r := Order.introduce (e.opened.left.pf.andI a (Order.recordFits 0 s.succ l.succ l.succ))
  have m := ap (readCarrier (carryCarrier v src.carrier) l.succ).2 r
  exact pad (e.elim (p:=.mem l B) (e:=512) (done (pad m (by decide)))
    (of_decide_eq_true rfl)) (by decide)

theorem Active.transport (a : Active Γ g B D η (f 10) τ t i x p y)
    (ext : Force.extend f (context (setupTheory Ω)) Γ)
    (top : Stage Γ g δ V)
    (src : Five.Table Γ B R s) (dst : Five.Table Γ D S δ)
    (sd : Pf Γ (entry (f 10) s δ) 512)
    (lz : Pf Γ (entry (f 10) l z) 0)
    (u : Pf Γ (relationF s l p) (2^159)) :
    Pf Γ (stepF g δ z y) (2^231) := by
  have pp := ap (readCarrier src.carrier p).1 a.selector
  have order := writeOrder ext src.order u (pad pp (by decide))
  have high := transportOrder ext src dst sd lz a.linked (pad order (by decide))
  let A := entry S z y
  let P := relationF δ z y
  have j := Joint.push Γ A
  have k := Force.comp j (Joint.push (A :: Γ) P)
  have r := readOrder (x:=z) (y:=y) (Force.comp ext j)
    (extra A dst.order) (get List.mem_cons_self)
  have v := Five.atHistory (x:=z) (y:=y) (Force.comp ext k)
    (pad (extra P (extra A top.regular)) (by decide))
    (pad (extra P (extra A top.history)) (by decide)) (get List.mem_cons_self)
  exact pad ((v.inlineProof r).inlineProof high) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseMeetProject

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseMeetCut
section


/-! Open t|s at the actual lower test. Both the selector and its later
cut belong to the live comparison at τ by right-side inclusion. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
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

open Q5Bounds.Choice.SetForcing.Term (rowF hasF unionF)
open GraphKit.Orders (regularF cutF inLevelF dep_in dep_cut)
variable {M V H B D η e w τ i p y a : Fin n}
open GraphKit.Orders (relationF stepF dep_relation dep_step dep_triple)
open Decide PinBuild
open GroundRules (Rule Ready)
open private renameId from Hub.CodeSetBlock
variable {s t X Y U v k g : Fin n} {Q : HF.Formula n}

open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Q5Bounds.Choice.SetForcing.Term (consistentF)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
open GraphKit.Orders (dep_fire dep_con coordinateF)
open Greatest.Permutation (Row openRow)
variable {δ r z τ' i' x' b' j k' l h : Fin n}
variable {R S y' p' u : Fin n}
open Source.Forcing.Realize (tests)
open Measure.Pinned (Registry)
open private Five.arrows Five.Arrows Five.Arrows.gr Five.Arrows.down
  Five.Arrows.first Five.Arrows.second Five.eqs Five.carrierImages
  from Hub.CodeSiteChooseFire
open private guardRank from Hub.ForcingJointGuardedRowRank
open private Pin.existsAt from Hub.ForcingMeasureRegistryMap

theorem belowCut (k : Ground Γ) (co : Pf Γ (coordinateF τ) 0)
    (u : Pf Γ (stepF g τ t p) 0) (v : Pf Γ (cutF p s l) 0) :
    Pf Γ (stepF g τ t l) (2^120+86) := by
  have q : Hit Γ (cutF p s l) 0 := ⟨v,Order.Compose.small (dep_cut ..)⟩
  have inc : Pf Γ (Order.Compose.sub l p) 57 :=
    pad ((done q.fresh.left.start.left.pf).imp.all (of_decide_eq_true rfl)) (by decide)
  have rank := guardRank k (pad (ordOfReg (regularAt co)) (by decide))
    (pad (unpack u).right.left.pf (by decide)) inc
  exact Joint.shrink (pad u (by decide)) (pad inc (by decide)) rank

private theorem shaved (k : Ground Γ) (co : Pf Γ (coordinateF τ) 0)
    (u : Pf Γ (stepF g τ t p) (2^121)) (v : Pf Γ (cutF t s l) 0) :
    Pf Γ (stepF g τ t l) (2^122) := by
  let P := stepF g τ t t
  have a := belowCut (g:=g) (t:=t) (p:=t) (k.push P) (extra P co)
    (get List.mem_cons_self) (extra P v)
  exact pad (a.inlineProof (stepSelf u)) (by decide)

theorem withCutAt (c : Pf Γ (ex (cutF t.succ s.succ 0)) (2^220)) (sz : depth Q ≤ 430)
    (use : ∀ {m} {Δ : List (HF.Formula m)} {j : Fin n → Fin m}, Force.extend j Γ Δ →
      ∀ l, Pf Δ (cutF (j t) (j s) l) 0 → Pf Δ (rename j Q) d) :
    Pf Γ Q (d+2^221) := by
  have h : Hit Γ (ex (cutF t.succ s.succ 0)) (2^220) :=
    ⟨c,by rw [depth_ex]; have r := dep_cut t.succ s.succ 0; omega⟩
  have a := use (added (cutF t.succ s.succ 0) Γ) 0 h.opened.pf
  exact pad (h.elim (e:=d) (done a) sz) (by omega)

theorem Active.withCut (a : Active Γ g B D η e τ t i x p y)
    (k : Ground Γ) (reg : Pf Γ (regularF s) 512)
    (sm : Pf Γ (.mem s η) 566) (co : Pf Γ (coordinateF τ) 0) (sz : depth Q ≤ 430)
    (use : ∀ {m} {Δ : List (HF.Formula m)} {j : Fin n → Fin m}, Force.extend j Γ Δ →
      ∀ l, Pf Δ (.mem (j s) (j τ)) 0 → Pf Δ (.mem (j η) (j τ)) 0 →
      Pf Δ (cutF (j t) (j s) l) 0 → Pf Δ (stepF (j g) (j τ) (j t) l) 0 →
      Pf Δ (rename j Q) d) : Pf Γ Q (d+2^222) := by
  let P := HF.Formula.mem s τ
  let R := HF.Formula.mem η τ
  let Δ := R :: P :: Γ
  have v := Force.comp (Joint.push Γ P) (Joint.push (P :: Γ) R)
  have st : Pf Δ P 0 := get (.tail _ List.mem_cons_self)
  have reg₀ := pad (regularAt co) (show 24 ≤ 512 by decide)
  have z := Pin.existsAt (k.map v) (extra R (extra P reg)) (extra R (extra P reg₀))
    (pad st (by decide)) t
  have h : Pf Δ Q (2^122+d+2^221) := by
    refine withCutAt z sz ?_
    intro m Ξ f j l cut
    let A := stepF (f g) (f τ) (f t) l
    have ext := Force.comp v j
    have jc := carry ext co
    rw [renCoord] at jc
    have r := shaved (k.map ext) jc (stepCarry ext a.below) cut
    have b := use (Force.comp ext (Joint.push Ξ A)) l (extra A (carry j st))
      (extra A (carry j (get (u:=R) List.mem_cons_self))) (extra A cut) (get List.mem_cons_self)
    exact b.inlineProof r
  exact pad ((h.inlineProof (extra P a.later)).inlineProof
    (Order.Compose.trans (ordinal reg₀) a.later sm)) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseMeetCut

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseMeetLink
section


/-! Choose one common image. Once chosen, the same reference is used
on both sides, including in the proof it lies in the target carrier. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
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

open Q5Bounds.Choice.SetForcing.Term (rowF hasF unionF)
open GraphKit.Orders (regularF cutF inLevelF dep_in dep_cut)
variable {M V H B D η e w τ i p y a : Fin n}
open GraphKit.Orders (relationF stepF dep_relation dep_step dep_triple)
open Decide PinBuild
open GroundRules (Rule Ready)
open private renameId from Hub.CodeSetBlock
variable {s t X Y U v k g : Fin n} {Q : HF.Formula n}

open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Q5Bounds.Choice.SetForcing.Term (consistentF)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
open GraphKit.Orders (dep_fire dep_con coordinateF)
open Greatest.Permutation (Row openRow)
variable {δ r z τ' i' x' b' j k' l h : Fin n}
variable {R S y' p' u : Fin n}
open Source.Forcing.Realize (tests)
open Measure.Pinned (Registry)
open private Five.arrows Five.Arrows Five.Arrows.gr Five.Arrows.down
  Five.Arrows.first Five.Arrows.second Five.eqs Five.carrierImages
  from Hub.CodeSiteChooseFire
open private Order.recordFits from Hub.CodeEquationForward

theorem withLinked (ext : Force.extend f (context (setupTheory Ω)) Γ)
    (src : Five.Table Γ B R s) (dst : Five.Table Γ D S δ)
    (sd : Pf Γ (entry (f 10) s δ) 512) (v : Pf Γ (relationF s l p) (2^159))
    (sz : depth Q ≤ 430)
    (use : ∀ {m} {Δ : List (HF.Formula m)} {j : Fin n → Fin m}, Force.extend j Γ Δ →
      ∀ z, Pf Δ (.mem (j l) (j B)) 0 → Pf Δ (entry (j (f 10)) (j l) z) 0 →
      Pf Δ (rename j Q) d) : Pf Γ Q (d+2^161) := by
  have r := Five.arrows (j:=graphMap f) (graphFacts ext).2
  have H := Five.Arrows.gr r
  have im := H.maps (Five.eqs ext) Measure.Pinned.carrierDef (h:=1024) (by decide)
    (u:=s) (v:=δ) (z:=B) (j:=D)
    (pad sd (by decide)) (pad src.carrier (by decide)) (pad dst.carrier (by decide))
  let P := HF.Formula.mem l B
  let E := entry (f 10).succ l.succ 0
  have i := Joint.push Γ P
  have l₀ : Pf (P :: Γ) P 0 := get List.mem_cons_self
  have w : Hit (P :: Γ) (ex E) (2^105) :=
    ⟨Five.carrierImages (u:=B) (v:=D) (e:=f 10) (Five.Arrows.down r) im i l
      (pad l₀ (by decide)),of_decide_eq_true rfl⟩
  have j := added E (P :: Γ)
  have m := use (Force.comp i j) 0 (carry j l₀) w.opened.pf
  have c := w.elim (p:=Q) (e:=d) (done m) sz
  exact pad (c.inlineProof (firstMember src v)) (by omega)

theorem imageMember (top : Stage Γ g δ V) (dst : Five.Table Γ D S δ)
    (v : Pf Γ (stepF g δ z y) (2^231)) : Pf Γ (.mem z D) (2^231+267) := by
  have p := Order.introduce (top.history.andI (stepSelf v) (Order.recordFits g δ z z))
  exact ap (readCarrier dst.carrier z).2 p

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseMeetLink

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseMeet
section



/-! Both mixes can use the same proof that an active pair admits
a common selector and a common upper image. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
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

open Q5Bounds.Choice.SetForcing.Term (rowF hasF unionF)
open GraphKit.Orders (regularF cutF inLevelF dep_in dep_cut)
variable {M V H B D η e w τ i p y a : Fin n}
open GraphKit.Orders (relationF stepF dep_relation dep_step dep_triple)
open Decide PinBuild
open GroundRules (Rule Ready)
open private renameId from Hub.CodeSetBlock
variable {s t X Y U v k g : Fin n} {Q : HF.Formula n}

open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Q5Bounds.Choice.SetForcing.Term (consistentF)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
open GraphKit.Orders (dep_fire dep_con coordinateF)
open Greatest.Permutation (Row openRow)
variable {δ r z τ' i' x' b' j k' l h : Fin n}
variable {R S y' p' u : Fin n}
open Source.Forcing.Realize (tests)
open Measure.Pinned (Registry)
open private Five.arrows Five.Arrows Five.Arrows.gr Five.Arrows.down
  Five.Arrows.first Five.Arrows.second Five.eqs Five.carrierImages
  from Hub.CodeSiteChooseFire

set_option maxHeartbeats 200000 in
theorem withMeet (ext : Force.extend f (context (setupTheory Ω)) Γ)
    (K : Stage Γ g δ V) (src : Five.Table Γ B R s) (dst : Five.Table Γ D S δ)
    (reg : Pf Γ (regularF s) 512) (small : Pf Γ (.mem s η) 566)
    (sd : Pf Γ (entry (f 10) s δ) 512) (lt : Pf Γ (.mem τ δ) 0)
    (co : Pf Γ (coordinateF τ) 0)
    (a : Active Γ g B D η (f 10) τ t h x p y)
    (b : Active Γ g B D η (f 10) τ t h x' p' y')
    (sz : depth Q ≤ 430)
    (use : ∀ {m} {Δ : List (HF.Formula m)} {j : Fin n → Fin m}, Force.extend j Γ Δ →
      ∀ l z, Winning Δ (j g) (j B) (j D) (j (f 10)) (j s) (j δ) (j η) (j τ) (j t)
        (j y) (j y') l z → Pf Δ (rename j Q) d) : Pf Γ Q (d+2^232) := by
  apply pad (d:=2^231+267+d+2^161+2^222) _ (by omega)
  refine a.withCut K.ground reg small co sz ?_
  intro m Δ j v l st later cut below
  have c := carry v co
  have r := carry v reg
  rw [renCoord] at c
  rw [renReg] at r
  have l₀ := (a.map v).project (K.map v) r st (carry v lt) c (moveTable v src) cut
  have l₁ := (b.map v).project (K.map v) r st (carry v lt) c (moveTable v src) cut
  have sz' : depth (rename j Q) ≤ 430 := by rw [depth_rename]; exact sz
  refine withLinked (Force.comp ext v) (moveTable v src) (moveTable v dst)
    (carry v sd) l₀ sz' ?_
  intro m' Ξ j' v' z lB ez
  rw [Line.rename_comp]
  have w := Force.comp v v'
  have L := carry v' l₀
  have R := carry v' l₁
  rw [renameRelation] at L R
  have left := (a.map w).transport (Force.comp ext w) (K.map w) (moveTable w src)
    (moveTable w dst) (carry w sd) ez L
  have right := (b.map w).transport (Force.comp ext w) (K.map w) (moveTable w src)
    (moveTable w dst) (carry w sd) ez R
  have zD := imageMember (K.map w) (moveTable w dst) left
  let P := HF.Formula.mem z ((j' ∘ j) D)
  have c := carry v' cut
  rw [renCut] at c
  have b₀ := use (Force.comp w (Joint.push Ξ P)) (j' l) z
    ⟨extra P lB,get List.mem_cons_self,extra P ez,extra P (carry v' later),
      extra P c,extra P (stepCarry v' below),pad (extra P left) (by decide),
      pad (extra P right) (by decide)⟩
  exact b₀.inlineProof zD

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseMeet

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseSecondCuts
section


/-! # The lower left and lower right restrictions form a graph edge -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit
open Force (Pf get carry pad ap)
open private Line.rename_comp Line.rename_and Line.rename_ex Line.rename_number
  from Hub.ClassCost
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Q5Bounds.Theory (ordinalFormula)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin 19 → Fin n} {b x c L N : Fin n}

open Q5Bounds.Choice.SetForcing.Term (rowF hasF unionF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open GraphKit.Orders (stepF dep_fire inLevelF cutF dep_cut)
open Q5Bounds.Frontend.SetProof.Decide
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
variable {M V H B D η e w τ i p y a δ T g t ρ U C : Fin n} {Q : HF.Formula n}

open GraphKit.Orders (dep_con coordinateF)
open Q5Bounds.Choice.SetForcing.Term (consistentF)
open GroundRules (Ready)
open private Five.registeredClosed from Hub.CodeSiteSeedImage
variable {X h u q : Fin n}

open PinBuild
open private Five.arrows Five.Arrows Five.Arrows.gr Five.Arrows.down
  Five.Arrows.second Five.eqs Five.carrierImages
  from Hub.CodeSiteChooseFire
open private renameId from Hub.CodeSetBlock
variable {l z : Fin n}

private theorem restrictedAt {j : Fin 8 → Fin n} (r : Five.Arrows Γ j)
    (eqs : Measure.Pinned.Equality Γ)
    (src : Pf Γ (Pin.carrier B (j 2)) 48) (dst : Pf Γ (Pin.carrier D (j 5)) 48)
    (hp : Pf Γ (.mem p B) 0) (linked : Pf Γ (entry (j 0) l z) 0)
    (left : Pf Γ (cutF l (j 2) p) 0) (right : Pf Γ (cutF z (j 5) y) 0) :
    Pf Γ (entry (j 0) p y) (2^105+48) := by
  have H := Five.Arrows.gr r
  have im := H.maps eqs Measure.Pinned.carrierDef (h:=1024) (by decide)
    (u:=j 2) (v:=j 5) (z:=B) (j:=D)
    (pad (Five.Arrows.second r) (by decide)) (pad src (by decide)) (pad dst (by decide))
  have self : Force.extend id Γ Γ := fun p h => by rw [renameId]; exact h
  have has := Five.carrierImages (u:=B) (v:=D) (e:=j 0)
    (Five.Arrows.down r) im self p (pad hp (by decide))
  exact Five.commutePoint (e:=j 0) (t:=j 2) (u:=j 5) (p:=l) (y:=z)
    (a:=p) (b:=y) H eqs (Five.Arrows.second r) has linked left right

attribute [local irreducible] anchor matrix Pin.carrier cutF
private theorem restrictedImage (ext : Force.extend f (context (setupTheory Ω)) Γ)
    (hp : Pf Γ (.mem p (f 8)) 0) (linked : Pf Γ (entry (f 10) l z) 0)
    (left : Pf Γ (cutF l (f 12) p) 0) (right : Pf Γ (cutF z (f 15) y) 0) :
    Pf Γ (entry (f 10) p y) (2^105+48) := by
  have r := Five.arrows (j:=graphMap f) (graphFacts ext).2
  exact restrictedAt (j:=graphMap f) (B:=f 8) (D:=f 2) (p:=p) (l:=l) (z:=z) (y:=y)
    r (Five.eqs ext) (tables ext).u.carrier (tables ext).v.carrier hp linked left right

theorem withMiddleCut (ext : Force.extend f (context (setupTheory Ω)) Γ)
    (lv : Pf Γ (.mem l (f 4)) 0) (zv : Pf Γ (.mem z (f 0)) 0)
    (lz : Pf Γ (entry (f 10) l z) 0) (sz : depth Q ≤ 430)
    (use : ∀ {m} {Δ : List (HF.Formula m)} {j : Fin n → Fin m}, Force.extend j Γ Δ →
      ∀ p y, Pf Δ (.mem p (j (f 8))) 0 → Pf Δ (.mem y (j (f 2))) 0 →
      Pf Δ (entry (j (f 10)) p y) 0 →
      Pf Δ (cutF (j l) (j (f 12)) p) 0 → Pf Δ (cutF (j z) (j (f 15)) y) 0 →
      Pf Δ (rename j Q) d) : Pf Γ Q (d+2^223) := by
  have k := (groundAt Ω).map ext
  have data := threeCuts k (graphFacts ext).1 (tables ext)
  have self : Force.extend id Γ Γ := fun p h => by rw [renameId]; exact h
  have cuts := Pin.four (a:=graphMap f) k (graphFacts ext).1
  apply pad (d:=2^100+2311+(2^100+2311+(2^105+48+d))+2^221+2^221) _ (by omega)
  refine withCutAt (s:=f 12) (cuts.2.1 self l) sz ?_
  intro m Δ j v p left
  have smaller : depth (rename j Q) ≤ 430 := by rw [depth_rename]; exact sz
  refine withCutAt (s:=j (f 15)) (cuts.2.2.2 v (j z)) smaller ?_
  intro m' Δ' j' v' y right
  have w := Force.comp v v'
  have a := carry v' left
  rw [renCut] at a
  have b := (data.1.map w).point (carry w lv) a
  have c := (data.2.2.map w).point (carry w zv) right
  let P := HF.Formula.mem (j' p) (j' (j (f 8)))
  let Y := HF.Formula.mem y (j' (j (f 2)))
  let E := entry (j' (j (f 10))) (j' p) y
  have i := Joint.push Δ' P
  have q : Pf (P :: Δ') P 0 := get List.mem_cons_self
  have r := restrictedImage (l:=j' (j l)) (z:=j' (j z)) (p:=j' p) (y:=y)
    (Force.comp ext (Force.comp w i)) q (extra P (carry w lz)) (extra P a) (extra P right)
  have ix := Force.comp i (Force.comp (Joint.push _ Y) (Joint.push _ E))
  have out := use (Force.comp w ix) (j' p) y (extra E (extra Y q))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
    (extra E (extra Y (extra P a))) (extra E (extra Y (extra P right)))
  rw [Line.rename_comp]
  exact ((out.inlineProof (extra Y r)).inlineProof (extra P c)).inlineProof b

open private Five.inRank Five.fixedLow from Hub.CodeSiteChooseFire
open private Decide.NameChild.existsLevel from Hub.CodeFamilyCheckFirst
open GraphKit.Orders (regularF)
variable {s r : Fin n}

theorem projectEarlier (k : Ground Γ)
    (reg : Pf Γ (regularF η) 512) (low : Pf Γ (.mem s η) 566)
    (st : Pf Γ (.mem η τ) 0) (co : Pf Γ (coordinateF τ) 0)
    (src : Pf Γ (Pin.carrier B s) 48) (p0 : Pf Γ (.mem p B) 0)
    (u : Pf Γ (stepF g τ t p) 0) (v : Pf Γ (cutF t η r) 0) :
    Pf Γ (stepF g η r p) (2^158) := by
  let P := cutF p η p
  have lev := levelExists (unpack u).left.pf st
  have rank := Order.Compose.mono k (ordinal reg) lev low (Five.inRank src p0)
  have fixed := Five.fixedLow k (ordinal reg) rank
  have a := orderedStep (g:=g) (t:=η) (s:=τ) (x:=t) (y:=p) (a:=r) (b:=p)
    (k.push P) (extra P reg) (pad (extra P (regularAt co)) (by decide))
    (extra P st) (extra P u) ((rawOfMember src p0).under P)
    ⟨pad (extra P v) (by decide),Order.Compose.small (dep_cut ..)⟩
    ⟨get List.mem_cons_self,Order.Compose.small (dep_cut ..)⟩
  exact pad (a.inlineProof fixed) (by decide)
end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseSecondCuts

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseSecond
section


/-! # The second mixed condition needs agreement of firings and the two triggers

Both the retained and the new part of the mixed set are present here.
The common support bound, rank and all row typings come from Second.support;
the trigger proof can use the resulting step before proving either law.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit
open Force (Pf get carry pad ap)
open private Line.rename_comp Line.rename_and Line.rename_ex Line.rename_number
  from Hub.ClassCost
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Q5Bounds.Theory (ordinalFormula)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin 19 → Fin n} {b x c L N : Fin n}

open Q5Bounds.Choice.SetForcing.Term (rowF hasF unionF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open GraphKit.Orders (stepF dep_fire inLevelF cutF dep_cut)
open Q5Bounds.Frontend.SetProof.Decide
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
variable {M V H B D η e w τ i p y a δ T g t ρ U C : Fin n} {Q : HF.Formula n}

open GraphKit.Orders (dep_con coordinateF)
open Q5Bounds.Choice.SetForcing.Term (consistentF)
open GroundRules (Ready)
open private Five.registeredClosed from Hub.CodeSiteSeedImage
variable {X h u q : Fin n}

def MeetsSecond (Ω : List (HF.Formula 1)) :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 19 → Fin n},
    Force.extend f (context (setupTheory Ω)) Γ →
    Joint.Ordinals.Inputs Γ → Ready Γ rules → Ready Γ Collect.rules →
    ∀ g X U V h u q, Second Γ f g X U V h u q → ∀ τ t,
      Pf Γ (.mem τ (f 16)) 0 → Pf Γ (coordinateF τ) 0 →
      Pf Γ (Order.Compose.test g q τ t) 0 → ∀ i x x',
        Pf Γ (fires g q τ t i x) 0 → Pf Γ (fires g q τ t i x') 0 →
        Pf Γ (.eq x x') (2^247+1088)

def AnswersSecond (Ω : List (HF.Formula 1)) :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 19 → Fin n},
    Force.extend f (context (setupTheory Ω)) Γ →
    Joint.Ordinals.Inputs Γ → Ready Γ rules → Ready Γ Collect.rules →
    ∀ g X U V h u q, Second Γ f g X U V h u q →
      Pf Γ (stepF g (f 16) q q) (2^249) → Pf Γ (answered f u q) (2^249)

theorem Second.consistent (z : Second Γ f g X U V h u q)
    (scope : Force.extend f (context (setupTheory Ω)) Γ)
    (laws : Joint.Ordinals.Inputs Γ) (ready : Ready Γ rules) (paid : Ready Γ Collect.rules)
    (meet : MeetsSecond Ω) (lt : Pf Γ (.mem τ (f 16)) 0) (coord : Pf Γ (coordinateF τ) 0)
    (test : Pf Γ (Order.Compose.test g q τ t) 0) : Pf Γ (consistentF g q q τ t) (2^248) := by
  let P := fires g.succ.succ q.succ.succ τ.succ.succ t.succ.succ 1 0
  let R := fires g.succ.succ.succ q.succ.succ.succ τ.succ.succ.succ t.succ.succ.succ 2 0
  let Θ := (Γ.map (rename Fin.succ)).map (rename Fin.succ)
  let v := Force.comp (Order.Compose.up Γ) (Order.Compose.up _)
  let k := Force.comp (Force.comp v (Joint.push Θ P)) (added R (P :: Θ))
  have c := carry k coord
  have a := carry k test
  rw [renCoord] at c
  rw [renTest] at a
  have p : Pf (P :: Θ) P 0 := get List.mem_cons_self
  have r := meet (Force.comp scope k) (laws.map k) (ready.map k) (paid.map k)
    _ _ _ _ _ _ _ (z.map k) _ _ (carry k lt) c a 2 1 0
    (carry (added R (P :: Θ)) p) (get List.mem_cons_self)
  exact pad (((done r).imp.all.imp.leftRight (done p).imp).all.all
    (Order.Compose.small (dep_con g q q τ t))) (by decide)

theorem secondValidOfMeeting (paid : ∀ r ∈ Collect.rules, closedAtInput r.sentence ∈ Ω)
    (meet : MeetsSecond Ω) (trigger : AnswersSecond Ω) : SecondValid Ω := by
  intro n Γ f i l a g X U V h u q z
  have c : Ready Γ Collect.rules := fun r hr =>
    Five.registeredClosed i (setupKept (paid r hr))
  have step : Pf Γ (stepF g (f 16) q q) (2^249) := by
    obtain ⟨r,rank⟩ := z.support i l c
    apply pad (d:=2^248+86) _ (by decide)
    refine Order.Compose.build (d:=2^248) (pad rank (by decide))
      (pad rank (by decide)) (pad r.pf (by decide)) ?_
    intro m Δ j v τ t lt coord test
    exact (z.map v).consistent (Force.comp i v) (l.map v) (a.map v) (c.map v)
      meet lt coord test
  exact ⟨step,trigger i l a c g X U V h u q z step⟩

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseSecond

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseTriggerCut
section


/-! # The mixed guard survives restriction

Recompute the row's rank against ρ in the opened frame. Since τ lies
strictly below ρ, this places the newly inserted row in the actual cut
of the mixed set.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit
open Force (Pf get carry pad ap)
open private Line.rename_comp Line.rename_and Line.rename_ex Line.rename_number
  from Hub.ClassCost
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Q5Bounds.Theory (ordinalFormula)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin 19 → Fin n} {b x c L N : Fin n}

open Q5Bounds.Choice.SetForcing.Term (rowF hasF unionF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open GraphKit.Orders (stepF dep_fire inLevelF cutF dep_cut)
open Q5Bounds.Frontend.SetProof.Decide
open Atoms.Equation (Unions)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
variable {M V H B D η e w τ i p y a δ T g t ρ U C : Fin n} {Q : HF.Formula n}

open private Order.Compose.Joint.regularRow from Hub.ForcingJointLift

theorem fireTailCut (laws : Joint.Ordinals.Inputs Γ) (pair : pairLaw n ∈ Γ) (un : Unions Γ)
    (K : CheckRank.Frame Γ τ T) (W : CheckRank.Frame Γ δ V)
    (lt : Pf Γ (.mem τ δ) 0) (ix : Pf Γ (.mem i τ) 0)
    (nx : Pf Γ (inLevelF x τ) 0) (na : Pf Γ (inLevelF a τ) 0)
    (np : Pf Γ (inLevelF p τ) 0) (h : Pf Γ (spec M V H B D η e) 0)
    (hp : Pf Γ (.mem p B) 0) (hy : Pf Γ (.mem y D) 0) (link : Pf Γ (entry e p y) 0)
    (later : Pf Γ (.mem η τ) 0) (src : Pf Γ (hasF y τ i x a) 0)
    (hist : Pf Γ (Order.history g δ) 0) (tp : Pf Γ (stepF g τ t p) 0)
    (ta : Pf Γ (stepF g τ t a) 0)
    (R : CheckRank.Frame Γ ρ U) (lr : Pf Γ (.mem τ ρ) 0)
    (cut : Pf Γ (cutF M ρ C) 0) :
    Pf Γ (fires g C τ t i x) (2^182) := by
  apply pad (d:=2^171+2^180) _ (by decide)
  refine withInserted laws pair un K W lt ix nx na np h hp hy link later src
    (Order.Compose.small (dep_fire ..)) ?_
  intro m Δ j ext b w union ib row live
  have low := Order.Compose.Joint.regularRow (R.map ext) (carry ext lr)
    (w:=w) (j:=j i) (y:=j x) (a:=b) ⟨row,of_decide_eq_true rfl⟩
    (carry ext ix) (Rank.carryIn ext nx) ib
  have v := ((Hit.mk cut (Order.Compose.small (dep_cut ..))).shiftCut ext).put
    (pad live (show 255 ≤ 2^148 by decide)) low
  have u := carry ext hist
  rw [renameHistory] at u
  rw [renFire]
  exact pad (fireGuard u (carry ext lt) (stepCarry ext tp) (stepCarry ext ta) union ib
    (contain v row)) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseTriggerCut

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseTriggerShift
section




/-! A test below the main comparison extends the selector at any later
coordinate. Restrict to the coordinate and compose in the same history. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit
open Force (Pf get carry pad ap)
open private Line.rename_comp Line.rename_and Line.rename_ex Line.rename_number
  from Hub.ClassCost
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Q5Bounds.Theory (ordinalFormula)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin 19 → Fin n} {b x c L N : Fin n}

open Q5Bounds.Choice.SetForcing.Term (rowF hasF unionF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open GraphKit.Orders (stepF dep_fire inLevelF cutF dep_cut)
open Q5Bounds.Frontend.SetProof.Decide
open Atoms.Equation (Unions)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
variable {M V H B D η e w τ i p y a δ T g t ρ U C : Fin n} {Q : HF.Formula n}

open GraphKit.Orders (coordinateF dep_coord dep_in regularF dep_step dep_con)
open PinBuild
variable {s r j u h X q z Y W : Fin n}
open private Five.inRank Five.fixedLow Five.gaps from Hub.CodeSiteChooseFire
open private Five.currentPair from Hub.CodeSiteChooseFire

/-- The trigger uses only the input theory. It works both with the five
retained pairs and at a local cutoff inside the expanded head context. -/
abbrev TriggerInputs (Ω : List (HF.Formula 1)) (Γ : List (HF.Formula n)) (o : Fin n) :=
  Order.Inputs (setupTheory Ω) Γ o

variable {o : Fin n}

theorem TriggerInputs.fromScope (scope : Force.extend f (context (setupTheory Ω)) Γ) :
    TriggerInputs Ω Γ (f 18) :=
  fun _ h => original scope _ (.tail _ h)

theorem TriggerInputs.map (scope : TriggerInputs Ω Γ o) {l : Fin n → Fin m}
    (j : Force.extend l Γ Δ) : TriggerInputs Ω Δ (l o) := by
  intro u hu
  have h := j _ (scope u hu)
  rw [Line.rename_comp] at h
  exact h

theorem TriggerInputs.pair (scope : TriggerInputs Ω Γ o) : pairLaw n ∈ Γ := by
  have p : closedAtInput (PureZFCore.sentence .pairing) ∈ setupTheory Ω := inputPairing _
  have h := scope _ p
  rw [closedAtInput,Line.rename_comp, show (fun _ : Fin 1 => o) ∘ Fin.elim0 =
    Fin.elim0 from funext fun i => i.elim0] at h
  exact h

theorem TriggerInputs.union (scope : TriggerInputs Ω Γ o) : Unions Γ := by
  have h := scope _ (unionAtInput Ω)
  rw [closedAtInput,Line.rename_comp, show (fun _ : Fin 1 => o) ∘ Fin.elim0 =
    Fin.elim0 from funext fun i => i.elim0] at h
  exact h

theorem unionsAt (scope : Force.extend f (context (setupTheory Ω)) Γ) : Unions Γ :=
  (TriggerInputs.fromScope scope).union

/-- A trigger only reads the pair and union laws and an order proof.
The latter may be checked over a smaller list of sentences at the
initial site, before installing the full verification theory. -/
structure TriggerBasis (Ω : List (HF.Formula 1)) (Γ : List (HF.Formula n)) (o : Fin n) : Prop where
  inputs : Order.Inputs Ω Γ o
  steps : Order.Steps Ω
  pair : pairLaw n ∈ Γ
  union : Unions Γ

theorem TriggerBasis.map (a : TriggerBasis Ω Γ o) {l : Fin n → Fin m}
    (j : Force.extend l Γ Δ) : TriggerBasis Ω Δ (l o) := by
  refine ⟨?_,a.steps,j _ a.pair,a.union.map j⟩
  intro u hu
  have h := j _ (a.inputs u hu)
  rw [Line.rename_comp] at h
  exact h

theorem TriggerInputs.basis (a : TriggerInputs Ω Γ o) :
    TriggerBasis (setupTheory Ω) Γ o :=
  ⟨a,Order.fromOrdinary (inputKept (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
      (setupOrder Ω),TriggerInputs.pair a,TriggerInputs.union a⟩

theorem nextStepOf (scope : TriggerBasis Ω Γ o)
    (Z : Stage Γ g τ T) (l : Pf Γ (stepF g τ r a) 64)
    (k : Pf Γ (stepF g τ a p) (2^158)) :
    Pf Γ (stepF g τ r p) (2^225+5) := by
  let σ : Fin 6 → Fin n := Fin.cases τ (Fin.cases g (Fin.cases r
    (Fin.cases a (Fin.cases p (fun _ => o)))))
  have u := carry (scope.inputs.fill σ rfl) scope.steps.compose
  simp only [rename,regularF,Line.rename_comp,renameHistory,renameStep] at u
  exact ap (ap (ap (ap (ap u Z.regular) Z.history) l) (stepSelf k)) k

theorem stepSelectorOf (scope : TriggerBasis Ω Γ o)
    (Z : Stage Γ g ρ U) (K : Stage Γ g τ T) (lt : Pf Γ (.mem τ ρ) 0)
    (sel : Pf Γ (stepF g ρ t p) 0) (test : Pf Γ (Order.Compose.test g t τ r) 0)
    (np : Pf Γ (inLevelF p τ) (2^100+1024)) (rp : Hit Γ (raw p) 203) :
    Pf Γ (stepF g τ r p) (2^225+53) := by
  let P := andF (cutF t.succ τ.succ 0) (tripleF g.succ τ.succ r.succ 0)
  have v : Hit Γ (ex P) 0 := ⟨test,Order.Compose.small (depthTest ..)⟩
  let i := added P Γ
  let R := cutF p.succ τ.succ p.succ
  let b := Joint.push (P :: Γ.map (rename Fin.succ)) R
  let e := Force.comp i b
  have h := Five.fixedLow Z.ground (pad (ordOfReg K.frame.reg) (by decide)) np
  have w := carry i h
  rw [renCut] at w
  have a := orderedStep (g:=g.succ) (s:=ρ.succ) (t:=τ.succ) (x:=t.succ) (y:=p.succ)
    (b:=p.succ) ((Z.map e).ground) (pad (K.map e).regular (by decide))
    (pad (Z.map e).regular (by decide)) (carry e lt) (stepCarry e sel) (rp.shiftRaw e)
    (v.opened.left.under R) ⟨get List.mem_cons_self,Order.Compose.small (dep_cut ..)⟩
  have l := ((Joint.historyRow (Z.map i).history (carry i lt) r.succ 0).left.ap v.opened.right.pf).pf
  refine v.elim (p:=stepF g τ r p) (e:=2^225+5) ?_ (Order.Compose.small (dep_step ..))
  rw [renameStep]
  exact done (nextStepOf (TriggerBasis.map scope i) (K.map i)
    (pad l (by decide)) (pad (a.inlineProof w) (by decide)))

theorem nextStepAt (scope : TriggerInputs Ω Γ o)
    (Z : Stage Γ g τ T) (l : Pf Γ (stepF g τ r a) 64)
    (k : Pf Γ (stepF g τ a p) (2^158)) :
    Pf Γ (stepF g τ r p) (2^225+5) :=
  nextStepOf (TriggerInputs.basis scope) Z l k

theorem stepSelectorAt (scope : TriggerInputs Ω Γ o)
    (Z : Stage Γ g ρ U) (K : Stage Γ g τ T) (lt : Pf Γ (.mem τ ρ) 0)
    (sel : Pf Γ (stepF g ρ t p) 0) (test : Pf Γ (Order.Compose.test g t τ r) 0)
    (np : Pf Γ (inLevelF p τ) (2^100+1024)) (rp : Hit Γ (raw p) 203) :
    Pf Γ (stepF g τ r p) (2^225+53) :=
  stepSelectorOf (TriggerInputs.basis scope) Z K lt sel test np rp

theorem nextStep (scope : Force.extend f (context (setupTheory Ω)) Γ)
    (Z : Stage Γ g τ T) (l : Pf Γ (stepF g τ r a) 64)
    (k : Pf Γ (stepF g τ a p) (2^158)) :
    Pf Γ (stepF g τ r p) (2^225+5) :=
  nextStepAt (TriggerInputs.fromScope scope) Z l k

theorem stepSelector (scope : Force.extend f (context (setupTheory Ω)) Γ)
    (Z : Stage Γ g ρ U) (K : Stage Γ g τ T) (lt : Pf Γ (.mem τ ρ) 0)
    (sel : Pf Γ (stepF g ρ t p) 0) (test : Pf Γ (Order.Compose.test g t τ r) 0)
    (np : Pf Γ (inLevelF p τ) (2^100+1024)) (rp : Hit Γ (raw p) 203) :
    Pf Γ (stepF g τ r p) (2^225+53) :=
  stepSelectorAt (TriggerInputs.fromScope scope) Z K lt sel test np rp

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseTriggerShift

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseTriggerLate
section


/-! # A common trigger for the full mix and its proper restrictions

Keep both restrictions explicit. The high branch is the only one that
needs a mixed row. The source guard is activated by the test, and the
selector was transported down to that very test. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit
open Force (Pf get carry pad ap)
open private Line.rename_comp Line.rename_and Line.rename_ex Line.rename_number
  from Hub.ClassCost
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Q5Bounds.Theory (ordinalFormula)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin 19 → Fin n} {b x c L N : Fin n}

open Q5Bounds.Choice.SetForcing.Term (rowF hasF unionF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open GraphKit.Orders (stepF dep_fire inLevelF cutF dep_cut)
open Q5Bounds.Frontend.SetProof.Decide
open Atoms.Equation (Unions)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
variable {M V H B D η e w τ i p y a δ T g t ρ U C : Fin n} {Q : HF.Formula n}

open GraphKit.Orders (coordinateF dep_coord dep_in regularF dep_step dep_con)
open PinBuild
variable {s r j u h X q z Y W : Fin n}
open private Five.inRank Five.fixedLow Five.gaps from Hub.CodeSiteChooseFire
open private Five.currentPair from Hub.CodeSiteChooseFire

open Q5Bounds.Choice.SetForcing.Term (consistentF)
open GraphKit.Orders (limitStage)

structure Prompt (Γ : List (HF.Formula n)) (g s B D η δ X V M H e p y b : Fin n) : Prop where
  data : SupportData Γ B D s η δ
  bottom : Stage Γ g η X
  top : Stage Γ g δ V
  lim : Pf Γ (rename (fun _ => η) limitStage) 512
  mix : Pf Γ (spec M V H B D η e) 0
  hp : Pf Γ (.mem p B) 0
  hy : Pf Γ (.mem y D) 0
  link : Pf Γ (entry e p y) 0
  low : Pf Γ (cutF y η b) 0

theorem Prompt.map {l : Fin n → Fin m} (h : Prompt Γ g s B D η δ X V M H e p y b)
    (i : Force.extend l Γ Δ) :
    Prompt Δ (l g) (l s) (l B) (l D) (l η) (l δ) (l X) (l V) (l M) (l H) (l e) (l p) (l y) (l b) := by
  have a := carry i h.lim
  have q := carry i h.mix
  have z := carry i h.low
  rw [Line.rename_comp] at a
  rw [specMap] at q
  rw [renCut] at z
  exact ⟨h.data.map i,h.bottom.map i,h.top.map i,a,q,carry i h.hp,carry i h.hy,carry i h.link,z⟩

structure Response (Γ : List (HF.Formula n)) (g s B D η δ X V M H e p y b ρ U t C : Fin n)
    : Prop extends Prompt Γ g s B D η δ X V M H e p y b where
  stage : Stage Γ g ρ U
  restrict : Pf Γ (cutF M ρ C) 0
  main : Pf Γ (stepF g ρ t C) 0
  sel : Pf Γ (stepF g ρ t p) 0
  base : Pf Γ (stepF g ρ t b) 0
  lower : ∀ {m} {Δ : List (HF.Formula m)} {l : Fin n → Fin m}, Force.extend l Γ Δ →
    ∀ j, Pf Δ (.mem j (l ρ)) 0 → Pf Δ (.mem j (l δ)) 566

theorem Response.map {l : Fin n → Fin m} (h : Response Γ g s B D η δ X V M H e p y b ρ U t C)
    (i : Force.extend l Γ Δ) :
    Response Δ (l g) (l s) (l B) (l D) (l η) (l δ) (l X) (l V) (l M) (l H) (l e) (l p)
      (l y) (l b) (l ρ) (l U) (l t) (l C) := by
  have r := carry i h.restrict
  rw [renCut] at r
  exact ⟨h.toPrompt.map i,h.stage.map i,r,stepCarry i h.main,stepCarry i h.sel,stepCarry i h.base,
    fun a => h.lower (Force.comp i a)⟩

open private renameId from Hub.CodeSetBlock
private theorem Response.sendLate {o : Fin n} (z : Response Γ g s B D η δ X V M H e p y b ρ U t C)
    (scope : TriggerBasis Ω Γ o)
    (K : Stage Γ g τ T) (lt : Pf Γ (.mem τ ρ) 0)
    (later : Pf Γ (.mem η τ) 0) (test : Pf Γ (Order.Compose.test g t τ r) 0)
    (ix : Pf Γ (.mem i τ) 0) (nx : Pf Γ (inLevelF x τ) 0)
    (na : Pf Γ (inLevelF a τ) 0) (src : Pf Γ (hasF y τ i x a) 0)
    (run : Pf Γ (tripleF g τ r a) 24) :
    Pf Γ (fires g C τ r i x) (2^226) := by
  have st := z.data.below (ordOfReg K.frame.reg) later
  have np : Pf Γ (inLevelF p τ) (2^100+1024) :=
    Order.Compose.mono K.ground (ordOfReg K.frame.reg)
      (z.stage.frame.below (pad lt (by decide))).existsLevel st (Five.inRank z.data.source z.hp)
  have rp := rawOfMember z.data.source z.hp
  have sel := stepSelectorOf scope z.stage K lt z.sel test np rp
  have ta := ((Joint.historyRow z.stage.history lt r a).left.ap run).pf
  have high := z.lower (l:=id) (Δ:=Γ) (fun _ h => by rwa [renameId]) τ lt
  let A := HF.Formula.mem τ δ
  let N := inLevelF p τ
  let P := stepF g τ r p
  let F := stepF g τ r a
  let l := Force.comp (Joint.push Γ A)
    (Force.comp (Joint.push _ N) (Force.comp (Joint.push _ P) (Joint.push _ F)))
  have z' := z.map l
  have f' := TriggerBasis.map scope l
  have v := fireTailCut (g:=g) (t:=r) (a:=a) (x:=x) (i:=i)
    z'.data.laws (TriggerBasis.pair f') (TriggerBasis.union f') (K.map l).frame z'.top.frame
    (get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))) (carry l ix)
    (Rank.carryIn l nx) (Rank.carryIn l na) (get (.tail _ (.tail _ List.mem_cons_self)))
    z'.mix z'.hp z'.hy z'.link (carry l later) (carry l src) z'.top.history
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self) z'.stage.frame
    (carry l lt) z'.restrict
  have out := (v.inlineProof (extra P (extra N (extra A ta)))).inlineProof (extra N (extra A sel))
  exact pad ((out.inlineProof (extra A np)).inlineProof high) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseTriggerLate

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseTriggerRows
section


/-! # Sending late and early firings to a common test

The early case sends an original row into the head via the image restriction.
The late case inserts a new guard into the current mixed restriction.
The boundary itself is a limit stage, hence never a coordinate. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit
open Force (Pf get carry pad ap)
open private Line.rename_comp Line.rename_and Line.rename_ex Line.rename_number
  from Hub.ClassCost
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Q5Bounds.Theory (ordinalFormula)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin 19 → Fin n} {b x c L N : Fin n}

open Q5Bounds.Choice.SetForcing.Term (rowF hasF unionF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open GraphKit.Orders (stepF dep_fire inLevelF cutF dep_cut)
open Q5Bounds.Frontend.SetProof.Decide
open Atoms.Equation (Unions)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
variable {M V H B D η e w τ i p y a δ T g t ρ U C : Fin n} {Q : HF.Formula n}

open GraphKit.Orders (coordinateF dep_coord dep_in regularF dep_step dep_con)
open PinBuild
variable {s r j u h X q z Y W : Fin n}
open private Five.inRank Five.fixedLow Five.gaps from Hub.CodeSiteChooseFire
open private Five.currentPair from Hub.CodeSiteChooseFire

open Q5Bounds.Choice.SetForcing.Term (consistentF)
open GraphKit.Orders (limitStage)



variable {o : Fin n}
private theorem Response.high (z : Response Γ g s B D η δ X V M H e p y b ρ U t C)
    (scope : TriggerBasis Ω Γ o)
    (lt : Pf Γ (.mem τ ρ) 0) (co : Pf Γ (coordinateF τ) 0)
    (later : Pf Γ (.mem η τ) 0) (test : Pf Γ (Order.Compose.test g t τ r) 0)
    (src : Pf Γ (hasF y τ i x a) 0) (run : Pf Γ (tripleF g τ r a) 24) :
    Pf Γ (fires g t τ r i x) (2^227) := by
  let R := raw y
  let I := HF.Formula.mem i τ
  let X' := inLevelF x τ
  let A := inLevelF a τ
  have hy := rawOfMember z.data.target z.hy
  have b := typeAtHas (z.stage.ground.equality.push R) (y:=y)
    ⟨get List.mem_cons_self,hy.size⟩ (extra R src)
  have q := b.right
  have l := Force.comp (Joint.push (R :: Γ) I) (Force.comp (Joint.push _ X') (Joint.push _ A))
  have u := Force.comp (Joint.push Γ R) l
  have c := z.map u
  have goal : Pf (A :: X' :: I :: R :: Γ) (fires g C τ r i x) (2^226+4000) := by
    have reg := regularAt co
    refine c.stage.lower (η:=τ) (d:=2^226) (pad (extra A (extra X' (extra I (extra R reg)))) (by decide))
      (pad (carry u lt) (by decide)) (Order.Compose.small (dep_fire ..)) ?_
    intro m Δ j ext T K low
    have jj := Force.comp u ext
    have a' := carry jj test
    rw [renTest] at a'
    rw [renFire]
    exact Response.sendLate (z.map jj) (TriggerBasis.map scope jj) K low (carry jj later) a'
      (i:=j i) (x:=j x) (a:=j a)
      (carry ext (get (u:=I) (.tail _ (.tail _ List.mem_cons_self))))
      (Rank.carryIn ext (get (u:=X') (.tail _ List.mem_cons_self)))
      (Rank.carryIn ext (get (u:=A) List.mem_cons_self)) (carry jj src) (carry jj run)
  have n := (goal.inlineProof (extra X' (extra I q.right.right.pf))).inlineProof (extra I q.right.left.pf)
  have m := (n.inlineProof q.left.pf).inlineProof hy.pf
  exact pad (Joint.retain (evalAt z.main lt co test) m) (by decide)

private theorem Response.early (z : Response Γ g s B D η δ X V M H e p y b ρ U t C)
    (lt : Pf Γ (.mem τ ρ) 0) (co : Pf Γ (coordinateF τ) 0)
    (earlier : Pf Γ (.mem τ η) 0) (test : Pf Γ (Order.Compose.test g t τ r) 0)
    (hw : Pf Γ (.mem w y) 24) (row : Pf Γ (rowF w τ i x a) 24)
    (run : Pf Γ (tripleF g τ r a) 24) : Pf Γ (fires g t τ r i x) (2^149) := by
  let R := raw y
  have hy := rawOfMember z.data.target z.hy
  have v := Joint.earlyRow (z.bottom.frame.map (Joint.push Γ R)) (x:=y) (w:=w)
    ⟨get List.mem_cons_self,hy.size⟩ (extra R earlier)
    (j:=i) (y:=x) (b:=a) ⟨extra R row,of_decide_eq_true rfl⟩ (extra R hw)
  have q := (Hit.mk z.low (Order.Compose.small (dep_cut ..))).put
    (pad hw (show 24 ≤ 203 + (2^148+306) by decide)) (v.inlineProof hy.pf)
  exact pad (Joint.retain (evalAt z.base lt co test) (Joint.makeFire q row run)) (by decide)

private theorem clash (E : EqEnv Γ) (lim : Pf Γ (rename (fun _ => η) limitStage) 512)
    (co : Pf Γ (coordinateF τ) 0) (eq : Pf Γ (.eq τ η) 0) :
    Pf Γ .bot 20000 := by
  have z : depth limitStage ≤ 1024 := of_decide_eq_true rfl
  have b := E.substitute limitStage (z.trans (by decide)) (fun _ => η) (fun _ => τ)
    (fun _ => E.symm eq)
  have a := Hit.mk co (Order.Compose.small (dep_coord ..))
  rw [coordinateF,Line.rename_and] at a
  exact pad (ap a.right.pf (ap b lim)) (by omega)

private theorem Response.sendRow (z : Response Γ g s B D η δ X V M H e p y b ρ U t C)
    (scope : TriggerBasis Ω Γ o)
    (lt : Pf Γ (.mem τ ρ) 0) (co : Pf Γ (coordinateF τ) 0)
    (test : Pf Γ (Order.Compose.test g t τ r) 0)
    (hw : Pf Γ (.mem w y) 24) (row : Pf Γ (rowF w τ i x a) 24)
    (run : Pf Γ (tripleF g τ r a) 24) : Pf Γ (fires g t τ r i x) (2^228) := by
  let P := HF.Formula.mem τ η
  let R := HF.Formula.mem η τ
  let E := HF.Formula.eq τ η
  let O := orF R E
  have a₀ := z.data.laws.compare (pad (ordOfReg (regularAt co)) (by decide))
    (pad (ordOfReg z.bottom.frame.reg) (by decide))
  have l : Hit Γ (orF P O) (2^110+54) := ⟨a₀,of_decide_eq_true rfl⟩
  have h : Hit (O :: Γ) (orF R E) 0 := ⟨get List.mem_cons_self,of_decide_eq_true rfl⟩
  have j := Force.comp (Joint.push Γ O) (Joint.push _ R)
  have v := Force.comp j (Joint.push _ (hasF y τ i x a))
  have x₁ := (z.map (Joint.push Γ P)).early (w:=w) (i:=i) (x:=x) (a:=a)
    (extra P lt) (extra P co) (get List.mem_cons_self) (extra P test)
    (extra P hw) (extra P row) (extra P run)
  let S := hasF y τ i x a
  let W := rowF w τ i x a
  have src := (contain (w:=w) (τ:=τ) (i:=i) (x:=x) (b:=a)
    (extra W hw) (get List.mem_cons_self)).inlineProof row
  have x₂ := (z.map v).high (i:=i) (x:=x) (a:=a) (TriggerBasis.map scope v)
    (carry v lt) (extra S (extra R (extra O co))) (get (.tail _ List.mem_cons_self))
    (extra S (extra R (extra O test))) (get List.mem_cons_self) (carry v run)
  have bad := clash ((z.stage.ground.equality.push O).push E) (extra E (extra O z.lim))
    (extra E (extra O co)) (get List.mem_cons_self)
  have sm := Order.Compose.small (dep_fire g t τ r i x)
  have x₃ := Greatest.Permutation.Switch.fromFalse bad sm
  exact pad (Decide.Graph.casesOr l sm x₁
    (Decide.Graph.casesOr h sm (x₂.inlineProof (extra R (extra O src))) x₃)) (by decide)

theorem Response.sendsOf (z : Response Γ g s B D η δ X V M H e p y b ρ U t C)
    (scope : TriggerBasis Ω Γ o)
    (lt : Pf Γ (.mem τ ρ) 0) (co : Pf Γ (coordinateF τ) 0)
    (test : Pf Γ (Order.Compose.test g t τ r) 0) :
    Joint.Sends Γ g τ r y t (max (2^228) 24+96) := by
  apply Joint.sendByRows
  intro m Δ j l i x w a hw row run
  have coord := carry l co
  have h := carry l test
  rw [renCoord] at coord
  rw [renTest] at h
  exact (z.map l).sendRow (TriggerBasis.map scope l) (carry l lt) coord h hw row run

theorem Response.sendsAt (z : Response Γ g s B D η δ X V M H e p y b ρ U t C)
    (scope : TriggerInputs Ω Γ o)
    (lt : Pf Γ (.mem τ ρ) 0) (co : Pf Γ (coordinateF τ) 0)
    (test : Pf Γ (Order.Compose.test g t τ r) 0) :
    Joint.Sends Γ g τ r y t (max (2^228) 24+96) :=
  z.sendsOf (TriggerInputs.basis scope) lt co test

theorem Response.sends (z : Response Γ g s B D η δ X V M H e p y b ρ U t C)
    (scope : Force.extend f (context (setupTheory Ω)) Γ)
    (lt : Pf Γ (.mem τ ρ) 0) (co : Pf Γ (coordinateF τ) 0)
    (test : Pf Γ (Order.Compose.test g t τ r) 0) :
    Joint.Sends Γ g τ r y t (max (2^228) 24+96) :=
  z.sendsAt (TriggerInputs.fromScope scope) lt co test

private theorem sendCons (sent : Joint.Sends Γ g τ r y t (max (2^228) 24+96))
    (sliced : Hit Γ (cutF y ρ Y) 24) (v : Pf Γ (consistentF g t C τ r) 80) :
    Pf Γ (consistentF g t Y τ r) (2^229) := by
  let P := fires g.succ.succ Y.succ.succ τ.succ.succ r.succ.succ 1 0
  let j := Force.comp (Order.Compose.up Γ) (Order.Compose.up _)
  let k := Force.comp j (Joint.push _ P)
  have x := includedFire (sliced.shiftCut k) (g:=g.succ.succ) (r:=r.succ.succ)
    (c:=τ.succ.succ) (j:=1) (y:=0) (get List.mem_cons_self)
  have w := Joint.Sends.applyAt (sent.map k) x
  have u := (Hit.mk v (Order.Compose.small (dep_con ..))).fresh.fresh.left
  exact pad (((done u.pf).leftRight (done w).imp).all.all (Order.Compose.small (dep_con ..))) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseTriggerRows

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseTriggerBase
section


/-! # Both forms of the trigger, using one comparison theorem

At the full height take both own cuts. At a proper coordinate use the
actual cut in the test and produce the image cut as a witness. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit
open Force (Pf get carry pad ap)
open private Line.rename_comp Line.rename_and Line.rename_ex Line.rename_number
  from Hub.ClassCost
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Q5Bounds.Theory (ordinalFormula)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin 19 → Fin n} {b x c L N : Fin n}

open Q5Bounds.Choice.SetForcing.Term (rowF hasF unionF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open GraphKit.Orders (stepF dep_fire inLevelF cutF dep_cut)
open Q5Bounds.Frontend.SetProof.Decide
open Atoms.Equation (Unions)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
variable {M V H B D η e w τ i p y a δ T g t ρ U C : Fin n} {Q : HF.Formula n}

open GraphKit.Orders (coordinateF dep_coord dep_in regularF dep_step dep_con)
open PinBuild
variable {s r j u h X q z Y W : Fin n}
open private Five.inRank Five.fixedLow Five.gaps from Hub.CodeSiteChooseFire
open private Five.currentPair from Hub.CodeSiteChooseFire

open Q5Bounds.Choice.SetForcing.Term (consistentF)
open GraphKit.Orders (limitStage)


open private introduceTest from Hub.CodeUnionQuotient
open private Decide.NameChild.existsLevel from Hub.CodeFamilyCheckFirst

variable {o : Fin n}
theorem Response.belowOf (z : Response Γ g s B D η δ X V M H e p y b ρ U t C)
    (scope : TriggerBasis Ω Γ o)
    (sl : Pf Γ (cutF y ρ Y) 0) : Pf Γ (stepF g ρ t Y) (2^230) := by
  have yy : Hit Γ (cutF y ρ Y) 24 := ⟨pad sl (by decide),Order.Compose.small (dep_cut ..)⟩
  have cap := cutBound (pad z.stage.regular (by decide)) (rawOfMember z.data.target z.hy) yy
  have lt := (unpack z.main).left.pf
  have iy := fromLower z.stage.ground (ordOfReg z.stage.frame.reg)
    (Decide.NameChild.existsLevel lt) cap
  apply pad (d:=2^229+86) _ (by decide)
  refine Order.Compose.build (d:=2^229) (pad lt (by decide)) (pad iy (by decide))
    (pad (unpack z.main).right.right.left.pf (by decide)) ?_
  intro m Δ j l τ w lt co test
  have v := z.map l
  exact sendCons (v.sendsOf (TriggerBasis.map scope l) lt co test) (yy.shiftCut l)
    (evalAt v.main lt co test)

attribute [local irreducible] regularF stepF cutF inLevelF ordinalFormula raw
theorem Prompt.triggerStepOf (z : Prompt Γ g s B D η δ X V M H e p y b)
    (scope : TriggerBasis Ω Γ o)
    (main : Pf Γ (stepF g δ t M) 0) (sel : Pf Γ (stepF g δ t p) 0)
    (base : Pf Γ (stepF g δ t b) 0) : Pf Γ (stepF g δ t y) (2^232) := by
  have o := PinBuild.ordinal (t:=δ) (pad z.top.regular (by decide))
  have q := Five.fixedLow (t:=δ) (y:=M) z.top.ground o (pad (unpack main).right.left.pf (by decide))
  have w := Five.fixedLow (t:=δ) (y:=y) z.top.ground o (pad (Five.inRank z.data.target z.hy) (by decide))
  let C' := cutF M δ M
  let P := cutF y δ y
  have u : Force.extend id Γ (P :: C' :: Γ) := Force.comp (Joint.push Γ C') (Joint.push _ P)
  have a : Response (P :: C' :: Γ) g s B D η δ X V M H e p y b δ V t M :=
    ⟨z.map u,z.top.map u,get (.tail _ List.mem_cons_self),
      stepCarry u main,stepCarry u sel,stepCarry u base,fun _ _ h => pad h (by decide)⟩
  have v := a.belowOf (Y:=y) (TriggerBasis.map scope u) (get List.mem_cons_self)
  have w' : Pf (C' :: Γ) P (2^101) := extra C' w
  have v' : Pf (C' :: Γ) (stepF g δ t y) (2^101+2^230) := v.inlineProof w'
  exact pad (v'.inlineProof q) (by decide)

theorem Response.belowAt (z : Response Γ g s B D η δ X V M H e p y b ρ U t C)
    (scope : TriggerInputs Ω Γ o)
    (sl : Pf Γ (cutF y ρ Y) 0) : Pf Γ (stepF g ρ t Y) (2^230) :=
  z.belowOf (TriggerInputs.basis scope) sl

theorem Prompt.triggerStepAt (z : Prompt Γ g s B D η δ X V M H e p y b)
    (scope : TriggerInputs Ω Γ o)
    (main : Pf Γ (stepF g δ t M) 0) (sel : Pf Γ (stepF g δ t p) 0)
    (base : Pf Γ (stepF g δ t b) 0) : Pf Γ (stepF g δ t y) (2^232) :=
  z.triggerStepOf (TriggerInputs.basis scope) main sel base

theorem Response.below (z : Response Γ g s B D η δ X V M H e p y b ρ U t C)
    (scope : Force.extend f (context (setupTheory Ω)) Γ)
    (sl : Pf Γ (cutF y ρ Y) 0) : Pf Γ (stepF g ρ t Y) (2^230) :=
  z.belowAt (TriggerInputs.fromScope scope) sl

theorem Prompt.triggerStep (z : Prompt Γ g s B D η δ X V M H e p y b)
    (scope : Force.extend f (context (setupTheory Ω)) Γ)
    (main : Pf Γ (stepF g δ t M) 0) (sel : Pf Γ (stepF g δ t p) 0)
    (base : Pf Γ (stepF g δ t b) 0) : Pf Γ (stepF g δ t y) (2^232) :=
  z.triggerStepAt (TriggerInputs.fromScope scope) main sel base

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseTriggerBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseTriggerPrompt
section


/-! The retained graph explicitly identifies its two intermediate
limits. Provide these fields together with the selector and head cut
to the common trigger construction. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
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

open Q5Bounds.Choice.SetForcing.Term (rowF hasF unionF)
open GraphKit.Orders (regularF cutF inLevelF dep_in dep_cut)
variable {M V H B D η e w τ i p y a : Fin n}
open GraphKit.Orders (relationF stepF dep_relation dep_step dep_triple)
open Decide PinBuild
open GroundRules (Rule Ready)
open private renameId from Hub.CodeSetBlock
variable {s t X Y U v k g : Fin n} {Q : HF.Formula n}

open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Q5Bounds.Choice.SetForcing.Term (consistentF)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
open GraphKit.Orders (dep_fire dep_con coordinateF)
open Greatest.Permutation (Row openRow)
variable {δ r z τ' i' x' b' j k' l h : Fin n}
open GraphKit.Orders (limitStage)
open private Five.gaps from Hub.CodeSiteChooseFire
open private anchorDepth from Hub.ForcingPinnedTest
open private Given Given.mk Given.split Given.left Given.right Given.pf
  from Hub.CodeEquationForward
variable {u q : Fin n}

private theorem limits {j : Fin 8 → Fin n} (h : Pf Γ (rename j anchor) 0) :
    Pf Γ (rename (fun _ => j 3) limitStage) 512 ∧
    Pf Γ (rename (fun _ => j 5) limitStage) 512 := by
  have i := Given.mk h ((depth_rename j anchor).le.trans (anchorDepth.trans (by decide)))
  have u := Given.left (Given.split i)
  have k₁ := Given.left (Given.split u)
  have k₂ := Given.right (Given.split k₁)
  have k₃ := Given.right (Given.split k₂)
  have k₄ := Given.right (Given.split k₃)
  have k₅ := Given.right (Given.split k₄)
  have a := Given.left (Given.split k₃)
  have b := Given.left (Given.split k₅)
  rw [Premise.atIndex,Line.rename_comp] at a b
  exact ⟨pad (Given.pf (Given.right (Given.split a))) (by decide),
    pad (Given.pf (Given.right (Given.split b))) (by decide)⟩

theorem First.prompt (z : First Γ f g X U V h u)
    (scope : Force.extend f (context (setupTheory Ω)) Γ)
    (laws : Joint.Ordinals.Inputs Γ) (hp : Pf Γ (.mem p (f 8)) 0)
    (hy : Pf Γ (.mem y (f 2)) 0) (edge : Pf Γ (entry (f 10) p y) 0)
    (cut : Pf Γ (cutF y (f 13) r) 0) :
    Prompt Γ g (f 12) (f 8) (f 2) (f 13) (f 15) X U u h (f 10) p y r := by
  have T := tables scope
  have a := (graphFacts scope).1
  exact ⟨⟨laws,T.u.carrier,T.v.carrier,.inl (pad (Five.gaps (j:=graphMap f) a).1 (by decide))⟩,
    z.chain.head,z.chain.middle,(limits (j:=graphMap f) a).1,z.spec,hp,hy,edge,cut⟩

theorem Second.prompt (z : Second Γ f g X U V h u q)
    (scope : Force.extend f (context (setupTheory Ω)) Γ)
    (laws : Joint.Ordinals.Inputs Γ) (hp : Pf Γ (.mem p (f 4)) 0)
    (hy : Pf Γ (.mem y (f 0)) 0) (edge : Pf Γ (entry (f 10) p y) 0)
    (cut : Pf Γ (cutF y (f 15) r) 0) :
    Prompt Γ g (f 14) (f 4) (f 0) (f 15) (f 16) U V q u (f 10) p y r := by
  have T := tables scope
  have a := (graphFacts scope).1
  exact ⟨⟨laws,T.a.carrier,T.b.carrier,.inl (pad (Five.gaps (j:=graphMap f) a).2 (by decide))⟩,
    z.chain.middle,z.chain.top,(limits (j:=graphMap f) a).2,z.next,hp,hy,edge,cut⟩

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseTriggerPrompt
