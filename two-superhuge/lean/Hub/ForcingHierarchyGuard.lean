import Hub.CodeUnionAgreement
import Hub.CodeDecoderDifferenceInduction
import Hub.CodeChainActive
import Hub.CodeUnionQuotient
import Hub.CodeForceCongruence
import Hub.CodePathSeparate
import Hub.CodeSetOrderPairs
import Hub.CodeAddSeedBase
import Hub.CodeRecognizePacket

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingHierarchyGuard
section



/-! # A guarded power set owner and its outgoing membership law -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Hierarchy.Power
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx up lower)
open Graph (C litRank)
open ForcedFinish.Link (quantified both)
open Local.RankStep (S B D T)
open private fwd iffIntro raiseRef from Hub.CodeCoordBase
variable {F : Ctx} {Γ : Assumptions F} {d k : Nat}
  {x y z a b u t : Idx F}

open private Quot.moveMem Quot.moveEp from Hub.CodeRankDown
open private Local.Owner.renameGuard from Hub.CodeOwnerNames

theorem wkSubset (t a : Idx F) :
    (subset t a).weakenFree Kind.raw = subset (up t) (up a) := by
  rw [subset,Compose.weaken,rename_forall,Compose.rImp,Compose.rImp,
    RawCollect.rMem,RawCollect.rMem,Local.Owner.renameGuard]
  rfl

private theorem child :
    Deduction (lit Z H :: liftHyps .raw scope) (guard top) 100 80 := by
  let Δ := lit Z H :: liftHyps .raw scope
  let q := lit (.here : Idx (.raw :: ZF)) (up Z)
  let Ξ := q :: liftHyps .raw Δ
  have i : Deduction Δ (included Z A) 100 6 :=
    contained (b:=H) (.there .here) ((Deduction.hyp .here).enlarge (by decide) (by decide))
  have l : Deduction Ξ (lit .here (up A)) 100 10 := by
    have r : Deduction Ξ q 0 0 := .hyp .here
    apply (((Local.Owner.opened i).weaken q).mp r).enlarge <;> decide +kernel
  have g : Deduction Ξ (guard (nm (up A))) 100 0 :=
    (Deduction.hyp (.there (.there (.there .here)))).enlarge (by decide) le_rfl
  have v : Deduction (lit .here (up A) :: Ξ) (guard top) 100 66 :=
    RawUnion.childGuard (a:=up A) (w:=.here) (by decide) (by decide +kernel)
      (g.weaken _) ((Deduction.hyp .here).enlarge (by decide) (by decide))
  have c : Deduction Δ (Local.RankStep.guardedChildren B) 100 72 := by
    apply (l.cut v).intro.allI.enlarge <;> decide +kernel
  have j : Deduction (Local.RankStep.guardedChildren B :: Δ) (guard top) 100 33 :=
    Local.RankStep.guardI ((Deduction.hyp .here).enlarge (by decide) (by decide))
  apply (c.cut j).enlarge <;> decide +kernel

theorem ownerGuard : Deduction scope (guard top) 100 90 := by
  have c : Deduction scope (Local.RankStep.guardedChildren S) 100 82 := by
    apply child.intro.allI.enlarge <;> decide +kernel
  have j : Deduction (Local.RankStep.guardedChildren S :: scope) (guard top) 100 33 :=
    Local.RankStep.guardI ((Deduction.hyp .here).enlarge (by decide) (by decide))
  apply (c.cut j).enlarge <;> decide +kernel

theorem atCandidate : Merge.pairs candidate 114 :=
  Quot.Input.pairsAdd ((Merge.liftPairs .raw (Quot.Input.pairsAdd Quot.Input.pairsAtContext)).weaken owner)

private theorem literalMono (v : Deduction Γ (included t a) 100 6)
    (m : Deduction Γ (mem x t) 16000 14105) : Deduction Γ (mem x a) 32768 14110 := by
  let Δ := Quot.pick x t :: liftHyps .raw Γ
  have i : Ref Δ ((lit .here (up t)).conj (ep (up x) .here)) := .here
  have r : Deduction Δ (lit .here (up a)) 16000 12 := by
    apply (((Local.Owner.opened v).weaken _).mp (RawUnion.litOfPick i)).enlarge
      <;> exact of_decide_eq_true rfl
  refine RawUnion.takePick (d:=14106) ((memRank ..).trans (by decide))
    (m.enlarge (by decide) (by decide)) ?_
  rw [Quot.moveMem]
  exact (Quot.put r ((RawUnion.eqOfPick i).enlarge (by decide) (by decide))).enlarge
    (by decide) (by decide)

theorem outgoing : Deduction candidate ((mem Z H).imp (subset Z A)) 32768 14125 := by
  let base := mem Z H :: candidate
  let Δ := Quot.pick Z H :: liftHyps .raw base
  let m := mem (.here : Idx (.raw :: .raw :: ZF)) (up (up Z))
  let Ξ := m :: Quot.Input.add Δ
  have i : Ref Ξ ((lit (up .here) (up (up H))).conj (ep (up (up Z)) (up .here))) := by
    rw [← Quot.moveEp]
    exact .there (.there .here)
  have j : Ref Ξ (packet (up (up A)) (up (up H))) :=
    .there (.there (.there (.there (.there .here))))
  have h := contained j (RawUnion.litOfPick i)
  let Θ := ep (up (up Z)) (up .here) :: Ξ
  have p : Merge.pairs Δ 117 :=
    (Merge.liftPairs .raw (atCandidate.weaken (mem Z H))).weaken _
  have y : Merge.pairs Θ 121 := ((Quot.Input.pairsAdd p).weaken _).weaken _
  have a : Deduction Θ (mem .here (up .here)) 16000 14100 :=
    Quot.Move.container (x:=up (up Z)) (y:=up .here) (y.enlarge le_rfl (by decide))
      (by decide) (by decide +kernel) .here (.there .here)
  have k : Deduction Ξ (mem .here (up .here)) 16000 14105 := by
    apply ((RawUnion.eqOfPick i).cut a).enlarge <;> decide +kernel
  have ans := literalMono h k
  have b : Deduction Δ (subset (up Z) (up A)) 32768 14120 := by
    apply ans.intro.intro.allI.enlarge <;> decide +kernel
  have f : Deduction base (mem Z H) 32768 14120 :=
    (Deduction.hyp .here).enlarge (by decide) (by decide)
  have n : Deduction Δ ((subset Z A).weakenFree Kind.raw) 32768 14120 := by
    rw [wkSubset]
    exact b
  apply (RawUnion.takePick (by decide +kernel) f n).intro.enlarge <;> decide +kernel

open private Q5Bounds.Frontend.Sets.rename_exists from Q5Bounds.Frontend.Sets

abbrev marked (a z t u : Idx F) :=
  (lit u t).iff ((lower u t).conj ((lit u a).conj (mem u z)))
abbrev slice (a b z t : Idx F) : Form F :=
  (lower t b).conj ((lower a t).conj
    ((marked (up a) (up z) (up t) .here).forallFreeTop Kind.raw))
abbrev row := slice (up A) (up H) (up Z) .here
abbrev branch := row :: liftHyps .raw negative

namespace Later

abbrev question := mem .here (up Z)
abbrev CtxY : Ctx := .cls :: ZF
abbrev CtxT : Ctx := .raw :: CtxY
abbrev ca : Idx CtxY := .there A
abbrev cb : Idx CtxY := .there H
abbrev cz : Idx CtxY := .there Z
abbrev newClass : Cls CtxY := .fvar .here
abbrev check : Form (.raw :: CtxT) :=
  belongs top ((newClass.weakenFree Kind.raw).weakenFree Kind.raw)
abbrev request : Form (.raw :: CtxT) :=
  (lit .here (up .here)).iff ((lower .here (up .here)).conj
    ((lit .here (up (up ca))).conj check))
abbrev receipt : Form CtxT :=
  (lower .here (up cb)).conj ((lower (up ca) .here).conj (request.forallFreeTop Kind.raw))
abbrev waiting := classLaw question :: liftHyps .cls negative
abbrev received := receipt :: liftHyps .raw waiting

private theorem delivered : Deduction waiting (receipt.existsFreeTop Kind.raw) 5961 136 := by
  have p : Deduction waiting (packet ca cb) 0 0 :=
    .hyp (.there (.there (.there .here)))
  apply (((p.right.right.allEBound (nm ca)).allEBound newClass).mp p.left).enlarge
    <;> decide +kernel

private theorem laterClass :
    Deduction (liftHyps .raw received) (check.iff (mem .here (up (up cz)))) 100 4 := by
  have d : Deduction waiting (classLaw question) 0 0 := .hyp .here
  have k := (d.lift .raw).weaken receipt
  rw [classLaw,underParam,weaken_forall,question,Compose.rIff,RawCollect.rMem,
    RawCollect.rMem] at k
  apply (Local.Owner.opened k).enlarge <;> decide +kernel

private theorem withClass :
    Deduction (liftHyps .raw received) (marked (up (up ca)) (up (up cz)) (up .here) .here)
      100 32 := by
  let m := lit (.here : Idx (.raw :: CtxT)) (up .here)
  let q := (lower (.here : Idx (.raw :: CtxT)) (up .here)).conj
    ((lit .here (up (up ca))).conj (mem .here (up (up cz))))
  have i : Deduction received receipt 0 0 := .hyp .here
  have h := Local.Owner.opened i.right.right
  have a : Deduction (m :: liftHyps .raw received) m 0 0 := .hyp .here
  have b : Deduction (q :: liftHyps .raw received) q 0 0 := .hyp .here
  have v := ((fwd h).weaken m).mp a
  have e := ((fwd laterClass).weaken m).mp v.right.right
  have r := (laterClass.backward.weaken q).mp b.right.right
  have f := v.left.andI (v.right.left.andI e)
  have g := (h.backward.weaken q).mp (b.left.andI (b.right.left.andI r))
  apply (iffIntro f.intro g.intro).enlarge <;> decide +kernel

private theorem converted :
    Deduction received (slice (up ca) (up cb) (up cz) .here) 5961 133 := by
  have v : Deduction received receipt 0 0 := .hyp .here
  apply (v.left.andI (v.right.left.andI withClass.allI)).enlarge <;> decide +kernel

theorem restriction : Deduction negative (row.existsFreeTop Kind.raw) 5961 144 := by
  apply Local.Owner.byClass (D:=question)
  · rw [Compose.weaken,Q5Bounds.Frontend.Sets.rename_exists,row,slice,Compose.rConj,
      Compose.rConj,rename_forall,marked,Compose.rIff,Compose.rConj,Compose.rConj,RawCollect.rMem]
    exact Local.Owner.replaceBody delivered converted (by decide +kernel) (by decide +kernel)
  all_goals decide +kernel
end Later

/-! ## Reading the two columns of the restriction -/

abbrev IJ : Ctx := .raw :: ZF
abbrev JX : Ctx := .raw :: IJ
abbrev IS : Idx IJ := .here
abbrev IZ : Idx IJ := up Z
abbrev IA : Idx IJ := up A
abbrev IH : Idx IJ := up H
abbrev memberZ := lit .here (up IZ) :: liftHyps .raw branch
abbrev memberA := Quot.pick .here (up IA) :: liftHyps .raw memberZ

theorem atSlice : Merge.pairs branch 117 :=
  (Merge.liftPairs .raw (atCandidate.weaken _)).weaken _

theorem atZ : Merge.pairs memberZ 119 :=
  (Merge.liftPairs .raw atSlice).weaken _

theorem atA : Merge.pairs memberA 121 :=
  (Merge.liftPairs .raw atZ).weaken _

theorem orderAtA : RawUnion.OrderTests memberA 123 := by
  have i : RawUnion.OrderTests candidate 114 :=
    ((RawUnion.tests.lift.weaken _).lift.weaken _).lift.weaken _
  have j : RawUnion.OrderTests branch 117 := (i.weaken _).lift.weaken _
  have k : RawUnion.OrderTests memberA 121 := (j.lift.weaken _).lift.weaken _
  exact ⟨k.down.enlarge le_rfl (by decide),k.trans.enlarge le_rfl (by decide)⟩

private theorem rowAt :
    Deduction (liftHyps .raw branch) (marked (up IA) (up IZ) (up IS) .here) 100 4 := by
  have i : Deduction branch row 0 0 := .hyp .here
  apply (Local.Owner.opened i.right.right).enlarge <;> decide +kernel

private theorem member_in_z :
    Deduction memberZ (mem .here (up IZ)) 16000 14003 := by
  have r := Diagonal.reflexive (Γ:=memberZ) .here (by decide) (by decide +kernel)
    (atZ.enlarge le_rfl (by decide))
  exact Quot.put ((Deduction.hyp .here).enlarge (by decide) (by decide)) r

private theorem member_in_a :
    Deduction memberZ (mem .here (up IA)) 16000 14010 := by
  have g : Deduction memberZ (guard (nm (up IZ))) 100 0 :=
    (Deduction.hyp (.there (.there (.there .here)))).enlarge (by decide) le_rfl
  have h := RawUnion.childGuard (w:=.here) (by decide) (by decide +kernel) g
    ((Deduction.hyp .here).enlarge (by decide) (by decide))
  have s : Deduction negative (subset Z A) 0 0 := .hyp .here
  have o := s.lift .raw
  rw [wkSubset] at o
  have d := (Local.Owner.opened (o.weaken row)).weaken (lit .here (up IZ))
  apply ((d.mp h).mp member_in_z).enlarge <;> decide +kernel

private theorem insideZ : Deduction memberA (mem .here (up (up IZ))) 16000 1750 := by
  have i : Ref memberA ((lit .here (up (up IA))).conj (ep (up .here) .here)) := .here
  have q := RawUnion.eqOfPick i
  let Θ := ep (up (.here : Idx JX)) .here :: memberA
  have r : Deduction Θ (ep .here (up .here)) 16000 1730 :=
    Quot.Move.swap ((atA.weaken _).enlarge le_rfl (by decide))
      (by decide) (by decide +kernel) .here
  have w : Deduction memberA (ep .here (up .here)) 16000 1740 := by
    apply (q.cut r).enlarge
    · have x := epRank (up (.here : Idx JX)) .here
      have y := epRank (.here : Idx (.raw :: JX)) (up .here)
      simp only [formulaRank]
      omega
    · decide
  exact (Quot.put (z:=up .here) ((Deduction.hyp (.there .here)).enlarge
    (by decide) (by decide)) w).enlarge le_rfl (by decide)

private theorem markedAtA :
    Deduction memberA (marked (up (up IA)) (up (up IZ)) (up (up IS)) .here) 100 8 := by
  -- The new raw slot for the member of A must also index the point test.
  have v : Deduction branch row 0 0 := .hyp .here
  have s := (v.lift .raw).weaken (lit .here (up IZ))
  rw [Compose.weaken,row,slice,Compose.rConj,Compose.rConj,rename_forall,
    marked,Compose.rIff,Compose.rConj,Compose.rConj,RawCollect.rMem] at s
  apply ((Local.Owner.opened s.right.right).weaken _).enlarge <;> decide +kernel

private theorem storedChild :
    Deduction memberA (mem (up .here) (up (up IS))) 16000 1770 := by
  have q : Ref memberA ((lit .here (up (up IA))).conj (ep (up .here) .here)) := .here
  have h := RawUnion.litOfPick q
  have i : Deduction memberA (lower (up (up IA)) (up (up IS))) 6000 10 := by
    have w : Deduction branch row 0 0 := .hyp .here
    have y := ((w.right.left.lift .raw).weaken (lit .here (up IZ))).lift .raw
    apply (y.weaken _).enlarge <;> decide +kernel
  have l := orderAtA.step h i
  have k : Deduction memberA (lit .here (up (up IS))) 16000 1760 := by
    apply (markedAtA.backward.mp (l.andI (h.andI insideZ))).enlarge <;> decide +kernel
  exact (Quot.put k ((RawUnion.eqOfPick q).enlarge (by decide) (by decide))).enlarge
    le_rfl (by decide)

private theorem leftColumn : Deduction branch (col IZ IS) 32768 14020 := by
  have hit : Deduction memberZ (mem .here (up IS)) 32768 14014 := by
    refine RawUnion.takePick (d:=14010) ((memRank ..).trans (by decide))
      (member_in_a.enlarge (by decide) le_rfl) ?_
    rw [Quot.moveMem]
    exact storedChild.enlarge (by decide) (by decide)
  apply hit.intro.allI.enlarge <;> decide +kernel

private theorem rightColumn :
    Deduction branch (col IS IZ) 32768 14020 ∧ Deduction branch (included IS IA) 100 20 := by
  let m := lit (.here : Idx JX) (up IS)
  have h : Deduction (m :: liftHyps .raw branch) m 0 0 := .hyp .here
  have q := ((fwd rowAt).weaken m).mp h
  constructor
  · apply q.right.right.intro.allI.enlarge <;> decide +kernel
  · apply q.right.left.intro.allI.enlarge <;> decide +kernel

private theorem chosen : Deduction branch (mem IZ IH) 32768 14040 := by
  obtain ⟨r,b⟩ := rightColumn
  have h := Merge.byColumns IZ IS (atSlice.enlarge le_rfl (by decide))
    (by decide) (by decide +kernel)
  have e : Deduction branch (ep IZ IS) 32768 14025 := by
    apply ((h.mp leftColumn).mp r).enlarge <;> decide +kernel
  have v : Ref branch (packet IA IH) := .there (.there (.there .here))
  have l : Deduction branch row 0 0 := .hyp .here
  have f : Deduction branch (lit IS IH) 32768 14025 := by
    apply ((pointAt v IS).backward.mp (l.left.andI b)).enlarge <;> decide +kernel
  rw [memOpen]
  change Deduction branch ((Quot.pick IZ IH).existsFreeTop Kind.raw) 32768 14040
  have u : Deduction branch ((Quot.pick IZ IH).instantiateFreeTop (nm IS)) 32768 14030 := by
    rw [Compose.atRaw,Quot.pick,Compose.rConj,Compose.rEp]
    apply (f.andI e).enlarge <;> decide +kernel
  obtain ⟨t,rt,dt⟩ := u
  refine ⟨.exI (Quot.pick IZ IH) (nm IS) t,?_,?_⟩
  · rw [rank_exI]
    exact max_le rt ((Nat.add_le_add_right (max_le (by decide)
      (pickRank IZ IH)) 2).trans (by decide))
  · rw [height_exI]; omega

theorem incoming : Deduction candidate ((subset Z A).imp (mem Z H)) 32768 14045 := by
  have t : Deduction branch ((mem Z H).weakenFree Kind.raw) 32768 14040 := by
    rw [Quot.moveMem]
    exact chosen
  apply (Later.restriction.exE (q:=mem Z H) t).intro.enlarge <;> decide +kernel

abbrev description : Form B :=
  ((guard top).imp (both ((mem Z H).imp (subset Z A))
    ((subset Z A).imp (mem Z H)))).forallFreeTop Kind.raw

theorem describe : Deduction scope description 32768 14131 := by
  have b := RawUnion.pairIntro (P:=(mem Z H).imp (subset Z A)) (Q:=(subset Z A).imp (mem Z H))
    (by decide +kernel) (by decide +kernel) outgoing (incoming.enlarge le_rfl (by decide))
  apply b.intro.allI.enlarge <;> decide +kernel

theorem existsAt : Deduction source (quantified description) 32768 14145 := by
  have g := ownerGuard.enlarge (show 100 ≤ 32768 by decide) (show 90 ≤ 14131 by decide)
  have k := RawUnion.freshWitness (P:=description) (by decide +kernel) g describe
  have p := obtainOwner.weaken (guard top)
  apply (p.exE (q:=quantified description) k).enlarge <;> decide +kernel

theorem ground : Deduction context
    (GraphKit.ambient (PureZFCore.sentence .powerSet) Fin.elim0) 32768 14147 := by
  apply existsAt.intro.allI.enlarge <;> decide +kernel

theorem atSetup : Deduction ForcedFinish.start
    (Line.read (PureZFCore.sentence .powerSet) Fin.elim0) 32768 14157 :=
  Local.Vacant.closedAtSetup (p:=PureZFCore.sentence .powerSet) ground

end Q5Bounds.Frontend.SetProof.Hierarchy.Power
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingHierarchyGuard

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingHierarchyGround
section




noncomputable section

/-! # Equality and the actual induction interface before any forcing fields -/
namespace Q5Bounds.Frontend.SetProof.Hierarchy
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawEventualHeredity (nameEquality)
open ForcedFinish.Link.Accept.Natural (same)
open Line.Ground (inductionF)
open private CodeInduction.Quot.columns CodeInduction.Quot.Input.introAll
  from Hub.CodeRankDown

private abbrev a : CodeInduction.Quot.R (.raw :: .raw :: Uniform.inputScope) := .there .here
private abbrev b : CodeInduction.Quot.R (.raw :: .raw :: Uniform.inputScope) := .here
private abbrev inside := same (nm a) (nm b) :: Quot.Input.add (Quot.Input.add context)

private theorem extAt :
    Deduction inside (nameEquality (nm a) (nm b)) 16000 14012 := by
  have p : Compose.Pairs inside 113 :=
    (Quot.Input.pairsAdd (Quot.Input.pairsAdd Quot.Input.pairsAtContext)).weaken _
  have diag := Diagonal.reflexive .here (by decide) (by decide +kernel)
    ((Compose.liftPairs .raw p).enlarge le_rfl (by decide))
  obtain ⟨l,r⟩ := CodeInduction.Quot.columns (Γ:=inside) (x:=a) (y:=b)
    (by decide) (by decide +kernel)
    ((Deduction.hyp (.there (.there .here))).enlarge (show 0 ≤ 16000 by decide) le_rfl)
    ((Deduction.hyp (.there .here)).enlarge (show 0 ≤ 16000 by decide) le_rfl)
    diag ((Deduction.hyp .here).enlarge (show 0 ≤ 16000 by decide) le_rfl)
  have j := Merge.byColumns a b (p.enlarge le_rfl (by decide)) (by decide) (by decide +kernel)
  rw [Move.eqAt]
  exact ((j.mp l).mp r).enlarge (by decide) (by decide)

theorem extensionality :
    Deduction context (GraphKit.ambient (PureZFCore.sentence .extensionality) Fin.elim0)
      16000 14017 := by
  have d := CodeInduction.Quot.Input.introAll (CodeInduction.Quot.Input.introAll extAt.intro)
  exact d.enlarge (by decide +kernel) le_rfl

theorem laws : GroundMatrix.Equality.Laws context 16000 14140 := by
  refine ⟨le_rfl,?_,?_,?_,?_,?_⟩
  all_goals rw [Line.read_ambient]
  · exact RawSeparate.startLaws _ (.head _)
  · exact RawSeparate.startLaws _ (.tail _ (.head _))
  · exact RawSeparate.startLaws _ (.tail _ (.tail _ (.head _)))
  · exact RawSeparate.startLaws _ (.tail _ (.tail _ (.tail _ (.head _))))
  · exact extensionality.enlarge le_rfl (by decide)

theorem inductionGround (φ : HF.Formula 1) (small : GraphKit.depth φ ≤ 2^251) :
    Deduction context (GraphKit.ambient (inductionF φ) Fin.elim0)
      (2^255) (2^253 + 4636) := by
  have t := Foundation.RawInduction.openInduction (φ:=φ) small
    (laws.enlarge le_rfl (by decide)) (by decide) (by decide +kernel) Fin.elim0
  rw [Line.read_ambient] at t
  have e : Foundation.RawInduction.vec (Fin.elim0 : Fin 0 → CodeInduction.Quot.R Uniform.inputScope) =
      Fin.elim0 := funext fun i => i.elim0
  rw [e] at t
  exact t

/-! ## Filtered Collection for child graphs and their contributions -/

open VonNeumannArithmetic (ex andF orF entry number)
open SetArithmetic (two rename)
open GraphKit (depth ambient computation)

/-- Each child contributes a set of objects to the recursive value.
For a check name, each child contributes one ordered pair with an empty tag. -/
inductive Operation where
  | rank
  | level
  | check

def relation : Operation → HF.Formula 2
  | .rank => orF (.mem 0 1) (.eq 0 1)
  | .level => .all (.imp (.mem 0 1) (.mem 0 2))
  | .check => ex (andF (VonNeumannArithmetic.empty 0) (VonNeumannArithmetic.ordered 2 0 1))

theorem rankSyntax : computation (relation .rank) = GraphKit.rankFormula := rfl
theorem levelSyntax : computation (relation .level) = GraphKit.levelFormula := rfl

def collectF (p : HF.Formula 2) : HF.Formula 0 :=
  let q : HF.Formula 6 := rename (two 0 1) p
  Atoms.Equation.closeFour (RawCollect.sentenceAt 0 q)

/-- The filter in slots z,x asks for some y in x justifying z. -/
def filterBody (p : HF.Formula 2) : HF.Formula 2 :=
  ex (andF (.mem 0 2) (rename (two 1 0) p))

def bounded (p : HF.Formula 2) : Prop :=
  Deduction context (ambient (collectF p) Fin.elim0) (2^256) 16301 ∧
  Deduction context (ambient (PathSeparate.sepF (filterBody p)) Fin.elim0) 32768 27123

theorem give {p : HF.Formula 2} (h : depth p ≤ 52) : bounded p := by
  constructor
  · exact RawCollect.atFour (P:=rename (two 0 1) p) (by rw [GraphKit.depth_rename]; omega)
  · apply PathSeparate.sepGround _ (by decide)
    simp only [filterBody,GraphKit.depth_ex,GraphKit.depth_and,GraphKit.depth_rename,depth]
    omega

def hereditaryIn : HF.Formula 2 :=
  andF (.mem 0 1) (.all (.imp (.mem 0 1) (.mem 0 2)))

theorem numeralFilters :
    Deduction context (ambient (PathSeparate.sepF (number (0 : Fin 1))) Fin.elim0)
      32768 27123 ∧
    Deduction context (ambient (PathSeparate.sepF hereditaryIn) Fin.elim0) 32768 27123 :=
  ⟨PathSeparate.sepGround _ (by decide) (by decide +kernel),
   PathSeparate.sepGround _ (by decide) (by decide +kernel)⟩

end Q5Bounds.Frontend.SetProof.Hierarchy
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingHierarchyGround

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeGroundInduct
section


/-! # Closing membership induction before opening the forcing graph -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GroundRules
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0
open CodeInduction
open GraphKit (depth ambient)
open Line.Ground (inductionF)
open Source (Deduction)
open Source.Forcing.Realize.Critical (context)
open Foundation.RawInduction

variable {n d : Nat}

private theorem closeAt {p : HF.Formula n} (sm : depth p + n ≤ bound + 40)
    (u : available p d) :
    Deduction context (ambient (Foundation.close p) Fin.elim0) (2^255) (d+2*n) := by
  induction n generalizing d with
  | zero =>
    have a := u Hierarchy.laws (by decide) (by decide) (by decide +kernel) Fin.elim0
    have eq : vec (Fin.elim0 : Fin 0 → Foundation.RawInduction.Id Uniform.inputScope) =
      Fin.elim0 := funext fun i => i.elim0
    rw [eq, Line.read_ambient] at a
    exact a
  | succ n ih =>
    have b := ih (p:=.all p) (by rw [depth]; omega) (bindOne (by omega) u)
    exact b.enlarge le_rfl (by omega)

/-- The coefficient of the arity is two, including when all parameters
are bound in the original setup before opening either graph witness. -/
theorem inductionAt (P : HF.Formula (n+1)) (a : n ≤ 32) (s : depth P ≤ 2^251) :
    Deduction context (ambient (Foundation.close (inductionF P)) Fin.elim0)
      (2^255) (2^253 + 4636 + 2*n) := by
  have u : available (inductionF P) (A+540) := by
    intro F Δ l h f g t σ
    exact openInduction s (h.enlarge le_rfl (by omega)) (by omega) (by omega) σ
  have b : depth (inductionF P) + n ≤ bound + 40 := by
    rw [Line.Ground.depth_induction,bound]
    omega
  exact closeAt b u

end Q5Bounds.Frontend.SetProof.GroundRules
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeGroundInduct

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeGroundList
section





/-! # Registering finite families of ground deductions

A registration keeps the deduction in the original setup together with
the formula *before* closing its parameter slots. After extending the
context we can supply several instances at once, each at its own tuple.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GroundRules
open Q5Bounds.Q5.Lower
open LaverWA0
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing.Realize.Critical (context)
open Source.Forcing.Realize.Critical.Local.Vacant (closedAtSetup)
open Line.Ground (inductionF depth_induction)
open GraphKit (depth)
open Force (Pf get pad)
open SetArithmetic (rename)
open private Line.rename_comp from Hub.ClassCost

variable {n m k d : Nat} {Ω : List (HF.Formula 1)} {Γ : List (HF.Formula n)}
  {Δ : List (HF.Formula m)} {f : Fin n → Fin m}

/-- The price of closing a formula is paid at setup. The field
`safe` licenses specialisation at the rank of the set frontend. -/
structure Rule where
  arity : Nat
  body : HF.Formula arity
  count : arity ≤ 32
  safe : depth body + arity ≤ 2^252+32
  rank : Nat
  height : Nat
  proof : Source.Deduction context (GraphKit.ambient (Foundation.close body) Fin.elim0) rank height
  rankOk : rank ≤ 2^255
  heightOk : height ≤ 2^253 + 4700

def Rule.sentence (r : Rule) := Foundation.close r.body

/-- Slot zero of the open scheme names the bounding set. -/
def Rule.separate (P : HF.Formula (n+1)) (a : n ≤ 9) (s : depth P ≤ 1000) : Rule :=
  ⟨n+1, PathSeparate.schema P, by omega, by rw [PathSeparate.schemaDepth]; omega,
   32768, 27123, PathSeparate.sepGround P a s, by decide, by decide⟩

/-- The induction subject is already bound. All other slots remain open. -/
def Rule.induct (P : HF.Formula (n+1)) (a : n ≤ 32) (s : depth P ≤ 2^251) : Rule :=
  ⟨n, inductionF P, a, by rw [depth_induction]; omega,
   2^255, 2^253 + 4636 + 2*n, inductionAt P a s, le_rfl, by omega⟩

def install (rs : List Rule) (Ω : List (HF.Formula 1)) :=
  rs.map (fun r => closedAtInput r.sentence) ++ Ω

variable {rs ts : List Rule} {r : Rule}

theorem installed (hr : r ∈ rs) (Ω : List (HF.Formula 1)) :
    closedAtInput r.sentence ∈ install rs Ω :=
  List.mem_append_left _ (List.mem_map_of_mem (f:=fun r => closedAtInput r.sentence) hr)

/-- Mixed lists can be added to any previously funded input. -/
theorem background (rs : List Rule) (b : Background Ω) : Background (install rs Ω) := by
  intro u hu
  rcases List.mem_append.mp hu with h | h
  · obtain ⟨t,_,rfl⟩ := List.mem_map.mp h
    have paid := closedAtSetup (p:=t.sentence) t.proof
    have ht := t.heightOk
    exact b.consClosed paid (t.rankOk.trans (by decide)) (by omega) _ List.mem_cons_self
  · exact b _ h

def Ready (Γ : List (HF.Formula n)) (rs : List Rule) : Prop :=
  ∀ r ∈ rs, Order.closed n r.sentence ∈ Γ

theorem Ready.ofClosed (h : Atoms.Equation.Closed Γ (install rs Ω)) : Ready Γ rs :=
  fun _ hr => h _ (installed hr Ω)

theorem Ready.restrict (h : Ready Γ rs) (i : ts ⊆ rs) : Ready Γ ts :=
  fun _ hr => h _ (i hr)

theorem Ready.map (h : Ready Γ rs) (i : Force.extend f Γ Δ) : Ready Δ rs := by
  intro r hr
  have a := i _ (h _ hr)
  rw [Order.closed, Line.rename_comp, show f ∘ (Fin.elim0 : Fin 0 → Fin n) = Fin.elim0
    from funext (fun i => i.elim0)] at a
  exact a

theorem Ready.specialise (h : Ready Γ rs) (i : r ∈ rs) (σ : Fin r.arity → Fin n) :
    Pf Γ (rename σ r.body) (2*r.arity) :=
  Foundation.reopenAt σ r.safe (h r i)

theorem Ready.separate {P : HF.Formula (k+1)} {a : k ≤ 9} {s : depth P ≤ 1000}
    (h : Ready Γ rs) (i : Rule.separate P a s ∈ rs) (x : Fin n) (σ : Fin k → Fin n) :
    Pf Γ (rename (Fin.cases x σ) (PathSeparate.schema P)) (2*(k+1)) :=
  h.specialise i (Fin.cases x σ)

theorem Ready.induct {P : HF.Formula (k+1)} {a : k ≤ 32} {s : depth P ≤ 2^251}
    (h : Ready Γ rs) (i : Rule.induct P a s ∈ rs) (σ : Fin k → Fin n) :
    Pf Γ (rename σ (inductionF P)) (2*k) :=
  h.specialise i σ

/-- Each use chooses its own arguments. Repeated uses are allowed. -/
structure Use (rs : List Rule) (n : Nat) where
  rule : Rule
  index : rule ∈ rs
  args : Fin rule.arity → Fin n

def Use.formula (u : Use rs n) := rename u.args u.rule.body

variable {X : HF.Formula n}

/-- Height increases by a common upper bound on the opening costs.
There is no dependence on the number of uses. -/
theorem Ready.dischargeAt (h : Ready Γ rs) (xs : List (Use rs n))
    (c : ∀ x ∈ xs, 2*x.rule.arity ≤ k) (a : Pf (xs.map Use.formula ++ Γ) X d) :
    Pf Γ X (k+d) := by
  apply a.supplyAll le_rfl
  intro u hu
  rcases List.mem_append.mp hu with e | e
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp e
    exact pad (h.specialise x.index x.args) (c x hx)
  · exact get e

theorem Ready.discharge (h : Ready Γ rs) (xs : List (Use rs n))
    (a : Pf (xs.map Use.formula ++ Γ) X d) : Pf Γ X (64+d) :=
  h.dischargeAt xs (fun x _ => Nat.mul_le_mul_left 2 x.rule.count) a

end Q5Bounds.Frontend.SetProof.GroundRules
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeGroundList

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSearchPairAdjoin
section



/-! # Pairing from the empty member of an inductive set and two adjunctions -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open AddSeed (Pf get extra ap)
open private LaverWA0.VonNeumannArithmetic.inductiveSet from Q5Bounds.Theory.VonNeumannArithmetic

def insertAt {n : Nat} (g p A : Fin n) := HF.Formula.all
  (andF ((HF.Formula.mem 0 A.succ).imp (orF (.mem 0 g.succ) (.eq 0 p.succ)))
    ((orF (.mem 0 g.succ) (.eq 0 p.succ)).imp (.mem 0 A.succ)))

def adjoinF : HF.Formula 0 := .all (.all (ex (insertAt 2 1 0)))

variable {n : Nat} {Γ : List (HF.Formula n)} {x y e s z : Fin n}

private theorem zeroMember (k : Pf Γ (LaverWA0.VonNeumannArithmetic.inductiveSet x) 0) : Pf Γ (ex (empty 0)) 84 := by
  let P := andF (empty 0) (HF.Formula.mem 0 x.succ)
  have p : Pf (P :: Γ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have a := p.left (of_decide_eq_true rfl)
  exact (k.left (of_decide_eq_true rfl)).exE (a.exFresh (of_decide_eq_true rfl))
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)

private theorem getEmpty (i : Order.closed n NumberSetup.seed ∈ Γ) :
    Pf Γ (ex (empty 0)) 132 := by
  have t : Pf Γ (ex (LaverWA0.VonNeumannArithmetic.inductiveSet 0)) 0 := get i
  have k : Pf (LaverWA0.VonNeumannArithmetic.inductiveSet 0 :: Γ.map (rename Fin.succ)) (LaverWA0.VonNeumannArithmetic.inductiveSet 0) 0 :=
    get List.mem_cons_self
  exact t.exE (q:=ex (empty 0)) (zeroMember k) (of_decide_eq_true rfl) (of_decide_eq_true rfl)

private theorem insert (a : Order.closed n adjoinF ∈ Γ) (g p : Fin n) :
    Pf Γ (ex (insertAt g.succ p.succ 0)) 4 := by
  have t : Deriv Γ (.all (.all (ex (insertAt 2 1 0)))) 0 0 := .hyp a
  exact ((t.allE g).allE p).enlarge (of_decide_eq_true rfl) le_rfl

private theorem readPair (a : Pf Γ (empty e) 0) (b : Pf Γ (insertAt e x s) 0)
    (c : Pf Γ (insertAt s y z) 0) : Pf Γ (doubleton x y z) 128 := by
  let Δ := Γ.map (rename Fin.succ)
  let E := HF.Formula.mem 0 e.succ
  let S := HF.Formula.mem 0 s.succ
  let Z := HF.Formula.mem 0 z.succ
  let X := HF.Formula.eq 0 x.succ
  let Y := HF.Formula.eq 0 y.succ
  have ha : Pf Δ (E.imp .bot) 2 := a.fresh.enlarge (of_decide_eq_true rfl) le_rfl
  have hb : Pf Δ (andF (S.imp (orF E X)) ((orF E X).imp S)) 2 :=
    b.fresh.enlarge (of_decide_eq_true rfl) le_rfl
  have hc : Pf Δ (andF (Z.imp (orF S Y)) ((orF S Y).imp Z)) 2 :=
    c.fresh.enlarge (of_decide_eq_true rfl) le_rfl
  have sx : Pf Δ (S.imp X) 30 := by
    have k := ap (AddSeed.extra S (hb.left (of_decide_eq_true rfl))) (get (d:=0) List.mem_cons_self)
    exact (ap k (AddSeed.extra _ ha)).impI.enlarge (of_decide_eq_true rfl) le_rfl
  have xs : Pf Δ (X.imp S) 30 := by
    have k : Pf (X :: Δ) (orF E X) 2 :=
      (AddSeed.extra (E.imp .bot) (get (d:=0) List.mem_cons_self)).impI.enlarge (of_decide_eq_true rfl) le_rfl
    exact (ap (AddSeed.extra _ (hb.right (of_decide_eq_true rfl))) k).impI.enlarge
      (of_decide_eq_true rfl) (by decide)
  have f : Pf Δ (Z.imp (orF X Y)) 64 := by
    have k := ap (AddSeed.extra Z (hc.left (of_decide_eq_true rfl))) (get (d:=0) List.mem_cons_self)
    have j : Pf (S :: X.imp .bot :: Z :: Δ) X 31 :=
      ap (AddSeed.extra _ (AddSeed.extra _ (AddSeed.extra _ sx))) (get (d:=0) List.mem_cons_self)
    have no := ap (get (d:=0) (.tail _ List.mem_cons_self)) j
    exact ((AddSeed.extra (X.imp .bot) k).mp no.impI).impI.impI.enlarge (of_decide_eq_true rfl) (by decide)
  have g : Pf Δ ((orF X Y).imp Z) 64 := by
    have k : Pf (orF X Y :: Δ) (orF X Y) 0 := get List.mem_cons_self
    have j : Pf (X :: S.imp .bot :: orF X Y :: Δ) S 31 :=
      ap (AddSeed.extra _ (AddSeed.extra _ (AddSeed.extra _ xs))) (get (d:=0) List.mem_cons_self)
    have no := ap (get (d:=0) (.tail _ List.mem_cons_self)) j
    have l := ((AddSeed.extra (S.imp .bot) k).mp no.impI).impI
    exact ((AddSeed.extra _ (hc.right (of_decide_eq_true rfl))).mp l).impI.enlarge
      (of_decide_eq_true rfl) (by decide)
  exact (f.andI g (of_decide_eq_true rfl)).allI.enlarge (of_decide_eq_true rfl) (by decide)

private theorem make (i : Order.closed n NumberSetup.seed ∈ Γ)
    (a : Order.closed n adjoinF ∈ Γ) (x y : Fin n) :
    Pf Γ (ex (doubleton x.succ y.succ 0)) 284 := by
  let Δ := empty 0 :: Γ.map (rename Fin.succ)
  let Ξ := insertAt 1 x.succ.succ 0 :: Δ.map (rename Fin.succ)
  let Θ := insertAt 1 y.succ.succ.succ 0 :: Ξ.map (rename Fin.succ)
  have a' : Order.closed (n+1) adjoinF ∈ Δ :=
    .tail _ (List.mem_map_of_mem (f:=rename Fin.succ) a)
  have a'' : Order.closed (n+2) adjoinF ∈ Ξ :=
    .tail _ (List.mem_map_of_mem (f:=rename Fin.succ) a')
  have t : Pf Θ (doubleton x.succ.succ.succ y.succ.succ.succ 0) 128 :=
    readPair (e:=2) (s:=1) (get (.tail _ (.tail _ List.mem_cons_self)))
      (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have h : Pf Ξ (ex (doubleton x.succ.succ.succ y.succ.succ.succ 0)) 188 :=
    (insert a'' 0 y.succ.succ).exE (q:=ex (doubleton x.succ.succ.succ y.succ.succ.succ 0))
      (t.exFresh (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  have j : Pf Δ (ex (doubleton x.succ.succ y.succ.succ 0)) 236 :=
    (insert a' 0 x.succ).exE (q:=ex (doubleton x.succ.succ y.succ.succ 0))
      h (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact (getEmpty i).exE (q:=ex (doubleton x.succ y.succ 0)) j
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)

theorem pair : AddSeed.Pf (NumberSetup.seed :: adjoinF :: [Order.eqRefl, Order.eqSymm,
    Order.eqTrans, Order.eqMem, GroundMatrix.Equality.extF])
    (PureZFCore.sentence .pairing) 3000 := by
  let Δ := NumberSetup.seed :: adjoinF :: [Order.eqRefl, Order.eqSymm,
    Order.eqTrans, Order.eqMem, GroundMatrix.Equality.extF]
  have t : Pf ((Δ.map (rename Fin.succ)).map (rename Fin.succ)) (ex (doubleton 2 1 0)) 284 :=
    make List.mem_cons_self (.tail _ List.mem_cons_self) 1 0
  exact t.allI.allI.enlarge (of_decide_eq_true rfl) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSearchPairAdjoin
