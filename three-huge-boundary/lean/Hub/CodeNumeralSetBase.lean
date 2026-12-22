import Hub.CodeCheckChild
import Hub.CodeOwnerNames
import Hub.CodeCoordBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeNumeralSetBase
section



/-! # An owner for the literal names of guarded numerals -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Positive.NumeralSet
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction
open Line.Ground (old)
open RawAccessibleNames (guard)
open Proof
open Source.Forcing.Realize.Critical
variable {F G : Ctx} {Γ : Assumptions F}

open private Positive.renameExists Positive.renameGuard
  from Hub.CodePositiveNames

def members (w : Raw F) : Form F :=
  ((member top (old w)).iff ((literal .here).existsFreeTop Kind.num)).forallFreeTop Kind.raw

def branch := members top :: liftHyps .raw ForcedFinish.start

theorem memberLaw : Deduction branch (members top) 0 0 := .hyp .here

theorem membersRank (w : Raw F) : formulaRank (members w) ≤ 32 := by
  simp only [members,formulaRank_all,formulaRank,member,formulaRank_ex,literal,rank_guard]
  decide

theorem renameLiteral (ρ : VariableRenaming F G) (i : Variable F Kind.raw) :
    ((literal i).existsFreeTop Kind.num).renameFree ρ =
      (literal (ρ i)).existsFreeTop Kind.num := by
  rw [Positive.renameExists]
  apply congrArg (Formula.existsFreeTop (σ:=language) Kind.num)
  exact congrArg₂ Formula.conj (Positive.renameGuard (VariableRenaming.lift ρ) .here) rfl

theorem renameMembers (ρ : VariableRenaming F G) (i : Variable F Kind.raw) :
    (members (.fvar i)).renameFree ρ = members (.fvar (ρ i)) := by
  rw [members,rename_forall]
  apply congrArg (Formula.forallFreeTop (σ:=language) Kind.raw)
  exact congrArg₂ Formula.iff rfl (renameLiteral (VariableRenaming.lift ρ) .here)

end Q5Bounds.Frontend.SetProof.Positive.NumeralSet
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeNumeralSetBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeNumeralSetIssue
section


/-! # Declaring the class of guarded numeral names below the starting node -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Positive.NumeralSet
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction hiding below
open Line.Ground (old)
open RawAccessibleNames (guard)
open Proof
open Source.Forcing.Realize.Critical
variable {F G : Ctx} {Γ : Assumptions F}

open GraphKit
open Uniform (inputScope)
open Local (ext issued issueStart actual)
open Local.Owner ( m c belongsX compareCost byClass replaceBody)
open private Q5Bounds.Q5.Lower.GraphKit.transitivity from Q5Bounds.Q5.Lower.GraphFacts

abbrev desc (F : Ctx) : Form (.raw :: F) := (literal .here).existsFreeTop Kind.num
abbrev request : Form (.raw :: inputScope) := (below top (old start)).conj (desc inputScope)
abbrev issuedClass := classLaw request
abbrev classified := issuedClass :: liftHyps .cls context
abbrev published := issued start :: liftHyps .raw classified
abbrev check := liftHyps .raw published
abbrev selected : Form Local.Owner.F :=
  (below top c).conj (desc (.raw :: ext))

private theorem classShift : issuedClass.weakenFree Kind.raw =
    (belongsX.iff selected).forallFreeTop Kind.raw := by
  rw [issuedClass,classLaw,weaken_forall]
  apply congrArg (Formula.forallFreeTop (σ:=language) Kind.raw)
  refine congrArg₂ Formula.iff rfl (congrArg₂ Formula.conj rfl ?_)
  change ((desc inputScope).renameFree
    (VariableRenaming.lift (VariableRenaming.weaken Kind.cls))).renameFree
    (VariableRenaming.lift (VariableRenaming.weaken Kind.raw)) = desc (.raw :: ext)
  rw [desc,renameLiteral,renameLiteral]; rfl

private theorem readClass : Deduction check (belongsX.iff selected) 5961 120 := by
  have init : Deduction classified issuedClass 0 0 := .hyp .here
  have d := (init.lift .raw).weaken (issued start)
  rw [classShift] at d
  apply (Local.Owner.opened d).enlarge <;> decide +kernel

private theorem trans :
    Deduction check ((below top c).imp ((below c (old top)).imp (below top (old top)))) 5961 120 := by
  have ht : Test.deduction Q5Bounds.Q5.Lower.GraphKit.transitivity ∈ standard requests :=
    List.mem_append_left _ (.tail _ (.tail _ (.head _)))
  have d := (((((test ht).lift .cls).weaken issuedClass).lift .raw).weaken (issued start)).lift .raw
  apply (((d.allEBound (old top)).allEBound c).allEBound top).enlarge <;> decide +kernel

private theorem point : Deduction check (m.iff selected) 5961 132 := by
  have i : Deduction published (issued start) 0 0 := .hyp .here
  have d : Deduction check actual 5961 120 := by
    apply (Local.Owner.opened i.right).enlarge <;> decide +kernel
  have a : Deduction check (below c (old top)) 5961 120 := by
    apply (i.left.lift .raw).enlarge <;> decide +kernel
  apply compareCost (M:=m) (X:=belongsX) (A:=below top c) (B:=below top (old top))
    (P:=desc (.raw :: ext)) d readClass a trans
  all_goals decide +kernel

abbrev node : Raw (.raw :: .raw :: inputScope) := old (old start)
abbrev bounded : Form (.raw :: inputScope) :=
  ((member top (old top)).iff ((below top node).conj (desc (.raw :: inputScope)))).forallFreeTop Kind.raw

open private Q5Bounds.Frontend.Sets.rename_exists from Q5Bounds.Frontend.Sets

private theorem shiftBounded :
    (bounded.existsFreeTop Kind.raw : Form inputScope).weakenFree Kind.cls =
      ((m.iff selected).forallFreeTop Kind.raw).existsFreeTop Kind.raw := by
  change (Formula.existsFreeTop (σ:=language) Kind.raw bounded).renameFree
    (VariableRenaming.weaken Kind.cls) = _
  rw [Q5Bounds.Frontend.Sets.rename_exists,bounded,rename_forall]
  apply congrArg (Formula.existsFreeTop (σ:=language) Kind.raw)
  apply congrArg (Formula.forallFreeTop (σ:=language) Kind.raw)
  exact congrArg₂ Formula.iff rfl (congrArg₂ Formula.conj rfl
    (renameLiteral (F:=.raw :: .raw :: inputScope) (G:=Local.Owner.F)
      (VariableRenaming.lift (VariableRenaming.lift
      (VariableRenaming.weaken Kind.cls))) .here))

theorem allocate : Deduction context (bounded.existsFreeTop Kind.raw) 5961 144 := by
  apply byClass (D:=request)
  · rw [shiftBounded]
    have t : Deduction published ((m.iff selected).forallFreeTop Kind.raw) 5961 133 := by
      apply point.allI.enlarge <;> decide +kernel
    apply replaceBody (issueStart.weaken issuedClass) t
    all_goals decide +kernel
  all_goals decide +kernel

end Q5Bounds.Frontend.SetProof.Positive.NumeralSet
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeNumeralSetIssue

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeNumeralSetGuard
section



/-! # The owner is accessible because each literal member is a guarded name -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Positive.NumeralSet
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction
open Line.Ground (old)
open RawAccessibleNames (guard)
open Proof
open Source.Forcing.Realize.Critical
variable {F G : Ctx} {Γ : Assumptions F}

open private CodeInduction.Quot.fwd from Hub.CodeCoordBase

private theorem atChild :
    Deduction (liftHyps .raw branch)
      ((Local.RankStep.child ForcedFinish.base).imp ((literal .here).existsFreeTop Kind.num))
      100 4 := by
  have a := memberLaw
  unfold members at a
  apply (CodeInduction.Quot.fwd (Local.Owner.opened a)).enlarge
    <;> exact of_decide_eq_true rfl

theorem names : Deduction branch (namesOnly top) 100 12 := by
  apply atChild.allI.enlarge <;> exact of_decide_eq_true rfl

private theorem tokenGuard {Γ' : Assumptions (.num :: F)} (i : Variable F Kind.raw) :
    Deduction (literal i :: Γ') (guard (.fvar (.there i))) 100 8 := by
  have a : Deduction (literal i :: Γ') (literal i) 0 0 := .hyp .here
  let z : Raw (.num :: F) := .fvar (.there i)
  have r : Deduction (literal i :: Γ') (.equal z z) 0 0 := ⟨Proof.eqRefl _,le_rfl,le_rfl⟩
  have s := a.right.eqSubstBound (.equal (.bvar .here) (.fvar (.there i))) r
  have t : Deduction (literal i :: Γ') (.equal (name .here) z) 32 4 :=
    s.enlarge (of_decide_eq_true rfl) (by decide)
  apply (t.eqSubstBound (guard (top : Raw (.raw :: .num :: F))).abstractFreeTop
    a.left).enlarge <;> exact of_decide_eq_true rfl

theorem accessible : Deduction branch (guard top) 100 33 := by
  apply Local.RankStep.guardI
  let m := Local.RankStep.child ForcedFinish.base
  have a := (atChild.weaken m).mp (.hyp .here)
  have t := Deduction.exE (q:=guard top) (b:=literal .here) a (tokenGuard .here)
  apply t.intro.allI.enlarge <;> exact of_decide_eq_true rfl

end Q5Bounds.Frontend.SetProof.Positive.NumeralSet
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeNumeralSetGuard

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeNumeralSet
section



/-! # All numerical names lie below the graph's first node

The added cutoff in the descriptor is discharged using the numerical
clause of the initial graph facts and the literal equality in the name. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Positive.NumeralSet
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction hiding below
open Line.Ground (old)
open RawAccessibleNames (guard)
open Proof
open Source.Forcing.Realize.Critical
variable {F G : Ctx} {Γ : Assumptions F}

open Uniform (inputScope)
open private CodeInduction.Quot.fwd CodeInduction.Quot.iffIntro
  from Hub.CodeCoordBase

abbrev owner := bounded :: liftHyps .raw context
abbrev testScope := liftHyps .raw owner
abbrev values := desc (.raw :: inputScope)
abbrev child : Form (.raw :: .raw :: inputScope) := member top (old top)
abbrev prior := below top node

private theorem atNumeral :
    Deduction (literal .here :: liftHyps .num (values :: testScope))
      (prior.weakenFree Kind.num) 5961 128 := by
  let Δ := literal .here :: liftHyps .num (values :: testScope)
  have w : Deduction Δ (literal .here) 0 0 := .hyp .here
  have n := ((((((initialFacts.right.left.right.lift .raw).weaken bounded).lift .raw).weaken
    values).lift .num).weaken (literal .here))
  have k : Deduction Δ (below (name .here) (node.weakenFree Kind.num)) 5961 120 := by
    apply (n.allEBound (number .here)).enlarge <;> decide +kernel
  let z : Raw (.num :: .raw :: .raw :: inputScope) := .fvar (.there .here)
  have r : Deduction Δ (.equal z z) 0 0 := ⟨Proof.eqRefl _,le_rfl,le_rfl⟩
  have e : Deduction Δ (.equal (name .here) z) 32 4 :=
    (w.right.eqSubstBound (.equal (.bvar .here) (.fvar (.there .here))) r).enlarge
      (of_decide_eq_true rfl) (by decide)
  let p := below (top : Raw (.raw :: .num :: .raw :: .raw :: inputScope))
    (old (node.weakenFree Kind.num))
  apply (e.eqSubstBound p.abstractFreeTop k).enlarge <;> decide +kernel

private theorem belowNode : Deduction (values :: testScope) prior 5961 132 := by
  have d : Deduction (values :: testScope) values 0 0 := .hyp .here
  apply (d.exE (b:=literal .here) (q:=prior) atNumeral).enlarge <;> decide +kernel

private theorem simplify : Deduction owner (members top) 5961 150 := by
  have a : Deduction owner bounded 0 0 := .hyp .here
  have t : Deduction testScope (child.iff (prior.conj values)) 64 2 := by
    unfold bounded at a
    apply (Local.Owner.opened a).enlarge <;> decide +kernel
  have f : Deduction (child :: testScope) values 100 8 := by
    apply (((CodeInduction.Quot.fwd t).weaken child).mp (.hyp .here)).right.enlarge
      <;> decide +kernel
  have i : Deduction (values :: testScope) values 0 0 := .hyp .here
  have b : Deduction (values :: testScope) child 5961 140 := by
    apply ((t.backward.weaken values).mp (belowNode.andI i)).enlarge <;> decide +kernel
  apply (CodeInduction.Quot.iffIntro f.intro b.intro).allI.enlarge <;> decide +kernel

def result (F : Ctx) : Form F :=
  (members top).existsFreeTop Kind.raw

theorem ground : Deduction context (result inputScope) 5961 156 := by
  obtain ⟨w,r,t⟩ := simplify
  have a : Deduction owner ((result inputScope).weakenFree Kind.raw) 5961 151 := by
    refine ⟨w.exIHere,?_,?_⟩
    · erw [rank_exIHere]
      exact max_le r (by decide +kernel)
    · erw [height_exIHere]; exact Nat.succ_le_succ t
  apply (allocate.exE (q:=result inputScope) (b:=bounded) a).enlarge <;> decide +kernel

theorem atSetup : Deduction ForcedFinish.start (result ForcedFinish.base) 5961 166 := by
  have a := Local.Vacant.inSetup ground
  simp only [Telescope.lift] at a
  exact a

open ForcedFinish (base)
open private Positive.closedRank from Hub.CodeCheckChild

private theorem sliceRank : formulaRank (slice base) ≤ 32768 := by
  have c := Positive.closedRank (top : Raw (.raw :: base))
  have n := namesRank (top : Raw (.raw :: base))
  simp only [slice,formulaRank,rank_guard]; omega

private theorem pack (h : Deduction branch (closed top) (2^252) (2^252)) :
    Deduction branch (slice base) (2^252) (2^252+4) := by
  apply (accessible.andI (h.andI names)).enlarge
  · have c := Positive.closedRank (top : Raw (.raw :: base))
    have n := namesRank (top : Raw (.raw :: base))
    simp only [formulaRank,rank_guard]; omega
  · decide

theorem fromClosed (h : Deduction branch (closed top) (2^252) (2^252)) :
    Deduction ForcedFinish.start (omegaSet base) (2^253) (2^253-1) := by
  obtain ⟨w,r,t⟩ := pack h
  have a : Deduction branch ((omegaSet base).weakenFree Kind.raw) (2^252) (2^252+5) := by
    refine ⟨w.exIHere,?_,?_⟩
    · erw [rank_exIHere]
      have := sliceRank
      simp only [sortRank]; omega
    · erw [height_exIHere]; exact Nat.succ_le_succ t
  apply (atSetup.exE (b:=members top) (q:=omegaSet base) a).enlarge _ (by decide)
  have m := membersRank (top : Raw (.raw :: base))
  have s := sliceRank
  simp only [omegaSet,formulaRank_ex,sortRank]; omega

end Q5Bounds.Frontend.SetProof.Positive.NumeralSet
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeNumeralSet
