import Hub.CodeCoordBase
import Hub.Domain
import Hub.CodeOwnerNames

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeOwnerTransfer
section


/-! # Apply a binary test to the two level names and their cutoffs -/
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local.Owner
open Q5Bounds.Q5 Q5Bounds.Q5.Lower GraphKit
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Uniform (inputScope)
open Proof

open RawAccessibleNames (guard)
open GraphEntry (slots)

abbrev two (x y : Raw B) : Actual Two B :=
  VariableSubstitution.cons x (VariableSubstitution.cons y VariableSubstitution.empty)

private def vals : Actual (slots Two) B :=
  VariableSubstitution.cons (old top) (VariableSubstitution.cons top
    (two (old (old start)) (old (old image))))

theorem transport (P : Form Two) (h : moves P ∈ standard requests) :
    Deduction bothVars (stage (inst P (two (old top) (old (old start))))
      (inst P (two top (old (old image))))) 5961 116 := by
  have d := underTwo (GraphKit.transfer P (label (slots Two))
    (GraphKit.source Two) (GraphKit.target Two)) vals h rfl
  change Deduction bothVars (stage
    ((inst P (GraphKit.source Two)).substituteFree (plug₂ vals))
    ((inst P (GraphKit.target Two)).substituteFree (plug₂ vals))) _ _ at d
  rw [inst_subst,inst_subst] at d
  have left : Eq (α := Actual Two B) (fun i => (GraphKit.source Two i).substituteMapped
      VariableSubstitution.boundId (plug₂ vals)) (two (old top) (old (old start))) := by
    funext _ i
    cases i with
    | here => rfl
    | there j => cases j with
      | here => rfl
      | there k => cases k
  have right : Eq (α := Actual Two B) (fun i => (GraphKit.target Two i).substituteMapped
      VariableSubstitution.boundId (plug₂ vals)) (two top (old (old image))) := by
    funext _ i
    cases i with
    | here => rfl
    | there j => cases j with
      | here => rfl
      | there k => cases k
  rw [left,right] at d
  exact d

end Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local.Owner
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeOwnerTransfer

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeOwnerAt
section



/-! # Transfer the guard to the chosen graph image -/
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local.Owner
open Q5Bounds.Q5 Q5Bounds.Q5.Lower GraphKit
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Uniform (inputScope)
open Proof

open RawAccessibleNames (guard)

theorem guardTransferAt :
    Deduction bothVars (stage (eligible.weakenFree Kind.raw) (guard top)) 5961 116 := by
  have h : moves (guard (.fvar .here)) ∈ standard requests :=
    List.mem_append_left _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
  have d := transport _ h
  rw [subst_guard,subst_guard] at d
  let ρ : VariableRenaming S B := VariableRenaming.weaken Kind.raw
  rw [show Formula.weakenFree (σ := language) Kind.raw eligible =
      inst (guard (top : Raw S)) (VariableSubstitution.of_renaming ρ)
    from (Formula.substituteMapped_of_renaming ρ eligible).symm,
    subst_guard]
  exact d

end Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local.Owner
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeOwnerAt

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingHeadGraphLevel
section


/-! # The literal domain of the partial graph

The finite request bundle gives an outer declaration and transitivity.
Apply the declaration at any chosen cutoff r with descriptor
"guarded and below r". Every selected child is below the new owner by
transitivity, giving both directions of the literal membership law.
The owner need never be below r. This is the first witness needed in
the construction of Ground.whole_graph. -/
noncomputable section
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local.GraphDomain
open Q5Bounds.Q5 Q5Bounds.Q5.Lower GraphKit
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Uniform (inputScope)
open Proof
open RawAccessibleNames (guard)
open private Q5Bounds.Frontend.Sets.rename_exists from Q5Bounds.Frontend.Sets
open private Local.Owner.renameGuard from Hub.CodeOwnerNames
open private outerTheorem from Hub.CodeCoordBase
open private Q5Bounds.Q5.Lower.GraphKit.transitivity from Q5Bounds.Q5.Lower.GraphFacts

/- The domain at r, and later the two reflected sections at p and w,
   all use this same construction. -/
namespace Section

private abbrev anchor (c : Variable inputScope Kind.raw) : Raw inputScope := .fvar c

abbrev accepts (c : Variable inputScope Kind.raw) : Pred (.raw :: inputScope) :=
  (below top (old (old (anchor c)))).conj (guard top)

abbrev description (c : Variable inputScope Kind.raw) : Pred inputScope :=
  ((RankStep.child inputScope).iff (accepts c)).forallFreeTop Kind.raw

private abbrev law (c : Variable inputScope Kind.raw) := classLaw (request (anchor c))
private abbrev withClass (c : Variable inputScope Kind.raw) := (law c) :: liftHyps .cls context
private abbrev withName (c : Variable inputScope Kind.raw) := issued (anchor c) :: liftHyps .raw (withClass c)
private abbrev checking (c : Variable inputScope Kind.raw) := liftHyps .raw (withName c)
private abbrev boundary (c : Variable inputScope Kind.raw) : Raw Owner.F := old (old ((anchor c).weakenFree Kind.cls))
private abbrev chosen (c : Variable inputScope Kind.raw) : Form Owner.F := (below top (boundary c)).conj (guard top)
private abbrev wanted (c : Variable inputScope Kind.raw) : Form Owner.F := Owner.m.iff (chosen c)

private theorem declaration (c : Variable inputScope Kind.raw) :
    Deduction (withClass c) ((issued (anchor c)).existsFreeTop Kind.raw) 5961 136 := by
  have d := outerTheorem.lift .cls
  apply ((((d.allEBound ((anchor c).weakenFree Kind.cls)).allEBound X).allEBound X).weaken (law c)).enlarge
    <;> exact of_decide_eq_true rfl

private theorem membership (c : Variable inputScope Kind.raw) : Deduction (checking c) (Owner.belongsX.iff (chosen c)) 5961 120 := by
  have eq : (law c).weakenFree Kind.raw = (Owner.belongsX.iff (chosen c)).forallFreeTop Kind.raw := by
    rw [law,classLaw,weaken_forall]
    apply congrArg (Formula.forallFreeTop (σ := language) Kind.raw)
    refine congrArg₂ Formula.iff rfl (congrArg₂ Formula.conj rfl ?_)
    change ((guard (top : Raw (.raw :: inputScope))).renameFree
      (VariableRenaming.lift (VariableRenaming.weaken Kind.cls))).renameFree
      (VariableRenaming.lift (VariableRenaming.weaken Kind.raw)) = guard top
    rw [Local.Owner.renameGuard,Local.Owner.renameGuard]
  have x : Deduction (withClass c) (law c) 0 0 := .hyp .here
  have y := (x.lift .raw).weaken (issued (anchor c))
  rw [eq] at y
  apply (Owner.opened y).enlarge <;> exact of_decide_eq_true rfl

private theorem compare (c : Variable inputScope Kind.raw) : Deduction (checking c) (wanted c) 5961 132 := by
  have a : Deduction (withName c) (issued (anchor c)) 0 0 := .hyp .here
  have b : Deduction (checking c) actual 5961 120 := by
    apply (Owner.opened a.right).enlarge <;> exact of_decide_eq_true rfl
  have edge : Deduction (checking c) (below (boundary c) (old top)) 5961 120 := by
    apply (a.left.lift .raw).enlarge <;> exact of_decide_eq_true rfl
  have d : Deduction (checking c)
      ((below top (boundary c)).imp ((below (boundary c) (old top)).imp (below top (old top))))
      5961 120 := by
    have ht : Test.deduction Q5Bounds.Q5.Lower.GraphKit.transitivity ∈ standard requests :=
      List.mem_append_left _ (.tail _ (.tail _ (.head _)))
    have t := (((((test ht).lift .cls).weaken (law c)).lift .raw).weaken (issued (anchor c))).lift .raw
    apply (((t.allEBound (old top)).allEBound (boundary c)).allEBound top).enlarge <;> exact of_decide_eq_true rfl
  apply Owner.compareCost (M:=Owner.m) (X:=Owner.belongsX) (A:=below top (boundary c))
    (B:=below top (old top)) (P:=guard top) b (membership c) edge d <;> exact of_decide_eq_true rfl

private theorem shift (c : Variable inputScope Kind.raw) : (((description c).existsFreeTop Kind.raw : Form inputScope).weakenFree Kind.cls : Form ext) =
    ((wanted c).forallFreeTop Kind.raw).existsFreeTop Kind.raw := by
  change (Formula.existsFreeTop (σ := language) Kind.raw (description c)).renameFree
    (VariableRenaming.weaken Kind.cls) = _
  rw [Q5Bounds.Frontend.Sets.rename_exists,description,rename_forall]
  apply congrArg (Formula.existsFreeTop (σ := language) Kind.raw)
  apply congrArg (Formula.forallFreeTop (σ := language) Kind.raw)
  exact congrArg₂ Formula.iff rfl (congrArg₂ Formula.conj rfl
    (Local.Owner.renameGuard (G:=.raw :: inputScope) (H:=.raw :: ext)
      (VariableRenaming.lift (VariableRenaming.weaken Kind.cls))))

theorem domain (c : Variable inputScope Kind.raw) : Deduction context ((description c).existsFreeTop Kind.raw) 5961 144 := by
  apply Owner.byClass (D:=request (anchor c))
  · rw [shift]
    have l : Deduction (withName c) ((wanted c).forallFreeTop Kind.raw) 5961 133 := by
      apply (compare c).allI.enlarge <;> exact of_decide_eq_true rfl
    exact Owner.replaceBody (declaration c) l (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)
  all_goals exact of_decide_eq_true rfl

end Section

abbrev accepts : Pred (.raw :: inputScope) :=
  (below top (old (old cutoff))).conj (guard top)

abbrev description : Pred inputScope :=
  ((RankStep.child inputScope).iff accepts).forallFreeTop Kind.raw

theorem domain : Deduction context (description.existsFreeTop Kind.raw) 5961 144 :=
  Section.domain (.there (.there (.there .here)))

end Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local.GraphDomain
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingHeadGraphLevel
