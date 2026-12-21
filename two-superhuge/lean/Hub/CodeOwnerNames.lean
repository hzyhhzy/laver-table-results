import Hub.CodeCoordBase
import Q5Bounds.Frontend.Sets
import Hub.CodeLinkUnary
import Hub.CodeSetNumeral
import Hub.CodeSetBlock

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeOwnerNames
section



/-! # The level law under the new class and the chosen owner -/
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local.Owner
open Q5Bounds.Q5 Q5Bounds.Q5.Lower GraphKit
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Uniform (inputScope)
open Proof

open RawAccessibleNames (guard)
open private Q5Bounds.Frontend.Sets.rename_exists from Q5Bounds.Frontend.Sets
open private substAll from Hub.Domain

abbrev F : Ctx := .raw :: .raw :: ext
abbrev c : Raw F := old (old (start.weakenFree Kind.cls))
abbrev selects : Form F := (below top c).conj (guard top)
abbrev belongsX : Form F := Q5Bounds.Frontend.belongs top
    ((X.weakenFree Kind.raw).weakenFree Kind.raw)
abbrev m : Form F := ScopeCalculus.member top (old top)
abbrev wanted : Form F := m.iff selects
abbrev isX : Form F := belongsX.iff selects

private theorem renameGuard {G H : Ctx} (ρ : VariableRenaming G H) :
    (guard (top : Raw (.raw::G))).renameFree (VariableRenaming.lift ρ) =
    guard (top : Raw (.raw::H)) := by
  rw [show Formula.renameFree (σ := language) (VariableRenaming.lift ρ)
    (guard (top : Raw (.raw::G))) =
      inst (guard top) (VariableSubstitution.of_renaming (VariableRenaming.lift ρ))
    from (Formula.substituteMapped_of_renaming _ _).symm]
  rw [subst_guard]
  rfl

theorem classShift :
    (classLaw (request start)).weakenFree Kind.raw = isX.forallFreeTop Kind.raw := by
  rw [classLaw,weaken_forall]
  apply congrArg (Formula.forallFreeTop (σ := language) Kind.raw)
  refine congrArg₂ Formula.iff rfl (congrArg₂ Formula.conj rfl ?_)
  change ((guard (top : Raw (.raw :: inputScope))).renameFree
    (VariableRenaming.lift (VariableRenaming.weaken Kind.cls))).renameFree
    (VariableRenaming.lift (VariableRenaming.weaken Kind.raw)) = guard top
  rw [renameGuard,renameGuard]

private abbrev orig : Pred (.raw :: inputScope) :=
  (ScopeCalculus.member top (old top)).iff
    ((below top (old (old start))).conj (guard top))

private theorem orig_eq : owner start = orig.forallFreeTop Kind.raw := by
  erw [owner,pullNext,levelPattern,substAll]
  apply congrArg (Formula.forallFreeTop (σ := language) Kind.raw)
  let t : Actual (.raw :: Two) (.raw :: .raw :: inputScope) := VariableSubstitution.liftFree (σ := language) Kind.raw
    (VariableSubstitution.liftFree Kind.raw (oneArg start))
  exact congrArg₂ Formula.iff rfl (congrArg₂ Formula.conj rfl (subst_guard top t))

theorem goalShift : (ownership start).weakenFree Kind.cls =
    (wanted.forallFreeTop Kind.raw).existsFreeTop Kind.raw := by
  change (Formula.existsFreeTop (σ := language) Kind.raw (owner start)).renameFree
    (VariableRenaming.weaken Kind.cls) = _
  rw [Q5Bounds.Frontend.Sets.rename_exists,orig_eq,rename_forall]
  apply congrArg (Formula.existsFreeTop (σ := language) Kind.raw)
  apply congrArg (Formula.forallFreeTop (σ := language) Kind.raw)
  exact congrArg₂ Formula.iff rfl (congrArg₂ Formula.conj rfl
    (renameGuard (G := .raw :: inputScope) (H := .raw :: ext) (VariableRenaming.lift (VariableRenaming.weaken Kind.cls))))

end Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local.Owner
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeOwnerNames

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRankGuard
section



/-! # Introduction of accessibility from the guards of literal children -/
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local.RankStep
open Q5Bounds.Q5 Q5Bounds.Q5.Lower GraphKit
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Uniform (inputScope)
open Proof

open RawAccessibleNames (guard)

open private LaverWA0.RawAccessibleNames.progressive from Q5Bounds.Compiler.Heredity


variable {F : Ctx}

abbrev child (F : Ctx) : Pred (.raw :: F) := ScopeCalculus.member top (old top)
abbrev guarded (F : Ctx) : Pred F := guard top
abbrev guardedChildren (F : Ctx) : Pred F :=
  ((child F).imp (guard top)).forallFreeTop Kind.raw

private abbrev withClass (F : Ctx) : Ctx := .cls :: .raw :: F
private abbrev C (F : Ctx) : Cls (withClass F) := .fvar .here
private abbrev a (F : Ctx) : Raw (withClass F) := .fvar (.there .here)
private abbrev literal (F : Ctx) : Pred (withClass F) := ScopeCalculus.member top (old (a F))
private abbrev atClass (F : Ctx) : Pred (withClass F) :=
  Q5Bounds.Frontend.belongs top ((C F).weakenFree Kind.raw)
private abbrev prog (F : Ctx) : Form (withClass F) :=
  LaverWA0.RawAccessibleNames.progressive (C F)

private theorem shifted :
    (guardedChildren F).weakenFree Kind.cls =
      ((literal F).imp (guard top)).forallFreeTop Kind.raw := by
  rw [guardedChildren,weaken_forall]
  apply congrArg (Formula.forallFreeTop (σ := language) Kind.raw)
  exact congrArg₂ Formula.imp rfl
    (Local.Owner.renameGuard (G := .raw :: F) (H := withClass F) (VariableRenaming.weaken Kind.cls))

private abbrev branch (Γ : Assumptions (.raw :: F)) := prog F :: liftHyps .cls Γ
private abbrev atChild (Γ : Assumptions (.raw :: F)) := literal F :: liftHyps .raw (branch Γ)

variable {Γ : Assumptions (.raw :: F)}

private theorem readChild (d : Deduction Γ (guardedChildren F) 100 20) :
    Deduction (atChild Γ) (guard top) 100 26 := by
  have s := d.lift .cls
  rw [shifted] at s
  have h : Deduction (atChild Γ) (literal F) 0 0 := .hyp .here
  apply (((Owner.opened (s.weaken (prog F))).weaken (literal F)).mp h).enlarge
    <;> exact of_decide_eq_true rfl

private theorem inClass (d : Deduction Γ (guardedChildren F) 100 20) :
    Deduction (atChild Γ) (atClass F) 100 28 := by
  have p : Deduction (branch Γ) (prog F) 0 0 := .hyp .here
  have cp := (p.lift .raw).weaken (literal F)
  have step : Deduction (atChild Γ) (((prog F).weakenFree Kind.raw).imp (atClass F)) 100 27 := by
    apply ((readChild d).allEBound ((C F).weakenFree Kind.raw)).enlarge
      <;> exact of_decide_eq_true rfl
  exact step.mp cp

theorem guardI (d : Deduction Γ (guardedChildren F) 100 20) :
    Deduction Γ (guarded F) 100 33 := by
  have p : Deduction (branch Γ) (prog F) 0 0 := .hyp .here
  have law : Deduction (branch Γ)
      ((((literal F).imp (atClass F)).forallFreeTop Kind.raw).imp
        (Q5Bounds.Frontend.belongs (a F) (C F))) 100 1 := by
    apply (p.allEBound (a F)).enlarge <;> exact of_decide_eq_true rfl
  apply (law.mp (inClass d).intro.allI).intro.allI.enlarge <;> exact of_decide_eq_true rfl

end Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local.RankStep
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRankGuard

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRankEmpty
section



/-! # Declaration of a hereditary empty name in the shared setup -/
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local.Vacant
open Q5Bounds.Q5 Q5Bounds.Q5.Lower GraphKit
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Uniform (inputScope)
open Proof

open RawAccessibleNames (guard)

open RankStep (child guarded guardedChildren)
open Owner (S)
abbrev noMembers : Form S :=
  ((child inputScope).imp .falsum).forallFreeTop Kind.raw
private abbrev emptyClass : Form ext := classLaw (.falsum : Pred inputScope)
private abbrev classified := emptyClass :: liftHyps .cls context
private abbrev issuedScope := issued start :: liftHyps .raw classified
private abbrev noChild : Form (.raw :: ext) :=
  ((child ext).imp .falsum).forallFreeTop Kind.raw
private abbrev mark : Form (.raw :: .raw :: ext) :=
  Q5Bounds.Frontend.belongs top ((X.weakenFree Kind.raw).weakenFree Kind.raw)

private theorem noChildAt : Deduction issuedScope noChild 100 12 := by
  let Δ := child ext :: liftHyps .raw issuedScope
  have a : Deduction issuedScope (issued start) 0 0 := .hyp .here
  have c : Deduction classified emptyClass 0 0 := .hyp .here
  have law : Deduction Δ (mark.iff .falsum) 100 5 := by
    have d := (c.lift .raw).weaken (issued start)
    change Deduction issuedScope ((mark.iff .falsum).forallFreeTop Kind.raw) _ _ at d
    apply ((Owner.opened d).weaken (child ext)).enlarge <;> decide +kernel
  obtain ⟨u,ur,uh⟩ := law
  obtain ⟨v,vr,vh⟩ := (Owner.opened a.right).weaken (child ext)
  have empty : Deduction Δ .falsum 100 10 := by
    refine ⟨u.forward.mp ((v.forward.mp (.hyp .here)).right),?_,?_⟩
    · simp only [Proof.rank,rank_forward,rank_right,max_le_iff]
      repeat' apply And.intro
      all_goals first | assumption | decide +kernel | exact vr.trans (by decide +kernel : _ ≤ 100)
    · simp only [height,height_forward,height_right]
      omega
  apply empty.intro.allI.enlarge <;> decide +kernel

theorem rawEmpty : Deduction context (noMembers.existsFreeTop Kind.raw) 5961 144 := by
  apply Owner.byClass (D := .falsum)
  · change Deduction classified (noChild.existsFreeTop Kind.raw) _ _
    apply Owner.replaceBody (issueStart.weaken emptyClass)
    · exact noChildAt.enlarge (by decide) (by decide)
    all_goals decide +kernel
  all_goals decide +kernel

abbrev here := noMembers :: liftHyps .raw context
theorem law : Deduction here noMembers 0 0 := .hyp .here

theorem accessible : Deduction here eligible 100 33 := by
  apply RankStep.guardI
  have m : Deduction (child inputScope :: liftHyps .raw here) (child inputScope) 0 0 := .hyp .here
  obtain ⟨d,dr,dh⟩ := (((Owner.opened law).weaken (child inputScope)).mp m)
  have gd : Deduction (child inputScope :: liftHyps .raw here) (guard top) 100 10 := by
    refine ⟨d.falseE,?_,?_⟩
    · simp only [Proof.falseE,Proof.rank,max_le_iff]
      exact ⟨dr.trans (by decide),by decide⟩
    · simp only [Proof.falseE,height]
      omega
  apply gd.intro.allI.enlarge <;> decide +kernel

end Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local.Vacant
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRankEmpty

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRankExclude
section


/-! # Eliminate quotient membership at an empty owner -/
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local.Vacant
open Q5Bounds.Q5 Q5Bounds.Q5.Lower GraphKit
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Uniform (inputScope)
open Proof

open RawAccessibleNames (guard)
open Owner (S)
open RawMemberRepresentative (quotientMember)
open RawBisimulation (binary equalityPattern)
open RawEventualHeredity (relation)

abbrev noQuotient : Form S :=
  ((guard top).imp ((quotientMember top (old top)).imp .falsum)).forallFreeTop Kind.raw

theorem without {F : Ctx} {Γ : Assumptions F} {P Q : Desc F}
    (k : formulaRank (P.conj Q) ≤ 18)
    (d : Deduction Γ (((Formula.openBoundTop (σ := language) Kind.raw P).imp .falsum).forallFreeTop Kind.raw) 0 1) :
    Deduction Γ ((Formula.existsE Kind.raw (P.conj Q)).imp .falsum) 100 12 := by
  let E : Form F := Formula.existsE Kind.raw (P.conj Q)
  let b := (Formula.openBoundTop (σ := language) Kind.raw P).conj (Formula.openBoundTop (σ := language) Kind.raw Q)
  let Δ := b :: liftHyps .raw (E :: Γ)
  have m : Deduction Δ b 0 0 := .hyp .here
  obtain ⟨u,ur,uh⟩ := ((Owner.opened (d.weaken E)).weaken b).mp m.left
  let e : Proof (E :: Γ) E := .hyp .here
  refine ⟨(e.exEBound (q := .falsum) u).intro,?_,?_⟩
  · erw [Proof.rank,rank_exEBound]
    change max (max e.rank (max u.rank (max (formulaRank (P.conj Q)) (0+1) + 4)))
      (formulaRank (E.imp .falsum)) ≤ 100
    have er : e.rank = 0 := rfl
    simp only [E,formulaRank,formulaRank_open,sortRank,er] at k ur ⊢
    omega
  · erw [height,height_exEBound]
    change max e.height (u.height + 3) + 1 + 1 ≤ 12
    have eh : e.height = 0 := rfl
    omega

end Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local.Vacant
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRankExclude

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRankQuotient
section



/-! # Eliminate quotient membership at an empty owner -/
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local.Vacant
open Q5Bounds.Q5 Q5Bounds.Q5.Lower GraphKit
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Uniform (inputScope)
open Proof

open RawAccessibleNames (guard)
open Owner (S B)
open RawMemberRepresentative (quotientMember)
open RawBisimulation (binary equalityPattern)
open RawEventualHeredity (relation)

private abbrev rawTest : Desc B :=
  .rel .member (.cons (.bvar .here) (.cons ((old top).weakenBound Kind.raw) .nil))

private def eqTest : Desc B :=
  (binary (B := [.raw,.raw,.raw]) (equalityPattern relation)
    (.bvar (.there .here)) (.bvar .here)).substitute
      (.map (VariableSubstitution.liftBound Kind.raw
        (VariableSubstitution.cons top (VariableSubstitution.cons (old top) VariableSubstitution.empty)))
        (VariableSubstitution.weakenBound (σ := language) Kind.raw VariableSubstitution.empty))

private theorem unpack : quotientMember (top : Raw B) (old top) =
    Formula.existsE Kind.raw (rawTest.conj eqTest) := rfl

open private Q5Bounds.Q5.Lower.GraphKit.ambient_rank from Hub.GraphRank

private theorem memberCost : formulaRank (quotientMember (top : Raw B) (old top)) ≤ 18 :=
  Q5Bounds.Q5.Lower.GraphKit.ambient_rank (.mem 0 1 : HF.Formula 2)
    (SetArithmetic.two (top : Raw B) (old top))

private theorem wrap {P : Form B} (k : formulaRank P ≤ 18)
    (d : Deduction (liftHyps .raw here) (P.imp .falsum) 100 12) :
    Deduction here (((guard top).imp (P.imp .falsum)).forallFreeTop Kind.raw) 100 15 := by
  apply (d.weaken (guard top)).intro.allI.enlarge
  · have g : formulaRank (guard (top : Raw B)) ≤ 11 := by decide
    simp only [formulaRank]
    omega
  · decide

private theorem price {P : Form B} (m : formulaRank P ≤ 18) :
    formulaRank (((guard top).imp (P.imp .falsum)).forallFreeTop Kind.raw : Form S) ≤ 100 := by
  have g : formulaRank (guard (top : Raw B)) ≤ 11 := by decide
  simp only [formulaRank_all,formulaRank]
  omega

theorem noQuotientRank : formulaRank noQuotient ≤ 100 := price memberCost

theorem vacant : Deduction here noQuotient 100 15 := by
  have no : Deduction (liftHyps .raw here)
      ((quotientMember top (old top)).imp .falsum) 100 12 := by
    rw [unpack]
    apply without
    · have h := memberCost
      rw [unpack,formulaRank] at h
      exact (le_max_right ..).trans h
    · exact law.lift .raw
  exact wrap memberCost no

end Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local.Vacant
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRankQuotient

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRankChoose
section


/-! # A ground existential from a literal empty declaration -/
noncomputable section
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local.Vacant
open Q5Bounds.Q5 Q5Bounds.Q5.Lower GraphKit
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Uniform (inputScope)
open Proof

open RawAccessibleNames (guard)

open VonNeumannArithmetic (ex)

private theorem dist (a b c : Nat) : max a b + c = max (a+c) (b+c) := by omega

private theorem choose {F : Ctx} {Γ : Assumptions F} {D A P : Pred F}
    (kd : formulaRank D ≤ 100) (ka : formulaRank A ≤ 100) (kp : formulaRank P ≤ 100)
    (w : Deduction Γ (D.existsFreeTop Kind.raw) 5961 144)
    (a : Deduction (D :: liftHyps .raw Γ) A 100 33)
    (p : Deduction (D :: liftHyps .raw Γ) P 100 15) :
    Deduction Γ (seek A P) 5961 145 := by
  obtain ⟨d,dr,dh⟩ := w
  obtain ⟨u,ur,uh⟩ := a
  obtain ⟨v,vr,vh⟩ := p
  let test : Pred F := A.imp (P.imp .falsum)
  let against : Pred F := Formula.weakenFree (σ := language) Kind.raw (test.forallFreeTop Kind.raw : Form F)
  let Δ := against :: D :: liftHyps .raw Γ
  let no : Proof Δ against := .hyp .here
  let body : Proof (D :: liftHyps .raw Γ) (against.imp .falsum) :=
    .intro (((Proof.allEHere (p := test) no).mp (u.weaken against)).mp (v.weaken against))
  refine ⟨d.exE (q := seek A P) body,?_,?_⟩
  · erw [rank_exE]
    change max d.rank (max body.rank (max (formulaRank D) (formulaRank (seek A P) + 1) + 4)) ≤ 5961
    have n : no.rank = 0 := rfl
    simp only [body,rank_allEHere,Proof.rank,n,against,test,formulaRank_weaken,
      formulaRank_all,formulaRank,dist,max_le_iff]
    repeat' apply And.intro
    all_goals omega
  · erw [height_exE]
    change max d.height (body.height + 3) + 1 ≤ 145
    have n : no.height = 0 := rfl
    simp only [body,height_allEHere,height,n]
    omega

abbrev emptySet : HF.Formula 0 := ex (VonNeumannArithmetic.empty 0)

theorem groundEmpty : Deduction context (ambient emptySet Fin.elim0) 5961 145 := by
  change Deduction context (seek eligible noQuotient) 5961 145
  exact choose (D := noMembers) (A := eligible) (P := noQuotient)
    (by decide) (by decide) noQuotientRank rawEmpty accessible vacant

end Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local.Vacant
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRankChoose

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRankGround
section



/-! # Ground facts in the setup sequent of the forced decoder -/
noncomputable section
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local.Vacant
open Q5Bounds.Q5 Q5Bounds.Q5.Lower GraphKit
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Uniform (inputScope)
open Proof

open RawAccessibleNames (guard)

open CodeInduction
variable {k h : Nat}

private theorem closeWeak {F : Ctx} (p : HF.Formula 0) :
    (ambient p (Fin.elim0 : Fin 0 → Raw F)).weakenFree Kind.num =
      ambient p (Fin.elim0 : Fin 0 → Raw (.num::F)) := by
  let ρ : VariableRenaming F (.num :: F) := VariableRenaming.weaken Kind.num
  rw [show Formula.weakenFree (σ := language) Kind.num
      (ambient p (Fin.elim0 : Fin 0 → Raw F)) =
    inst (ambient p Fin.elim0) (VariableSubstitution.of_renaming ρ)
    from (Formula.substituteMapped_of_renaming ρ _).symm,substAmbient]
  exact congrArg (ambient p) (funext fun i => i.elim0)

private theorem readSentence (p : HF.Formula 0) :
    Line.read p (Fin.elim0 : Fin 0 → Raw ForcedFinish.base) = ambient p Fin.elim0 := by
  erw [Line.read,ambientPattern,substAmbient]
  exact congrArg (ambient p) (funext fun i => i.elim0)

theorem closedAtSetup {p : HF.Formula 0}
    (d : Deduction context (ambient p Fin.elim0) k h) :
    Deduction ForcedFinish.start (Line.read p Fin.elim0) k (h+10) := by
  have a := inSetup d
  simp only [Telescope.lift,closeWeak] at a
  rw [readSentence]
  exact a

theorem emptyAtSetup :
    Deduction ForcedFinish.start (Line.read emptySet Fin.elim0) 5961 155 :=
  closedAtSetup groundEmpty

end Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local.Vacant
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRankGround

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSetTheoryPair
section




/-! # A raw unordered pair of two accessible names

Choose the pair from the first standard graph test. Its literal members
are the two given names, so the hereditary guard is preserved. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Pairing
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction
open RawAccessibleNames (guard)
open RawEventualHeredity (nameEquality)
open RawMemberRepresentative (quotientMember)
open Proof
open private CodeInduction.Quot.upair CodeInduction.Quot.choose CodeInduction.Quot.usePair
  CodeInduction.Quot.first CodeInduction.Quot.second CodeInduction.Quot.refl
  CodeInduction.Quot.fwd CodeInduction.Quot.sym CodeInduction.Quot.raisePair
  CodeInduction.Quot.raiseRef from Hub.CodeCoordBase

abbrev Id (F : Ctx) := Variable F Kind.raw
variable {F : Ctx} {Γ : Assumptions F} {x y z u t : Id F}
abbrev obj (x : Id F) : Raw F := .fvar x
abbrev up (x : Id F) : Id (.raw :: F) := .there x
abbrev equal (x y : Id F) : Form F := .equal (obj x) (obj y)
abbrev literal (x y : Id F) := member (obj x) (obj y)
abbrev belongsTo (x y : Id F) := quotientMember (obj x) (obj y)
abbrev same (x y : Id F) := nameEquality (obj x) (obj y)
abbrev live (x : Id F) := guard (obj x)
abbrev data (x y z : Id F) := CodeInduction.Quot.upair x y z
abbrev fresh (x y : Id F) := data (up x) (up y) .here

theorem choose (x y : Id F) (h : Deduction Γ (RawRelationCodes.unorderedIn F) 5961 112) :
    Deduction Γ ((fresh x y).existsFreeTop Kind.raw) 5961 114 :=
  CodeInduction.Quot.choose x y h

theorem raisePair (i : Ref Γ (data x y z)) :
    Nonempty (Ref (liftHyps .raw Γ) (data (up x) (up y) (up z))) :=
  ⟨CodeInduction.Quot.raisePair i⟩

theorem split (i : Ref Γ (data x y z)) (h : Ref Γ (literal t z)) :
    Deduction Γ ((equal t x).disj (equal t y)) 8 3 := by
  apply ((CodeInduction.Quot.fwd (CodeInduction.Quot.usePair i t)).mp (.hyp h)).enlarge
    <;> exact of_decide_eq_true rfl

theorem left (i : Ref Γ (data x y z)) : Deduction Γ (literal x z) 8 3 := by
  apply ((CodeInduction.Quot.usePair i x).backward.mp
    (CodeInduction.Quot.first y (CodeInduction.Quot.refl x))).enlarge
    <;> exact of_decide_eq_true rfl

theorem right (i : Ref Γ (data x y z)) : Deduction Γ (literal y z) 8 3 := by
  apply ((CodeInduction.Quot.usePair i y).backward.mp
    (CodeInduction.Quot.second x (CodeInduction.Quot.refl y))).enlarge
    <;> exact of_decide_eq_true rfl

private theorem liveAt (e : Ref Γ (equal t x)) (h : Ref Γ (live x)) :
    Deduction Γ (live t) 32 5 := by
  have sym := CodeInduction.Quot.sym (Deduction.hyp e)
  apply (sym.eqSubstBound (guard (top : Raw (.raw :: F))).abstractFreeTop
    (Deduction.hyp h)).enlarge <;> exact of_decide_eq_true rfl

private theorem memberLive (i : Ref Γ (data x y z)) (h : Ref Γ (literal t z))
    (a : Ref Γ (live x)) (b : Ref Γ (live y)) :
    Deduction Γ (live t) 100 18 := by
  obtain ⟨w,wr,wh⟩ := split i h
  obtain ⟨l,lr,lh⟩ := liveAt (t:=t) .here (.there a)
  obtain ⟨r,rr,rh⟩ := liveAt (t:=t) .here (.there b)
  refine ⟨w.orE l r,?_,?_⟩
  · simp only [orE,Proof.rank,max_le_iff]
    repeat' apply And.intro
    all_goals first | exact of_decide_eq_true rfl | omega
  · simp only [orE,height]
    omega

theorem pairLive (x y : Id F) (a : Ref Γ (live x)) (b : Ref Γ (live y)) :
    Deduction (fresh x y :: liftHyps .raw Γ) (guard top) 100 33 := by
  apply Local.RankStep.guardI
  let Δ := fresh x y :: liftHyps .raw Γ
  have i : Ref Δ (data (up x) (up y) .here) := .here
  obtain ⟨j⟩ := raisePair i
  have l : Ref Δ (live (up x)) := .there (CodeInduction.Quot.raiseRef a)
  have r : Ref Δ (live (up y)) := .there (CodeInduction.Quot.raiseRef b)
  have p := memberLive (.there j) (.here (p:=literal .here (up (.here : Id (.raw :: F)))))
    (.there (CodeInduction.Quot.raiseRef l)) (.there (CodeInduction.Quot.raiseRef r))
  apply p.intro.allI.enlarge <;> exact of_decide_eq_true rfl

end Q5Bounds.Frontend.SetProof.Pairing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSetTheoryPair

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSetTheoryMember
section



/-! # Membership in an accessible pair

A representative in the raw pair is literally one of its two entries.
Substituting that equality into the representative's bisimulation proof
gives the set-language disjunction. In the reverse direction either
entry supplies the required representative. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Pairing
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction
open RawAccessibleNames (guard)
open RawEventualHeredity (nameEquality)
open ForcedFinish.Link (both)
open ForcedFinish.Link.Accept.Rep (erank qrank put inside under)
open Proof
open private Line.Gen.wk from Hub.CodeForcedFinish
open private ForcedFinish.Link.Accept.combine ForcedFinish.Link.Accept.iffIntro
  from Hub.CodeLinkUnary
variable {F : Ctx} {Γ : Assumptions F} {x y z u t : Id F}

abbrev choice (u x y : Id F) := ((same u x).imp .falsum).imp (same u y)

theorem choiceRank (u x y : Id F) : formulaRank (choice u x y) ≤ 64 := by
  have a : formulaRank (same u x) ≤ 18 := erank _ _
  have b : formulaRank (same u y) ≤ 18 := erank _ _
  simp only [formulaRank]; omega

private theorem shift (u x y : Id F) :
    (choice u x y).weakenFree Kind.raw = choice (up u) (up x) (up y) := by
  change (((same u x).weakenFree Kind.raw).imp .falsum).imp
    ((same u y).weakenFree Kind.raw) = _
  unfold same
  rw [Line.Gen.wk,Line.Gen.wk,subst_nameEquality,subst_nameEquality]
  rfl

private theorem transport (e : Ref Γ (equal t x)) (h : Ref Γ (same u t)) :
    Deduction Γ (same u x) 128 35 := by
  let p : Form (.raw :: F) := same (up u) .here
  have atVar (i : Id F) : p.instantiateFreeTop (obj i) = same u i :=
    subst_nameEquality (obj (up u)) top (VariableSubstitution.instantiateFreeTop (obj i))
  have a : Deduction Γ (p.instantiateFreeTop (obj t)) 0 0 := by rw [atVar]; exact .hyp h
  obtain ⟨w,wr,wh⟩ := a
  rw [← atVar x]
  refine ⟨(Proof.hyp e).eqSubst p w,?_,?_⟩
  · have r : formulaRank p ≤ 18 := erank _ _
    rw [rank_eqSubst,Proof.rank]
    omega
  · rw [height_eqSubst,height]
    omega

private theorem alternative (i : Ref Γ (data x y z)) (m : Ref Γ (literal t z))
    (e : Ref Γ (same u t)) : Deduction Γ (choice u x y) 256 512 := by
  have a : formulaRank (same u x) ≤ 18 := erank _ _
  have b : formulaRank (same u y) ≤ 18 := erank _ _
  obtain ⟨l,lr,lh⟩ := transport (x:=x) .here (.there e)
  obtain ⟨r,rr,rh⟩ := transport (x:=y) .here (.there e)
  obtain ⟨w,wr,wh⟩ := split i m
  unfold choice
  refine ⟨w.orE (.intro (Proof.falseE ((Proof.hyp .here).mp (l.weaken _))))
    (.intro (r.weaken _)),?_,?_⟩
  · simp only [orE,Proof.falseE,Proof.rank,formulaRank,equal]; omega
  · simp only [orE,Proof.falseE,height]; omega

private theorem outgoing (u : Id F) (i : Ref Γ (data x y z)) :
    Deduction Γ ((belongsTo u z).imp (choice u x y)) 256 529 := by
  have a : Deduction (belongsTo u z :: Γ) (choice u x y) 256 528 := by
    apply under u (obj z) .here (choiceRank u x y)
    obtain ⟨j⟩ := raisePair (.there (q:=belongsTo u z) i)
    rw [shift]
    exact alternative (.there (.there (.there j))) .here (.there .here)
  apply a.intro.enlarge _ le_rfl
  have p : formulaRank (belongsTo u z) ≤ 18 := qrank _ _
  have q := choiceRank u x y
  rw [formulaRank]; omega

private theorem incoming (u : Id F) (i : Ref Γ (data x y z)) :
    Deduction Γ ((choice u x y).imp (belongsTo u z)) 256 550 := by
  apply ForcedFinish.Link.Accept.combine (erank _ _) (erank _ _) (qrank _ _)
  · exact (put u (obj z) (obj x) ((left i).weaken _ |>.enlarge (by decide) (by decide))
      ((Deduction.hyp .here).enlarge (by decide) (by decide))).enlarge (by decide) (by decide)
  · exact put u (obj z) (obj y) ((right i).weaken _ |>.enlarge (by decide) (by decide))
      ((Deduction.hyp .here).enlarge (by decide) (by decide))

def description (x y z : Id F) : Form F :=
  let p := belongsTo .here (up z)
  let q := choice .here (up x) (up y)
  ((guard top).imp (both (p.imp q) (q.imp p))).forallFreeTop Kind.raw

theorem describe (i : Ref Γ (data x y z)) :
    Deduction Γ (description x y z) 256 562 := by
  obtain ⟨j⟩ := raisePair i
  let p := belongsTo .here (up z)
  let q := choice .here (up x) (up y)
  have a : formulaRank p ≤ 18 := qrank _ _
  have b : formulaRank q ≤ 64 := choiceRank _ _ _
  have h := ForcedFinish.Link.Accept.iffIntro a b (outgoing .here (.there (q:=guard top) j))
    (incoming .here (.there j))
  apply h.intro.allI.enlarge _ le_rfl
  have g : formulaRank (guard (F:=.raw::F) top) = 11 := rfl
  simp only [both,formulaRank,g]; omega

end Q5Bounds.Frontend.SetProof.Pairing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSetTheoryMember

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSetTheory
section



/-! # Closed set axioms in the verifier background

Pairing uses the first essential test of the graph. Empty Set uses the
empty class and the outer declaration. Both sentences are available
in the input context before any of the forcing fields are opened. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.ForcedFinish
open RawAccessibleNames (guard)
open Proof

namespace Pairing
open ForcedFinish.Link (quantified both)
open ForcedFinish.Link.Accept.Rep (qrank erank)
variable {F : Ctx} {Γ : Assumptions F}

private theorem descRank (x y z : Id F) : formulaRank (description x y z) ≤ 100 := by
  have a : formulaRank (belongsTo .here (up z)) ≤ 18 := qrank _ _
  have b : formulaRank (same .here (up x)) ≤ 18 := erank _ _
  have c : formulaRank (same .here (up y)) ≤ 18 := erank _ _
  have g : formulaRank (guard (F:=.raw::F) top) = 11 := rfl
  simp only [description,formulaRank_all,both,formulaRank,g]; omega

/-- A raw existential with a guarded witness proves the corresponding
existential in the membership language. -/
private theorem witness {D P : Form (.raw :: F)}
    (kd : formulaRank D ≤ 100) (kp : formulaRank P ≤ 100)
    (d : Deduction Γ (D.existsFreeTop Kind.raw) 5961 114)
    (a : Deduction (D :: liftHyps .raw Γ) (guard top) 100 33)
    (p : Deduction (D :: liftHyps .raw Γ) P 256 562) :
    Deduction Γ (quantified P) 5961 580 := by
  let test := (guard (top : Raw (.raw :: F))).imp (P.imp .falsum)
  let against := Formula.weakenFree (σ:=language) Kind.raw (test.forallFreeTop Kind.raw)
  let Δ := D :: liftHyps .raw Γ
  have g : formulaRank (guard (F:=.raw::F) top) = 11 := rfl
  have h : Deduction (against :: Δ) test 256 1 := by
    let r : Proof (against :: Δ) against := .hyp .here
    refine ⟨Proof.allEHere (p:=test) r,?_,?_⟩
    · have z : r.rank = 0 := rfl
      rw [rank_allEHere,z]
      simp only [test,formulaRank,g]; omega
    · rw [height_allEHere]; exact le_rfl
  have b : Deduction Δ ((quantified P).weakenFree Kind.raw) 5961 570 := by
    apply ((h.mp (a.weaken _)).mp (p.weaken _)).intro.enlarge
    · simp only [against,test,formulaRank,formulaRank_weaken,formulaRank_all,g]; omega
    · decide
  apply (d.exE (q:=quantified P) b).enlarge
  · simp only [quantified,formulaRank,formulaRank_all,g]; omega
  · decide

abbrev add (Γ : Assumptions F) := guard top :: liftHyps .raw Γ

private theorem rawPairs :
    Deduction context (RawRelationCodes.unorderedIn Uniform.inputScope) 5961 108 :=
  Source.Forcing.Realize.Critical.test (t:=.pairs) (List.mem_append_left _ (.head _))

private theorem proveIn (h : Deduction Γ (RawRelationCodes.unorderedIn F) 5961 108) :
    Deduction Γ (GraphKit.ambient (PureZFCore.sentence .pairing) Fin.elim0) 5961 584 := by
  let G := Kind.raw :: Kind.raw :: F
  let x : Id G := .there .here
  let y : Id G := .here
  let Δ := add (add Γ)
  have k : Deduction Δ (RawRelationCodes.unorderedIn G) 5961 112 :=
    (((h.lift .raw).weaken _).lift .raw).weaken _
  have d := choose x y k
  have a : Deduction (fresh x y :: liftHyps .raw Δ) (guard top) 100 33 :=
    pairLive x y (.there .here) .here
  let P := description (up x) (up y) .here
  have p : Deduction (fresh x y :: liftHyps .raw Δ) P 256 562 := describe .here
  have price : formulaRank P ≤ 100 := descRank _ _ _
  have hit := witness (by exact of_decide_eq_true rfl) price d a p
  apply hit.intro.allI.intro.allI.enlarge _ le_rfl
  have g (B : Ctx) : formulaRank (guard (F:=.raw::B) top) = 11 := rfl
  simp only [quantified,formulaRank,formulaRank_all,g]; omega

theorem ground :
    Deduction context (GraphKit.ambient (PureZFCore.sentence .pairing) Fin.elim0) 5961 584 :=
  proveIn rawPairs

end Pairing

theorem pairingAtSetup :
    Deduction start (Line.read (PureZFCore.sentence .pairing) Fin.elim0) 5961 594 :=
  Local.Vacant.closedAtSetup Pairing.ground

def closedAtInput (p : HF.Formula 0) : HF.Formula 1 := SetArithmetic.rename Fin.elim0 p

/-- Add any closed deduction at its original price to the common background. -/
theorem Background.consClosed {Ω : List (HF.Formula 1)} (b : Background Ω)
    {p : HF.Formula 0} {k d : Nat}
    (h : Deduction start (Line.read p Fin.elim0) k d)
    (rank : k ≤ 2^256) (height : d ≤ 2^254) :
    Background (closedAtInput p :: Ω) := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · rw [closedAtInput,Line.read_rename]
    have e : Link.input ∘ (Fin.elim0 : Fin 0 → Fin 1) = Fin.elim0 :=
      funext fun i => i.elim0
    rw [e]
    exact h.enlarge rank height
  · exact b _ hq

def pairTheory := [closedAtInput (PureZFCore.sentence .pairing), closedAtInput Local.Vacant.emptySet]

theorem pairBackground : Background pairTheory := by
  have b : Background [] := fun _ h => by cases h
  have a := b.consClosed Local.Vacant.emptyAtSetup (by decide) (by decide)
  exact a.consClosed pairingAtSetup (by decide) (by decide)

end Q5Bounds.Frontend.SetProof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSetTheory

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeOrderEquality
section


/-! # The four closed laws used in decoding pairs -/
namespace Q5Bounds.Frontend.SetProof.Order
open LaverWA0

def eqRefl : HF.Formula 0 := .all (.eq 0 0)
def eqSymm : HF.Formula 0 := .all (.all (.imp (.eq 1 0) (.eq 0 1)))
def eqTrans : HF.Formula 0 := .all (.all (.all
  (.imp (.eq 2 1) (.imp (.eq 1 0) (.eq 2 0)))))
def eqMem : HF.Formula 0 := .all (.all (.all (.all
  (.imp (.eq 3 2) (.imp (.eq 1 0) (.imp (.mem 3 1) (.mem 2 0)))))))

structure Equality (Ω : List (HF.Formula 1)) : Prop where
  refl : closedAtInput eqRefl ∈ Ω
  symm : closedAtInput eqSymm ∈ Ω
  trans : closedAtInput eqTrans ∈ Ω
  mem : closedAtInput eqMem ∈ Ω

end Q5Bounds.Frontend.SetProof.Order
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeOrderEquality

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSetAssemblePrice
section


/-! # Depth and price of the open verifier tests

Only the three forcing tests depend on the search depth. We bound
each field before forming the conjunction and closing the eleven slots.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Line.Ground (inductionF invariantF lineF premise response readout)
open private Line.Ground.depth_bound from Hub.ClassCost
open private Link.transDepth from Hub.CodeSearchSite

namespace Assembly

private theorem testBound {n : Nat} {P : HF.Formula n} (f : Fin (n+4) → Fin 12)
    (h : depth P ≤ 2^250+977) :
    depth (rename f (Restricted.test atomic P)) ≤ 2^253 := by
  rw [depth_rename]
  have a : depth (Restricted.test atomic P) ≤ 86 + 4 * depth P :=
    Line.Ground.depth_bound _ _ _ _ _ _
  exact (a.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 h) 86)).trans (by decide)

private theorem inductionDepthOf {B : HF.Formula 1} (h : depth B ≤ 2^250) :
    depth (inductionF (invariantF B)) ≤ 2^250+977 := by
  rw [Line.Ground.depth_induction,invariantF,depth,depth]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Line.Ground.depth_line h) 1) 1) 5

private theorem inductionDepth :
    depth (inductionF (invariantF Line.acceptable)) ≤ 2^250+977 :=
  inductionDepthOf Line.acceptable_depth

private theorem premiseDepth {B : HF.Formula 1} (h : depth B ≤ 2^250) :
    depth (premise B) ≤ 2^250+977 := by
  have a := Line.Ground.depth_line h
  rw [lineF,depth_rename,depth] at a
  omega

private theorem readoutDepth : depth readout ≤ 2^250+977 := by
  have a : depth Line.satF ≤ 800 := Line.satDepth
  rw [readout,depth,response,Line.Ground.positive,depth_rename,depth_rename]
  have upper (x y : Nat) (h : x ≤ 800) (l : y ≤ 2^250) : max x y + 1 ≤ 2^250+977 :=
    (Nat.add_le_add_right (max_le (h.trans (by decide)) l) 1).trans (by decide)
  exact upper _ _ a Line.check_depth

private theorem pair {P Q : HF.Formula 12} {a b : Nat} (h : depth P ≤ a) (g : depth Q ≤ b) :
    depth (andF P Q) ≤ max a b + 3 := by
  rw [depth_and]
  omega

private theorem assembled {a b i j s ind out refl trans data check : HF.Formula 12}
    (ha : depth a ≤ 2^253) (hb : depth b ≤ 2^253)
    (hi : depth i ≤ 2^253) (hj : depth j ≤ 2^253) (hs : depth s ≤ 2^253)
    (hind : depth ind ≤ 2^253) (hout : depth out ≤ 2^253)
    (hr : depth refl ≤ 2^253) (ht : depth trans ≤ 2^253)
    (hd : depth data ≤ 2^253) (hc : depth check ≤ 2^253) :
    depth (Link.combine andF a b i j s ind out refl trans data check) ≤ 2^253+30 := by
  have laws := pair hind (pair hout (pair hr (pair ht hd)))
  exact (pair ha (pair hb (pair hi (pair hj (pair hs (pair laws hc)))))).trans (by decide)

theorem testsDepth : depth Link.testsF ≤ 2^253+30 := by
  unfold Link.testsF
  apply assembled
  · decide
  · rw [depth_rename]; decide +kernel
  · decide
  · decide
  · decide
  · exact testBound _ inductionDepth
  · exact testBound _ readoutDepth
  · rw [depth_rename]; decide +kernel
  · rw [depth_rename]; exact Link.transDepth.trans (by decide)
  · exact Link.data_depth.trans (by decide)
  · exact testBound _ (premiseDepth Line.acceptable_depth)

private theorem close (P : HF.Formula 12) (h : depth P ≤ 2^253+30) :
    depth (ex (ex (ex (ex (ex (ex (ex (ex (ex (ex (ex P))))))))))) ≤ 2^253+63 := by
  simp only [depth_ex]
  omega

theorem requestDepth : depth Link.requestF ≤ 2^253+63 := close _ testsDepth

private theorem constructionDepth {P Q : HF.Formula 1}
    (a : depth P ≤ 2^250) (b : depth Q ≤ 2^253+63) :
    depth (.imp P Q) ≤ 2^253+64 := by
  rw [depth]
  omega

theorem cap {n : Nat} {P : HF.Formula n} {k : Nat} (d : depth P ≤ k)
    (h : 24 + 4 * k + 128 ≤ 2^256) : price P + 128 ≤ 2^256 :=
  (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 4 d) 24) 128).trans h

end Assembly

theorem testsPrice : price Link.testsF + 128 ≤ 2^256 :=
  Assembly.cap Assembly.testsDepth (by decide)

theorem requestPrice : price Link.requestF + 128 ≤ 2^256 :=
  Assembly.cap Assembly.requestDepth (by decide)

theorem constructionPrice : price Link.construction + 128 ≤ 2^256 :=
  Assembly.cap (Assembly.constructionDepth Line.acceptable_depth Assembly.requestDepth) (by decide)

end Q5Bounds.Frontend.SetProof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSetAssemblePrice

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSetAssemble
section



/-! # Assembling the eleven fields of a verifier request

All components are open deductions in one environment. Each conjunction
inherits its rank allowance from the enclosing test.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open Line.Ground (inductionF invariantF premise readout)

structure Fields (Γ : List (HF.Formula 12)) (d : Nat) : Prop where
  a : Deriv Γ (rename (two 0 1) (.mem 0 1)) (2^256) d
  b : Deriv Γ (rename (three 2 0 0) (entry 0 1 2)) (2^256) d
  i : Deriv Γ (rename (two 8 3) (.mem 0 1)) (2^256) d
  j : Deriv Γ (rename (two 9 3) (.mem 0 1)) (2^256) d
  s : Deriv Γ (rename (two 10 3) (.mem 0 1)) (2^256) d
  ind : Deriv Γ (rename (Link.fixedFields Fin.castSucc)
    (Restricted.test atomic (inductionF (invariantF Line.acceptable)))) (2^256) d
  out : Deriv Γ (rename (Link.rowFields Fin.castSucc) (Restricted.test atomic readout)) (2^256) d
  refl : Deriv Γ (rename (two 1 2) Line.Ground.reflF) (2^256) d
  trans : Deriv Γ (rename (two 1 2) Leaf.transF) (2^256) d
  data : Deriv Γ Link.dataF (2^256) d
  check : Deriv Γ (rename (Link.rowFields Fin.castSucc)
    (Restricted.test atomic (premise Line.acceptable))) (2^256) d

variable {Γ : List (HF.Formula 12)} {d : Nat}

namespace Assembly

private def Part (Γ : List (HF.Formula 12)) (p : HF.Formula 12) (d m : Nat) :=
  price p ≤ 2^256 → Deriv Γ p (2^256) (d+m)

private theorem single {p : HF.Formula 12} (a : Deriv Γ p (2^256) d) : Part Γ p d 0 :=
  fun _ => a

private theorem pairProof {p q : HF.Formula 12} {m n : Nat}
    (a : Part Γ p d m) (b : Part Γ q d n) : Part Γ (andF p q) d (max m n + 24) := by
  intro room
  have bounds : price p ≤ 2^256 ∧ price q ≤ 2^256 := by
    simp only [price,GraphKit.depth_and] at room ⊢
    omega
  exact ((a bounds.1).andI (b bounds.2) room).enlarge le_rfl (by omega)

private theorem assemble {a b i j s ind out refl trans data check : HF.Formula 12}
    (ha : Deriv Γ a (2^256) d) (hb : Deriv Γ b (2^256) d)
    (hi : Deriv Γ i (2^256) d) (hj : Deriv Γ j (2^256) d) (hs : Deriv Γ s (2^256) d)
    (hind : Deriv Γ ind (2^256) d) (hout : Deriv Γ out (2^256) d)
    (hr : Deriv Γ refl (2^256) d) (ht : Deriv Γ trans (2^256) d)
    (hd : Deriv Γ data (2^256) d) (hc : Deriv Γ check (2^256) d) :
    Part Γ (Link.combine andF a b i j s ind out refl trans data check) d 240 := by
  have laws := pairProof (single hind) (pairProof (single hout)
    (pairProof (single hr) (pairProof (single ht) (single hd))))
  exact pairProof (single ha) (pairProof (single hb) (pairProof (single hi)
    (pairProof (single hj) (pairProof (single hs) (pairProof laws (single hc))))))

private theorem finish {P Q : HF.Formula 12} (h : Part Γ P d 240)
    (eq : P = Q) (room : price Q + 128 ≤ 2^256) : Deriv Γ Q (2^256) (d+240) := by
  subst Q
  exact h ((Nat.le_add_right _ 128).trans room)

end Assembly

theorem Fields.join (p : Fields Γ d) : Deriv Γ Link.testsF (2^256) (d+240) :=
  Assembly.finish (Assembly.assemble p.a p.b p.i p.j p.s p.ind p.out p.refl p.trans p.data p.check)
    rfl testsPrice

end Q5Bounds.Frontend.SetProof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSetAssemble

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSetPrepareBlock
section


/-! # Mapping a deduction through eleven existential slots

At each level the current witness supplies the corresponding slot of
the target. Existential elimination removes it from the conclusion.
The background retains only the original input slot.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepare
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename)
open GraphKit (depth depth_ex)
open private CodeInduction.Line.rename_comp from Hub.ClassCost

abbrev K := 2^256
abbrev H := 2^253

def eleven (p : HF.Formula 12) : HF.Formula 1 :=
  ex (ex (ex (ex (ex (ex (ex (ex (ex (ex (ex p))))))))))

theorem elevenDepth (p : HF.Formula 12) : depth (eleven p) = depth p + 33 := by
  simp only [eleven,depth_ex]

variable {n k d : Nat} {Ω : List (HF.Formula 1)}

private def MapProof (Γ : List (HF.Formula n)) (p q : HF.Formula n) (k d : Nat) :=
  price p + 64 ≤ k → price q + 64 ≤ k → Deriv (p :: Γ) q k d

private theorem closeOne {Γ : List (HF.Formula n)} {p q : HF.Formula (n+1)}
    (a : MapProof (Γ.map (rename Fin.succ)) p q k d) :
    MapProof Γ (ex p) (ex q) k (d+60) := by
  intro hp hq
  have smaller {u : HF.Formula (n+1)} (h : price (ex u) + 64 ≤ k) : price u + 64 ≤ k := by
    rw [price,depth_ex] at h
    unfold price
    omega
  have out := (a (smaller hp) (smaller hq)).exFresh ((Nat.le_add_right _ _).trans hq)
  have body : Deriv (p :: (ex p :: Γ).map (rename Fin.succ)) (rename Fin.succ (ex q))
      k (d+12) := by
    apply out.weaken
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact List.mem_cons_self
    · exact .tail _ (.tail _ hu)
  have hit : Deriv (ex p :: Γ) (ex p) k 0 :=
    (Deriv.hyp List.mem_cons_self).enlarge (Nat.zero_le _) le_rfl
  exact (hit.exE (q:=ex q) body hp hq).enlarge le_rfl (by omega)

private def shift (n : Nat) (Ω : List (HF.Formula 1)) : List (HF.Formula (n+1)) :=
  Ω.map (rename (fun _ => Fin.last n))

private theorem next {p q : HF.Formula (n+2)}
    (a : MapProof (shift (n+1) Ω) p q k d) :
    MapProof (shift n Ω) (ex p) (ex q) k (d+60) := by
  apply closeOne
  have eq : (shift n Ω).map (rename Fin.succ) = shift (n+1) Ω := by
    rw [shift,shift,List.map_map]
    apply congrArg (fun f => Ω.map f)
    funext u
    exact CodeInduction.Line.rename_comp _ _ _
  rw [eq]
  exact a

private theorem same (p : HF.Formula 1) : rename (fun _ : Fin 1 => Fin.last 0) p = p := by
  have e : (fun _ : Fin 1 => Fin.last 0) = id := funext (Fin.cases rfl fun i => i.elim0)
  rw [e]
  suffices ∀ {m} (u : HF.Formula m), rename id u = u from this p
  intro m u
  induction u with
  | all p ih =>
    rw [rename,show (Fin.cases 0 (Fin.succ ∘ id) : Fin (_+1) → Fin (_+1)) = id
      from funext (Fin.cases rfl fun _ => rfl),ih]
  | imp p q a b => exact congrArg₂ _ a b
  | _ => rfl

theorem mapEleven {p q : HF.Formula 12}
    (body : Deriv (p :: raised Ω) q k d)
    (hp : price (eleven p) + 64 ≤ k) (hq : price (eleven q) + 64 ≤ k) :
    Deriv (eleven p :: Ω) (eleven q) k (d+660) := by
  have a : MapProof (shift 11 Ω) p q k d := fun _ _ => body
  have b : MapProof (shift 0 Ω) (eleven p) (eleven q) k (d+660) :=
    next (next (next (next (next (next (next (next (next (next (next a))))))))))
  have e : shift 0 Ω = Ω := by
    unfold shift
    rw [show rename (fun _ : Fin 1 => Fin.last 0) = id from funext same,List.map_id]
  rw [e] at b
  exact b hp hq

end Q5Bounds.Frontend.SetProof.Prepare
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSetPrepareBlock

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSetPrepareData
section


/-! # A prepared row of forcing names

This is the open set formula for a condition and the seven names of
the prepared row. The order laws and foundation are separate deductions.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepare
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open Line.Ground (inductionF invariantF premise readout)


abbrev Form := HF.Formula 12
def site : Form := rename (three 1 2 3) Link.orderF
def checked : Form := rename (three 4 11 11) GraphKit.Checks.formula
def valid : Form := .mem 0 1
def live (i : Fin 12) : Form := .mem i 3
def fixedNames : Form := andF (live 4) (andF (live 5) (andF (live 6) (live 7)))
def rowNames : Form := andF (live 8) (andF (live 9) (live 10))
def forced (p : HF.Formula 8) : Form :=
  rename (Link.rowFields Fin.castSucc) (Restricted.test atomic p)
def induction : Form :=
  rename (Link.fixedFields Fin.castSucc) (Restricted.test atomic (inductionF (invariantF Line.acceptable)))
def reflexive : Form := rename (two 1 2) Line.Ground.reflF
def transitive : Form := rename (two 1 2) Leaf.transF
def self : Form := entry 2 0 0

def prepared : Form :=
  andF site <| andF checked <| andF valid <| andF fixedNames <| andF rowNames <|
  andF (forced (premise Line.acceptable)) (forced readout)

private theorem siteDepth : depth site ≤ 760 := by
  have e : depth (andF site (andF checked fixedNames)) ≤ 760 := Link.data_depth
  rw [depth_and] at e
  omega

private theorem preparedDepth : depth prepared ≤ H + 18 := by
  have a := Assembly.testBound (Link.rowFields Fin.castSucc) (Assembly.premiseDepth Line.acceptable_depth)
  have b := Assembly.testBound (Link.rowFields Fin.castSucc) Assembly.readoutDepth
  have u : depth checked ≤ 430 := (depth_rename _ _).le.trans GraphKit.Checks.small
  have v : depth valid ≤ 1 := by decide
  have x : depth fixedNames ≤ 16 := by decide
  have y : depth rowNames ≤ 16 := by decide
  exact (Assembly.pair siteDepth (Assembly.pair u (Assembly.pair v
    (Assembly.pair x (Assembly.pair y (Assembly.pair a b)))))).trans (by decide)

theorem preparedPrice : price prepared + 128 ≤ K :=
  Assembly.cap preparedDepth (by decide)

theorem blockPrice : price (eleven prepared) + 128 ≤ K := by
  apply Assembly.cap (k:=H+51) _ (by decide)
  rw [elevenDepth]
  exact Nat.add_le_add_right preparedDepth 33

abbrev Proof (Γ : List Form) (p : Form) (d : Nat) := Deriv Γ p K d

structure Facts (Γ : List Form) (d : Nat) : Prop where
  order : Proof Γ site d
  input : Proof Γ checked d
  condition : Proof Γ valid d
  fixed : Proof Γ fixedNames d
  i : Proof Γ (live 8) d
  j : Proof Γ (live 9) d
  s : Proof Γ (live 10) d
  check : Proof Γ (forced (premise Line.acceptable)) d
  out : Proof Γ (forced readout) d

variable {Γ : List Form} {p q : Form} {d : Nat}

private structure Paid (Γ : List Form) (p : Form) (d : Nat) : Prop where
  pf : Proof Γ p d
  rank : price p ≤ K

private theorem Paid.split (h : Paid Γ (andF p q) d) :
    Paid Γ p (d+24) ∧ Paid Γ q (d+24) := by
  have e := h.rank
  simp only [price,depth_and] at e
  exact ⟨⟨h.pf.left h.rank,by unfold price; omega⟩,
    ⟨h.pf.right h.rank,by unfold price; omega⟩⟩

private theorem Paid.take (h : Paid Γ p d) (budget : d ≤ 192) : Proof Γ p 192 :=
  h.pf.enlarge le_rfl budget

theorem openRow : Facts (prepared :: Γ) 192 := by
  have row : Paid (prepared :: Γ) prepared 0 :=
    ⟨(Deriv.hyp List.mem_cons_self).enlarge (Nat.zero_le _) le_rfl,
      (Nat.le_add_right _ 128).trans preparedPrice⟩
  obtain ⟨ord,t⟩ := Paid.split row
  obtain ⟨input,t⟩ := Paid.split t
  obtain ⟨valid,t⟩ := Paid.split t
  obtain ⟨names,t⟩ := Paid.split t
  obtain ⟨extra,t⟩ := Paid.split t
  obtain ⟨check,out⟩ := Paid.split t
  obtain ⟨i,t⟩ := Paid.split extra
  obtain ⟨j,s⟩ := Paid.split t
  exact ⟨ord.take (by decide),input.take (by decide),valid.take (by decide),names.take (by decide),
    i.take (by decide),j.take (by decide),s.take (by decide),check.take (by decide),out.take (by decide)⟩

private theorem joinData {p q r t : Form} (a : Proof Γ p d) (b : Proof Γ q d)
    (c : Proof Γ r d) (eq : t = andF p (andF q r)) (small : depth t ≤ 760) :
    Proof Γ t (d+48) := by
  subst t
  have cap : price (andF p (andF q r)) ≤ K :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left 4 small) 24).trans (by decide)
  have sub : price (andF q r) ≤ K := by
    rw [price,depth_and] at cap
    unfold price; omega
  exact (a.andI (b.andI c sub) cap).enlarge le_rfl (by omega)

theorem Facts.data (f : Facts Γ d) : Proof Γ Link.dataF (d+48) :=
  joinData f.order f.input f.fixed rfl Link.data_depth

end Q5Bounds.Frontend.SetProof.Prepare
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSetPrepareData

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSetForceSite
section


/-! # The four atomic forcing laws and the order of conditions -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Force
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename)

variable {n m r s d e k : Nat} {Γ : List (HF.Formula n)}
    {Δ : List (HF.Formula m)} {a b : HF.Formula r}
    {p q : Fin n} {σ : Fin r → Fin n}
variable {w : Site n}

abbrev T : Nat := 2^244
abbrev N (a : HF.Formula r) := a.imp .bot

inductive Atom : {r : Nat} → HF.Formula r → Prop
  | eq {r : Nat} (i j : Fin r) : Atom (.eq i j)
  | mem {r : Nat} (i j : Fin r) : Atom (.mem i j)

/-- Hypotheses on the order and its two atomic forcing predicates.
The bounds concern proof height at any substitution of condition
and name slots. No compound formula occurs as an atom. -/
structure Local (Γ : List (HF.Formula n)) (w : Site n) : Prop where
  refl (p : Fin n) : Pf Γ ((valid w p).imp (edge w p p)) T
  trans (p q u : Fin n) : Pf Γ ((valid w p).imp ((valid w q).imp ((valid w u).imp
    ((edge w u q).imp ((edge w q p).imp (edge w u p)))))) T
  down {r : Nat} {a : HF.Formula r} (atom : Atom a) (p q : Fin n) (σ : Fin r → Fin n) :
    Pf Γ ((valid w p).imp ((valid w q).imp ((edge w q p).imp
      ((tr w p σ a).imp (tr w q σ a))))) T
  regular {r : Nat} {a : HF.Formula r} (atom : Atom a) (p : Fin n) (σ : Fin r → Fin n) :
    Pf Γ ((valid w p).imp ((tr w p σ (N (N a))).imp (tr w p σ a))) T

def Laws (Γ : List (HF.Formula n)) (w : Site n) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, extend f Γ Δ → Local Δ (w.map f)

theorem Laws.map {f : Fin n → Fin m} (h : Laws Γ w) (ι : extend f Γ Δ) :
    Laws Δ (w.map f) := by
  intro s Λ g j
  exact h (comp ι j)

open private renameId from Hub.CodeSetBlock

theorem Laws.here (h : Laws Γ w) : Local Γ w := by
  have t : extend id Γ Γ := by
    intro u hu
    rwa [renameId]
  exact h t

theorem pad {u : HF.Formula n} (h : Pf Γ u d) (le : d ≤ e) : Pf Γ u e :=
  h.enlarge le_rfl le

theorem get {u : HF.Formula n} (i : u ∈ Γ) : Pf Γ u d :=
  (Deriv.hyp i).enlarge (Nat.zero_le _) (Nat.zero_le _)

theorem ap {u v : HF.Formula n} (f : Pf Γ (u.imp v) d) (x : Pf Γ u e) :
    Pf Γ v (max d e+1) :=
  (f.mp x).enlarge (max_le le_rfl le_rfl) le_rfl

theorem self (h : Laws Γ w) (v : Pf Γ (valid w p) T) : Pf Γ (edge w p p) (T+1) :=
  pad (ap (h.here.refl p) v) (by omega)

theorem topValid (Γ : List (HF.Formula n)) (w : Site n) (p : Fin n)
    (σ : Fin r → Fin n) (a : HF.Formula r) :
    Pf (below Γ w p σ a) (valid (w.map Fin.succ) 0) T :=
  get (.tail _ (.tail _ List.mem_cons_self))

theorem topEdge (Γ : List (HF.Formula n)) (w : Site n) (p : Fin n)
    (σ : Fin r → Fin n) (a : HF.Formula r) :
    Pf (below Γ w p σ a) (edge (w.map Fin.succ) 0 p.succ) T :=
  get (.tail _ List.mem_cons_self)

theorem topForced (Γ : List (HF.Formula n)) (w : Site n) (p : Fin n)
    (σ : Fin r → Fin n) (a : HF.Formula r) :
    Pf (below Γ w p σ a) (tr (w.map Fin.succ) 0 (Fin.succ ∘ σ) a) T :=
  get List.mem_cons_self

theorem topName (Γ : List (HF.Formula n)) (w : Site n) :
    Pf (binder Γ w) (named (w.map Fin.succ) 0) T :=
  get List.mem_cons_self

theorem carryEdge {f : Fin n → Fin m} (ι : extend f Γ Δ) (h : Pf Γ (edge w q p) d) :
    Pf Δ (edge (w.map f) (f q) (f p)) d :=
  carry ι h

theorem carryValid {f : Fin n → Fin m} (ι : extend f Γ Δ) (h : Pf Γ (valid w p) d) :
    Pf Δ (valid (w.map f) (f p)) d :=
  carry ι h

end Q5Bounds.Frontend.SetProof.Force
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSetForceSite

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSetPrepareOrder
section



/-! # Order fields from the pointwise forcing laws

The reflexive and transitive tests quantify over new conditions.
The weakening property of the forcing site allows those slots to
be chosen before instantiating its local laws.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepare
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename)
open GraphKit (depth)
open CodeInduction CodeInduction.ForcedFinish
open Force (Site)
variable {n : Nat} {Γ : List Form}

private theorem fresh {Δ : List (HF.Formula n)} {w : Site n} (h : Force.Laws Δ w) :
    Force.Laws (Δ.map (rename Fin.succ)) (w.map Fin.succ) :=
  h.map fun _ hu => List.mem_map_of_mem hu

private theorem reverse {Δ : List (HF.Formula n)} {a b c t : HF.Formula n}
    (h : Deriv Δ (.imp c (.imp b (.imp a t))) K Force.T)
    (cap : price (.imp a (.imp b (.imp c t))) ≤ K) :
    Deriv Δ (.imp a (.imp b (.imp c t))) K (Force.T+9) := by
  have lifted : Deriv (c :: b :: a :: Δ) (.imp c (.imp b (.imp a t))) K Force.T :=
    h.weaken fun _ hu => .tail _ (.tail _ (.tail _ hu))
  have g := ((lifted.mp (.hyp List.mem_cons_self)).mp
    (.hyp (.tail _ List.mem_cons_self))).mp (.hyp (.tail _ (.tail _ List.mem_cons_self)))
  apply g.impI.impI.impI.enlarge
  · simp only [price,depth] at cap ⊢; omega
  · decide

theorem orderTests (h : Force.Laws Γ ⟨1,2,3⟩) :
    Proof Γ reflexive H ∧ Proof Γ transitive H := by
  constructor
  · have a := (Force.Laws.here (fresh h)).refl 0
    exact (a.allI (Δ:=Γ)).enlarge (by decide +kernel) (by decide)
  · have t := (Force.Laws.here (fresh (fresh (fresh h)))).trans 2 1 0
    have g := reverse t (by decide +kernel)
    exact g.allI.allI.allI.enlarge (by decide +kernel) (by decide)

theorem conditionEdge (r : Proof Γ reflexive H) (p : Proof Γ valid 192) :
    Proof Γ self (H+3) := by
  have r' : Deriv Γ (.all (.imp (.mem 0 2) (entry 3 0 0))) K H := r
  have a : Proof Γ (.imp valid self) (H+2) :=
    (r'.allE 0).enlarge (by decide +kernel) le_rfl
  exact (a.mp p).enlarge (by decide) (by decide)

end Q5Bounds.Frontend.SetProof.Prepare
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSetPrepareOrder

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSetPrepareFields
section


/-! # Filling the verifier fields at a prepared condition

The site laws concern arbitrary conditions. The forced foundation rule
only needs the five fixed names and the condition. In particular neither
law sees the prepared row, the active line, or the readout.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepare
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open GraphKit (depth depth_and)


def onNames (p : Form) : Form :=
  valid.imp ((live 4).imp ((live 5).imp ((live 6).imp ((live 7).imp ((live 8).imp p)))))

structure Laws (Ω : List (HF.Formula 1)) : Prop where
  force : Force.Laws (rename (three 1 2 3) Link.orderF :: raised Ω) ⟨1,2,3⟩
  foundation : Proof (site :: raised Ω) (onNames induction) H

variable {Γ : List Form} {Ω : List (HF.Formula 1)} {p : Form} {d : Nat}

private theorem useNames (h : Proof Γ (onNames p) H) (a : Proof Γ valid 192)
    (x : Proof Γ fixedNames 192) (last : Proof Γ (live 8) 192) :
    Proof Γ p (H+6) := by
  have b := x.left (by decide)
  have rest := x.right (by decide)
  have c := rest.left (by decide)
  have t := rest.right (by decide)
  have e := t.left (by decide)
  have f := t.right (by decide)
  exact ((((((h.mp a).mp b).mp c).mp e).mp f).mp last).enlarge (by decide) (by decide)

private theorem addSite (u : Proof (prepared :: Γ) p d) :
    Proof (site :: prepared :: Γ) p d :=
  u.weaken fun _ h => .tail _ h

private theorem addPrepared (u : Proof (site :: Γ) p d) :
    Proof (site :: prepared :: Γ) p d := by
  apply u.weaken
  intro v h
  rcases List.mem_cons.mp h with rfl | h
  · exact List.mem_cons_self
  · exact .tail _ (.tail _ h)

theorem Laws.fields (L : Laws Ω) :
    Fields (site :: prepared :: raised Ω) (H+6) := by
  have facts : Facts (prepared :: raised Ω) 192 := openRow
  obtain ⟨r,t⟩ := orderTests L.force
  have edge := conditionEdge (addPrepared r) (addSite facts.condition)
  have ind := useNames (addPrepared L.foundation) (addSite facts.condition)
    (addSite facts.fixed) (addSite facts.i)
  exact ⟨(addSite facts.condition).enlarge le_rfl (by decide),edge.enlarge le_rfl (by decide),
    (addSite facts.i).enlarge le_rfl (by decide),(addSite facts.j).enlarge le_rfl (by decide),
    (addSite facts.s).enlarge le_rfl (by decide),ind,(addSite facts.out).enlarge le_rfl (by decide),
    (addPrepared r).enlarge le_rfl (by decide),(addPrepared t).enlarge le_rfl (by decide),
    (addSite facts.data).enlarge le_rfl (by decide),(addSite facts.check).enlarge le_rfl (by decide)⟩

private theorem discharge {p q : Form} (a : Proof Γ p 192)
    (b : Proof (p :: Γ) q (H+6+240))
    (s : price p + 128 ≤ K) (t : price q + 128 ≤ K) : Proof Γ q (H+249) := by
  apply (a.cut b).enlarge
  · simp only [price,depth] at s t ⊢; omega
  · decide

theorem Laws.openTests (L : Laws Ω) :
    Proof (prepared :: raised Ω) Link.testsF (H+249) := by
  exact discharge openRow.order L.fields.join (Assembly.cap siteDepth (by decide)) testsPrice

end Q5Bounds.Frontend.SetProof.Prepare
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSetPrepareFields

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSetPrepare
section


/-! # Constructing the verifier request from a prepared row

First prove the change of the existential matrix for arbitrary input.
Only the producer of the prepared names needs the input test.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepare
open Q5Bounds.Q5.Lower
open LaverWA0
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth)

variable {Ω : List (HF.Formula 1)}

private theorem applyMap {p q : HF.Formula 12} {t : HF.Formula 1}
    (h : Proof (p :: raised Ω) q (H+249)) (eq : t = eleven q)
    (hp : price (eleven p) + 128 ≤ K) (ht : price t + 128 ≤ K) :
    Deriv (eleven p :: Ω) t K (H+909) := by
  subst t
  exact mapEleven h ((Nat.add_le_add_left (by decide : 64 ≤ 128) _).trans hp)
    ((Nat.add_le_add_left (by decide : 64 ≤ 128) _).trans ht)

theorem Laws.request (L : Laws Ω) :
    Deriv (eleven prepared :: Ω) Link.requestF K (H+909) :=
  applyMap L.openTests rfl blockPrice requestPrice

private theorem applyPrepared {p q input t : HF.Formula 1}
    (core : Deriv (input :: Ω) p K H) (use : Deriv (p :: Ω) q K (H+909))
    (eq : t = .imp input q) (prod : price p + 128 ≤ K) (target : price t + 128 ≤ K) :
    Deriv Ω t K (2^254) := by
  subst t
  have b : Deriv (p :: input :: Ω) q K (H+909) := by
    apply use.weaken
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact List.mem_cons_self
    · exact .tail _ (.tail _ hu)
  apply (core.cut b).impI.enlarge
  · simp only [price,depth] at prod target ⊢; omega
  · decide

theorem setup (core : Deriv (Line.acceptable :: Ω) (eleven prepared) (2^256) (2^253))
    (laws : Laws Ω) : Deriv Ω Link.construction (2^256) (2^254) :=
  applyPrepared core laws.request rfl blockPrice constructionPrice

end Q5Bounds.Frontend.SetProof.Prepare
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSetPrepare

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSetAtoms
section


/-! # Six set deductions for the atomic forcing laws

The four fresh variables in front of the verifier slots range freely.
Transitivity uses the first three as conditions. The atomic tests use
slots 0 and 1 for conditions and slots 2 and 3 for the two name operands.
Substitution allows any of these values to coincide.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open LaverWA0
open CodeInduction
open Force (Site Pf valid edge tr N T)
open SetArithmetic (two rename)
open private Line.rename_comp from Hub.ClassCost

namespace Atoms

def old (i : Fin 12) : Fin 16 := i.succ.succ.succ.succ

def context (Ω : List (HF.Formula 1)) : List (HF.Formula 16) :=
  (Prepare.site :: raised Ω).map (rename old)

def site : Site 16 := (⟨1,2,3⟩ : Site 12).map old

def reflexivity : HF.Formula 16 := (valid site 0).imp (edge site 0 0)

def transitivity : HF.Formula 16 :=
  (valid site 0).imp ((valid site 1).imp ((valid site 2).imp
    ((edge site 2 1).imp ((edge site 1 0).imp (edge site 2 0)))))

def descent (a : HF.Formula 2) : HF.Formula 16 :=
  (valid site 0).imp ((valid site 1).imp ((edge site 1 0).imp
    ((tr site 0 (two 2 3) a).imp (tr site 1 (two 2 3) a))))

def regularity (a : HF.Formula 2) : HF.Formula 16 :=
  (valid site 0).imp ((tr site 0 (two 2 3) (N (N a))).imp (tr site 0 (two 2 3) a))

end Atoms

open Atoms (context reflexivity transitivity descent regularity)

/-- All six premises have the same finite context and the same cost. -/
structure Atoms (Ω : List (HF.Formula 1)) : Prop where
  refl : Pf (context Ω) reflexivity T
  trans : Pf (context Ω) transitivity T
  downEq : Pf (context Ω) (descent (.eq 0 1)) T
  downMem : Pf (context Ω) (descent (.mem 0 1)) T
  regularEq : Pf (context Ω) (regularity (.eq 0 1)) T
  regularMem : Pf (context Ω) (regularity (.mem 0 1)) T

namespace Atoms

variable {Ω : List (HF.Formula 1)} {m r : Nat} {Δ : List (HF.Formula m)}
  {f : Fin 12 → Fin m} {a : HF.Formula 2}

private def fill (f : Fin 12 → Fin m) (p q x y : Fin m) : Fin 16 → Fin m :=
  Fin.cases p (Fin.cases q (Fin.cases x (Fin.cases y f)))

private theorem extension (h : Force.extend f (Prepare.site :: raised Ω) Δ)
    (p q x y : Fin m) : Force.extend (fill f p q x y) (context Ω) Δ := by
  intro v hv
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
  rw [Line.rename_comp]
  exact h u hu

private theorem downAt (h : Force.extend f (Prepare.site :: raised Ω) Δ)
    (d : Pf (context Ω) (descent a) T) (p q x y : Fin m) :
    let w := (⟨1,2,3⟩ : Site 12).map f
    Pf Δ ((valid w p).imp ((valid w q).imp ((edge w q p).imp
      ((tr w p (two x y) a).imp (tr w q (two x y) a))))) T := by
  have t := Force.carry (extension h p q x y) d
  simp only [descent,rename,tr,Line.Ground.renameTranslate,SetArithmetic.two_map] at t
  exact t

private theorem regularAt (h : Force.extend f (Prepare.site :: raised Ω) Δ)
    (d : Pf (context Ω) (regularity a) T) (p x y : Fin m) :
    let w := (⟨1,2,3⟩ : Site 12).map f
    Pf Δ ((valid w p).imp ((tr w p (two x y) (N (N a))).imp (tr w p (two x y) a))) T := by
  have t := Force.carry (extension h p p x y) d
  simp only [regularity,rename,tr,Line.Ground.renameTranslate,SetArithmetic.two_map] at t
  exact t

theorem laws (A : Atoms Ω) : Force.Laws (Prepare.site :: raised Ω) ⟨1,2,3⟩ := by
  intro m Δ f h
  constructor
  · intro p
    exact Force.carry (extension h p p p p) A.refl
  · intro p q u
    exact Force.carry (extension h p q u u) A.trans
  · intro r a atom p q σ
    cases atom with
    | eq i j => exact downAt h A.downEq p q (σ i) (σ j)
    | mem i j => exact downAt h A.downMem p q (σ i) (σ j)
  · intro r a atom p σ
    cases atom with
    | eq i j => exact regularAt h A.regularEq p (σ i) (σ j)
    | mem i j => exact regularAt h A.regularMem p (σ i) (σ j)

theorem ofLaws (h : Force.Laws (Prepare.site :: raised Ω) ⟨1,2,3⟩) : Atoms Ω := by
  have t : Force.Local (context Ω) site :=
    h (f:=old) (Δ:=context Ω) fun _ hu => List.mem_map_of_mem hu
  exact ⟨t.refl 0,t.trans 0 1 2,
    t.down (.eq 0 1) 0 1 (two 2 3),t.down (.mem 0 1) 0 1 (two 2 3),
    t.regular (.eq 0 1) 0 (two 2 3),t.regular (.mem 0 1) 0 (two 2 3)⟩

theorem iff_laws : Atoms Ω ↔ Force.Laws (Prepare.site :: raised Ω) ⟨1,2,3⟩ :=
  ⟨laws,ofLaws⟩

end Atoms
end Q5Bounds.Frontend.SetProof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSetAtoms
