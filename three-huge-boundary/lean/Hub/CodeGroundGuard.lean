import Hub.CodeRootPairOrder
import Hub.Domain
import Hub.CodeLinkAcceptBase
import Hub.CodeLinkUnary
import Hub.CodeCheckChild
import Hub.CodeQuotMergeEdge

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeGroundGuard
section




/-! # Guarding arithmetic on arbitrary number terms

Discharge the numeral law before substitution. In particular the
successor rule can now be applied to a compound term. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GroundMatrix.Guards
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction
open Root (Num zero succ plus times)
open RawEventualStage (numeralLaw)
open RawAccessibleNames (guard)
open Proof

variable {F : Ctx} {Γ : Assumptions F} {k d : Nat}

abbrev I (x : Num F) : Form F := guard (nu x)

theorem rankI (x : Num F) : formulaRank (I x) = 11 := rank_guard _

inductive Op where
  | add
  | mul

def Op.eval (op : Op) (a b : Num F) : Num F :=
  match op with
  | .add => plus a b
  | .mul => times a b

abbrev one : Ctx := [.num]
abbrev two : Ctx := [.num,.num]
abbrev first : Num two := number (.there .here)
abbrev second : Num two := number .here

def closedAt (op : Op) (x y : Num F) := (I x).imp ((I y).imp (I (op.eval x y)))

def statement (op : Op) : Form two := (numeralLaw two).imp (closedAt op first second)

private theorem applyLaw {G : Ctx} (p : Form G)
    (h : Deduction [] ((numeralLaw G).imp p) k d) (N : Ref Γ (numeralLaw F))
    (σ : Actual G F) : Deduction Γ (inst p σ) k (d+2+Γ.length) := by
  obtain ⟨t,r,a⟩ := h
  have u : Deduction Γ (((numeralLaw G).imp p).substituteFree σ) k (d+1+Γ.length) := by
    refine ⟨(t.subst σ).useLemma,?_,?_⟩
    · rw [rank_useLemma,Proof.rank]
      exact r
    · rw [height_useLemma,Proof.height]
      omega
  change Deduction Γ ((numeralLaw F).imp (inst p σ)) _ _ at u
  exact (u.mp (Deduction.hyp N)).enlarge (by omega) (by omega)

private theorem unary :
    Deduction [] ((numeralLaw one).imp
      ((I (number .here)).imp (I (succ (number .here))))) 256 192 := by
  let Δ : Assumptions one := [I (number .here), numeralLaw one]
  have a := Calibrate.guard_succ (Γ:=Δ) .here (.there .here) .here
  apply a.intro.intro.enlarge <;> decide +kernel

theorem successor (N : Ref Γ (numeralLaw F)) (x : Num F) :
    Deduction Γ ((I x).imp (I (succ x))) 256 (194+Γ.length) := by
  let σ : Actual one F := VariableSubstitution.cons x VariableSubstitution.empty
  have h := applyLaw _ unary N σ
  have e : inst ((I (number (F:=one) .here)).imp (I (succ (number .here)))) σ =
      (I x).imp (I (succ x)) :=
    congrArg₂ Formula.imp (subst_guard (name .here) σ)
      (subst_guard (nu (succ (number .here))) σ)
  exact e ▸ h

theorem specialize {op : Op} (h : Deduction [] (statement op) k d)
    (N : Ref Γ (numeralLaw F)) (x y : Num F) :
    Deduction Γ (closedAt op x y) k (d+2+Γ.length) := by
  let σ : Actual two F := VariableSubstitution.cons y
    (VariableSubstitution.cons x VariableSubstitution.empty)
  have e : inst (closedAt op first second) σ = closedAt op x y := by
    have u : (nu (op.eval first second)).substituteMapped VariableSubstitution.boundId σ =
        nu (op.eval x y) := by cases op <;> rfl
    exact congrArg₂ Formula.imp (subst_guard (nu first) σ)
      (congrArg₂ Formula.imp (subst_guard (nu second) σ)
        ((subst_guard (nu (op.eval first second)) σ).trans (congrArg guard u)))
  rw [← e]
  exact applyLaw (closedAt op first second) h N σ

open private Root.Eqn Root.sym Root.trans Root.liftRight Root.mulRight
  Root.addZero Root.addSucc Root.mulZero Root.mulSucc
  from Hub.CodeSetBlock
open private Root.hasPred Root.predecessor from Hub.CodeSetBlock

namespace Step

abbrev initial : Assumptions one := [I (number .here), numeralLaw one]
abbrev prop (op : Op) : Form two := I (op.eval first second)
abbrev scope (op : Op) := Numeric.hypotheses initial (prop op)
abbrev atZero (op : Op) := Formula.equal second zero :: scope op
abbrev three : Ctx := .num :: two
abbrev x : Num three := number (.there (.there .here))
abbrev i : Num three := number (.there .here)
abbrev j : Num three := number .here
abbrev before (op : Op) := Root.hasPred .here :: scope op
abbrev atNext (op : Op) := Formula.equal i (succ j) :: liftHyps .num (before op)

variable (op : Op)

def law : Ref (atNext op) (numeralLaw three) :=
  .there (.there (.there (.there (.there .here))))

def parameter : Ref (atNext op) (I x) := .there (.there (.there (.there .here)))

private theorem smaller : Deduction (atNext op) (numLess j i) 32 10 := by
  have e : Root.Eqn (atNext op) i (succ j) 0 := (Deduction.hyp .here).enlarge (by decide) le_rfl
  let p := (numLess (number (F:=.num :: three) (.there .here)) top).abstractFreeTop
  have m : Deduction (atNext op) (p.instantiateTop (succ j)) 8 8 := Root.ltSucc j
  apply ((Root.sym e).eqSubstBound p m).enlarge <;> decide +kernel

theorem prior : Deduction (atNext op) (I (op.eval x j)) 32 11 := by
  let p := (numLess j i).imp (Numeric.keep .num (prop op))
  have t : Ref (before op) (p.forallFreeTop Kind.num) := .there .here
  have use : Deduction (liftHyps .num (before op)) p 32 2 := by
    let u : Proof (before op) (p.forallFreeTop Kind.num) := .hyp t
    refine ⟨Proof.allEHere (p:=p) (u.lift .num),?_,?_⟩
    · erw [rank_allEHere,rank_lift]
      have r : u.rank = 0 := rfl
      rw [r]
      have e : formulaRank p = max 0 (formulaRank (Numeric.keep .num (prop op)) + 1) + 1 := rfl
      rw [e,Numeric.keep_rank,prop,rankI]
      decide
    · rw [height_allEHere,height_lift]
      exact le_rfl
  have e : Numeric.keep .num (prop op) = I (op.eval x j) := by cases op <;> rfl
  rw [← e]
  exact (use.weaken _).mp (smaller op)

private theorem move {x y : Num F} (e : Root.Eqn Γ x y 6)
    (a : Deduction Γ (I x) k d) :
    Deduction Γ (I y) (max k 16) (max d 7 + 1) := by
  let p : Form (.num :: F) := I (number .here)
  have atValue (z : Num F) : p.instantiateFreeTop z = I z :=
    subst_guard (name .here) (VariableSubstitution.instantiateFreeTop z)
  rw [← atValue y]
  rw [← atValue x] at a
  obtain ⟨t,r,h⟩ := e
  obtain ⟨u,s,l⟩ := a
  refine ⟨t.eqSubst p u,?_,?_⟩
  · rw [rank_eqSubst]
    have q : formulaRank p = 11 := rankI _
    omega
  · rw [height_eqSubst]
    omega

def baseValue (op : Op) : Num two := match op with
  | .add => first
  | .mul => zero

def advance (op : Op) : Num three := match op with
  | .add => succ (plus x j)
  | .mul => plus (times x j) x

private theorem baseEq : Root.Eqn (atZero op) (baseValue op) (op.eval first second) 6 := by
  have e : Root.Eqn (atZero op) second zero 0 := (Deduction.hyp .here).enlarge (by decide) le_rfl
  cases op
  · exact (Root.sym (Root.trans (Root.liftRight first e) (Root.addZero first))).enlarge
      le_rfl (by decide)
  · exact (Root.sym (Root.trans (Root.mulRight first e) (Root.mulZero first))).enlarge
      le_rfl (by decide)

private theorem advanceEq : Root.Eqn (atNext op) (advance op) (op.eval x i) 6 := by
  have e : Root.Eqn (atNext op) i (succ j) 0 := (Deduction.hyp .here).enlarge (by decide) le_rfl
  cases op
  · exact Root.sym (Root.trans (Root.liftRight x e) (Root.addSucc x j))
  · exact Root.sym (Root.trans (Root.mulRight x e) (Root.mulSucc x j))

theorem zeroCase : Deduction (atZero op) (prop op) 256 256 := by
  have h : Deduction (atZero op) (I (baseValue op)) 256 192 := by
    cases op
    · exact (Deduction.hyp (.there (.there (.there .here)))).enlarge
        (by decide) (by decide)
    · apply (Calibrate.guard_zero (.there (.there (.there (.there .here))))).enlarge <;>
        decide +kernel
  exact (move (baseEq op) h).enlarge (by decide) (by decide)

theorem nextCase (h : Deduction (atNext op) (I (advance op)) k d) :
    Deduction (atNext op) ((prop op).weakenFree Kind.num) (max k 16) (max d 7 + 1) := by
  have e : (prop op).weakenFree Kind.num = I (op.eval x i) := by cases op <;> rfl
  rw [e]
  exact move (advanceEq op) h

end Step

open private Numeric.shift from Hub.CodeChild

namespace Step

private theorem split (op : Op) (lo : 256 ≤ k)
    (next : Deduction (atNext op) ((prop op).weakenFree Kind.num) k k) :
    Deduction (scope op) (prop op) (k+16) (k+16) := by
  let c := Formula.equal i (succ j)
  have rank : formulaRank (prop op) = 11 := rankI _
  have s : Deduction (before op) (prop op) k (k+4) := by
    apply (Deduction.exE (b:=c) (q:=prop op) (.hyp .here) next).enlarge
    · have r : formulaRank c = 0 := rfl
      omega
    · omega
  obtain ⟨p,pr,ph⟩ := Root.predecessor (Γ:=scope op) .here
  obtain ⟨a,ar,ah⟩ := zeroCase op
  obtain ⟨b,br,bh⟩ := s
  refine ⟨p.orE a b,?_,?_⟩
  · have l : formulaRank (Root.hasPred (F:=two) .here) = 0 := rfl
    simp only [Proof.orE,Proof.rank,formulaRank,l,rank]
    omega
  · simp only [Proof.orE,Proof.height]
    omega

theorem close (op : Op) (lo : 256 ≤ k)
    (next : Deduction (atNext op) ((prop op).weakenFree Kind.num) k k) :
    Deduction [] (statement op) (k+191) (k+191) := by
  have rp : formulaRank (prop op) = 11 := rankI _
  have a := Numeric.allIndices (Γ:=initial) (P:=prop op)
    (show formulaRank (prop op) ≤ k+16 by omega) (.there .here) (split op lo next)
  let p : Form two := (I second).imp (prop op)
  have b : Deduction (liftHyps .num initial) p (k+182) (k+186) := by
    obtain ⟨u,r,h⟩ := a
    refine ⟨Proof.allEHere (p:=p) (u.lift .num),?_,?_⟩
    · erw [rank_allEHere,rank_lift]
      have e : formulaRank p = 13 := by unfold p; rw [formulaRank,rankI,rp]; decide
      change u.rank ≤ k + 16 + 2*1 + 164 at r
      omega
    · erw [height_allEHere,height_lift]
      change u.height ≤ k + 16 + 2*1 + 2 + 164 at h
      omega
  have c : Deduction (I second :: liftHyps .num initial) (prop op) (k+182) (k+188) := by
    exact ((b.weaken _).mp (Deduction.hyp .here)).enlarge (by omega) (by omega)
  change Deduction [] ((numeralLaw two).imp ((I first).imp ((I second).imp (prop op)))) _ _
  have u : Deduction [I second,I first,numeralLaw two] (prop op) (k+182) (k+188) := c
  apply u.intro.intro.intro.enlarge
  · have a : formulaRank (numeralLaw two) ≤ 32 := by decide +kernel
    simp only [formulaRank,rankI,rp]
    omega
  · omega

end Step

theorem sum : Deduction [] (statement .add) 512 512 := by
  have a := (successor (Step.law .add) (plus Step.x Step.j)).mp (Step.prior .add)
  have t := Step.nextCase .add a
  exact (Step.close .add (k:=256) le_rfl (t.enlarge (by decide) (by decide))).enlarge
    (by decide) (by decide)

theorem add (N : Ref Γ (numeralLaw F)) (x y : Num F) :
    Deduction Γ ((I x).imp ((I y).imp (I (plus x y)))) 512 (514+Γ.length) :=
  specialize sum N x y

theorem product : Deduction [] (statement .mul) 768 768 := by
  have a := (add (Step.law .mul) (times Step.x Step.j) Step.x).mp (Step.prior .mul)
  have t := Step.nextCase .mul (a.mp (Deduction.hyp (Step.parameter .mul)))
  exact (Step.close .mul (k:=544) (by decide) (t.enlarge (by decide) (by decide))).enlarge
    (by decide) (by decide)

theorem mul (N : Ref Γ (numeralLaw F)) (x y : Num F) :
    Deduction Γ ((I x).imp ((I y).imp (I (times x y)))) 768 (770+Γ.length) :=
  specialize product N x y

open ForcedFinish

def closure (op : Op) (F : Ctx) : Form F :=
  ((closedAt op (number (F:=.num :: .num :: F) (.there .here))
    (number .here)).forallFreeTop Kind.num).forallFreeTop Kind.num

private theorem startLaw (op : Op) (room : 256 ≤ k) (h : Deduction [] (statement op) k k) :
    Deduction start (closure op base) k (k+16) := by
  let Γ := liftHyps .num (liftHyps .num start)
  have n : Ref Γ (numeralLaw _) := Numeric.shift .num (Numeric.shift .num Link.Accept.law)
  let a := number (F:=.num :: .num :: base) (.there .here)
  let b := number (F:=.num :: .num :: base) .here
  have u := specialize h n a b
  apply u.allI.allI.enlarge
  · rw [formulaRank_all]
    simp only [closedAt,formulaRank,rankI]
    omega
  · have len : Γ.length = 12 := of_decide_eq_true rfl
    omega

theorem addAtStart : Deduction start (closure .add base) 512 528 :=
  startLaw .add (by decide) sum

theorem mulAtStart : Deduction start (closure .mul base) 768 784 :=
  startLaw .mul (by decide) product

end Q5Bounds.Frontend.SetProof.GroundMatrix.Guards
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeGroundGuard

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeGroundOrder
section





/-! # The order tests stay in the accessible numerical cut

The difference witness in strict comparison lies below the right
argument. Downward closure therefore covers both explicit bounded
quantifiers and the hidden existential of strict comparison. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GroundMatrix.Guards
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction
open Root (Num zero succ plus times)
open RawEventualStage (numeralLaw)
open RawAccessibleNames (guard)
open Proof

variable {F : Ctx} {Γ : Assumptions F} {k d : Nat}


open private Root.Eqn Root.sym Root.trans Root.comm Root.liftSucc Root.addSucc
  from Hub.CodeSetBlock
open private Numeric.shift from Hub.CodeChild

private def downAt (x y : Num F) := (I y).imp ((Root.lt x y).imp (I x))

private theorem downLaw :
    Deduction [] ((numeralLaw two).imp (downAt first second)) 256 256 := by
  let Δ : Assumptions two := [numLess first second, I second, numeralLaw two]
  have t := cutDown (Γ:=Δ) (.there .here) .here (.there (.there .here)) (.there .here)
    (Deduction.hyp .here)
  apply t.intro.intro.intro.enlarge <;> decide +kernel

theorem down (N : Ref Γ (numeralLaw F)) (x y : Num F) :
    Deduction Γ ((I y).imp ((Root.lt x y).imp (I x))) 256 (258+Γ.length) := by
  let σ : Actual two F := VariableSubstitution.cons y
    (VariableSubstitution.cons x VariableSubstitution.empty)
  have t := applyLaw _ downLaw N σ
  have e : inst (downAt first second) σ = (I y).imp ((Root.lt x y).imp (I x)) :=
    congrArg₂ Formula.imp (subst_guard (nu second) σ)
      (congrArg₂ Formula.imp (show inst (Root.lt first second) σ = Root.lt x y by rfl)
        (subst_guard (nu first) σ))
  exact e ▸ t

theorem difference (a u b : Num F) :
    Deduction Γ ((Formula.equal (plus a (succ u)) b).imp (Root.lt u b)) 16 (Γ.length+64) := by
  let Δ := Formula.equal (plus a (succ u)) b :: Γ
  have t : Root.Eqn Δ (plus a (succ u)) b 0 :=
    (Deduction.hyp .here).enlarge (by decide) le_rfl
  have e := Root.trans (Root.addSucc u a) (Root.trans (Root.liftSucc (Root.comm u a))
    (Root.trans (Root.sym (Root.addSucc a u)) t))
  have f : Root.Eqn Δ (plus u (succ a)) b (Γ.length+60) := by
    apply e.enlarge le_rfl
    simp only [Δ,List.length_cons]
    omega
  have g : Deduction Δ (Root.lt u b) 16 (Γ.length+61) := by
    unfold Root.lt
    refine Deduction.exIBound (k:=16) _ a ?_
    simpa [plus,succ] using! f
  apply g.intro.enlarge
  · change max 16 (max 0 (0+1)+1) ≤ 16
    decide
  · omega

open ForcedFinish

def downStatement (F : Ctx) : Form F :=
  ((downAt (number (F:=.num :: .num :: F) (.there .here)) (number .here)).forallFreeTop
    Kind.num).forallFreeTop Kind.num

theorem downAtStart : Deduction start (downStatement base) 256 272 := by
  let Γ := liftHyps .num (liftHyps .num start)
  have n : Ref Γ (numeralLaw _) := Numeric.shift .num (Numeric.shift .num Link.Accept.law)
  have h := down n (number (.there .here)) (number .here)
  apply h.allI.allI.enlarge <;> decide +kernel

def gap (a u b : Num F) := (Formula.equal (plus a (succ u)) b).imp (Root.lt u b)

def gapStatement (F : Ctx) : Form F :=
  (((gap (number (F:=.num :: .num :: .num :: F) (.there (.there .here)))
     (number (.there .here)) (number .here)).forallFreeTop Kind.num).forallFreeTop Kind.num).forallFreeTop
     Kind.num

theorem gapAtStart : Deduction start (gapStatement base) 16 79 := by
  let Γ := liftHyps .num (liftHyps .num (liftHyps .num start))
  have h := difference (Γ:=Γ) (number (.there (.there .here))) (number (.there .here)) (number .here)
  apply h.allI.allI.allI.enlarge <;> decide +kernel

def successorStatement (F : Ctx) : Form F :=
  ((I (number (F:=.num :: F) .here)).imp (I (succ (number .here)))).forallFreeTop Kind.num

theorem succAtStart : Deduction start (successorStatement base) 256 207 := by
  have n := Numeric.shift .num Link.Accept.law
  have h := successor n (number .here)
  apply h.allI.enlarge <;> decide +kernel

theorem zeroAtStart : Deduction start (I zero) 256 320 := by
  apply (Calibrate.guard_zero Link.Accept.law).enlarge <;> decide +kernel

/-! ## The set-theoretic number predicate for guarded numerals -/

open ForcedFinish
open RawMemberRepresentative (quotientMember)
open private Link.Accept.memberRank from Hub.CodeLinkAcceptBase
open private Line.Gen.close from Hub.CodeForcedFinish
open private Line.Ground.readAll from Hub.CodeForcedFinish
open private LaverWA0.VonNeumannArithmetic.inductiveSet from Q5Bounds.Theory.VonNeumannArithmetic

private theorem inductive_eq (v : Fin 1 → Raw F) :
    Line.read (LaverWA0.VonNeumannArithmetic.inductiveSet 0) (Link.Accept.push v) =
      Positive.closed top := by
  have e : LaverWA0.VonNeumannArithmetic.inductiveSet (0 : Fin 2) =
      SetArithmetic.rename (fun _ => 0) (LaverWA0.VonNeumannArithmetic.inductiveSet (0 : Fin 1)) :=
    rfl
  rw [e,Line.read_rename]
  rfl

private theorem closedRank (u : Raw F) : formulaRank (Positive.closed u) ≤ 16384 :=
  (Line.read_rank _ _).trans (by decide +kernel)

private def everyIndex (F : Ctx) : Form (.raw :: F) :=
  Numeric.valid (F:=.raw :: F)
    (quotientMember (name .here) (.fvar (.there .here)))

private theorem indexRank (F : Ctx) : formulaRank (everyIndex F) ≤ 64 :=
  (Numeric.valid_rank _).trans
    ((Nat.add_le_add_right (Link.Accept.Rep.qrank _ _) 14).trans (by decide))

private theorem atClass : Deduction start
    (Line.Gen.every (Positive.closed top) (everyIndex base)) 67000 67003 := by
  have N : Ref Link.Accept.classScope (numeralLaw _) :=
    .there (.there (Numeric.shift .raw Link.Accept.law))
  have b := Link.Accept.Natural.membershipStep Quot.Input.transferAtSetup
  have h := Numeric.allIndices (P:=Link.Accept.belongs)
    (Link.Accept.memberRank.trans (by decide)) N b
  have r : formulaRank (Line.Gen.every (Positive.closed top) (everyIndex base)) ≤ 67000 := by
    have c := closedRank (top : Raw (.raw :: base))
    have t := indexRank base
    simp only [Line.Gen.every,formulaRank_all,formulaRank,rank_guard]
    omega
  apply Line.Gen.close r
  unfold Link.Accept.classScope Link.Accept.bind at h
  rw [inductive_eq] at h
  have a : Link.Accept.belongs = quotientMember (name .here) (.fvar (.there .here)) := by
    rw [Link.Accept.belongs,Line.read_ambient]
    rfl
  rw [a] at h
  exact h.enlarge (by decide +kernel) (by decide +kernel)

abbrev nextScope := .num :: base

private theorem shiftClass (F : Ctx) :
    (Line.Gen.every (Positive.closed top) (everyIndex F)).weakenFree Kind.num =
      Line.Gen.every (Positive.closed top) (everyIndex (.num :: F)) := by
  rw [Line.Gen.every,weaken_forall,Line.Gen.every]
  apply congrArg (Formula.forallFreeTop (σ:=language) Kind.raw)
  let ρ : VariableRenaming (.raw :: F) (.raw :: .num :: F) :=
    VariableRenaming.lift (VariableRenaming.weaken Kind.num)
  let σ : Actual (.raw :: F) (.raw :: .num :: F) := VariableSubstitution.of_renaming ρ
  have g : (guard (top : Raw (.raw :: F))).renameFree ρ = guard top := by
    rw [show (guard (top : Raw (.raw :: F))).renameFree ρ = inst (guard top) σ from
      (Formula.substituteMapped_of_renaming _ _).symm,subst_guard]
    rfl
  have a : (Positive.closed (top : Raw (.raw :: F))).renameFree ρ = Positive.closed top := by
    rw [show (Positive.closed (top : Raw (.raw :: F))).renameFree ρ =
      inst (Positive.closed top) σ from (Formula.substituteMapped_of_renaming _ _).symm,
      Positive.closed, Positive.closed,Line.read_ambient,Line.read_ambient,
      Source.Forcing.Realize.Critical.Local.substAmbient]
    rfl
  have n : (everyIndex F).renameFree ρ = everyIndex (.num :: F) := by
    unfold everyIndex Numeric.valid
    rw [rename_forall]
    apply congrArg (Formula.forallFreeTop (σ:=language) Kind.num)
    let τ : Actual (.num :: .raw :: F) (.num :: .raw :: .num :: F) :=
      VariableSubstitution.of_renaming (VariableRenaming.lift ρ)
    simp only [Formula.renameFree,Renaming.free,Formula.rename]
    rw [← Formula.substituteMapped_of_renaming]
    exact congrArg₂ Formula.imp (subst_guard (name .here) τ)
      (subst_quotientMember (name .here) (.fvar (.there .here)) τ)
  exact congrArg₂ Formula.imp g (congrArg₂ Formula.imp a n)

private theorem freshClass : Deduction (liftHyps .num start)
    (Line.Gen.every (Positive.closed top) (everyIndex nextScope)) 67000 67004 := by
  have h := atClass.lift .num
  rw [shiftClass] at h
  exact h

private theorem underClass :
    Deduction (Positive.closed top :: guard top ::
       liftHyps .raw (guard (name .here) :: liftHyps .num start))
      (quotientMember (name (.there .here)) top) 67000 67016 := by
  let p : Form (.raw :: nextScope) :=
    (guard top).imp ((Positive.closed top).imp (everyIndex nextScope))
  let Γ := guard (name .here) :: liftHyps .num start
  let Δ := Positive.closed top :: guard top :: liftHyps .raw Γ
  have m : Deduction Γ (p.forallFreeTop Kind.raw) 67000 67005 := freshClass.weaken _
  have u : Deduction (liftHyps .raw Γ) p 67000 67007 := by
    obtain ⟨d,r,t⟩ := m
    refine ⟨Proof.allEHere (p:=p) (d.lift .raw),?_,?_⟩
    · erw [rank_allEHere,rank_lift]
      have c := closedRank (top : Raw (.raw :: nextScope))
      have z := indexRank nextScope
      simp only [p,formulaRank,rank_guard]
      omega
    · erw [height_allEHere,height_lift]
      omega
  have a : Deduction Δ (everyIndex nextScope) 67000 67011 :=
    (((u.weaken _).mp (.hyp .here)).weaken _).mp (.hyp .here)
  let b : Form (.num :: .raw :: nextScope) :=
    (guard (name .here)).imp (quotientMember (name .here) (.fvar (.there .here)))
  have v := Deduction.allE (b:=b) a (number (.there .here))
  have g : Deduction Δ (guard (name (.there .here))) 0 0 :=
    .hyp (.there (.there .here))
  apply (Deduction.mp (p:=guard (name (.there .here)))
    (q:=quotientMember (name (.there .here)) top) v g).enlarge
  · have t := Link.Accept.Rep.qrank (name (F:=.num :: .raw :: nextScope) .here)
      (.fvar (.there .here))
    simp only [b,formulaRank,rank_guard]
    omega
  · decide

def naturalLaw (F : Ctx) : Form F :=
  ((guard (name (F:=.num :: F) .here)).imp (Positive.natural (name .here))).forallFreeTop Kind.num

theorem naturalAtStart : Deduction start (naturalLaw base) 67000 67021 := by
  have h : Positive.natural (name (F:=nextScope) .here) =
      Line.Gen.every (Positive.closed top) (quotientMember (name (.there .here)) top) := by
    rw [Positive.natural,VonNeumannArithmetic.number,Line.Ground.readAll]
    change Line.Gen.every (Line.read (LaverWA0.VonNeumannArithmetic.inductiveSet 0) (Link.Accept.push (fun _ : Fin 1 => name .here)))
      (Line.read (.mem 1 0) (Link.Accept.push (fun _ : Fin 1 => name .here))) = _
    rw [inductive_eq,Line.read_ambient]
    rfl
  have a : formulaRank (Positive.natural (name (F:=nextScope) .here)) ≤ 16384 :=
    (Line.read_rank _ _).trans (by decide +kernel)
  have u : Deduction (guard (name .here) :: liftHyps .num start)
      (Positive.natural (name .here)) 67000 67019 := by
    rw [h] at a ⊢
    exact Line.Gen.close (a.trans (by decide)) underClass
  apply u.intro.allI.enlarge _ le_rfl
  simp only [formulaRank,rank_guard]
  omega

end Q5Bounds.Frontend.SetProof.GroundMatrix.Guards
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeGroundOrder

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeGroundTerms
section



/-! # Numerical guards for the actual arguments of the bounded compiler

Substitute into the translated term by the bound substitution used
in CodeReadout.plug. Its guard is priced by the corresponding set
graph at any output slot. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GroundMatrix.Translation
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction
open Root (Num zero succ plus times)
open RawEventualStage (numeralLaw)
open RawAccessibleNames (guard)
open Proof
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open MatrixEval (Arg)
open SetArithmetic (Slots)
open GraphKit (depth depth_ex depth_and)
open VonNeumannArithmetic (ex andF)

open private LaverWA0.SetArithmetic.Slots.up from Q5Bounds.Theory.Arithmetic
open private LaverWA0.NumericalEndpoint.term LaverWA0.NumericalEndpoint.var
  from Q5Bounds.Compiler.Calibration
variable {F : Ctx} {Γ : Assumptions F} {k d n : Nat} {B : SortContext sig}

abbrev S := ArithmeticPath.canonical
abbrev Sub (B : SortContext sig) (F : Ctx) := Actual (B.map NumericalEndpoint.liftKind) F

def atVar (σ : Sub B F) (i : Variable B N) : Num F :=
  σ (LaverWA0.NumericalEndpoint.var i)

def value (σ : Sub B F) (t : Arg B) : Num F :=
  (LaverWA0.NumericalEndpoint.term t).substituteMapped σ VariableSubstitution.empty

def numeric (σ : Sub B F) (p : MatrixEval.Limited.Form B) : Form F :=
  Source.Forcing.Realize.Critical.CodeReadout.plug (NumericalEndpoint.translate p) σ

def raw (s : Slots B [] n) (w : Fin n → Raw F) (p : MatrixEval.Limited.Form B) : Form F :=
  Line.read (SetArithmetic.formula S s p) w

private theorem zeroLaw :
    Deduction [] ((numeralLaw []).imp (Guards.I zero)) 256 192 := by
  have h := Calibrate.guard_zero (Γ:=[numeralLaw []]) .here
  apply h.intro.enlarge <;> decide +kernel

theorem zeroGuard (law : Ref Γ (numeralLaw F)) :
    Deduction Γ (Guards.I zero) 256 (194+Γ.length) := by
  let σ : Actual [] F := VariableSubstitution.empty
  have h := Guards.applyLaw _ zeroLaw law σ
  have e : inst (Guards.I (zero (F:=[]))) σ = Guards.I zero := subst_guard (nu zero) σ
  exact e ▸ h

variable {σ : Sub B F}

structure Guarded (Γ : Assumptions F) (σ : Sub B F) (k d : Nat) : Prop where
  room : 768 ≤ k
  length : Γ.length + 1024 ≤ d
  law : Nonempty (Ref Γ (numeralLaw F))
  slots : ∀ i, Deduction Γ (Guards.I (atVar σ i)) k d

theorem valueVar (σ : Sub B F) (i : Variable B N) :
    value σ (.bvar i) = atVar σ i := by
  rw [value,LaverWA0.NumericalEndpoint.term]; rfl

theorem valueZero (σ : Sub B F) : value σ (MatrixEval.Limited.numeral 0) = zero := by
  rw [MatrixEval.Limited.numeral,value,LaverWA0.NumericalEndpoint.term]; rfl

theorem valueSucc (σ : Sub B F) (a : Arg B) :
    value σ (MatrixEval.Limited.succ a) = succ (value σ a) := by
  rw [MatrixEval.Limited.succ,value,LaverWA0.NumericalEndpoint.term]; rfl

theorem valueAdd (σ : Sub B F) (a b : Arg B) :
    value σ (MatrixEval.Limited.plus a b) = plus (value σ a) (value σ b) := by
  rw [MatrixEval.Limited.plus,value,LaverWA0.NumericalEndpoint.term]; rfl

theorem valueMul (σ : Sub B F) (a b : Arg B) :
    value σ (MatrixEval.Limited.times a b) = times (value σ a) (value σ b) := by
  rw [MatrixEval.Limited.times,value,LaverWA0.NumericalEndpoint.term]; rfl

theorem Guarded.term {n : Nat} (h : Guarded Γ σ k d) (s : Slots B [] n) (z : Fin n) :
    (t : Arg B) → Deduction Γ (Guards.I (value σ t)) k (d + depth (SetArithmetic.graph S s z t))
  | .bvar i => by
    rw [valueVar]
    exact (h.slots i).enlarge le_rfl (Nat.le_add_right ..)
  | .fvar i => nomatch i
  | .app Item1SchemaChallenge.Func.zero .nil => by
    obtain ⟨law⟩ := h.law
    have r := h.room
    have l := h.length
    rw [value,LaverWA0.NumericalEndpoint.term]
    exact (zeroGuard law).enlarge (by omega) (by omega)
  | .app Item1SchemaChallenge.Func.succ (.cons a .nil) => by
    obtain ⟨law⟩ := h.law
    have r := h.room
    have l := h.length
    have u := (Guards.successor law (value σ a)).mp (Guarded.term h s.up 0 a)
    rw [value,LaverWA0.NumericalEndpoint.term,SetArithmetic.graph]
    change Deduction Γ (Guards.I (succ (value σ a))) k (d+depth (ex (andF _ _)))
    rw [depth_ex,depth_and]
    exact u.enlarge (by omega) (by omega)
  | .app Item1SchemaChallenge.Func.add (.cons a (.cons b .nil)) => by
    obtain ⟨law⟩ := h.law
    have r := h.room
    have l := h.length
    have u := ((Guards.add law (value σ a) (value σ b)).mp
      (Guarded.term h s.up.up 1 a)).mp (Guarded.term h s.up.up 0 b)
    rw [value,LaverWA0.NumericalEndpoint.term,SetArithmetic.graph]
    change Deduction Γ (Guards.I (plus (value σ a) (value σ b))) k
      (d+depth (ex (ex (andF _ (andF _ _)))))
    rw [depth_ex,depth_ex,depth_and,depth_and]
    exact u.enlarge (by omega) (by omega)
  | .app Item1SchemaChallenge.Func.mul (.cons a (.cons b .nil)) => by
    obtain ⟨law⟩ := h.law
    have r := h.room
    have l := h.length
    have u := ((Guards.mul law (value σ a) (value σ b)).mp
      (Guarded.term h s.up.up 1 a)).mp (Guarded.term h s.up.up 0 b)
    rw [value,LaverWA0.NumericalEndpoint.term,SetArithmetic.graph]
    change Deduction Γ (Guards.I (times (value σ a) (value σ b))) k
      (d+depth (ex (ex (andF _ (andF _ _)))))
    rw [depth_ex,depth_ex,depth_and,depth_and]
    exact u.enlarge (by omega) (by omega)
termination_by t => t.size
decreasing_by all_goals simp only [FirstOrder.Term.size, Arguments.size]; omega

end Q5Bounds.Frontend.SetProof.GroundMatrix.Translation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeGroundTerms

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeGroundConversion
section





/-! # Guards for the hidden and explicit numerical witnesses

Weakened terms do not depend on the new slot. Fill the new slot
with zero solely to prove the guard of such a term at the depth
of its actual graph. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GroundMatrix.Translation
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction
open Root (Num zero succ plus times extendAt val)
open RawEventualStage (numeralLaw)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open MatrixEval (Arg shift)
open SetArithmetic (Slots)
open GraphKit (depth depth_ex depth_and)
open VonNeumannArithmetic (ex andF)
open private LaverWA0.SetArithmetic.Slots.up from Q5Bounds.Theory.Arithmetic
variable {F : Ctx} {Γ : Assumptions F} {k d n : Nat} {B : SortContext sig}
variable {σ : Sub B F}

abbrev FormB (B : SortContext sig) := MatrixEval.Limited.Form B

def size (s : Slots B [] n) (p : FormB B) : Nat :=
  depth (SetArithmetic.formula S s p)

theorem Guarded.pushZero (h : Guarded Γ σ k d) : Guarded Γ (extendAt σ zero) k d := by
  refine ⟨h.room,h.length,h.law,?_⟩
  intro i
  cases i with
  | here =>
    obtain ⟨a⟩ := h.law
    have r := h.room
    have l := h.length
    exact (zeroGuard a).enlarge (by omega) (by omega)
  | there i => exact h.slots i

theorem Guarded.shifted (h : Guarded Γ σ k d)
    (s : Slots (N::B) [] n) (z : Fin n) (x : Arg B) :
    Deduction Γ (Guards.I (val σ x)) k (d + depth (SetArithmetic.graph S s z (shift x))) := by
  rw [← Root.val_shift σ zero x]
  exact h.pushZero.term s z (shift x)

def Protects (p : FormB (N::B)) : Prop :=
  ∀ {F : Ctx} {Γ : Assumptions F} {k d n : Nat} {σ : Sub B F},
    Guarded Γ σ k d → ∀ (s : Slots (N::B) [] n) (u : Num F),
      formulaRank (Root.plug (extendAt σ u) p) + 16 ≤ k →
      Deduction Γ (Root.plug (extendAt σ u) p) k d →
      Deduction Γ (Guards.I u) k (d + size s p + 16)

def equation (x y : Arg B) : FormB (N::B) :=
  .equal (MatrixEval.Limited.plus (shift x)
    (MatrixEval.Limited.succ MatrixEval.Limited.top)) (shift y)

theorem ltEquation (x y : Arg B) :
    RawEndpoint.lt x y = .existsE N (equation x y) := rfl

theorem equationDepth (s : Slots (N::B) [] n) (x y : Arg B) :
    depth (SetArithmetic.graph S s.up 0 (shift y)) ≤ size s (equation x y) := by
  rw [size,equation,SetArithmetic.formula]
  change _ ≤ depth (ex (andF _ _))
  rw [depth_ex,depth_and]
  omega

theorem ltDepth (s : Slots B [] n) (x y : Arg B) :
    size s.bind (equation x y) ≤ size s (RawEndpoint.lt x y) := by
  rw [ltEquation,size,size,SetArithmetic.formula]
  change _ ≤ depth (ex (andF _ _))
  rw [depth_ex,depth_and]
  omega

theorem guardDifference (x y : Arg B) : Protects (equation x y) := by
  intro F Γ k d n σ h s u _ hyp
  have r := h.room
  have l := h.length
  obtain ⟨law⟩ := h.law
  rw [equation,Root.plug_equal,Root.val_plus,Root.val_shift,Root.val_succ,
    Root.val_top,Root.val_shift] at hyp
  have small := (Guards.difference (val σ x) u (val σ y)).mp hyp
  have upper := h.shifted s.up 0 y
  have bound := equationDepth s x y
  apply (((Guards.down law u (val σ y)).mp upper).mp small).enlarge <;> omega

def testLt (t : Arg B) : FormB (N::B) := RawEndpoint.lt MatrixEval.Limited.top (shift t)

private theorem testAt (h : Guarded Γ σ k d) (s : Slots (N::B) [] n) (u : Num F)
    (t : Arg B) (hyp : Deduction Γ (Root.plug (extendAt σ u) (testLt t)) k (d+1)) :
    Deduction Γ (Guards.I u) k (d + size s (testLt t) + 4) := by
  have r := h.room
  have l := h.length
  obtain ⟨law⟩ := h.law
  rw [testLt,Root.plug_lt,Root.val_top,Root.val_shift] at hyp
  have upper := h.pushZero.shifted s.bind.up 0 (shift t)
  rw [Root.val_shift] at upper
  have bound := (equationDepth s.bind MatrixEval.Limited.top (shift t)).trans
    (ltDepth s MatrixEval.Limited.top (shift t))
  unfold testLt
  apply (((Guards.down law u (val σ t)).mp upper).mp hyp).enlarge <;> omega

theorem guardTest (t : Arg B) : Protects (testLt t) := by
  intro F Γ k d n σ h s u _ hyp
  exact (testAt h s u t (hyp.enlarge le_rfl (by omega))).enlarge le_rfl (by omega)

theorem guardPair (t : Arg B) (q : FormB (N::B)) : Protects ((testLt t).conj q) := by
  intro F Γ k d n σ h s u small hyp
  change formulaRank ((Root.plug (extendAt σ u) (testLt t)).conj (Root.plug (extendAt σ u) q)) + 16 ≤ k at small
  change Deduction Γ ((Root.plug (extendAt σ u) (testLt t)).conj (Root.plug (extendAt σ u) q)) k d at hyp
  have first := testAt h s u t (hyp.left.enlarge (by simp only [formulaRank] at small ⊢; omega) le_rfl)
  have bound : size s (testLt t) ≤ size s ((testLt t).conj q) := by
    rw [size,size,SetArithmetic.formula]
    change _ ≤ depth (andF _ _)
    rw [depth_and]
    omega
  exact first.enlarge le_rfl (by omega)

end Q5Bounds.Frontend.SetProof.GroundMatrix.Translation
end

/-! # Priced Boolean conversion from the implication-only set language -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GroundMatrix
open LaverWA0 YesMetaZFC.Logic FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction.ForcedFinish.Link (both)
open private CodeInduction.ForcedFinish.Link.Convert.get from Hub.CodeRootPairOrder
open Proof

variable {F : Ctx} {Γ : Assumptions F} {k d e : Nat} {a b p q : Form F}

structure Compare (Γ : Assumptions F) (a p : Form F) (k d : Nat) : Prop where
  left : formulaRank a + 32 ≤ k
  right : formulaRank p + 32 ≤ k
  read : Deduction Γ (a.imp p) k d
  write : Deduction Γ (p.imp a) k d

namespace Compare

theorem raise (u : Compare Γ a p k d) (h : d ≤ e) : Compare Γ a p k e :=
  ⟨u.left,u.right,u.read.enlarge le_rfl h,u.write.enlarge le_rfl h⟩

private theorem pair (f : Deduction Γ a k d) (g : Deduction Γ b k d)
    (r : formulaRank a + 12 ≤ k) (s : formulaRank b + 12 ≤ k) :
    Deduction Γ (both a b) k (d+4) := by
  have t : Deduction ((a.imp (b.imp .falsum)) :: Γ) (a.imp (b.imp .falsum)) 0 0 :=
    .hyp .here
  apply ((t.mp (f.weaken _)).mp (g.weaken _)).intro.enlarge
  · simp only [formulaRank,← Nat.add_max_add_right,Nat.max_le]; omega
  · omega

private theorem arrows (f : Deduction Γ (p.imp a) k d)
    (g : Deduction Γ (b.imp q) k d)
    (ra : formulaRank a + 16 ≤ k) (rb : formulaRank b + 16 ≤ k)
    (rp : formulaRank p + 16 ≤ k) (rq : formulaRank q + 16 ≤ k) :
    Deduction Γ ((a.imp b).imp (p.imp q)) k (d+7) := by
  obtain ⟨x,r,t⟩ := f
  obtain ⟨y,s,u⟩ := g
  refine ⟨.intro (.intro (((y.weaken _).weaken _).mp ((Proof.hyp (.there .here)).mp
    (((x.weaken _).weaken _).mp (.hyp .here))))),?_,?_⟩
  · simp only [rank,formulaRank,← Nat.add_max_add_right,Nat.max_le]; omega
  · simp only [height,← Nat.add_max_add_right,Nat.max_le]; omega

theorem arrow (u : Compare Γ a p k d) (v : Compare Γ b q k d)
    (ha : formulaRank (a.imp b) + 32 ≤ k) (hp : formulaRank (p.imp q) + 32 ≤ k) :
    Compare Γ (a.imp b) (p.imp q) k (d+7) := by
  refine ⟨ha,hp,?_,?_⟩
  simp only [formulaRank,← Nat.add_max_add_right,Nat.max_le] at ha hp
  · exact arrows u.write v.read (by omega) (by omega) (by omega) (by omega)
  · simp only [formulaRank,← Nat.add_max_add_right,Nat.max_le] at ha hp
    exact arrows u.read v.write (by omega) (by omega) (by omega) (by omega)

theorem negated (u : Compare Γ a p k d)
    (ha : formulaRank (a.imp .falsum) + 32 ≤ k) (hp : formulaRank p.neg + 32 ≤ k) :
    Compare Γ (a.imp .falsum) p.neg k (d+12) := by
  obtain ⟨f,r,h⟩ := u.read
  obtain ⟨g,s,t⟩ := u.write
  refine ⟨ha,hp,?_,?_⟩
  · refine ⟨.intro (.notI ((Proof.hyp (.there .here)).mp
      (((g.weaken _).weaken _).mp (.hyp .here)))),?_,?_⟩
    · simp only [formulaRank,← Nat.add_max_add_right,Nat.max_le] at ha hp
      simp only [notI,rank,formulaRank,← Nat.add_max_add_right,Nat.max_le]; omega
    · simp only [notI,height,← Nat.add_max_add_right,Nat.max_le]; omega
  · refine ⟨.intro (.intro (.contradiction
      (((f.weaken _).weaken _).mp (.hyp .here)) (.hyp (.there .here)))),?_,?_⟩
    · simp only [formulaRank,← Nat.add_max_add_right,Nat.max_le] at ha hp
      simp only [rank,rank_contradiction,formulaRank,← Nat.add_max_add_right,Nat.max_le]; omega
    · simp only [height,height_contradiction,← Nat.add_max_add_right,Nat.max_le]; omega

theorem paired (u : Compare Γ a p k d) (v : Compare Γ b q k d)
    (ha : formulaRank (both a b) + 32 ≤ k) (hp : formulaRank (p.conj q) + 32 ≤ k) :
    Compare Γ (both a b) (p.conj q) k (d+16) := by
  have r := u.left
  have s := v.left
  have l := u.right
  have m := v.right
  refine ⟨ha,hp,?_,?_⟩
  · have w : Deduction (both a b :: Γ) (both a b) k 0 :=
      (Deduction.hyp .here).enlarge (Nat.zero_le _) le_rfl
    obtain ⟨x,y⟩ := CodeInduction.ForcedFinish.Link.Convert.get (p:=a) (q:=b) (by omega) w
    apply (((u.read.weaken _).mp x).andI ((v.read.weaken _).mp y)).intro.enlarge
    · simp only [both,formulaRank,← Nat.add_max_add_right,Nat.max_le]; omega
    · omega
  · have w : Deduction (p.conj q :: Γ) (p.conj q) 0 0 := .hyp .here
    have x := ((u.write.weaken _).mp w.left).enlarge
      (show _ ≤ k by simp only [formulaRank,← Nat.add_max_add_right,Nat.max_le]; omega) le_rfl
    have y := ((v.write.weaken _).mp w.right).enlarge
      (show _ ≤ k by simp only [formulaRank,← Nat.add_max_add_right,Nat.max_le]; omega) le_rfl
    apply (pair x y (by omega) (by omega)).intro.enlarge
    · simp only [both,formulaRank,← Nat.add_max_add_right,Nat.max_le]; omega
    · omega

theorem either (u : Compare Γ a p k d) (v : Compare Γ b q k d)
    (ha : formulaRank ((a.imp .falsum).imp b) + 32 ≤ k)
    (hp : formulaRank (p.disj q) + 32 ≤ k) :
    Compare Γ ((a.imp .falsum).imp b) (p.disj q) k (d+16) := by
  have r := u.left
  have s := v.left
  have l := u.right
  have m := v.right
  refine ⟨ha,hp,?_,?_⟩
  · obtain ⟨f,t,h⟩ := u.read
    obtain ⟨g,w,z⟩ := v.read
    refine ⟨.intro (.byCases p (.orL (.hyp .here))
      (.orR (((g.weaken _).weaken _).mp ((Proof.hyp (.there .here)).mp
        (.intro (.contradiction ((((f.weaken _).weaken _).weaken _).mp (.hyp .here))
          (.hyp (.there .here)))))))),?_,?_⟩
    · simp only [byCases,orL,orR,rank,rank_contradiction,formulaRank,← Nat.add_max_add_right,Nat.max_le]; omega
    · simp only [byCases,orL,orR,height,height_contradiction,← Nat.add_max_add_right,Nat.max_le]; omega
  · obtain ⟨f,t,h⟩ := u.write
    obtain ⟨g,w,z⟩ := v.write
    refine ⟨.intro (.intro (.orE (.hyp (.there .here))
      (.falseE ((Proof.hyp (.there .here)).mp
        ((((f.weaken _).weaken _).weaken _).mp (.hyp .here))))
      ((((g.weaken _).weaken _).weaken _).mp (.hyp .here)))),?_,?_⟩
    · simp only [orE,falseE,rank,formulaRank,← Nat.add_max_add_right,Nat.max_le]; omega
    · simp only [orE,falseE,height,← Nat.add_max_add_right,Nat.max_le]; omega

theorem biconditional (u : Compare Γ a p k d) (v : Compare Γ b q k d)
    (ha : formulaRank (both (a.imp b) (b.imp a)) + 32 ≤ k)
    (hp : formulaRank (p.iff q) + 32 ≤ k) :
    Compare Γ (both (a.imp b) (b.imp a)) (p.iff q) k (d+32) := by
  have r := u.left
  have s := v.left
  have l := u.right
  have m := v.right
  have i := u.arrow v (by simp only [both,formulaRank,← Nat.add_max_add_right,Nat.max_le] at ha ⊢; omega)
    (by simp only [formulaRank,← Nat.add_max_add_right,Nat.max_le] at hp ⊢; omega)
  have j := v.arrow u (by simp only [both,formulaRank,← Nat.add_max_add_right,Nat.max_le] at ha ⊢; omega)
    (by simp only [formulaRank,← Nat.add_max_add_right,Nat.max_le] at hp ⊢; omega)
  have e := i.paired j ha (by simp only [formulaRank,← Nat.add_max_add_right,Nat.max_le] at hp ⊢; omega)
  refine ⟨ha,hp,?_,?_⟩
  · obtain ⟨f,t,h⟩ := e.read
    let z := (f.weaken (both (a.imp b) (b.imp a))).mp (Proof.hyp .here)
    refine ⟨.intro (Proof.iffI z.left z.right),?_,?_⟩
    · simp only [z,both,rank,rank_iffI,rank_left,rank_right,formulaRank,← Nat.add_max_add_right,Nat.max_le] at t ⊢; omega
    · simp only [z,height,height_iffI,height_left,height_right,← Nat.add_max_add_right,Nat.max_le]; omega
  · obtain ⟨f,t,h⟩ := e.write
    let z : Proof (p.iff q :: Γ) (p.iff q) := .hyp .here
    refine ⟨.intro ((f.weaken _).mp (Proof.andI z.forward z.backward)),?_,?_⟩
    · simp only [z,both,rank,rank_andI,rank_forward,rank_backward,formulaRank,← Nat.add_max_add_right,Nat.max_le] at t ⊢; omega
    · simp only [z,height,height_andI,height_forward,height_backward,← Nat.add_max_add_right,Nat.max_le]; omega

theorem top (h : 48 ≤ k) :
    Compare Γ (.imp .falsum .falsum) .truth k 3 := by
  refine ⟨by simp only [formulaRank]; omega,by simp only [formulaRank]; omega,?_,?_⟩
  · refine ⟨.intro .trivial,?_,by simp only [Proof.trivial,height]; omega⟩
    simp only [Proof.trivial,rank,formulaRank,← Nat.add_max_add_right,Nat.max_le]; omega
  · refine ⟨.intro (.intro (.hyp .here)),?_,by simp only [height]; omega⟩
    simp only [rank,formulaRank,← Nat.add_max_add_right,Nat.max_le]; omega

theorem bot (h : 48 ≤ k) :
    Compare Γ .falsum .falsum k 1 := by
  have p : Deduction Γ (.imp .falsum .falsum) k 1 := by
    refine ⟨.intro (.hyp .here),?_,le_rfl⟩
    simp only [rank,formulaRank,← Nat.add_max_add_right,Nat.max_le]; omega
  exact ⟨by simp only [formulaRank]; omega,by simp only [formulaRank]; omega,p,p⟩

end Compare
end Q5Bounds.Frontend.SetProof.GroundMatrix
end

/-! # Price for reading bounded arithmetic in any extension of the input

The hypotheses of Core are the common-value equality case and two
domain changes for binders. Both changes have an explicit proof
that the relevant numerical witnesses carry their guards. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GroundMatrix.Translation
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing.Realize.Critical
open RawEventualStage (numeralLaw)
open RawAccessibleNames (guard)
open RawEventualHeredity (nameEquality)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open MatrixEval (Arg shift)
open SetArithmetic (Slots three)
open GraphKit (depth depth_ex depth_and)
open VonNeumannArithmetic (ex andF)
open private LaverWA0.SetArithmetic.noSlots from Q5Bounds.Theory.Arithmetic
open private Numeric.shift from Hub.CodeChild

variable {F : Ctx} {Γ : Assumptions F} {k d n : Nat} {B : SortContext sig}
variable {s : Slots B [] n} {w : Fin n → Raw F} {σ : Sub B F}

abbrev budget : Nat := 2^253

inductive Extension : {F : Ctx} → Assumptions F → Nat → Prop where
  | initial : Extension start budget
  | lift {F : Ctx} {Γ : Assumptions F} {d : Nat} (h : Extension (F:=F) Γ d) (i : Kind) : Extension (liftHyps i Γ) (d+1)
  | weaken {F : Ctx} {Γ : Assumptions F} {d : Nat} (h : Extension (F:=F) Γ d) (p : Form F) : Extension (p :: Γ) (d+1)
  | raise {F : Ctx} {Γ : Assumptions F} {d e : Nat} (h : Extension (F:=F) Γ d) (u : d ≤ e) : Extension Γ e

theorem Extension.length (h : Extension Γ d) : Γ.length + 1024 ≤ d := by
  induction h with
  | initial => decide +kernel
  | lift _ _ ih => simp only [liftHyps,List.length_map]; omega
  | weaken _ _ ih => rw [List.length_cons]; omega
  | raise _ _ ih => omega

theorem Extension.equality (h : Extension Γ d) : Equality.Laws Γ budget d := by
  induction h with
  | initial => exact Equality.startLaws.enlarge (by decide) (by decide)
  | lift _ i ih => exact ih.lift i
  | weaken _ p ih => exact ih.weaken p
  | raise _ u ih => exact ih.enlarge le_rfl u

theorem Extension.law (h : Extension Γ d) : Nonempty (Ref Γ (numeralLaw F)) := by
  induction h with
  | initial => exact ⟨Link.Accept.law⟩
  | lift _ i ih => exact ⟨Numeric.shift i (Classical.choice ih)⟩
  | weaken _ _ ih => exact ⟨.there (Classical.choice ih)⟩
  | raise _ _ ih => exact ih

structure Match (Γ : Assumptions F) (s : Slots B [] n) (w : Fin n → Raw F)
    (σ : Sub B F) (d : Nat) : Prop where
  context : Extension Γ d
  hereditary : ∀ i, Deduction Γ (guard (w (s.bound i))) budget d
  numerical : ∀ i, Deduction Γ (Guards.I (atVar σ i)) budget d
  equal : ∀ i, Deduction Γ (nameEquality (w (s.bound i)) (nu (atVar σ i))) budget d

theorem Match.guards (h : Match Γ s w σ d) : Guarded Γ σ budget d :=
  ⟨by decide,h.context.length,h.context.law,h.numerical⟩

def cost (p : FormB B) : Nat := formulaRank (NumericalEndpoint.translate p)

def charge (s : Slots B [] n) (p : FormB B) : Nat :=
  16 * size s p + 65536 * (1 + cost p)

def Small (s : Slots B [] n) (p : FormB B) : Prop :=
  1024 + 4 * size s p + cost p ≤ budget

def Agreement (p : FormB B) : Prop :=
  ∀ {F : Ctx} {Γ : Assumptions F} {d n : Nat} {s : Slots B [] n}
    {w : Fin n → Raw F} {σ : Sub B F},
    Match Γ s w σ d → Small s p →
    Compare Γ (raw s w p) (numeric σ p) budget (d + charge s p)

variable {p q r : FormB B}

theorem Small.left (h : Small s p) (w : Fin n → Raw F) :
    formulaRank (raw s w p) + 32 ≤ budget := by
  have a : formulaRank (raw s w p) ≤ 18 + 4 * size s p := Line.read_rank _ _
  unfold Small at h
  omega

theorem Small.right (h : Small s p) (σ : Sub B F) :
    formulaRank (numeric σ p) + 32 ≤ budget := by
  have a : formulaRank (numeric σ p) = cost p := CodeReadout.rank_plug _ _
  unfold Small at h
  omega

private theorem descend {j : Nat} (a : Agreement p) (m : Match Γ s w σ d) (h : Small s q)
    (e : size s p + j ≤ size s q) (r : cost p ≤ cost q) :
    Compare Γ (raw s w p) (numeric σ p) budget (d + charge s q - 16*j) := by
  unfold Small at h
  exact (a m (by unfold Small; omega)).raise (by unfold charge; omega)

private theorem reserve (j : Nat) (small : j ≤ 2) (s : Slots B [] n) (q : FormB B) (d : Nat) :
    (d + charge s q - 16*j) + 16*j ≤ d + charge s q := by
  unfold charge
  omega

theorem Agreement.neg (a : Agreement p) : Agreement p.neg := by
  intro F Γ d n s w σ m h
  have u := descend (j:=1) a m h (by simp only [size,SetArithmetic.formula]; change _ ≤ depth (.imp _ .bot); rw [depth]; omega)
    (by simp only [cost,NumericalEndpoint.translate,formulaRank]; omega)
  exact (u.negated (h.left w) (h.right σ)).raise (by have := reserve 1 (by decide) s p.neg d; omega)

theorem Agreement.conj (a : Agreement p) (b : Agreement q) : Agreement (p.conj q) := by
  intro F Γ d n s w σ m h
  have step : size s p + 1 ≤ size s (p.conj q) ∧ size s q + 1 ≤ size s (p.conj q) := by
    unfold size
    rw [SetArithmetic.formula]
    constructor <;> (change _ ≤ depth (andF _ _); rw [depth_and]; omega)
  have rank : cost p ≤ cost (p.conj q) ∧ cost q ≤ cost (p.conj q) := by
    simp only [cost,NumericalEndpoint.translate,formulaRank]; omega
  have u := descend a m h step.1 rank.1
  have v := descend b m h step.2 rank.2
  exact (u.paired v (h.left w) (h.right σ)).raise (by have := reserve 1 (by decide) s (p.conj q) d; omega)

theorem Agreement.disj (a : Agreement p) (b : Agreement q) : Agreement (p.disj q) := by
  intro F Γ d n s w σ m h
  have step : size s p + 1 ≤ size s (p.disj q) ∧ size s q + 1 ≤ size s (p.disj q) := by
    unfold size
    rw [SetArithmetic.formula]
    constructor <;> (change _ ≤ depth (.imp (.imp _ .bot) _); rw [depth,depth]; omega)
  have rank : cost p ≤ cost (p.disj q) ∧ cost q ≤ cost (p.disj q) := by
    simp only [cost,NumericalEndpoint.translate,formulaRank]; omega
  have u := descend a m h step.1 rank.1
  have v := descend b m h step.2 rank.2
  exact (u.either v (h.left w) (h.right σ)).raise (by have := reserve 1 (by decide) s (p.disj q) d; omega)

theorem Agreement.imp (a : Agreement p) (b : Agreement q) : Agreement (p.imp q) := by
  intro F Γ d n s w σ m h
  have step : size s p + 1 ≤ size s (p.imp q) ∧ size s q + 1 ≤ size s (p.imp q) := by
    unfold size
    rw [SetArithmetic.formula]
    constructor <;> (rw [depth]; omega)
  have rank : cost p ≤ cost (p.imp q) ∧ cost q ≤ cost (p.imp q) := by
    simp only [cost,NumericalEndpoint.translate,formulaRank]; omega
  have u := descend a m h step.1 rank.1
  have v := descend b m h step.2 rank.2
  exact (u.arrow v (h.left w) (h.right σ)).raise (by have := reserve 1 (by decide) s (p.imp q) d; omega)

theorem Agreement.iff (a : Agreement p) (b : Agreement q) : Agreement (p.iff q) := by
  intro F Γ d n s w σ m h
  have step : size s p + 2 ≤ size s (p.iff q) ∧ size s q + 2 ≤ size s (p.iff q) := by
    unfold size
    rw [SetArithmetic.formula]
    constructor <;> (change _ ≤ depth (andF (.imp _ _) (.imp _ _)); rw [depth_and,depth,depth]; omega)
  have rank : cost p ≤ cost (p.iff q) ∧ cost q ≤ cost (p.iff q) := by
    simp only [cost,NumericalEndpoint.translate,formulaRank]; omega
  have u := descend a m h step.1 rank.1
  have v := descend b m h step.2 rank.2
  exact (u.biconditional v (h.left w) (h.right σ)).raise (by have := reserve 2 (by decide) s (p.iff q) d; omega)

structure Core : Prop where
  equality : ∀ {B : SortContext sig} (x y : Arg B), Agreement (.equal x y)
  someNumber : ∀ {B : SortContext sig} {p : FormB (N::B)},
    Protects p → Agreement p → Agreement (.existsE N p)
  everyNumber : ∀ {B : SortContext sig} {p q : FormB (N::B)},
    Protects p → Agreement p → Agreement q → Agreement (.forallE N (p.imp q))

theorem Core.less (h : Core) (x y : Arg B) : Agreement (RawEndpoint.lt x y) :=
  h.someNumber (guardDifference x y) (h.equality _ _)

theorem Core.bounded (h : Core) (b : RawEndpoint.Bounded p) : Agreement p := by
  induction b with
  | top =>
    intro F Γ d n s w σ m h
    exact (Compare.top (k:=budget) (by decide)).raise (by unfold charge; omega)
  | bot =>
    intro F Γ d n s w σ m h
    exact (Compare.bot (k:=budget) (by decide)).raise (by unfold charge; omega)
  | eq x y => exact h.equality x y
  | less x y => exact h.less x y
  | neg _ a => exact a.neg
  | and _ _ a b => exact a.conj b
  | or _ _ a b => exact a.disj b
  | imp _ _ a b => exact a.imp b
  | iff _ _ a b => exact a.iff b
  | exLt t _ a =>
    exact h.someNumber (guardPair t _) (Agreement.conj (h.less MatrixEval.Limited.top (shift t)) a)
  | allLt t _ a =>
    exact h.everyNumber (guardTest t) (h.less MatrixEval.Limited.top (shift t)) a

private theorem extensionAt (B : Ctx) :
    Extension (Telescope.extend start B) (budget + B.length) := by
  induction B with
  | nil => exact .initial
  | cons i _ h => exact h.lift i

private theorem withPrefix (h : Extension Γ d) (extra : Assumptions F) :
    Extension (extra ++ Γ) (d + extra.length) := by
  induction extra with
  | nil => exact h
  | cons a _ ih => exact ih.weaken a

private abbrev slots := LaverWA0.SetArithmetic.noSlots.bind.bind.bind

private def env (l n z : Variable F Kind.num) :
    Sub [N,N,N] F := CodeReadout.args (number l) (number n) (number z)

private theorem init {x y : Raw F} {l n z : Variable F Kind.num}
    (h : Extension Γ (budget+32)) (a : Slot Γ x l) (b : Slot Γ y n)
    (c : Deduction Γ (guard (name z)) 0 0) :
    Match Γ slots (three x y (name z)) (env l n z) (budget+64) := by
  have r : 32 ≤ budget := by decide
  have d : 3 ≤ budget + 32 := by decide
  have e : 3 ≤ budget + 64 := by decide
  have lo : budget + 32 + 2 ≤ budget + 64 := by decide
  refine ⟨h.raise (by decide),?_,?_,?_⟩
  · intro i
    cases i with
    | here => exact a.raw.enlarge r e
    | there i =>
      cases i with
      | here => exact b.raw.enlarge r e
      | there i =>
        cases i with
        | here => exact c.enlarge (Nat.zero_le _) (Nat.zero_le _)
        | there i => cases i
  · intro i
    cases i with
    | here => exact a.numeric.enlarge r e
    | there i =>
      cases i with
      | here => exact b.numeric.enlarge r e
      | there i =>
        cases i with
        | here => exact c.enlarge (Nat.zero_le _) (Nat.zero_le _)
        | there i => cases i
  · intro i
    cases i with
    | here => exact (h.equality.matched d a).enlarge le_rfl lo
    | there i =>
      cases i with
      | here => exact (h.equality.matched d b).enlarge le_rfl lo
      | there i =>
        cases i with
        | here => exact (h.equality.matched d (.direct c)).enlarge le_rfl lo
        | there i => cases i

private abbrev compiled (p : MatrixEval.P) : FormB [N,N,N] :=
  MatrixEval.Limited.compile MatrixEval.Limited.top MatrixEval.registers p

private theorem valid (p : MatrixEval.P) (a : Line.ScreenDepth.cost p ≤ 2^240)
    (b : Uniform.testDepth p ≤ 42) :
    Small slots (compiled p) ∧
    budget + 64 + charge slots (compiled p) + 1 ≤ 2^254-10 := by
  have t := Line.ScreenDepth.search_depth p
  rw [Line.searchF,depth_ex,depth_and,depth_ex,depth_and] at t
  have m : size slots (compiled p) ≤ 1020 + 400 * Line.ScreenDepth.cost p := by
    unfold size compiled slots S
    omega
  have r : cost (compiled p) ≤ 42 := (Uniform.table_rank p).trans b
  unfold Small charge budget
  omega

theorem Core.rule (h : Core) : Rule := by
  intro B extra small short p a b x y l n z Δ rawL rawN input matrix
  have t : Extension Δ (budget + 32) :=
    (withPrefix (extensionAt B) extra).raise (by omega)
  have m := init t rawL rawN input
  obtain ⟨j,w⟩ := valid p a b
  have u := h.bounded (MatrixEval.Limited.bounded p MatrixEval.Limited.top MatrixEval.registers) m j
  exact (u.read.mp matrix).enlarge (show max 0 budget ≤ 2^254 by decide) (by rw [Nat.zero_max]; exact w)

end Q5Bounds.Frontend.SetProof.GroundMatrix.Translation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeGroundConversion
