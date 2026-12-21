import Hub.CodeNumeralSetBase
import Hub.CodeLinkUnary
import Hub.CodeNumeralMoveQuot

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeNumeralSuccBase
section



/-! # Literal members of the owner of the guarded numerals -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Positive.NumeralSet
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction
open Line.Ground (old)
open RawAccessibleNames (guard)
open RawMemberRepresentative (quotientMember)
open RawEventualHeredity (nameEquality)
open RawEventualStage (numeralLaw)
open SetArithmetic (two)
open Proof
variable {F G : Ctx} {Γ : Assumptions F}

private theorem memberVar (i : Variable F Kind.num) (w : Variable F Kind.raw)
    (m : Deduction Γ (members (.fvar w)) 0 2)
    (g : Deduction Γ (guard (name i)) 0 0) :
    Deduction Γ (member (name i) (.fvar w)) 128 20 := by
  let p := (guard (name (F:=.num :: F) .here)).conj
    (Formula.equal (name (.there i)) (name .here))
  have e : Deduction Γ (.equal (name i) (name i)) 0 0 := ⟨.eqRefl _,le_rfl,le_rfl⟩
  have v : Deduction Γ (p.existsFreeTop Kind.num) 64 6 := by
    have t := g.andI e
    apply (Deduction.exIBound p.abstractFreeTop (number i) t).enlarge
    · simp only [p,formulaRank_abstract,formulaRank,rank_guard]
      decide
    · decide
  have law : Deduction Γ ((member (name i) (.fvar w)).iff (p.existsFreeTop Kind.num)) 64 3 := by
    unfold members at m
    apply (m.allE (name i)).enlarge
    · simp only [member,literal,formulaRank,formulaRank_ex,rank_guard]
      decide
    · exact le_rfl
  apply (law.backward.mp v).enlarge
  · simp only [member,p,formulaRank,formulaRank_ex,rank_guard]
    decide
  · decide

/-- A guarded numeral is one of the owner's literal members. -/
theorem memberOfName (n : Root.Num F) (w : Variable F Kind.raw)
    (m : Ref Γ (members (.fvar w))) (g : Deduction Γ (guard (nu n)) 512 512) :
    Deduction Γ (member (nu n) (.fvar w)) 1024 520 := by
  let p := guard (name (F:=.num :: F) .here)
  have h := (Deduction.hyp m).lift .num
  rw [show (members (.fvar w)).weakenFree Kind.num = members (.fvar (.there w))
    from renameMembers (VariableRenaming.weaken Kind.num) w] at h
  have t : Deduction (p :: liftHyps .num Γ) (member (name .here) (.fvar (.there w))) 128 20 :=
    memberVar .here (.there w) (h.weaken p) (.hyp .here)
  have b := t.intro.allI.allE n
  have eq : p.instantiateFreeTop n = guard (nu n) :=
    subst_guard _ (VariableSubstitution.instantiateFreeTop n)
  change Deduction Γ ((p.instantiateFreeTop n).imp (member (nu n) (.fvar w))) _ _ at b
  rw [eq] at b
  apply (b.mp g).enlarge
  · simp only [p,member,formulaRank,rank_guard]
    decide
  · decide

end Q5Bounds.Frontend.SetProof.Positive.NumeralSet
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeNumeralSuccBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeNumeralZero
section



/-! # The literal owner of the guarded numerals contains the empty ordinal -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Positive.NumeralSet
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction CodeInduction.ForcedFinish
open RawAccessibleNames (guard)
open RawMemberRepresentative (quotientMember)
open RawEventualHeredity (nameEquality)
open Proof
open Source.Forcing.Realize.Critical
variable {F : Ctx} {Γ : Assumptions F} {k d : Nat}

open private Numeric.shift from Hub.CodeChild
open private LaverWA0.VonNeumannArithmetic.inductiveSet from Q5Bounds.Theory.VonNeumannArithmetic
open VonNeumannArithmetic (andF ex empty)
open Line (read)
open RawEventualStage (numeralLaw)

def zeroPart : HF.Formula 1 := ex (andF (empty 0) (.mem 0 1))

private theorem first {w : Raw F}
    (u : Deduction Γ (guard (nu Root.zero)) 512 512)
    (e : Deduction Γ (read (empty 0) (fun _ : Fin 1 => nu Root.zero)) 8192 8192)
    (t : Deduction Γ (quotientMember (nu Root.zero) w) 16000 16020) :
    Deduction Γ (read zeroPart (fun _ => w)) 32768 32768 := by
  let ρ : Fin 2 → Raw F := Fin.cases (nu Root.zero) (fun _ : Fin 1 => w)
  have a : Deduction Γ (read (empty 0) ρ) 32768 8192 := by
    rw [show VonNeumannArithmetic.empty (0 : Fin 2) = SetArithmetic.rename (fun _ => 0) (VonNeumannArithmetic.empty (0 : Fin 1)) from rfl,
      Line.read_rename]
    exact e.enlarge (by decide) le_rfl
  have b : Deduction Γ (read (.mem 0 1) ρ) 32768 16020 := by
    rw [Line.read_ambient]
    exact t.enlarge (by decide) le_rfl
  have paired := Line.CheckChild.pairI (by decide +kernel) a b
  have h := Line.CheckChild.exI (p:=andF (empty 0) (.mem 0 1))
    (ρ:=fun _ : Fin 1 => w) (x:=nu Root.zero) (by decide +kernel)
    (u.enlarge (show 512 ≤ 32768 by decide) le_rfl) paired
  exact h.enlarge le_rfl (by decide)

theorem zero : Deduction branch (read zeroPart (fun _ => top)) 32768 32768 := by
  have l : Ref branch (numeralLaw _) := .there (Numeric.shift .raw Link.Accept.law)
  have g : Deduction branch (guard (nu Root.zero)) 512 512 :=
    (Calibrate.guard_zero l).enlarge (by decide) (by decide)
  have p := ((Quot.Compose.liftPairs .raw pairsStart).weaken (members top)).enlarge
    le_rfl (by decide : 126 + 1 + 1 ≤ 148)
  have b := memberOfName Root.zero .here (Γ:=branch) .here g
  exact first g (Link.Accept.emptyNumeral l (by decide)) (quotient p (by decide) (by decide) b)

theorem closeInduction
    (s : Deduction branch (Link.Accept.Natural.closed top) (2^250) (2^250)) :
    Deduction branch (Positive.closed top) (2^252) (2^252) := by
  have step : Deduction branch (read Link.Accept.Natural.closedF (fun _ => top))
      (2^250) (2^250) := by
    rw [Line.read_ambient]
    exact s
  have together := Line.CheckChild.pairI (by decide +kernel)
    (zero.enlarge (by decide : 32768 ≤ 2^250) le_rfl) step
  exact together.enlarge (by decide) (by decide)

end Q5Bounds.Frontend.SetProof.Positive.NumeralSet
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeNumeralZero

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeNumeralSuccOffer
section



/-! # Supplying a guarded successor to the closure formula -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Positive.NumeralSet
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction
open Line.Ground (old)
open RawAccessibleNames (guard)
open RawMemberRepresentative (quotientMember)
open RawEventualHeredity (nameEquality)
open RawEventualStage (numeralLaw)
open SetArithmetic (two)
open Proof
variable {F G : Ctx} {Γ : Assumptions F}

open ForcedFinish.Link.Accept
open Line (read)
open VonNeumannArithmetic (ex andF)
open private Line.Ground.readAll from Hub.CodeForcedFinish
open private Line.read_imp from Hub.ClassCost

def successorWitnessF : HF.Formula 2 :=
  ex (andF (VonNeumannArithmetic.successor 1 0) (.mem 0 2))

def successorWitness (x w : Raw F) := read successorWitnessF (two x w)

theorem successorWitnessRank (x w : Raw F) : formulaRank (successorWitness x w) ≤ 1024 :=
  (Line.read_rank successorWitnessF _).trans (by decide +kernel)

theorem shiftWitness (x w : Variable F Kind.raw) :
    (successorWitness (.fvar x) (.fvar w)).weakenFree Kind.num =
      successorWitness (.fvar (.there x)) (.fvar (.there w)) := by
  rw [successorWitness,successorWitness,Line.read_ambient,Line.read_ambient,Natural.shift]
  exact congrArg (GraphKit.ambient successorWitnessF) (funext <| Fin.cases rfl
    (Fin.cases rfl (fun i => i.elim0)))

theorem provide {x w y : Raw F}
    (g : Deduction Γ (guard y) 512 512)
    (s : Deduction Γ (read (VonNeumannArithmetic.successor 0 1) (two x y)) (2^220) (2^220))
    (m : Deduction Γ (quotientMember y w) 16000 16020) :
    Deduction Γ (successorWitness x w) (2^221) (2^221) := by
  let ρ : Fin 3 → Raw F := Fin.cases y (two x w)
  have a : Deduction Γ (read (VonNeumannArithmetic.successor 1 0) ρ) (2^220) (2^220) := by
    rw [show VonNeumannArithmetic.successor (1 : Fin 3) 0 =
      SetArithmetic.rename (two 1 0) (VonNeumannArithmetic.successor 0 1) from rfl,
      Line.read_rename,SetArithmetic.two_map]
    exact s
  have b : Deduction Γ (read (.mem 0 2) ρ) (2^220) (2^220) := by
    rw [Line.read_ambient]
    exact m.enlarge (by decide) (by decide)
  have r := Line.CheckChild.pairI (by decide +kernel) a b
  have t := Line.CheckChild.exI (ρ:=two x w) (x:=y)
    (p:=andF (VonNeumannArithmetic.successor 1 0) (.mem 0 2)) (by decide +kernel)
    (g.enlarge (show 512 ≤ 2^220 by decide) le_rfl) r
  exact t.enlarge (by decide) (by decide)

def premise (Γ : Assumptions F) (w : Raw F) :=
  quotientMember top (old w) :: guard top :: liftHyps .raw Γ

theorem finish (w : Raw F)
    (h : Deduction (premise Γ w) (successorWitness top (old w)) (2^240) (2^240)) :
    Deduction Γ (Natural.closed w) (2^250) (2^250) := by
  have form : Natural.closed w =
      (((guard top).imp ((quotientMember top (old w)).imp
        (successorWitness top (old w)))).forallFreeTop Kind.raw) := by
    rw [Natural.closed,← Line.read_ambient,Natural.closedF,Line.Ground.readAll,Line.read_imp]
    apply congrArg (Formula.forallFreeTop (σ:=language) Kind.raw)
    apply congrArg (Formula.imp (guard top))
    refine congrArg₂ Formula.imp ?_ ?_
    · rw [Line.read_ambient]
      rfl
    · exact congrArg (read successorWitnessF) (funext <| Fin.cases rfl
        (Fin.cases rfl (fun i => i.elim0)))
  rw [form]
  unfold premise at h
  apply h.intro.intro.allI.enlarge
  · have a := Rep.qrank top (old w)
    have b := successorWitnessRank top (old w)
    simp only [formulaRank,rank_guard]
    omega
  · decide

end Q5Bounds.Frontend.SetProof.Positive.NumeralSet
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeNumeralSuccOffer

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeNumeralSuccRep
section




/-! # Opening a guarded representative of an arbitrary quotient member -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Positive.NumeralSet
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction
open Line.Ground (old)
open RawAccessibleNames (guard)
open RawMemberRepresentative (quotientMember)
open RawEventualHeredity (nameEquality)
open RawEventualStage (numeralLaw)
open SetArithmetic (two)
open Proof
variable {F G : Ctx} {Γ : Assumptions F}

open ForcedFinish.Link.Accept
open private Numeric.shift from Hub.CodeChild
open private Positive.shiftNames from Hub.CodeCheckChild
open private Positive.tokenRank from Hub.CodePositiveNames

abbrev Owner := Kind.raw :: ForcedFinish.base
abbrev Argument := Kind.raw :: Owner
abbrev StepScope := Kind.num :: Argument
abbrev w : Variable Argument Kind.raw := .there .here
abbrev arg : Variable Argument Kind.raw := .here

def localStep := premise branch top
def openToken := token arg :: liftHyps .num localStep
def withGuard := guard (name (F:=StepScope) .here) :: openToken

private theorem represented : Deduction localStep (represents arg) 1024 550 := by
  let m := quotientMember top (.fvar w)
  have n := names.lift .raw
  rw [show (namesOnly (top : Raw Owner)).weakenFree Kind.raw = namesOnly (.fvar w)
    from Positive.shiftNames .here] at n
  have k : Deduction localStep (namesOnly (.fvar w)) 100 15 :=
    (n.weaken (guard top)).weaken m
  apply (k.cut (memberRep arg (.fvar w) .here (.there .here))).enlarge
  · have rn := namesRank (.fvar w)
    have rr := repRank arg
    rw [formulaRank]
    omega
  · decide

private theorem evidence : Deduction openToken (token arg) 0 0 := .hyp .here

theorem previous : Deduction withGuard
    (nameEquality (.fvar (.there arg)) (name .here)) 1024 16 := by
  have h := evidence
  unfold token at h
  apply (h.right.weaken (guard (name .here))).enlarge
  · have r := Rep.erank (.fvar (.there arg)) (name (F:=StepScope) .here)
    simp only [formulaRank,rank_guard]; omega
  · decide

def priorGuard : Ref withGuard (guard (.fvar (.there arg))) :=
  .there (.there (Numeric.shift .num (.there .here)))

def arithmetic : Ref withGuard (numeralLaw StepScope) := by
  let N : Ref branch (numeralLaw _) := .there (Numeric.shift .raw ForcedFinish.Link.Accept.law)
  let B : Ref localStep (numeralLaw _) := .there (.there (Numeric.shift .raw N))
  exact .there (.there (Numeric.shift .num B))

def retained : Ref withGuard (members (.fvar (.there w))) := by
  let a : Ref branch (members top) := .here
  have p : Ref localStep (members (.fvar w)) := by
    have v := Numeric.shift .raw a
    rw [show (members (top : Raw Owner)).weakenFree Kind.raw = members (.fvar w)
      from renameMembers (VariableRenaming.weaken Kind.raw) .here] at v
    exact .there (.there v)
  have v := Numeric.shift .num p
  rw [show (members (.fvar w)).weakenFree Kind.num = members (.fvar (.there w))
    from renameMembers (VariableRenaming.weaken Kind.num) w] at v
  exact .there (.there v)

theorem nextGuard : Deduction withGuard (guard (nu (Root.succ (number .here)))) 512 512 :=
  (Calibrate.guard_succ .here arithmetic .here).enlarge (by decide) (by decide)

theorem nextLiteral :
    Deduction withGuard (member (nu (Root.succ (number .here))) (.fvar (.there w))) 1024 520 :=
  memberOfName _ _ retained nextGuard

theorem nextShape : Deduction withGuard
    (Line.read (VonNeumannArithmetic.successor 0 1)
      (two (name .here) (nu (Root.succ (number .here))))) 8192 8192 :=
  successorNumeral .here arithmetic (by decide)

theorem viaRepresentative (h : Deduction withGuard
    (successorWitness (.fvar (.there arg)) (.fvar (.there w))) (2^221) (2^221)) :
    Deduction branch (Natural.closed top) (2^250) (2^250) := by
  have a := evidence
  unfold token at a
  have k : Deduction openToken
      ((successorWitness (.fvar arg) (.fvar w)).weakenFree Kind.num) (2^222) (2^222) := by
    rw [shiftWitness]
    apply (a.left.cut h).enlarge
    · have r := Rep.erank (.fvar (.there arg)) (name (F:=StepScope) .here)
      have z := successorWitnessRank (.fvar (.there arg) : Raw StepScope) (.fvar (.there w))
      simp only [formulaRank,rank_guard]
      omega
    · decide
  apply finish
  have d := Deduction.exE (b:=token arg) (q:=successorWitness (.fvar arg) (.fvar w)) represented k
  apply d.enlarge
  · have t := Positive.tokenRank arg
    have v := successorWitnessRank (.fvar arg) (.fvar w)
    omega
  · decide

end Q5Bounds.Frontend.SetProof.Positive.NumeralSet
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeNumeralSuccRep
