import Hub.CodePositiveNames
import Hub.CodeRootPairOrder

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodePositive
section


/-! # The local arithmetic conversion sufficient for positive calibration -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Positive
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction CodeInduction.ForcedFinish
open Line (read)

abbrev rawScope : Ctx := .raw :: .raw :: Env
abbrev output : Variable rawScope Kind.raw := .there .here
abbrev limit : Variable rawScope Kind.raw := .here

/-- The outer witness is the output. The inner one is the search limit.
Each fresh numerical variable comes with a guard and an equality to
the corresponding raw witness in the hereditary quotient. -/
def matched := pair opened output limit

structure Conversion : Prop where
  out : Deduction opened (represents output) (2^256) (2^255)
  bound : Deduction opened (represents limit) (2^256) (2^255)
  matrix : Deduction matched (ReturnCheck.test request) (2^256) (2^255)

/-- A deduction of the exact arithmetic readout in the return context.
Neither the raw nor the numerical binders retain an answer hypothesis. -/
theorem Conversion.positive (c : Conversion) :
    Deduction (read (Line.searchF MatrixEval.check) (fun _ => name z) :: returned Link.kept)
      (ReturnCheck.guarded z) (2^256) (2^256-2) :=
  (discharge (assemble request output limit (by decide) (by decide)
    c.out c.bound c.matrix)).enlarge le_rfl (by decide)

end Q5Bounds.Frontend.SetProof.Positive
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodePositive

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodePositiveSlots
section



/-! # The three slots of the positive arithmetic matrix after matching -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Positive
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open CodeInduction CodeInduction.ForcedFinish
open Source (Deduction)
open Line (read)
open SetArithmetic (three)
open RawAccessibleNames (guard)
open RawEventualHeredity (nameEquality)
open Source.Forcing.Realize.Critical.Local (substAmbient)
open private Line.Gen.wk from Hub.CodeForcedFinish
open private Numeric.shift from Hub.CodeChild
open private tokenRank shiftToken from Hub.CodePositiveNames

abbrev scope : Ctx := .num :: .num :: rawScope
abbrev rawLimit : Raw scope := .fvar (.there (.there limit))
abbrev rawOutput : Raw scope := .fvar (.there (.there output))
abbrev original : Variable scope Kind.num := .there (.there request)

private theorem shiftThree {F : Ctx} (p : HF.Formula 3) (x y z : Raw F) :
    (read p (three x y z)).weakenFree Kind.num =
      read p (three (x.weakenFree Kind.num) (y.weakenFree Kind.num) (z.weakenFree Kind.num)) := by
  rw [Line.read_ambient,Line.read_ambient,Line.Gen.wk,substAmbient]
  apply congrArg (GraphKit.ambient _)
  rw [← SetArithmetic.three_map (fun a : Raw F => a.weakenFree Kind.num)]
  funext i
  exact Term.substituteMapped_of_renaming (sourceFree := F) (targetFree := Kind.num :: F)
    (VariableRenaming.weaken Kind.num) _

private theorem args : Link.Accept.push (Link.Accept.push input) =
    three (.fvar limit) (.fvar output) (name request) := by
  funext i
  match i with
  | 0 | 1 | 2 => rfl

theorem raw : Deduction matched
    (read matrix (three rawLimit rawOutput (name original))) 0 0 := by
  have h : Deduction matched
      (((read matrix (Link.Accept.push (Link.Accept.push input))).weakenFree Kind.num).weakenFree
        Kind.num) 0 0 := .hyp (.there (.there .here))
  rw [args,shiftThree,shiftThree] at h
  exact h

theorem originalGuard : Deduction matched (guard (name original)) 0 0 := by
  let r : Ref (Link.Accept.step (returned Link.kept) input) (guard (name (.there z))) :=
    .there (.there (Numeric.shift .raw (Calibrate.inputGuard Link.kept)))
  let s : Ref opened (guard (name request)) := .there (.there (.there (Numeric.shift .raw r)))
  let t : Ref (bind opened output) (guard (name (.there request))) :=
    .there (Numeric.shift .num s)
  exact .hyp (.there (Numeric.shift .num t))

theorem rawLimitGuard : Deduction matched (guard rawLimit) 0 0 :=
  .hyp (.there (.there (.there (.there .here))))

theorem rawOutputGuard : Deduction matched (guard rawOutput) 0 0 :=
  .hyp (.there (.there (.there (.there (.there (.there .here))))))

theorem limitRep :
    Deduction matched (guard (name .here)) 32 3 ∧
    Deduction matched (nameEquality rawLimit (name .here)) 32 3 := by
  have h : Deduction matched (token (F:=.num :: rawScope) (.there limit)) 0 0 := .hyp .here
  have r := tokenRank (F:=.num :: rawScope) (.there limit)
  unfold token at h r
  exact ⟨h.left.enlarge (by simp only [formulaRank] at r ⊢; omega) (by decide),
    h.right.enlarge (by simp only [formulaRank] at r ⊢; omega) (by decide)⟩

theorem outputRep :
    Deduction matched (guard (name ReturnCheck.output)) 32 3 ∧
    Deduction matched (nameEquality rawOutput (name ReturnCheck.output)) 32 3 := by
  have h : Deduction matched ((token output).weakenFree Kind.num) 0 0 := .hyp (.there .here)
  have r := tokenRank output
  rw [← Proof.formulaRank_weaken (s:=Kind.num),shiftToken] at r
  rw [shiftToken] at h
  exact ⟨outputGuard opened output limit,
    h.right.enlarge (by simp only [formulaRank] at r ⊢; omega) (by decide)⟩

end Q5Bounds.Frontend.SetProof.Positive
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodePositiveSlots

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodePositiveCover
section


/-! # Using the same numeral representation law for either search -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Positive
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction CodeInduction.ForcedFinish
open Line (read)
open Line.Ground (old)
open RawAccessibleNames (guard)
open RawEventualHeredity (nameEquality)
open GraphKit (depth)
open Proof
open private renameExists tokenRank from Hub.CodePositiveNames
open private Line.Gen.wk from Hub.CodeForcedFinish
open Source.Forcing.Realize.Critical.Local (substAmbient)

variable {F G : Ctx} {Γ : Assumptions F} {d n : Nat}

def natural (x : Raw F) := read (VonNeumannArithmetic.number 0) (fun _ : Fin 1 => x)
def coverBody (F : Ctx) : Form (.raw :: F) :=
  (guard top).imp ((natural top).imp (represents .here))

/-- A single representation assertion on the original verifier context.
It does not mention any of the arithmetic programs. -/
def coverage (F : Ctx) : Form F := (coverBody F).forallFreeTop Kind.raw

private theorem renameRep (ρ : VariableRenaming F G) (u : Variable F Kind.raw) :
    (represents u).renameFree ρ = represents (ρ u) := by
  rw [represents,renameExists]
  apply congrArg (Formula.existsFreeTop (σ:=language) Kind.num)
  let σ : Actual (.num :: F) (.num :: G) := VariableSubstitution.of_renaming (VariableRenaming.lift ρ)
  rw [show (token u).renameFree (VariableRenaming.lift ρ) = inst (token u) σ
    from (Formula.substituteMapped_of_renaming _ _).symm]
  exact congrArg₂ Formula.conj (subst_guard (name .here) σ)
    (subst_nameEquality (.fvar (.there u)) (name .here) σ)

private theorem shiftCover : (coverage F).weakenFree Kind.raw = coverage (.raw :: F) := by
  rw [coverage,weaken_forall]
  apply congrArg (Formula.forallFreeTop (σ:=language) Kind.raw)
  let ρ : VariableRenaming (.raw :: F) (.raw :: .raw :: F) :=
    VariableRenaming.lift (VariableRenaming.weaken Kind.raw)
  let σ : Actual (.raw :: F) (.raw :: .raw :: F) := VariableSubstitution.of_renaming ρ
  have g : (guard (top : Raw (.raw :: F))).renameFree ρ = guard top := by
    rw [show (guard (top : Raw (.raw :: F))).renameFree ρ = inst (guard top) σ from
      (Formula.substituteMapped_of_renaming _ _).symm,subst_guard]
    rfl
  have a : (natural (top : Raw (.raw :: F))).renameFree ρ = natural top := by
    rw [show (natural (top : Raw (.raw :: F))).renameFree ρ = inst (natural top) σ from
      (Formula.substituteMapped_of_renaming _ _).symm,natural,natural,Line.read_ambient,
      Line.read_ambient,substAmbient]
    rfl
  exact congrArg₂ Formula.imp g (congrArg₂ Formula.imp a (renameRep ρ .here))

private theorem rankBody (F : Ctx) : formulaRank (coverBody F) ≤ 16384 := by
  have h : formulaRank (natural (top : Raw (.raw :: F))) ≤ 16000 :=
    (Line.read_rank (VonNeumannArithmetic.number (0 : Fin 1)) _).trans (by decide +kernel)
  have a := tokenRank (F:=.raw :: F) .here
  simp only [coverBody,represents,formulaRank,formulaRank_ex,rank_guard,
    show sortRank Kind.num = 0 by decide]
  omega

private theorem rawNumber (v : Fin n → Raw F) :
    read (VonNeumannArithmetic.number 0) (Link.Accept.push v) = natural top := by
  have eq : VonNeumannArithmetic.number (0 : Fin (n+1)) =
      SetArithmetic.rename (fun _ => 0) (VonNeumannArithmetic.number (0 : Fin 1)) := rfl
  rw [eq,Line.read_rename]
  rfl

theorem atFresh (v : Fin n → Raw F) (h : Deduction Γ (coverage F) (2^253) d) :
    Deduction (Link.Accept.step Γ v) (represents .here) (2^253) (d+6) := by
  obtain ⟨t,r,w⟩ := h.lift .raw
  have a : Deduction (liftHyps .raw Γ) (coverBody F) (2^253) (d+2) := by
    refine ⟨Proof.allEHere (p:=coverBody F) t,?_,?_⟩
    · erw [rank_allEHere]; exact max_le r ((Nat.add_le_add_right (rankBody F) 3).trans (by decide))
    · erw [height_allEHere]; exact Nat.succ_le_succ w
  let y := read (VonNeumannArithmetic.number 0) (Link.Accept.push v)
  have b : Deduction (Link.Accept.step Γ v) y 0 0 := .hyp .here
  unfold y at b
  rw [rawNumber] at b
  exact ((((a.weaken (guard top)).mp (.hyp .here)).weaken y).mp b).enlarge
    (by omega) (by omega)

theorem atBoth (v : Fin 1 → Raw F) (m : HF.Formula 3)
    (h : Deduction Γ (coverage F) (2^253) d) :
    Deduction (Link.Accept.two Γ v m) (represents (.there .here)) (2^253) (d+10) ∧
    Deduction (Link.Accept.two Γ v m) (represents .here) (2^253) (d+10) := by
  have a := (atFresh v h).lift .raw
  rw [show (represents (F:=.raw :: F) .here).weakenFree Kind.raw =
    represents (.there .here) from renameRep (VariableRenaming.weaken Kind.raw) .here] at a
  have b := h.lift .raw
  rw [shiftCover] at b
  have t : Deduction (Link.Accept.step Γ v) (coverage _) (2^253) (d+3) :=
    (b.weaken _).weaken _
  exact ⟨((a.weaken _).weaken _).weaken _,(atFresh (Link.Accept.push v) t).weaken _⟩

theorem rejectLimit (h : Deduction start (coverage base) (2^253) (2^253)) :
    Deduction Link.Accept.branch (represents .here) (2^254) (2^254-10) :=
  (atBoth Link.Accept.v Link.Accept.matrix h).2.enlarge (by decide) (by decide)

private theorem extend (n : Nat) (h : Deduction Γ (coverage F) (2^253) d) :
    Deduction (Telescope.extend Γ (ScopeTransfer.slots n)) (coverage _) (2^253) (d+n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    have l := ih.lift .raw
    rw [shiftCover] at l
    exact l

theorem ofCoverage (h : Deduction start (coverage base) (2^253) (2^253))
    (check : Deduction matched (ReturnCheck.test request) (2^256) (2^255)) : Conversion := by
  have g := extend 11 h
  have t : Deduction (returned Link.kept) (coverage Env) (2^253) (2^253+17) :=
    (((((g.weaken _).weaken _).weaken _).weaken _).weaken _).weaken _
  obtain ⟨a,b⟩ := atBoth input matrix t
  exact ⟨a.enlarge (by decide) (by decide),b.enlarge (by decide) (by decide),check⟩

end Q5Bounds.Frontend.SetProof.Positive
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodePositiveCover

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodePositiveLiteral
section


/-! # Literal numeral members cover the quotient members -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Positive
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction CodeInduction.ForcedFinish.Link.Accept
open Line.Ground (old)
open RawAccessibleNames (guard)
open RawEventualHeredity (nameEquality)
open RawMemberRepresentative (quotientMember)
open Proof
open private Numeric.shift from Hub.CodeChild
open private Line.Gen.wk from Hub.CodeForcedFinish
open private tokenRank from Hub.CodePositiveNames


variable {F : Ctx} {Γ : Assumptions F}

def literal (u : Variable F Kind.raw) : Form (.num :: F) :=
  (guard (name .here)).conj (.equal (.fvar (.there u)) (name .here))

def namesOnly (w : Raw F) : Form F :=
  ((member top (old w)).imp ((literal .here).existsFreeTop Kind.num)).forallFreeTop Kind.raw

theorem namesRank (w : Raw F) : formulaRank (namesOnly w) ≤ 32 := by
  simp only [namesOnly,formulaRank_all,formulaRank,member,formulaRank_ex,literal,rank_guard]
  decide

theorem repRank (u : Variable F Kind.raw) : formulaRank (represents u) ≤ 18 := by
  rw [represents,formulaRank_ex]
  exact max_le (by decide) (tokenRank _)

private theorem liftEq (u v : Variable F Kind.raw) :
    (nameEquality (.fvar u) (.fvar v)).weakenFree Kind.num =
      nameEquality (.fvar (.there u)) (.fvar (.there v)) := by
  rw [Line.Gen.wk,subst_nameEquality]
  rfl

/-- A literal equality suffices to replace the representative in the
quotient equality, while retaining the guard on the same numeral. -/
private theorem asToken (u v : Variable F Kind.raw)
    (e : Ref Γ (nameEquality (.fvar u) (.fvar v))) :
    Deduction (literal v :: liftHyps .num Γ) (token u) 256 40 := by
  let Δ := literal v :: liftHyps .num Γ
  let eq : Form (.num :: F) := .equal (.fvar (.there v)) (name .here)
  have m := Numeric.shift .num e
  rw [liftEq] at m
  have t : Deduction (eq :: Δ) (nameEquality (.fvar (.there u)) (name .here)) 128 35 :=
    Rep.transport (.there u) (.there v) .here .here (.there (.there m))
  have a : Deduction Δ (literal v) 0 0 := .hyp .here
  have r := Rep.erank (.fvar (.there u)) (name (F:=.num :: F) .here)
  apply (a.left.andI (a.right.cut t)).enlarge
  · simp only [formulaRank,rank_guard]; omega
  · omega

private theorem fromLiteral (u v : Variable F Kind.raw)
    (e : Ref Γ (nameEquality (.fvar u) (.fvar v)))
    (a : Deduction Γ ((literal v).existsFreeTop Kind.num) 256 2) :
    Deduction Γ (represents u) 256 48 := by
  obtain ⟨t,r,d⟩ := asToken u v e
  have body : Deduction (literal v :: liftHyps .num Γ)
      ((represents u).weakenFree Kind.num) 256 41 := by
    refine ⟨t.exIHere,?_,?_⟩
    · erw [rank_exIHere]
      exact max_le r ((Nat.add_le_add_right (max_le (by decide : sortRank Kind.num ≤ 18) (tokenRank u)) 2).trans (by decide))
    · erw [height_exIHere]; exact Nat.succ_le_succ d
  apply (Deduction.exE (b:=literal v) (q:=represents u) a body).enlarge
  · have h := repRank u
    simp only [literal,formulaRank,rank_guard]
    omega
  · decide

theorem memberRep (u : Variable F Kind.raw) (w : Raw F)
    (law : Ref Γ (namesOnly w)) (m : Ref Γ (quotientMember (.fvar u) w)) :
    Deduction Γ (represents u) 256 528 := by
  apply Rep.under u w m ((repRank _).trans (by decide))
  let Δ := Rep.inside Γ u w
  let p : Form (.raw :: F) := (member top (old w)).imp ((literal .here).existsFreeTop Kind.num)
  let q : Proof Δ ((p.forallFreeTop Kind.raw : Form F).weakenFree Kind.raw) :=
    .hyp (.there (.there (.there (Numeric.shift .raw law))))
  have b : Deduction Δ p 256 1 := by
    refine ⟨q.allEHere,?_,?_⟩
    · erw [rank_allEHere]
      have h := namesRank w
      change formulaRank (p.forallFreeTop Kind.raw) ≤ 32 at h
      rw [formulaRank_all] at h
      have r : q.rank = 0 := rfl
      exact max_le (r.le.trans (by decide)) (by omega)
    · erw [height_allEHere]; exact le_rfl
  rw [show (represents u).weakenFree Kind.raw = represents (.there u)
    from renameRep (VariableRenaming.weaken Kind.raw) u]
  have a := (b.mp (.hyp .here)).enlarge (show max 0 256 ≤ 256 by decide) le_rfl
  exact (fromLiteral (.there u) .here (.there .here) a).enlarge le_rfl (by decide)

end Q5Bounds.Frontend.SetProof.Positive
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodePositiveLiteral
