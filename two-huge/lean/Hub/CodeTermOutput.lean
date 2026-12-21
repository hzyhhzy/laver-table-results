import Hub.CodeSetExtractInput

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeTermOutput
section


/-! # Coverage replaces arbitrary graph outputs by numeral representatives -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GroundMatrix.Terms
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing.Realize.Critical
open RawAccessibleNames (guard)
open RawEventualHeredity (nameEquality)
open RawMemberRepresentative (quotientMember)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open Root (Num zero succ plus times)
open MatrixEval (Arg)
open SetArithmetic (Slots two three)
open GraphKit (depth depth_ex depth_and depth_rename)
open VonNeumannArithmetic (ex andF)
open Translation
open Line.Ground (old)
open Link.Accept.Rep (erank qrank)
open Q5Bounds.Frontend.Proof hiding budget
open private LaverWA0.SetArithmetic.Slots.up from Q5Bounds.Theory.Arithmetic
open private Line.Ground.readAll from Hub.CodeForcedFinish
open private Line.Gen.wk Line.Gen.wkTerm Line.Gen.wkGuard from Hub.CodeForcedFinish
variable {F : Ctx} {Γ : Assumptions F} {d e n : Nat} {B : SortContext sig}
variable {s : Slots B [] n} {w : Fin n → Raw F} {σ : Sub B F}
variable {a b : Arg B} {x y u v : Raw F}

open private Positive.tokenRank from Hub.CodePositiveNames
open private Positive.rawNumber from Hub.CodePositive
open Line.CheckChild (assume)
variable {op : Guards.Op}

theorem freshCover (h : Extension Γ d) {P : Form (.raw::F)}
    (j : Deduction (branch Γ P) (Positive.natural top) budget 24) :
    Deduction (branch Γ P) (Positive.represents .here) budget (d+9) := by
  have u := Positive.atFresh (n:=0) Fin.elim0 h.cover
  unfold Link.Accept.step at u
  rw [Positive.rawNumber] at u
  have a : formulaRank (Positive.natural (top : Raw (.raw::F))) ≤ 16000 :=
    (Line.read_rank (VonNeumannArithmetic.number (0 : Fin 1)) _).trans (by decide +kernel)
  have b := Positive.tokenRank (F:=.raw::F) .here
  have c : 32768 ≤ budget := by decide
  have l := h.length
  apply ((u.intro.weaken P).mp j).enlarge
  · simp only [Positive.represents,formulaRank,formulaRank_ex,show sortRank Kind.num = 0 by decide]
    unfold budget at *
    omega
  · omega

theorem upGuard (g : G Γ x d) (k : Kind) :
    G (liftHyps k Γ) (x.weakenFree k) (d+1) := by
  rw [G,← Line.Gen.wkGuard]
  exact g.lift k

theorem byToken {Δ : Assumptions (.raw::F)} (g : G Δ top d) :
    Move (Positive.bind Δ .here) ((top : Raw (.raw::F)).weakenFree Kind.num)
      (name .here) (d+2) := by
  have t : Deduction (Positive.bind Δ .here) (Positive.token .here) 0 0 := .hyp .here
  have r := erank ((top : Raw (.raw::F)).weakenFree Kind.num) (name .here)
  have lo : 128 ≤ budget := by decide
  change formulaRank (nameEquality (.fvar (.there .here)) (name (F:=.num::.raw::F) .here)) ≤ 18 at r
  unfold Positive.token at t
  refine ⟨(upGuard g .num).weaken _,?_,?_⟩
  · apply t.left.enlarge
    · simp only [formulaRank,rank_guard]; omega
    · omega
  · apply t.right.enlarge
    · simp only [formulaRank,rank_guard]; omega
    · omega

theorem representedOut {Δ : Assumptions (.raw::F)} (law : Triples op)
    (r t : Num (.raw::F)) (h : Extension Δ d) (a : G Δ (nu r) d) (b : G Δ (nu t) d)
    (g : G Δ top d) (j : Deduction Δ (Positive.represents .here) budget (d+9))
    (p : Deduction Δ (graph3 op r t top) budget 0) :
    E Δ top (nu (op.eval r t)) (d+3310) := by
  have f := triplesOut law ((h.lift .num).weaken (Positive.token .here))
    (r.weakenFree Kind.num) (t.weakenFree Kind.num) (number .here)
    ((upGuard a .num).weaken _) ((upGuard b .num).weaken _) (byToken g)
  have z := p.lift .num
  unfold graph3 at z
  rw [shiftRead] at z
  have eq : (fun i => (three (nu r) (nu t) (top : Raw (.raw::F)) i).weakenFree Kind.num) =
      three (nu (r.weakenFree Kind.num)) (nu (t.weakenFree Kind.num))
        ((top : Raw (.raw::F)).weakenFree Kind.num) :=
    by
      funext i
      refine Fin.cases rfl (fun j => ?_) i
      exact Fin.cases rfl (fun _ => rfl) j
  rw [eq] at z
  have v := f ((z.weaken _).enlarge le_rfl (by omega))
  have u : Deduction (Positive.bind Δ .here)
      ((nameEquality top (nu (op.eval r t))).weakenFree Kind.num) budget (d+2+3300) := by
    rw [shiftEq]
    cases op <;> exact v
  have l := eqPrice (top : Raw (.raw::F)) (nu (op.eval r t))
  have k := Positive.tokenRank (F:=.raw::F) .here
  have lo : 128 ≤ budget := by decide
  apply (Deduction.exE (b:=Positive.token .here) (q:=nameEquality top (nu (op.eval r t))) j u).enlarge
  · omega
  · omega

theorem topOut (law : Triples op) (h : Extension Γ d) (r t : Num F)
    (a : G Γ (nu r) d) (b : G Γ (nu t) d) :
    E (branch Γ (graph3 op (r.weakenFree Kind.raw) (t.weakenFree Kind.raw) top))
      top (old (nu (op.eval r t))) (d+3+3310) := by
  let P := graph3 op (r.weakenFree Kind.raw) (t.weakenFree Kind.raw) top
  have p : Deduction (branch Γ P) P budget 0 := assume .here
  have j := freshCover h (outputNumber op (r.weakenFree Kind.raw) (t.weakenFree Kind.raw) p)
  let r' : Num (.raw :: F) := r.weakenFree Kind.raw
  let t' : Num (.raw :: F) := t.weakenFree Kind.raw
  have v := representedOut (Δ:=branch Γ P) law r' t'
    ((underExt h).weaken P) (liftedGuard a P) (liftedGuard b P) (upperGuard P)
    (j.enlarge le_rfl (by omega)) p
  cases op <;> exact v

abbrev consequence (op : Guards.Op) : HF.Formula 4 :=
  .imp (SetArithmetic.rename (three 1 2 0) (symbol op)) (.eq 0 3)

theorem readConsequence (op : Guards.Op) (w : Fin 4 → Raw F) :
    Line.read (consequence op) w = (Line.read (symbol op) (three (w 1) (w 2) (w 0))).imp
      (nameEquality (w 0) (w 3)) := by
  change (Line.read (SetArithmetic.rename (three 1 2 0) (symbol op)) w).imp (Line.read (.eq 0 3) w) = _
  rw [Line.read_rename,SetArithmetic.three_map,Line.read_ambient (.eq ..)]
  rfl

theorem triplesRead (law : Triples op) (h : Extension Γ d) (r t : Num F)
    (g : G Γ u d) (a : G Γ (nu r) d) (b : G Γ (nu t) d) :
    Deduction Γ ((graph3 op r t u).imp (nameEquality u (nu (op.eval r t)))) budget (d+4096) := by
  let w := three (nu r) (nu t) (nu (op.eval r t))
  have d₀ := graphDepth op
  have lo : 4096 ≤ budget := by decide
  have sm : 34 + 4*depth (.all (consequence op)) ≤ budget := by
    rw [depth,consequence,depth,depth_rename,depth]
    omega
  have z : Deduction Γ (Line.read (.all (consequence op)) w) budget (d+3316) := by
    rw [Line.Ground.readAll,readConsequence]
    have k := topOut law h r t a b
    have l := smallRead _ (three (old (nu r)) (old (nu t)) top) (graphRoom op)
    have q := eqPrice (top : Raw (.raw::F)) (old (nu (op.eval r t)))
    change Deduction Γ (((guard top).imp ((graph3 op (r.weakenFree Kind.raw)
      (t.weakenFree Kind.raw) top).imp (nameEquality top (old (nu (op.eval r t)))))).forallFreeTop
        Kind.raw) budget _
    change formulaRank (graph3 op (r.weakenFree Kind.raw) (t.weakenFree Kind.raw) top) + 32 ≤ budget at l
    apply k.intro.intro.allI.enlarge _ le_rfl
    simp only [formulaRank,rank_guard]
    omega
  have v := Line.CheckChild.applyAll sm z g
  rw [readConsequence] at v
  exact v.enlarge le_rfl (by omega)

theorem Triples.binary (law : Triples op) : Binary op := by
  intro F Γ d u r t h g a b
  exact ⟨smallRead _ _ (graphRoom op),eqPrice _ _,triplesRead law h r t g a b,
    triplesIn law h r t g a b⟩

theorem fromTriples (add : Triples .add) (mul : Triples .mul) : TermConversion :=
  convert (Triples.binary add) (Triples.binary mul)

theorem calibrateTriples (add : Triples .add) (mul : Triples .mul) : Calibration :=
  TermConversion.calibration (fromTriples add mul)

end Q5Bounds.Frontend.SetProof.GroundMatrix.Terms
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeTermOutput

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeTermClosed
section


/-! # Two closed universal laws yield calibration -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GroundMatrix.Terms
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing.Realize.Critical
open RawAccessibleNames (guard)
open RawEventualHeredity (nameEquality)
open RawMemberRepresentative (quotientMember)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open Root (Num zero succ plus times)
open MatrixEval (Arg)
open SetArithmetic (Slots two three)
open GraphKit (depth depth_ex depth_and depth_rename)
open VonNeumannArithmetic (ex andF)
open Translation
open Line.Ground (old)
open Link.Accept.Rep (erank qrank)
open Q5Bounds.Frontend.Proof hiding budget
open private LaverWA0.SetArithmetic.Slots.up from Q5Bounds.Theory.Arithmetic
open private Line.Ground.readAll from Hub.CodeForcedFinish
open private Line.Gen.wk Line.Gen.wkTerm Line.Gen.wkGuard from Hub.CodeForcedFinish
variable {F : Ctx} {Γ : Assumptions F} {d e n : Nat} {B : SortContext sig}
variable {s : Slots B [] n} {w : Fin n → Raw F} {σ : Sub B F}
variable {a b : Arg B} {x y u v : Raw F}

open private Reflection.erase from Hub.CodeGroundReflection
variable {op : Guards.Op} {J : Ctx}

def body3 (op : Guards.Op) (r t c : Num F) : Form F :=
  let g := graph3 op r t (nu c)
  let e := Formula.equal c (op.eval r t)
  (guard (nu r)).imp ((guard (nu t)).imp ((guard (nu c)).imp ((g.imp e).conj (e.imp g))))

def body2 (op : Guards.Op) (r t : Num F) : Form F :=
  (body3 op (r.weakenFree Kind.num) (t.weakenFree Kind.num) (number .here)).forallFreeTop Kind.num

def body1 (op : Guards.Op) (r : Num F) : Form F :=
  (body2 op (r.weakenFree Kind.num) (number .here)).forallFreeTop Kind.num

def statement (op : Guards.Op) (F : Ctx) : Form F :=
  (body1 op (number (F:=Kind.num :: F) .here)).forallFreeTop Kind.num

/-- One proof of a closed universal law, in the original verifier context. -/
def Closed (op : Guards.Op) : Prop :=
  Deduction start (statement op base) budget budget

private theorem mapped {s : Kind} (x : Expr F s) (τ : Actual F J) :
    (x.weakenFree Kind.num).substituteMapped VariableSubstitution.boundId
      (VariableSubstitution.liftFree Kind.num τ) =
    (x.substituteMapped VariableSubstitution.boundId τ).weakenFree Kind.num := by
  induction x using Term.rec
    (motive_2 := fun k (a : Arguments language [] F k) =>
      (a.weakenFree Kind.num).substituteMapped VariableSubstitution.boundId
        (VariableSubstitution.liftFree Kind.num τ) =
      (a.substituteMapped VariableSubstitution.boundId τ).weakenFree Kind.num) with
  | bvar i => cases i
  | fvar => rfl
  | app f a ih => exact congrArg (Term.app f) ih
  | nil => rfl
  | cons x a ih jh => exact congrArg₂ Arguments.cons ih jh

private theorem substGraph (op : Guards.Op) (r t c : Num F) (τ : Actual F J) :
    inst (graph3 op r t (nu c)) τ = graph3 op
      (r.substituteMapped VariableSubstitution.boundId τ)
      (t.substituteMapped VariableSubstitution.boundId τ)
      (nu (c.substituteMapped VariableSubstitution.boundId τ)) := by
  unfold graph3
  rw [Line.read_ambient,Line.read_ambient,Local.substAmbient]
  apply congrArg (GraphKit.ambient _)
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  exact Fin.cases rfl (fun _ => rfl) j

theorem substBody3 (op : Guards.Op) (r t c : Num F) (τ : Actual F J) :
    inst (body3 op r t c) τ = body3 op
      (r.substituteMapped VariableSubstitution.boundId τ)
      (t.substituteMapped VariableSubstitution.boundId τ)
      (c.substituteMapped VariableSubstitution.boundId τ) := by
  refine congrArg₂ Formula.imp (subst_guard (nu r) τ)
    (congrArg₂ Formula.imp (subst_guard (nu t) τ)
      (congrArg₂ Formula.imp (subst_guard (nu c) τ) ?_))
  have g := substGraph op r t c τ
  refine congrArg₂ Formula.conj (congrArg₂ Formula.imp g ?_)
    (congrArg₂ Formula.imp ?_ g)
  all_goals cases op <;> rfl

theorem substBody2 (op : Guards.Op) (r t : Num F) (τ : Actual F J) :
    inst (body2 op r t) τ = body2 op
      (r.substituteMapped VariableSubstitution.boundId τ)
      (t.substituteMapped VariableSubstitution.boundId τ) := by
  unfold body2
  rw [Reflection.substAll,substBody3,mapped,mapped]
  rfl

theorem substBody1 (op : Guards.Op) (r : Num F) (τ : Actual F J) :
    inst (body1 op r) τ = body1 op (r.substituteMapped VariableSubstitution.boundId τ) := by
  unfold body1
  rw [Reflection.substAll,substBody2,mapped]
  rfl

theorem substStatement (op : Guards.Op) (τ : Actual F J) :
    inst (statement op F) τ = statement op J := by
  unfold statement
  rw [Reflection.substAll,substBody1]
  rfl

theorem carried (law : Closed op) (h : Extension Γ d) :
    Deduction Γ (statement op F) budget d := by
  induction h with
  | initial => exact law
  | lift _ i ih =>
    have t := ih.lift i
    rw [Line.Gen.wk,substStatement] at t
    exact t
  | weaken _ p ih => exact ih.weaken p
  | raise _ u ih => exact ih.enlarge le_rfl u

theorem graphRank (op : Guards.Op) (r t : Num F) (u : Raw F) :
    formulaRank (graph3 op r t u) ≤ 900 := by
  have l := graphDepth op
  unfold graph3
  have g := Line.read_rank (symbol op) (three (nu r) (nu t) u)
  omega

theorem bodyRank3 (op : Guards.Op) (r t c : Num F) :
    formulaRank (body3 op r t c) ≤ 1024 := by
  have g := graphRank op r t (nu c)
  simp only [body3,formulaRank,rank_guard]
  omega

theorem bodyRank2 (op : Guards.Op) (r t : Num F) : formulaRank (body2 op r t) ≤ 1100 := by
  rw [body2,formulaRank_all]
  have a := bodyRank3 op (r.weakenFree Kind.num) (t.weakenFree Kind.num) (number .here)
  change formulaRank _ + 2 ≤ 1100
  omega

theorem bodyRank1 (op : Guards.Op) (r : Num F) : formulaRank (body1 op r) ≤ 1200 := by
  rw [body1,formulaRank_all]
  have a := bodyRank2 op (r.weakenFree Kind.num) (number .here)
  change formulaRank _ + 2 ≤ 1200
  omega

theorem statementRank (op : Guards.Op) (F : Ctx) : formulaRank (statement op F) ≤ 2048 := by
  rw [statement,formulaRank_all]
  have a := bodyRank1 op (number (F:=.num::F) .here)
  change formulaRank _ + 2 ≤ 2048
  omega

theorem instantiate (law : Closed op) (h : Extension Γ d) (r t c : Num F) :
    Deduction Γ (body3 op r t c) budget (d+3) := by
  have lo : 4096 ≤ budget := by decide
  have p := carried law h
  unfold statement at p
  have u : Deduction Γ (body1 op r) budget (d+1) := by
    have eq : inst (body1 op (number (F:=.num::F) .here)) (VariableSubstitution.instantiateFreeTop r) =
        body1 op r := by rw [substBody1]; rfl
    rw [← eq]
    apply (p.allE r).enlarge _ le_rfl
    have a := bodyRank1 op (number (F:=.num::F) .here)
    omega
  unfold body1 at u
  have v : Deduction Γ (body2 op r t) budget (d+2) := by
    have eq : inst (body2 op (r.weakenFree Kind.num) (number .here))
        (VariableSubstitution.instantiateFreeTop t) = body2 op r t := by
      rw [substBody2,Reflection.erase]; rfl
    rw [← eq]
    apply (u.allE t).enlarge _ le_rfl
    have a := bodyRank2 op (r.weakenFree Kind.num) (number .here)
    omega
  unfold body2 at v
  have eq : inst (body3 op (r.weakenFree Kind.num) (t.weakenFree Kind.num) (number .here))
      (VariableSubstitution.instantiateFreeTop c) = body3 op r t c := by
    rw [substBody3,Reflection.erase,Reflection.erase]; rfl
  rw [← eq]
  apply (v.allE c).enlarge _ le_rfl
  have a := bodyRank3 op (r.weakenFree Kind.num) (t.weakenFree Kind.num) (number .here)
  omega

theorem Closed.triples (law : Closed op) : Triples op := by
  intro F Γ d r t c h a b e
  have n := instantiate law h r t c
  unfold body3 at n
  have j := ((n.mp a).mp b).mp e
  have g := graphRank op r t (nu c)
  have lo : 4096 ≤ budget := by decide
  refine ⟨by omega,by rw [formulaRank]; omega,?_,?_⟩
  · apply j.left.enlarge
    · simp only [formulaRank]; omega
    · omega
  · apply j.right.enlarge
    · simp only [formulaRank]; omega
    · omega

theorem fromClosed (add : Closed .add) (mul : Closed .mul) : TermConversion :=
  fromTriples add.triples mul.triples

theorem calibrateClosed (add : Closed .add) (mul : Closed .mul) : Calibration :=
  TermConversion.calibration (fromClosed add mul)

end Q5Bounds.Frontend.SetProof.GroundMatrix.Terms
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeTermClosed
