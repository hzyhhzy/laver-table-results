import Hub.CodeSetNumeral
import Hub.CodeLinkUnary

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodePositiveNames
section



/-! # Opening numerical representatives of the two positive witnesses -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Positive
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction
open CodeInduction.ForcedFinish.Link.Accept.Rep (erank)
open RawAccessibleNames (guard)
open RawEventualHeredity (nameEquality)
open Source.Forcing.Realize.Critical
open Proof

variable {F G : Ctx} {Γ : Assumptions F} {k d : Nat}

private theorem renameExists (ρ : VariableRenaming F G) (p : Form (.num :: F)) :
    (p.existsFreeTop Kind.num).renameFree ρ =
      (p.renameFree (VariableRenaming.lift ρ)).existsFreeTop Kind.num := by
  change Formula.existsE Kind.num
    (p.abstractFreeTop.renameMapped (VariableRenaming.lift VariableRenaming.id) ρ) = _
  rw [VariableRenaming.lift_id]
  simp only [Formula.existsFreeTop,Formula.abstractFreeTop,Formula.renameFree,Renaming.free,
    Formula.rename,Substitution.abstractFreeTop,Formula.substitute]
  rw [← Formula.substituteMapped_of_renaming ρ,
    ← Formula.substituteMapped_of_renaming _ p,
    Formula.substituteMapped_comp,Formula.substituteMapped_comp]
  congr 2
  funext _ i
  cases i <;> rfl

private theorem renameGuard (ρ : VariableRenaming F G) (i : Variable F Kind.num) :
    (guard (name i)).renameFree ρ = guard (name (ρ i)) := by
  rw [show (guard (name i)).renameFree ρ =
    inst (guard (name i)) (VariableSubstitution.of_renaming ρ)
      from (Formula.substituteMapped_of_renaming _ _).symm,subst_guard]
  rfl

private theorem renameTest (ρ : VariableRenaming F G) (i : Variable F Kind.num) :
    (ReturnCheck.test i).renameFree (VariableRenaming.lift (VariableRenaming.lift ρ)) =
      ReturnCheck.test (ρ i) := by
  unfold ReturnCheck.test CodeReadout.plug
  simp only [Formula.renameFree,Renaming.free,Formula.rename]
  rw [← Formula.substituteMapped_of_renaming,Formula.substituteMapped_comp]
  congr 1
  · funext s j
    cases j with
    | here => rfl
    | there j => cases j with
      | here => rfl
      | there j => cases j with
        | here => rfl
        | there j => cases j
  · funext s j
    cases j

theorem liftGuarded (i : Variable F Kind.num) :
    (ReturnCheck.guarded i).weakenFree Kind.raw = ReturnCheck.guarded (.there i) := by
  let ρ : VariableRenaming F (Kind.raw :: F) := VariableRenaming.weaken Kind.raw
  let p := (guard (name (F:=.num :: .num :: F) ReturnCheck.output)).conj (ReturnCheck.test i)
  change ((p.existsFreeTop Kind.num).existsFreeTop Kind.num).renameFree ρ = _
  rw [renameExists,renameExists]
  apply congrArg (Formula.existsFreeTop (σ:=language) Kind.num)
  apply congrArg (Formula.existsFreeTop (σ:=language) Kind.num)
  let τ : VariableRenaming (.num :: .num :: F) (.num :: .num :: .raw :: F) :=
    VariableRenaming.lift (VariableRenaming.lift ρ)
  exact congrArg₂ Formula.conj (renameGuard τ ReturnCheck.output) (renameTest ρ i)

/-- A raw witness and a guarded numerical name represent the same set. -/
def token (u : Variable F Kind.raw) : Form (.num :: F) :=
  (guard (name .here)).conj (nameEquality (.fvar (.there u)) (name .here))

def represents (u : Variable F Kind.raw) : Form F := (token u).existsFreeTop Kind.num

def bind (Γ : Assumptions F) (u : Variable F Kind.raw) :=
  token u :: liftHyps .num Γ

def pair (Γ : Assumptions F) (x y : Variable F Kind.raw) :=
  bind (bind Γ x) (.there y)

private theorem tokenRank (u : Variable F Kind.raw) : formulaRank (token u) ≤ 18 :=
  max_le (show 11 ≤ 18 by decide) (erank _ _)

private theorem shiftToken (u : Variable F Kind.raw) :
    (token u).weakenFree Kind.num = (guard (name (.there .here))).conj
      (nameEquality (.fvar (.there (.there u))) (name (.there .here))) := by
  rw [show (token u).weakenFree Kind.num =
    inst (token u) (VariableSubstitution.of_renaming (VariableRenaming.weaken Kind.num))
    from (Formula.substituteMapped_of_renaming _ _).symm]
  let σ : Actual (.num :: F) (.num :: .num :: F) :=
    VariableSubstitution.of_renaming (VariableRenaming.weaken Kind.num)
  exact congrArg₂ Formula.conj (subst_guard (name .here) σ)
    (subst_nameEquality (.fvar (.there u)) (name .here) σ)

private theorem shiftRep (u : Variable F Kind.raw) :
    (represents u).weakenFree Kind.num = represents (.there u) := by
  let ρ : VariableRenaming F (Kind.num :: F) := VariableRenaming.weaken Kind.num
  change ((token u).existsFreeTop Kind.num).renameFree ρ = _
  rw [renameExists]
  apply congrArg (Formula.existsFreeTop (σ:=language) Kind.num)
  rw [show (token u).renameFree (VariableRenaming.lift ρ) =
    inst (token u) (VariableSubstitution.of_renaming (VariableRenaming.lift ρ))
    from (Formula.substituteMapped_of_renaming _ _).symm]
  let σ : Actual (.num :: F) (.num :: .num :: F) :=
    VariableSubstitution.of_renaming (VariableRenaming.lift ρ)
  exact congrArg₂ Formula.conj (subst_guard (name .here) σ)
    (subst_nameEquality (.fvar (.there u)) (name .here) σ)

theorem outputGuard (Γ : Assumptions F) (x y : Variable F Kind.raw) :
    Deduction (pair Γ x y) (guard (name ReturnCheck.output)) 32 3 := by
  have a : Deduction (bind Γ x) (token x) 0 0 := .hyp .here
  have b := a.lift .num
  rw [shiftToken] at b
  have h := erank (.fvar (.there (.there x))) (name (F:=.num :: .num :: F) (.there .here))
  apply (b.left.weaken _).enlarge _ le_rfl
  simp only [formulaRank,rank_guard]
  omega

private theorem select {u : Variable F Kind.raw} {p : Form (.num :: F)}
    {e : Nat} (room : 64 ≤ k) (rank : formulaRank p ≤ 28)
    (h : Deduction Γ (represents u) k d) (b : Deduction (bind Γ u) p k e) :
    Deduction Γ (p.existsFreeTop Kind.num) k (max d (e+4)+1) := by
  obtain ⟨t,r,a⟩ := b
  have w : Deduction (bind Γ u) ((p.existsFreeTop Kind.num : Form F).weakenFree Kind.num) k (e+1) :=
    ⟨t.exIHere,by rw [rank_exIHere]; change max _ (max 0 _ + 2) ≤ _; omega,
      by rw [height_exIHere]; omega⟩
  apply (Deduction.exE (b:=token u) (q:=p.existsFreeTop Kind.num) h w).enlarge _ le_rfl
  have m := tokenRank u
  rw [formulaRank_ex]
  change max k (max k (max _ (max 0 _ + 1) + 4)) ≤ k
  omega

theorem assemble (i : Variable F Kind.num) (x y : Variable F Kind.raw)
    (room : 64 ≤ k) (low : 3 ≤ d)
    (a : Deduction Γ (represents x) k d) (b : Deduction Γ (represents y) k d)
    (test : Deduction (pair Γ x y) (ReturnCheck.test i) k d) :
    Deduction Γ (ReturnCheck.guarded i) k (d+12) := by
  let p := (guard (name (F:=.num :: .num :: F) ReturnCheck.output)).conj (ReturnCheck.test i)
  have r := ReturnCheck.test_rank i
  have s : formulaRank p ≤ 28 := max_le (show 11 ≤ 28 by decide) r
  have g := (outputGuard Γ x y).enlarge (show 32 ≤ k by omega) low
  have v : Deduction (pair Γ x y) p k (d+2) := by
    apply (g.andI test).enlarge
    · simp only [formulaRank,rank_guard]; omega
    · omega
  have c := b.lift .num
  rw [shiftRep] at c
  have w := select room s (c.weaken (token x)) v
  have t : formulaRank (p.existsFreeTop Kind.num) ≤ 28 := by
    rw [formulaRank_ex]
    exact max_le (by decide) s
  exact (select room t a w).enlarge le_rfl (by omega)

end Q5Bounds.Frontend.SetProof.Positive
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodePositiveNames

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodePositiveOpen
section


/-! # Returning from the two raw witnesses of the ground search -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Positive
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction CodeInduction.ForcedFinish
open Line (read)
open Line.Ground (numExists)
open GraphKit (depth depth_and depth_ex)
open RawAccessibleNames (guard)
open private Link.Accept.eliminate from Q5Bounds.Q5.Lower.Frontend.CodeLinkAccept
open private ForcedFinish.searchShape from Hub.CodeSearchSite
open Proof

variable {F : Ctx} {Γ : Assumptions F} {d : Nat}

/-- Insert a denial of the answer beneath the five fields contributed
by the two binders. The local proof itself has no denial as a premise. -/
private theorem refute {a b c e f q : Form F}
    (ha : formulaRank a ≤ 2^255) (hb : formulaRank b ≤ 2^255)
    (hc : formulaRank c ≤ 2^255) (he : formulaRank e ≤ 2^255)
    (hf : formulaRank f ≤ 2^255) (hq : formulaRank q ≤ 28)
    (body : Deduction (a :: b :: c :: e :: f :: Γ) q (2^256) d) :
    Deduction (a :: b :: c :: e :: f :: q.neg :: Γ) .falsum (2^256) (d+20) := by
  let Δ := a :: b :: c :: e :: f :: q.neg :: Γ
  have u : Deduction Δ (f.imp (e.imp (c.imp (b.imp (a.imp q))))) _ _ :=
    ((((((body.intro.intro.intro.intro.intro.weaken q.neg).weaken f).weaken e).weaken c).weaken b).weaken a)
  have s := ((((u.mp (.hyp (.there (.there (.there (.there .here)))))).mp
    (.hyp (.there (.there (.there .here))))).mp (.hyp (.there (.there .here)))).mp
      (.hyp (.there .here))).mp (.hyp .here)
  have v : Deduction Δ q (2^256) (d+16) := by
    apply s.enlarge
    · simp only [formulaRank,Nat.zero_max]; omega
    · simp only [Nat.zero_max]; omega
  obtain ⟨t,r,h⟩ := v
  refine ⟨.contradiction t (.hyp (.there (.there (.there (.there (.there .here)))))),?_,?_⟩
  · simp only [rank_contradiction,Proof.rank,formulaRank]; omega
  · simp only [height_contradiction,Proof.height]; omega

private theorem conclude {p q : Form F} (hp : formulaRank p ≤ 2^255)
    (hq : formulaRank q ≤ 28)
    (body : Deduction (p :: q.neg :: Γ) .falsum (2^256) (d+40)) :
    Deduction (p :: Γ) q (2^256) (d+50) := by
  obtain ⟨t,r,h⟩ := body
  let a : Proof (q.neg :: p :: Γ) .falsum :=
    (((t.intro.intro.weaken p).weaken q.neg).mp (.hyp .here)).mp (.hyp (.there .here))
  refine ⟨.byContradiction a,?_,?_⟩
  · simp only [a,Proof.byContradiction,Proof.falseE,Proof.rank,formulaRank]; omega
  · simp only [a,Proof.byContradiction,Proof.falseE,Proof.height]; omega

private theorem cheap {n : Nat} {p : HF.Formula n} (v : Fin n → Raw F)
    (h : depth p ≤ 2^250) : formulaRank (read p v) ≤ 2^255 :=
  (Line.read_rank _ _).trans ((Nat.add_le_add_left (Nat.mul_le_mul_left 4 h) 18).trans
    (by decide))

private theorem numD {n : Nat} (x : Fin n) :
    depth (VonNeumannArithmetic.number x) = 19 := rfl

private theorem refuteBind {a : Form (.raw :: F)} {b c : Form (.raw :: .raw :: F)}
    {q : Form F} (ha : formulaRank a ≤ 2^255) (hb : formulaRank b ≤ 2^255)
    (hc : formulaRank c ≤ 2^255) (hq : formulaRank q ≤ 28)
    (body : Deduction (c :: Link.Accept.bind (Link.Accept.bind Γ a) b)
      ((q.weakenFree Kind.raw).weakenFree Kind.raw) (2^256) d) :
    Deduction (c :: Link.Accept.bind (Link.Accept.bind (q.neg :: Γ) a) b)
      .falsum (2^256) (d+20) := by
  apply refute _ _ _ _ _ _ body
  · exact hc
  · exact hb
  · rw [rank_guard]; decide
  · rw [formulaRank_weaken]; exact ha
  · rw [formulaRank_weaken,rank_guard]; decide
  · rw [formulaRank_weaken,formulaRank_weaken]; exact hq

private theorem unroll (p : HF.Formula 1) (m : HF.Formula 3)
    (eq : p = numExists (numExists m)) (small : depth p ≤ 2^250)
    (i : Variable F Kind.num) (w : Fin 1 → Raw F)
    (h : Deduction (Link.Accept.two Γ w m) (ReturnCheck.guarded (.there (.there i))) (2^256) d) :
    Deduction (read p w :: Γ) (ReturnCheck.guarded i) (2^256) (d+50) := by
  subst p
  have r := cheap w small
  have s := ReturnCheck.guarded_rank i
  have cap : depth m ≤ 2^250 := by
    simp only [numExists,depth_ex,depth_and,numD] at small
    omega
  apply conclude r s
  apply Link.Accept.eliminate w m (r.trans (by decide))
  rw [← liftGuarded,← liftGuarded] at h
  refine refuteBind ?_ ?_ (cheap _ cap) s h
  · exact cheap _ (by rw [numD]; decide)
  · exact cheap _ (by rw [numD]; decide)

def input : Fin 1 → Raw Env := fun _ => name z
def opened := Link.Accept.two (returned Link.kept) input matrix
def request : Variable (.raw :: .raw :: Env) Kind.num := .there (.there z)

theorem discharge (h : Deduction opened (ReturnCheck.guarded request) (2^256) d) :
    Deduction (read (Line.searchF MatrixEval.check) input :: returned Link.kept)
      (ReturnCheck.guarded z) (2^256) (d+50) :=
  unroll _ matrix ForcedFinish.searchShape Line.check_depth z input h

end Q5Bounds.Frontend.SetProof.Positive
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodePositiveOpen
