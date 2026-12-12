import ZDeduction

/-! Main results for Zermelo set theory. No assumption on whether
    the actual table periods are bounded. -/
set_option autoImplicit false
namespace Zerm

open ZOmega
/-- Meaning of the first-order arithmetic sentence that was translated.
    T is a table on the residues modulo 2^m in the library convention. -/
theorem standard_periods :
    standardModel.sat LT.unbounded standardModel.empty ↔
    ∀ x : Nat, ∃ m : Nat, ∃ T : LaverLowerBounds.FiniteTable (2^m),
      ∀ p, 0 < p → (∀ b, T.mul 1 (p+b) = T.mul 1 b) → x < p := by
  have e : @Model.empty standardModel = @LT.empty := by funext k i;cases i
  exact (StdTruth.formula LT.unbounded standardModel.empty).trans
    ((iff_of_eq (congrArg (fun f : FiniteTypes.Env [] => FiniteTypes.truth (compile LT.unbounded) f) e)).trans LT.standard_meaning)

/-- The pure set sentence is evaluated at the least inductive set of
    a Zermelo model. Uniform period and the first-row statement refer to
    that very arithmetic, with internal order, zero and successor. -/
theorem full_witness :
    ∃ A : Deck, A.world.Z ∧ A.world.TruePiOne ∧ A.world.Omega A.omegaSet ∧
      (∀ X, Deck.mem X A.omegaSet ↔ ∃ i, X = A.nat i) ∧
      (∀ i j, Deck.mem (A.nat i) (A.nat j) ↔ A.M.lt i j) ∧
      (∀ o x y z, A.world.Op o (A.nat x) (A.nat y) (A.nat z) ↔ A.M.op o x y = z) ∧
      A.M.Arithmetic ∧ A.M.BinaryTables ∧ A.M.CommonPeriod ∧
      (A.world.trueS SF.unbounded ↔ A.M.sat LT.unbounded A.M.empty) ∧
      ¬A.world.trueS SF.unbounded := by
  obtain ⟨A⟩ := deckExists
  exact ⟨A,A.isZ,A.pure_pi,A.omega,A.omega_iff,A.natLtIff,A.opNat,
    NumLaw.arith A.pi,LT.binary A.pi,LT.shared A.pi A.barred,A.closed first_U,A.noU⟩

/-- A genuine first-order countermodel. The statement here mentions
    neither labels nor graphs, nor any proof calculus. -/
theorem countermodel :
    ∃ W : World, W.Z ∧ W.TruePiOne ∧ ¬ W.trueS SF.unbounded := by
  obtain ⟨A⟩ := deckExists
  exact ⟨A.world,A.isZ,A.pure_pi,A.noU⟩

theorem noProof (plus : Bool) : ¬ Proves SF.Axiom plus SF.unbounded := by
  obtain ⟨W,z,p,b⟩ := countermodel
  obtain ⟨x,_⟩ := z.empty
  intro d
  exact b (Proves.sound d W ⟨x⟩ (fun h v => W.ax z h v) (fun _ => p))

/-- Z + all true universal closures of bounded arithmetic cannot prove
    unboundedness of the first-row periods of the classical Laver tables. -/
theorem Z_truePiOne_not_proves : ¬ Proves SF.Axiom true SF.unbounded := noProof true

/-- In particular, Zermelo set theory alone does not prove unboundedness. -/
theorem Z_not_proves : ¬ Proves SF.Axiom false SF.unbounded := noProof false

#print axioms standard_periods
#print axioms full_witness
#print axioms countermodel
#print axioms Z_truePiOne_not_proves
#print axioms Z_not_proves

end Zerm
