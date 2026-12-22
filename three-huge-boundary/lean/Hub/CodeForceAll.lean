import Q5Bounds.Q5.Lower.Frontend.CodeForceMP
import Hub.ContextProof
import Hub.SubstReject

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeForceAll
section


/-! # Specialisation to a member of the fixed set of forcing names

The raw quantifier introduces a slot before the condition. The test for
its body expects the new name after all four forcing parameters. Moving
the slot preserves the original condition, order and set of names.
-/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.Line
open private read_imp from Hub.ClassCost
namespace Ground
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename two two_map)
open RawAccessibleNames (guard)
open private specialiseAt from Q5Bounds.Q5.Lower.Frontend.CodeForceMP

variable {X Y : Type} {r k d : Nat} {F : Ctx} {Γ : Assumptions F}

def insert (η : Fin (r+4) → X) (x : X) : Fin (r+5) → X :=
  Fin.cases (η 0) (Fin.cases (η 1) (Fin.cases (η 2) (Fin.cases (η 3)
    (Fin.cases x (η ∘ Restricted.slots)))))

theorem insert_map (f : X → Y) (η : Fin (r+4) → X) (x : X) :
    f ∘ insert η x = insert (f ∘ η) (f x) :=
  funext (Fin.cases rfl fun i => Fin.cases rfl (fun j => Fin.cases rfl (fun l =>
    Fin.cases rfl (fun u => Fin.cases rfl (fun _ => rfl) u) l) j) i)

theorem insert_slots (η : Fin (r+4) → X) (x : X) :
    insert η x ∘ Restricted.slots = Fin.cases x (η ∘ Restricted.slots) := rfl

private def belowAll (φ : HF.Formula (r+1)) : HF.Formula (r+5) :=
  Restricted.translate atomic φ (0 : Fin (r+4)).succ (1 : Fin (r+4)).succ
    (2 : Fin (r+4)).succ (3 : Fin (r+4)).succ (Fin.cases 0 (Fin.succ ∘ Restricted.slots))

private theorem belowAllAt (φ : HF.Formula (r+1)) (η : Fin (r+4) → Raw F) (x : Raw F) :
    read (belowAll φ) (Fin.cases x η) = read (Restricted.test atomic φ) (insert η x) := by
  let f := insert (r := r) Fin.succ 0
  have eq : Fin.cases x η ∘ f = insert η x := insert_map (Fin.cases x η) Fin.succ 0
  rw [← eq,← read_rename,Restricted.test,renameTranslate]
  rfl

private def allBody (φ : HF.Formula (r+1)) : HF.Formula (r+5) :=
  .imp (.mem 0 (3 : Fin (r+4)).succ) (belowAll φ)

private theorem allBodyAt (φ : HF.Formula (r+1)) (η : Fin (r+4) → Raw F) (x : Raw F) :
    read (allBody φ) (Fin.cases x η) =
      (read (.mem 0 1) (two x (η 3))).imp (read (Restricted.test atomic φ) (insert η x)) := by
  have mem : HF.Formula.mem 0 (3 : Fin (r+4)).succ =
      rename (two 0 (3 : Fin (r+4)).succ) (.mem 0 1) := rfl
  rw [allBody,read_imp,belowAllAt,mem,read_rename,two_map]
  rfl

/-- Specialise first at the guarded name and then discharge its
membership in the name set. Both facts can be derived locally. -/
theorem forceAllAt (φ : HF.Formula (r+1)) (η : Fin (r+4) → Raw F) (x : Raw F)
    (h : Deduction Γ (read (Restricted.test atomic (.all φ)) η) k d)
    (g : Deduction Γ (guard x) k d)
    (mem : Deduction Γ (read (.mem 0 1) (two x (η 3))) k d) :
    Deduction Γ (read (Restricted.test atomic φ) (insert η x))
      (max k (formulaRank (read (Restricted.test atomic (.all φ)) η) + 1)) (d+3) := by
  have hit := specialiseAt (allBody φ) η x h g
  rw [allBodyAt] at hit
  change Deduction Γ _ (max k (formulaRank (read (.all (allBody φ)) η)+1)) _
  exact (hit.mp mem).enlarge (by omega) (by omega)

theorem forceAll (φ : HF.Formula (r+1)) (η : Fin (r+4) → Raw F) (x : Raw F)
    (h : Ref Γ (read (Restricted.test atomic (.all φ)) η))
    (g : Ref Γ (guard x)) (mem : Ref Γ (read (.mem 0 1) (two x (η 3)))) :
    Deduction Γ (read (Restricted.test atomic φ) (insert η x))
      (formulaRank (read (Restricted.test atomic (.all φ)) η) + 1) 3 :=
  (forceAllAt φ η x (.hyp h) (.hyp g) (.hyp mem)).enlarge
    (max_le (Nat.zero_le _) le_rfl) le_rfl

end Ground
end Q5Bounds.Frontend.CodeInduction.Line
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeForceAll

-- BEGIN Q5Bounds.Q5.Lower.Frontend.UniformScreen
section



/-! # Opening the rejection test in the proof-producing frontend

A failed disjunctive search rules out a certificate for either test.
The two projections preserve the certificate's own search bound. In
particular there is no bound on the search encoded in the proof script.
-/
namespace Q5Bounds.Frontend.Uniform
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Proof (rank height notI contradiction)
open MatrixEval
open private underSetup Test includeLeft includeRight atOutput rejectAt height_left height_right
  from Hub.MatrixEvalTable
open private rank_includeLeft rank_includeRight rank_atOutput rank_num
  from Hub.ContextProof

variable {G : Ctx} {Γ : Assumptions G}

private theorem dist (x y z : Nat) : max x y + z = max (x + z) (y + z) := by omega

private def ruleLeft (a b : Test G) (d : Proof Γ (Formula.existsE (σ := language) Kind.num (a.disj b)).neg) :
    Proof Γ (Formula.existsE (σ := language) Kind.num a).neg :=
  .notI (.contradiction (includeLeft a b (.hyp .here)) (d.weaken _))

private def ruleRight (a b : Test G) (d : Proof Γ (Formula.existsE (σ := language) Kind.num (a.disj b)).neg) :
    Proof Γ (Formula.existsE (σ := language) Kind.num b).neg :=
  .notI (.contradiction (includeRight a b (.hyp .here)) (d.weaken _))

private theorem leftCost (a b : Test G) (d : Proof Γ (Formula.existsE (σ := language) Kind.num (a.disj b)).neg) :
    (ruleLeft a b d).rank ≤ max d.rank (max (formulaRank a) (formulaRank b) + 5) ∧
    (ruleLeft a b d).height ≤ max 10 (d.height + 4) := by
  unfold ruleLeft notI
  simp only [rank,height,contradiction,rank_includeLeft,height_left,formulaRank,rank_num]
  generalize formulaRank a = i
  generalize formulaRank b = j
  simp only [Nat.zero_max,Nat.max_zero,dist,max_le_iff]
  repeat' apply And.intro
  all_goals omega

private theorem rightCost (a b : Test G) (d : Proof Γ (Formula.existsE (σ := language) Kind.num (a.disj b)).neg) :
    (ruleRight a b d).rank ≤ max d.rank (max (formulaRank a) (formulaRank b) + 5) ∧
    (ruleRight a b d).height ≤ max 10 (d.height + 4) := by
  unfold ruleRight notI
  simp only [rank,height,contradiction,rank_includeRight,height_right,formulaRank,rank_num]
  generalize formulaRank a = i
  generalize formulaRank b = j
  simp only [Nat.zero_max,Nat.max_zero,dist,max_le_iff]
  repeat' apply And.intro
  all_goals omega

variable {Δ : Assumptions inputScope}

structure Checked (Γ : Assumptions G) (p : Form G) (r h : Nat) where
  proof : Proof Γ p
  rank : proof.rank ≤ r
  height : proof.height ≤ h

private abbrev absent (a : Test G) : Form G :=
  (Formula.existsE (σ := language) Kind.num a).neg

private def projections (a b : Test G) (d : Proof Γ (absent (a.disj b))) (r t : Nat)
    (ha : formulaRank a ≤ r) (hb : formulaRank b ≤ t) :
    Checked Γ (absent a) (max d.rank (max r t + 5)) (max 10 (d.height + 4)) ×
    Checked Γ (absent b) (max d.rank (max r t + 5)) (max 10 (d.height + 4)) := by
  have l := leftCost a b d
  have u := rightCost a b d
  have m := max_le_max (le_refl d.rank) (Nat.add_le_add_right (max_le_max ha hb) 5)
  exact ⟨⟨_,l.1.trans m,l.2⟩,⟨_,u.1.trans m,u.2⟩⟩

private theorem point (a : Table) :
    formulaRank (atOutput (atInput a) input) ≤ formulaRank a := by
  rw [rank_atOutput,rank_atInput]

private theorem underDisj (a b : Table) (F : Ctx) :
    underSetup (a.disj b) F = (underSetup a F).disj (underSetup b F) := by
  induction F with
  | nil => rfl
  | cons i F ih =>
    simp only [underSetup,ih]
    rfl

private theorem inputDisj (a b : Table) :
    noRejection (a.disj b) = absent ((atOutput (atInput a) input).disj (atOutput (atInput b) input)) := by
  unfold noRejection atInput
  rw [underDisj]
  rfl

/-- Split at the level of the two compiled tables, retaining the
actual proof and both estimates on each side. -/
def exclusions (a b : Table) : ∀ (d : Proof Δ (noRejection (a.disj b))),
    Checked Δ (noRejection a) (max d.rank (max (formulaRank a) (formulaRank b) + 5))
      (max 10 (d.height + 4)) ×
    Checked Δ (noRejection b) (max d.rank (max (formulaRank a) (formulaRank b) + 5))
      (max 10 (d.height + 4)) :=
  by
  rw [inputDisj]
  intro d
  exact projections (Γ := Δ) (atOutput (atInput a) input) (atOutput (atInput b) input)
    d _ _ (point a) (point b)

end Q5Bounds.Frontend.Uniform
end
-- END Q5Bounds.Q5.Lower.Frontend.UniformScreen
