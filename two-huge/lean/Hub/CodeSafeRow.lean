import Q5Bounds.Q5.Lower.Frontend.CodeLineDepth
import Hub.ClassCost
import Q5Bounds.Q5.Lower.Frontend.CodeForceMP
import Hub.RootLink

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSafeRow
section




noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.Line.Ground
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Source.Forcing Source.Forcing.Arithmetic.Test
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename)
open MoveLive (formulaRank)
open CutoffCompactness ScopeCalculus
open private book_depth from Q5Bounds.Q5.Lower.Frontend.CodeLineDepth

open private depth_bound from Hub.ClassCost

/-- Arguments in order are current line, request, universe, decoder,
term table, designated root, formula, assignment. Screening belongs to
the same premise as the book and the active row. -/
def premise (B : HF.Formula 1) : HF.Formula 8 :=
  andF (rename (fun _ => 1) B)
    (andF (rename (Atomic.five 1 2 3 4 5) bookF)
      (rename (Decoder.four 3 0 6 7) replay.line))

def response : HF.Formula 8 := rename (Decoder.four 2 3 6 7) satF

/-- Rank cost of forcing the simultaneous line implication. -/
def rowCost (b : Nat) := 18 + 4 * (86 + 4 * (b + 970))

theorem ranks8 {F : Ctx} {B : HF.Formula 1} {b : Nat} (smallB : depth B ≤ b)
    (η : Fin 12 → Raw F) :
    formulaRank (read (Restricted.test atomic (premise B)) η) ≤ rowCost b ∧
    formulaRank (read (Restricted.test atomic (.imp (premise B) response)) η) ≤ rowCost b ∧
    formulaRank (read (Restricted.test atomic response) η) ≤ rowCost b := by
  have r : depth replay.line ≤ 800 := replayDepth
  have a : depth satF ≤ 800 := satDepth
  have l : depth (premise B) ≤ b + 969 := by
    simp only [premise,depth_and,depth_rename]
    have := book_depth
    omega
  have u : depth response ≤ 800 := by rw [response,depth_rename]; exact a
  have bound (φ : HF.Formula 8) (h : depth φ ≤ b + 970) :
      formulaRank (read (Restricted.test atomic φ) η) ≤ rowCost b := by
    apply (read_rank _ _).trans
    apply Nat.add_le_add_left
    apply Nat.mul_le_mul_left
    exact (depth_bound _ _ _ _ _ _).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 h) _)
  exact ⟨bound _ (by omega),bound _ (by rw [depth]; omega),bound _ (by omega)⟩

end Q5Bounds.Frontend.CodeInduction.Line.Ground
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSafeRow

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeForceStep
section



noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.Line.Ground
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Source.Forcing Source.Forcing.Arithmetic.Test
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename)

open private book_depth from Q5Bounds.Q5.Lower.Frontend.CodeLineDepth

variable {r n j : Nat}

def beforeF (φ : HF.Formula (r+1)) : HF.Formula (r+1) :=
  .all (.imp (.mem 0 1) (rename (Fin.cases 0 (fun i => i.succ.succ)) φ))

def progressiveF (φ : HF.Formula (r+1)) : HF.Formula r :=
  .all (.imp (beforeF φ) φ)

def inductionF (φ : HF.Formula (r+1)) : HF.Formula r :=
  .imp (progressiveF φ) (.all φ)

/-- The new arguments are assignment, formula and current line. The
remaining five arguments stay fixed throughout the induction. -/
def rotate : Fin 8 → Fin 8 :=
  Fin.cases 2 (Fin.cases 3 (Fin.cases 4 (Fin.cases 5
    (Fin.cases 6 (Fin.cases 7 (Fin.cases 1 (fun _ => 0)))))))

def lineF (B : HF.Formula 1) : HF.Formula 8 :=
  rename rotate (.imp (premise B) response)

def invariantF (B : HF.Formula 1) : HF.Formula 6 := .all (.all (lineF B))

theorem depth_line {B : HF.Formula 1} {b : Nat} (h : depth B ≤ b) :
    depth (lineF B) ≤ b+970 := by
  have r : depth replay.line ≤ 800 := replayDepth
  have a : depth satF ≤ 800 := satDepth
  have u := book_depth
  rw [lineF,depth_rename,depth]
  simp only [response,premise,depth_and,depth_rename]
  omega

theorem depth_induction (φ : HF.Formula (r+1)) :
    depth (inductionF φ) = depth φ + 5 := by
  simp only [inductionF,progressiveF,beforeF,depth,depth_rename]
  omega

theorem translateRename (φ : HF.Formula r) (f : Fin r → Fin j)
    (p c d b : Fin n) (σ : Fin j → Fin n) :
    Restricted.translate atomic (rename f φ) p c d b σ =
      Restricted.translate atomic φ p c d b (σ ∘ f) := by
  induction φ generalizing n j with
  | bot => rfl
  | eq | mem => rfl
  | imp φ ψ ih jh =>
    rw [rename,Restricted.translate,Restricted.translate,ih,jh]
    rfl
  | all φ ih =>
    rw [rename,Restricted.translate,Restricted.translate,ih]
    congr 2
    apply congrArg (Restricted.translate atomic φ p.succ c.succ d.succ b.succ)
    exact funext (Fin.cases rfl fun _ => rfl)

def onNames (f : Fin r → Fin j) : Fin (r+4) → Fin (j+4) :=
  Fin.cases 0 (Fin.cases 1 (Fin.cases 2 (Fin.cases 3 (Restricted.slots ∘ f))))

theorem renamedTest (φ : HF.Formula r) (f : Fin r → Fin j) :
    Restricted.test atomic (rename f φ) = rename (onNames f) (Restricted.test atomic φ) := by
  rw [Restricted.test,Restricted.test,translateRename,renameTranslate]
  rfl

end Q5Bounds.Frontend.CodeInduction.Line.Ground
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeForceStep

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeScreened
section


noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.Line

open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Q5.Lower Q5Bounds.Theory

open private LaverWA0.SetArithmetic.noSlots from Q5Bounds.Theory.Arithmetic

def searchF (p : MatrixEval.P) : HF.Formula 1 :=
  ex (andF (VonNeumannArithmetic.number 0) (ex (andF (VonNeumannArithmetic.number 0)
    (SetArithmetic.formula ArithmeticPath.canonical
      LaverWA0.SetArithmetic.noSlots.bind.bind.bind
      (MatrixEval.Limited.compile MatrixEval.Limited.top MatrixEval.registers p)))))

def acceptable : HF.Formula 1 :=
  andF (VonNeumannArithmetic.number 0) (.imp (searchF MatrixEval.reject) .bot)

end Q5Bounds.Frontend.CodeInduction.Line
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeScreened
