import Q5Bounds.Q5.Lower.GraphEntry
import Q5Bounds.Q5.Lower.GraphTransfer
import Q5Bounds.Compiler.Heredity
import Q5Bounds.Compiler.Representatives
import Q5Bounds.Q5.Lower.GraphBundle

-- BEGIN Q5Bounds.Q5.Lower.GraphRank
section



namespace Q5Bounds.Q5.Lower.GraphKit
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus
open ScopeTransfer (slots)
variable {n : Nat}

private theorem onlyRaw {i : Kind} (v : Variable (slots n) i) : i = .raw := by
  induction n with
  | zero => cases v
  | succ n ih =>
    cases v with
    | here => rfl
    | there v => exact ih v

/-- Logical depth before relativisation. -/
def depth : {n : Nat} → HF.Formula n → Nat
  | _, .bot | _, .eq .. | _, .mem .. => 0
  | _, .imp P Q => max (depth P) (depth Q) + 1
  | _, .all P => depth P + 1

private theorem lengths (n : Nat) :
    (indices (slots n)).length = n ∧ (GraphEntry.slots (slots n)).length = 2*n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    simp only [slots,indices,List.length_cons,List.length_map,GraphEntry.slots]
    omega

end Q5Bounds.Q5.Lower.GraphKit
end
-- END Q5Bounds.Q5.Lower.GraphRank

-- BEGIN Q5Bounds.Q5.Lower.GraphExistence
section





namespace Q5Bounds.Q5.Lower.GraphKit
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus
open MoveLive (formulaRank formulaRank_subst)
open RawAccessibleNames (guard)
open ScopeTransfer (slots slot)


variable {n : Nat} {F : Ctx}

private abbrev newest {F : Ctx} : Raw (.raw::F) := .fvar .here

/-- The ambient interpretation has no bound on the raw witnesses.
Membership and equality still use the hereditary quotient. -/
def ambient {n : Nat} (φ : HF.Formula n) {F : Ctx} (ρ : Fin n → Raw F) : Form F :=
  match φ with
  | .bot => .falsum
  | .eq i j => RawEventualHeredity.nameEquality (ρ i) (ρ j)
  | .mem i j => RawMemberRepresentative.quotientMember (ρ i) (ρ j)
  | .imp P Q => (ambient P ρ).imp (ambient Q ρ)
  | .all P =>
    ((guard newest).imp
      (ambient P (Fin.cases newest fun i => (ρ i).weakenFree Kind.raw))).forallFreeTop Kind.raw

def ambientPattern (φ : HF.Formula n) : Form (slots n) :=
  ambient φ (fun i => .fvar (slot n i))

def counterexample (P : HF.Formula (n+1)) : Form (.raw::slots n) :=
  (guard newest).conj (ambientPattern P).neg

def failureTest (P : HF.Formula (n+1)) : Test :=
  .reflect (counterexample P) (fun v => Kind.noConfusion (Q5Bounds.Q5.Lower.GraphKit.onlyRaw v))

def ambientTest (φ : HF.Formula n) : Test :=
  .move (ambientPattern φ)
    (fun v => Kind.noConfusion (Q5Bounds.Q5.Lower.GraphKit.onlyRaw v))

private theorem ambient_rank (φ : HF.Formula n) (ρ : Fin n → Raw F) :
    formulaRank (ambient φ ρ) ≤ 18 + 4 * depth φ := by
  induction φ generalizing F with
  | bot => exact Nat.zero_le _
  | eq i j =>
    rw [ambient,RawEventualHeredity.nameEquality,inst,Formula.substituteFree,
      formulaRank_subst,depth]
    exact le_rfl
  | mem i j =>
    rw [ambient,RawMemberRepresentative.quotientMember,formulaRank_subst,depth]
    exact le_rfl
  | imp P Q ih jh =>
    have := ih ρ
    have := jh ρ
    rw [ambient,formulaRank,depth]
    omega
  | @all n P ih =>
    let τ : Fin (n+1) → Raw (.raw::F) :=
      Fin.cases newest (fun i => (ρ i).weakenFree Kind.raw)
    have bound := ih τ
    rw [ambient,Formula.forallFreeTop,formulaRank,Formula.abstractFreeTop,formulaRank_subst,
      formulaRank,depth]
    change max 11 (formulaRank (ambient P τ) + 1) + 1 + 2 ≤ _
    omega

theorem ambientPattern_bound (φ : HF.Formula n) :
    formulaRank (ambientPattern φ) ≤ 18 + 4 * depth φ :=
  ambient_rank _ _

theorem ambientTest_bound (φ : HF.Formula n) :
    (ambientTest φ).size ≤ 8 * depth φ + 12 * n + 50 := by
  have l := Q5Bounds.Q5.Lower.GraphKit.lengths n
  have a := ambientPattern_bound φ
  change 0 + 2 * formulaRank (moveTest (ambientPattern φ)) + 10 ≤ _
  rw [moveRank]
  omega

theorem failureTest_bound (P : HF.Formula (n+1)) :
    (failureTest P).size ≤ 8 * depth P + 8 * n + 52 := by
  have l := (Q5Bounds.Q5.Lower.GraphKit.lengths n).1
  have len : (slots n).length = n := by
    clear P l
    induction n <;> simp_all [slots]
  have a := ambientPattern_bound P
  change 0 + 2 * formulaRank (reflectTest (counterexample P)) + 10 ≤ _
  rw [reflectRank,counterexample]
  change 0 + 2 * (max 11 (formulaRank (ambientPattern P) + 1) + 2 +
    2 * (indices (slots n)).length + 2 * (slots n).length) + 10 ≤ _
  omega

end Q5Bounds.Q5.Lower.GraphKit
end
-- END Q5Bounds.Q5.Lower.GraphExistence

-- BEGIN Q5Bounds.Q5.Lower.GraphWitness
section


namespace Q5Bounds.Q5.Lower.GraphKit
open LaverWA0
open SetArithmetic (rename)
open VonNeumannArithmetic (andF ex)
variable {n : Nat}

def boundedBy (P : HF.Formula (n+1)) : HF.Formula (n+1) :=
  ex (andF (.mem 0 1) (rename (Fin.cases 0 (fun i => i.succ.succ)) P))

def witnessTests (P : HF.Formula (n+1)) : List Test :=
  [ambientTest (ex P), failureTest (.imp P .bot), ambientTest (boundedBy P)]

theorem depth_rename {k : Nat} (f : Fin n → Fin k) (P : HF.Formula n) :
    depth (rename f P) = depth P := by
  induction P generalizing k with
  | all _ ih => rw [rename,depth,depth,ih]
  | imp _ _ ih jh => rw [rename,depth,depth,ih,jh]
  | _ => rfl

theorem depth_ex (P : HF.Formula (n+1)) : depth (ex P) = depth P + 3 := by
  change depth (.imp (.all (.imp P .bot)) .bot) = _
  simp only [depth,Nat.max_zero]

theorem depth_and (P Q : HF.Formula n) : depth (andF P Q) = max (depth P) (depth Q + 1) + 2 := by
  change depth (.imp (.imp P (.imp Q .bot)) .bot) = _
  simp only [depth,Nat.max_zero]

theorem witness_cost (P : HF.Formula (n+1)) :
    size (witnessTests P) ≤ 8 * depth P + 12 * n + 160 := by
  have a := ambientTest_bound (ex P)
  have b := failureTest_bound (.imp P .bot)
  have c := ambientTest_bound (boundedBy P)
  have e : depth (boundedBy P) = depth P + 6 := by
    simp only [boundedBy,depth_ex,depth_and,depth,depth_rename,Nat.zero_max]
  rw [e] at c
  rw [depth_ex] at a
  rw [depth,depth] at b
  rw [witnessTests,size,size,size,size]
  omega

end Q5Bounds.Q5.Lower.GraphKit
end
-- END Q5Bounds.Q5.Lower.GraphWitness
