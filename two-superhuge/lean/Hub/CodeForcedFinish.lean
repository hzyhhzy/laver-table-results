import Q5Bounds.Q5.Lower.Frontend.CodeChecks
import Hub.CodeChild
import Q5Bounds.Q5.Lower.Frontend.CodeForceMP
import Hub.CodeSafeRow
import Q5Bounds.Q5.Lower.Frontend.CodeScreenedDepth
import Hub.CodeForceAll
import Hub.Bundle
import Hub.ContextProof
import Hub.ClassCost
import Hub.Domain
import Two.Theory
import Q5Bounds.Choice.Relativize
import Hub.GraphRank

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeForcedFinish
section







noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.ForcedFinish
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Proof
open RawAccessibleNames (guard)
open Source.Forcing.Realize.Critical

open Uniform (inputScope)
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (two three)
open VonNeumannArithmetic (entry)
open ScopeTransfer (slots slot)
open Line (read)
open Line.Ground (premise response rowCost)

abbrev base : Ctx := [.num,.num] ++ inputScope
def head : Form base :=
  Root.pair (number (.there .here)) (number .here) (number (.there (.there .here)))
def start := head :: Telescope.extend CodeChecks.opened [.num,.num]

abbrev fields := slots 11
abbrev Env := fields ++ base
abbrev params := fields ++ [Kind.num,Kind.num]

def z : Variable Env Kind.num := GraphKit.after fields (.there (.there .here))

def field (i : Fin 11) : Raw Env := .fvar (GraphKit.before base (slot 11 i))

def η : Fin 12 → Raw Env :=
  Fin.cases (field 0) (Fin.cases (field 1) (Fin.cases (field 2)
    (Fin.cases (field 3) (Fin.cases (field 8) (fun i => field i.succ.succ.succ.succ)))))

def condition : Form Env :=
  (guard (η 0)).conj ((read (.mem 0 1) (two (η 0) (η 1))).conj
    (read (entry 0 1 2) (three (η 2) (η 0) (η 0))))

variable (B : HF.Formula 1) (law : Form Env)

def check := read (Restricted.test atomic (premise B)) η
def sound := read (Restricted.test atomic (.imp (premise B) response)) η
def target := read (Restricted.test atomic response) η
def packet := condition.conj (law.conj (check B))
def request := Telescope.witnesses base fields (packet B law)
def localΓ := check B :: law :: condition :: packet B law :: Telescope.extend start fields
def given := target :: localΓ B law

variable {k b : Nat}

private theorem condRank : formulaRank condition ≤ 512 := by
  have r := Line.read_rank (.mem 0 1) (two (η 0) (η 1))
  have s := Line.read_rank (entry 0 1 2) (three (η 2) (η 0) (η 0))
  exact max_le (show 11 ≤ 512 by decide)
    (max_le (r.trans (by decide)) (s.trans (by decide +kernel)))

private theorem floor (room : rowCost b ≤ k) : 3000 ≤ k := by
  apply le_trans (by decide : 3000 ≤ rowCost 0)
  apply le_trans _ room
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 4
    (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (Nat.add_le_add_right (Nat.zero_le b) 970)) 86)) 18

theorem accepted (depth : GraphKit.depth B ≤ b) (room : rowCost b ≤ k)
    (verify : Deduction (localΓ B law) (sound B) k k) :
    Deduction (localΓ B law) target (k+1) (k+5) := by
  have c : Deduction (localΓ B law) condition 0 0 := .hyp (.there (.there .here))
  have lo := floor room
  have cr := condRank
  simp only [condition,formulaRank] at cr
  have hit := Line.Ground.forceMPAt (premise B) response η verify
    ((Deduction.hyp .here).enlarge (by omega) (by omega))
    (c.left.enlarge (by simp only [formulaRank]; omega) (by omega))
    (c.right.left.enlarge (by simp only [formulaRank]; omega) (by omega))
    (c.right.right.enlarge (by simp only [formulaRank]; omega) (by omega))
  have r := (Line.Ground.ranks8 depth η).2.1.trans room
  exact hit.enlarge (max_le (by omega) (Nat.succ_le_succ r)) le_rfl

private theorem splice {F : Ctx} {Γ : Assumptions F} {a q : Form F} {j : Nat}
    (room : 3000 ≤ k) (small : j ≤ 100) (ra : formulaRank a ≤ k) (rq : formulaRank q ≤ 28)
    (left : Deduction Γ a (k+1) (k+5))
    (right : Deduction (a :: Γ) q (k+4) (max (k+2) (j+585)+12)) :
    Deduction Γ q (k+8) (k+16) := by
  apply (left.cut right).enlarge
  · rw [formulaRank]; omega
  · omega

end Q5Bounds.Frontend.CodeInduction.ForcedFinish
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeForcedFinish

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeForceClose
section





/-! # Priced membership induction and specialisation of a forced row -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.Line.Ground
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open RawAccessibleNames (guard)
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (two three)
open VonNeumannArithmetic (entry)
open GraphKit (depth)

variable {k d r : Nat} {F : Ctx} {Γ : Assumptions F}

def atNames (φ : HF.Formula r) (v : Fin (r+4) → Raw F) :=
  read (Restricted.test atomic φ) v

/-- The costs here include the specialisation of the forced formula. -/
private theorem cutRank (φ : HF.Formula r) (v : Fin (r+4) → Raw F)
    (room : 363 + 16 * depth φ ≤ k) :
    max k (formulaRank (atNames φ v) + 1) ≤ k := by
  have h : formulaRank (atNames φ v) ≤ 362 + 16 * depth φ := forceRank φ v
  omega

structure Live (Γ : Assumptions F) (N x : Raw F) (k d : Nat) : Prop where
  valid : Deduction Γ (guard x) k d
  mem : Deduction Γ (read (.mem 0 1) (two x N)) k d

def allCost (B : HF.Formula 1) := 363 + 16 * (depth (lineF B) + 7)

/-- Use set induction at the original condition, then call the result
with the row index, formula and assignment in that order. -/
theorem closeAt (B : HF.Formula 1) (v : Fin 9 → Raw F) {i a σ : Raw F}
    (room : allCost B ≤ k)
    (law : Deduction Γ (atNames (inductionF (invariantF B)) v) k d)
    (step : Deduction Γ (atNames (progressiveF (invariantF B)) v) k d)
    (g : Deduction Γ (guard (v 0)) k d)
    (c : Deduction Γ (read (.mem 0 1) (two (v 0) (v 1))) k d)
    (e : Deduction Γ (read (entry 0 1 2) (three (v 2) (v 0) (v 0))) k d)
    (I : Live Γ (v 3) i k d) (A : Live Γ (v 3) a k d) (S : Live Γ (v 3) σ k d) :
    Deduction Γ (atNames (.imp (premise B) response)
      (insert (insert (insert v i) a) σ ∘ onNames rotate)) k (d+14) := by
  unfold allCost at room
  have all : Deduction Γ (atNames (.all (invariantF B)) v) k (d+5) :=
    (forceMPAt (progressiveF (invariantF B)) (.all (invariantF B)) v law step g c e).enlarge
      (cutRank (inductionF (invariantF B)) v (by
        rw [depth_induction,invariantF,depth,depth]; exact room)) le_rfl
  have first : Deduction Γ (atNames (invariantF B) (insert v i)) k (d+8) :=
    (forceAllAt (invariantF B) v i all (I.valid.enlarge le_rfl (by omega))
      (I.mem.enlarge le_rfl (by omega))).enlarge (cutRank (.all (invariantF B)) v (by
        rw [invariantF,depth,depth,depth]; omega)) le_rfl
  have second : Deduction Γ (atNames (.all (lineF B)) (insert (insert v i) a)) k (d+11) :=
    (forceAllAt (.all (lineF B)) (insert v i) a first (A.valid.enlarge le_rfl (by omega))
      (A.mem.enlarge le_rfl (by omega))).enlarge (cutRank (invariantF B) (insert v i) (by
        rw [invariantF,depth,depth]; omega)) le_rfl
  have third : Deduction Γ (atNames (lineF B) (insert (insert (insert v i) a) σ)) k (d+14) :=
    (forceAllAt (lineF B) _ σ second (S.valid.enlarge le_rfl (by omega))
      (S.mem.enlarge le_rfl (by omega))).enlarge (cutRank (.all (lineF B)) _ (by
        rw [depth]; omega)) le_rfl
  rw [atNames,lineF,renamedTest,read_rename] at third
  exact third

private theorem cover {B : HF.Formula 1} (h : depth B ≤ 2^250) :
    allCost B ≤ 2^256 :=
  le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 16
    (Nat.add_le_add_right (depth_line h) 7)) 363)
    (by decide : 363 + 16 * (2^250 + 970 + 7) ≤ 2^256)

theorem paid : allCost acceptable ≤ 2^256 := cover acceptable_depth

end Q5Bounds.Frontend.CodeInduction.Line.Ground
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeForceClose

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeForceImpIntro
section


/-! # Introducing a forced implication at an arbitrary condition

Open a fresh, stronger condition. Its carrier, order and set of names
are inherited from the original condition, as is the tuple of names.
The order entry still refers to the original condition in its last slot.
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
open SetArithmetic (rename two three two_map three_map)
open VonNeumannArithmetic (entry)
open RawAccessibleNames (guard)
open private shifted Q5Bounds.Frontend.CodeInduction.Line.Ground.body
  from Q5Bounds.Q5.Lower.Frontend.CodeForceMP

variable {F : Ctx} {Γ : Assumptions F} {r k d : Nat}

abbrev old (v : Raw F) := v.weakenFree Kind.raw

def down (η : Fin (r+4) → Raw F) : Fin (r+4) → Raw (.raw :: F) :=
  Fin.cases top (fun j => old (η j.succ))

def assumeAt (Γ : Assumptions F) (φ : HF.Formula r) (η : Fin (r+4) → Raw F) :=
  atNames φ (down η) ::
    read (entry 0 1 2) (three (old (η 2)) top (old (η 0))) ::
    read (.mem 0 1) (two top (old (η 1))) :: guard top :: liftHyps .raw Γ

private theorem readAll {n : Nat} (p : HF.Formula (n+1)) (η : Fin n → Raw F) :
    read (.all p) η =
      ((guard top).imp (read p (Fin.cases top (old ∘ η)))).forallFreeTop Kind.raw := by
  rw [read_ambient,read_ambient]
  rfl

private theorem shiftedDown (φ : HF.Formula r) (η : Fin (r+4) → Raw F) :
    read (shifted φ) (Fin.cases top (old ∘ η)) = atNames φ (down η) := by
  let f : Fin (r+4) → Fin (r+5) := Fin.cases 0 (fun j => j.succ.succ)
  have e : down η = Fin.cases top (old ∘ η) ∘ f :=
    funext (Fin.cases rfl fun _ => rfl)
  rw [e,atNames,← read_rename,Restricted.test,renameTranslate]
  rfl

/-- The implication in the ground test uses both the new condition
and the old one for the order entry. Only the new one enters the tests. -/
theorem impShape (φ ψ : HF.Formula r) (η : Fin (r+4) → Raw F) :
    atNames (.imp φ ψ) η =
      ((guard top).imp
        ((read (.mem 0 1) (two top (old (η 1)))).imp
          ((read (entry 0 1 2) (three (old (η 2)) top (old (η 0)))).imp
            ((atNames φ (down η)).imp (atNames ψ (down η)))))).forallFreeTop Kind.raw := by
  have mem : HF.Formula.mem 0 (1 : Fin (r+4)).succ =
      rename (two 0 (1 : Fin (r+4)).succ) (.mem 0 1) := rfl
  have order : entry (2 : Fin (r+4)).succ 0 (0 : Fin (r+4)).succ =
      rename (three (2 : Fin (r+4)).succ 0 (0 : Fin (r+4)).succ) (entry 0 1 2) := rfl
  change read (.all (Q5Bounds.Frontend.CodeInduction.Line.Ground.body φ ψ)) η = _
  rw [readAll,Q5Bounds.Frontend.CodeInduction.Line.Ground.body,
    read_imp,read_imp,read_imp,shiftedDown,shiftedDown,mem,order,
    read_rename,read_rename,two_map,three_map]
  rfl

private theorem discharge {p q u v w : Form (.raw :: F)}
    (rank : formulaRank ((p.imp (q.imp (u.imp (v.imp w)))).forallFreeTop Kind.raw) ≤ k)
    (h : Deduction (v :: u :: q :: p :: liftHyps .raw Γ) w k d) :
    Deduction Γ ((p.imp (q.imp (u.imp (v.imp w)))).forallFreeTop Kind.raw) k (d+5) := by
  apply h.intro.intro.intro.intro.allI.enlarge _ le_rfl
  rw [Proof.formulaRank_all] at rank
  have tail {a b : Form (.raw :: F)} (s : formulaRank (a.imp b) ≤ k) :
      formulaRank b ≤ k := by rw [formulaRank] at s; omega
  have h₁ := (Nat.le_add_right _ 2).trans rank
  have h₂ := tail h₁
  have h₃ := tail h₂
  have h₄ := tail h₃
  exact max_le (max_le (max_le (max_le (max_le le_rfl h₄) h₃) h₂) h₁) rank

theorem impIntroAt (φ ψ : HF.Formula r) (η : Fin (r+4) → Raw F)
    (room : 362 + 16 * GraphKit.depth (.imp φ ψ) ≤ k)
    (body : Deduction (assumeAt Γ φ η) (atNames ψ (down η)) k d) :
    Deduction Γ (atNames (.imp φ ψ) η) k (d+5) := by
  have rank : formulaRank (atNames (.imp φ ψ) η) ≤ k := (forceRank _ _).trans room
  rw [impShape] at rank ⊢
  exact discharge rank body

end Ground
end Q5Bounds.Frontend.CodeInduction.Line
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeForceImpIntro

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeLineApply
section




/-! # Instantiating a universally quantified block under a branch -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.Line
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open GraphKit (quantify quantify_rank)

variable {F G B : Ctx} {n k d : Nat} {Γ : Assumptions F}

def send (ρ : Actual G F) (x : Raw G) :=
  x.substituteMapped VariableSubstitution.boundId ρ

private theorem abstractTerm {s : Kind} (i : Kind) (x : Expr F s) :
    (x.weakenFree i).substituteMapped (VariableSubstitution.abstractBound (σ := language) i)
      VariableSubstitution.abstractFreeTop = x.weakenBound i := by
  induction x using Term.rec (motive_2 := fun k (a : Arguments language [] F k) =>
    (a.weakenFree i).substituteMapped (VariableSubstitution.abstractBound (σ := language) i)
      VariableSubstitution.abstractFreeTop = a.weakenBound i) with
  | bvar j => cases j
  | fvar => rfl
  | app f a ih => exact congrArg (Term.app f) ih
  | nil => rfl
  | cons x a ih jh => exact congrArg₂ Arguments.cons ih jh

private theorem oneBinder {i : Kind} (p : Form (i :: G)) (ρ : Actual G F) :
    inst (p.forallFreeTop i) ρ = (inst p (VariableSubstitution.liftFree i ρ)).forallFreeTop i := by
  simp only [inst,Formula.substituteFree,Formula.forallFreeTop,Formula.abstractFreeTop,
    Formula.substitute,Substitution.abstractFreeTop,Substitution.free_map,Formula.substituteMapped]
  rw [Formula.substituteMapped_comp,Formula.substituteMapped_comp]
  congr 2
  funext s v
  cases v with
  | here => rfl
  | there v => exact (abstractTerm i (ρ v)).symm

def extend (ρ : Actual G F) : (B : Ctx) → Actual (B ++ G) (B ++ F)
  | [] => ρ
  | i :: B => VariableSubstitution.liftFree i (extend ρ B)

theorem universal (ρ : Actual G F) (p : Form (B ++ G)) :
    inst (quantify G B p) ρ = quantify F B (inst p (extend ρ B)) := by
  induction B with
  | nil => rfl
  | cons i B ih =>
    rw [quantify,ih,quantify]
    exact congrArg (quantify F B) (oneBinder p (extend ρ B))

private theorem openAt {p : Form (B ++ G)} (ρ : Actual G F) (τ : Actual B F)
    (h : Deduction Γ (inst (quantify G B p) ρ) k d) :
    Deduction Γ (inst p (fun j => (extend ρ B j).substituteMapped
      VariableSubstitution.boundId (fill τ)))
      (max k (formulaRank p + 2 * B.length + 1)) (d + 2 * B.length + 1) := by
  rw [universal] at h
  obtain ⟨a,r,w⟩ := h
  obtain ⟨height,rank⟩ := Proof.specialise_cost B (inst p (extend ρ B)) τ a
  have eq : formulaRank (inst p (extend ρ B)) = formulaRank p :=
    formulaRank_subst p (.free_map (extend ρ B))
  rw [eq] at rank
  have out : Deduction Γ ((inst p (extend ρ B)).substituteFree (fill τ))
      (max k (formulaRank p + 2 * B.length + 1)) (d + 2 * B.length + 1) :=
    ⟨_,rank.trans (max_le_max r le_rfl),height.le.trans
      (Nat.succ_le_succ (Nat.add_le_add_right w _))⟩
  rw [inst_subst] at out
  exact out

end Q5Bounds.Frontend.CodeInduction.Line
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeLineApply

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeLineGen
section





noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.Line
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open RawAccessibleNames (guard)

open Source (Deduction)
variable {F : Ctx} {Γ : Assumptions F} {k d : Nat}

namespace Gen

def every (p q : Form (.raw :: F)) : Form F :=
  ((guard top).imp (p.imp q)).forallFreeTop Kind.raw

private theorem close {p q : Form (.raw :: F)} (room : formulaRank (every p q) ≤ k)
    (h : Deduction (p :: guard top :: liftHyps .raw Γ) q k d) :
    Deduction Γ (every p q) k (d+3) := by
  apply h.intro.intro.allI.enlarge _ le_rfl
  simp only [every,Proof.formulaRank_all,formulaRank] at room ⊢
  omega

private theorem wk (s : Kind) (p : Form F) :
    p.weakenFree s = inst p (VariableSubstitution.of_renaming (VariableRenaming.weaken s)) :=
  (Formula.substituteMapped_of_renaming (sourceFree := F) (targetFree := s :: F)
    (VariableRenaming.weaken s) p).symm

private theorem wkTerm (s : Kind) (u : Raw F) :
    send (VariableSubstitution.of_renaming (VariableRenaming.weaken s)) u = u.weakenFree s :=
  Term.substituteMapped_of_renaming (sourceFree := F) (targetFree := s :: F)
    (VariableRenaming.weaken s) u

private theorem wkGuard (s : Kind) (u : Raw F) :
    (guard u).weakenFree s = guard (u.weakenFree s) := by
  rw [wk,subst_guard]
  exact congrArg guard (wkTerm s u)

end Gen

end Q5Bounds.Frontend.CodeInduction.Line
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeLineGen

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSearchOrder
section



noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.Line

namespace Ground
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive

open SetArithmetic (rename two two_map)

open VonNeumannArithmetic (entry)

open Source.Forcing.Realize.Critical.Local (substAmbient)


def reflF : HF.Formula 2 := .all (.imp (.mem 0 1) (entry 2 0 0))

variable {F : Ctx} {r k d : Nat} {Γ : Assumptions F}

def orderAt (v : Fin (r+4) → Raw F) := read reflF (two (v 1) (v 2))

private theorem shiftRead {n : Nat} (p : HF.Formula n) (ρ : Fin n → Raw F) :
    (read p ρ).weakenFree Kind.raw = read p (old ∘ ρ) := by
  rw [read_ambient,read_ambient,Line.Gen.wk,substAmbient]
  apply congrArg (GraphKit.ambient _)
  funext i
  exact Term.substituteMapped_of_renaming (sourceFree := F) (targetFree := Kind.raw :: F)
    (VariableRenaming.weaken Kind.raw) (ρ i)

end Ground
end Q5Bounds.Frontend.CodeInduction.Line
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSearchOrder

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSetProof
section



/-! # Open natural deduction in the pure language of sets

The slots are set variables. Every use of a set axiom, including the
laws of equality, must be supplied in the hypotheses or by a cut.
The two indices bound rank and extra height after interpretation.
-/
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open SetArithmetic (rename)
open GraphKit (depth)
open CodeInduction (top)
open CodeInduction.Line (read)
open CodeInduction.Line.Ground (old)
open Source (Deduction)
open RawAccessibleNames (guard)
def atSlot {n : Nat} (i : Fin n) : Fin (n+1) → Fin n := Fin.cases i id

def price {n : Nat} (p : HF.Formula n) : Nat := 24 + 4 * depth p

inductive Deriv : {n : Nat} → List (HF.Formula n) → HF.Formula n → Nat → Nat → Prop
  | hyp {n : Nat} {Δ : List (HF.Formula n)} {p} (i : p ∈ Δ) : Deriv Δ p 0 0
  | impI {n : Nat} {Δ : List (HF.Formula n)} {p q k d} (a : Deriv (p :: Δ) q k d) :
      Deriv Δ (.imp p q) (max k (price (.imp p q))) (d+2)
  | mp {n : Nat} {Δ : List (HF.Formula n)} {p q k d r e}
      (f : Deriv Δ (.imp p q) k d) (x : Deriv Δ p r e) :
      Deriv Δ q (max k r) (max d e+1)
  | classical {n : Nat} {Δ : List (HF.Formula n)} {p k d}
      (a : Deriv Δ (.imp (.imp p .bot) .bot) k d) :
      Deriv Δ p (max k (price p)) (d+8)
  | allI {n : Nat} {Δ : List (HF.Formula n)} {p k d}
      (a : Deriv (Δ.map (rename Fin.succ)) p k d) :
      Deriv Δ (.all p) (max k (price (.all p))) (d+4)
  | allE {n : Nat} {Δ : List (HF.Formula n)} {p k d}
      (a : Deriv Δ (.all p) k d) (i : Fin n) :
      Deriv Δ (rename (atSlot i) p) (max k (price (.all p))) (d+2)
  | subst {n m : Nat} {Δ : List (HF.Formula n)} {p k d} (a : Deriv Δ p k d)
      (σ : Fin n → Fin m) : Deriv (Δ.map (rename σ)) (rename σ p) k d
  | weaken {n : Nat} {Δ Θ : List (HF.Formula n)} {p k d} (a : Deriv Δ p k d)
      (incl : ∀ u ∈ Δ, u ∈ Θ) : Deriv Θ p k d
  | enlarge {n : Nat} {Δ : List (HF.Formula n)} {p k d r e} (a : Deriv Δ p k d)
      (rk : k ≤ r) (ht : d ≤ e) : Deriv Δ p r e

end Q5Bounds.Frontend.SetProof
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSetProof

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingMeasureBase
section
/-! # Fixed set formulas for the two reflections of a huge pair -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.Relativize (rel)
open Q5Bounds.Theory (ordinalFormula)
open SetArithmetic (two three rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open CodeInduction
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Hub.ClassCost

abbrev R := 4*2^220
abbrev Pr {n : Nat} (Γ : List (HF.Formula n)) (p : HF.Formula n) (d : Nat) :=
  Deriv Γ p R d

variable {n m : Nat}

def bigTest : HF.Formula 2 := Two.hugeAt 0 1
def innerTest : HF.Formula 3 := rel bigTest 0 (two 1 2)
def ordTest : HF.Formula 2 := rel (ordinalFormula (0 : Fin 1)) 0 (fun _ => 1)

def big (a b : Fin n) := rename (two a b) bigTest
def inner (u a b : Fin n) := rename (three u a b) innerTest
def ord (u a : Fin n) := rename (two u a) ordTest

/-- Existential quantification in the literal relativization. -/
def ask (u : Fin n) (p : HF.Formula (n+1)) :=
  HF.Formula.imp (.all (.imp (.mem 0 u.succ) (.imp p .bot))) .bot

def firstRow (b k : Fin n) : HF.Formula (n+1) :=
  andF (.mem b.succ 0) (andF (.mem 0 k.succ) (big 0 k.succ))
def nextRow (g a k : Fin n) : HF.Formula (n+1) :=
  andF (.mem g.succ 0) (andF (.mem 0 k.succ) (big a.succ 0))

def cut (u k : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 u.succ) (.imp (ord u.succ 0) (.mem 0 k.succ)))
def low (u k : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 k.succ) (.mem 0 u.succ))
def down (u : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 u.succ) (.all (.imp (.mem 0 u.succ.succ)
    (.imp (big 1 0) (inner u.succ.succ 1 0)))))
def first (k l : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 k.succ) (.imp (ex (firstRow 0 l.succ)) (ex (firstRow 0 k.succ))))
def next (k l : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 k.succ) (.all (.imp (.mem 0 k.succ.succ)
    (.imp (ex (nextRow 1 0 l.succ.succ)) (ex (nextRow 1 0 k.succ.succ))))))

def inputs (u k l : Fin n) : List (HF.Formula n) :=
  [.mem k l, big k l, cut u k, low u k, down u, first k l, next k l]

def pick (u g a : Fin n) := andF (.mem g.succ 0) (inner u.succ a.succ 0)
def later (u a : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 u.succ) (.imp (ord u.succ 0) (ask u.succ (pick u.succ 0 a.succ))))
def choose (u b : Fin n) := andF (.mem b.succ 0) (later u.succ 0)
def conclusion (u : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 u.succ) (.imp (ord u.succ 0) (ask u.succ (choose u.succ 0))))

theorem conclusion_exact :
    conclusion (0 : Fin 1) = rel Two.unbounded (0 : Fin 1) Fin.succ := by
  rfl

theorem relDepth {r : Nat} (p : HF.Formula r) (c : Fin n) (σ : Fin r → Fin n) :
    depth (rel p c σ) ≤ 2 * depth p := by
  induction p generalizing n with
  | bot | mem | eq => simp only [rel,depth]; omega
  | imp a b i j =>
    have h := i c σ
    have g := j c σ
    rw [rel,depth,depth]
    omega
  | all a i =>
    have h := i c.succ (Fin.cases 0 (Fin.succ ∘ σ))
    simp only [rel,depth]
    omega

theorem depthBig : depth bigTest ≤ 210 := by decide +kernel
theorem depthOrd : depth ordTest ≤ 80 := by decide +kernel
theorem depthInner : depth innerTest ≤ 420 :=
  (relDepth bigTest _ _).trans (Nat.mul_le_mul_left 2 depthBig)

theorem atBig (f : Fin n → Fin m) (a b : Fin n) : rename f (big a b) = big (f a) (f b) := by
  rw [big,Line.rename_comp,SetArithmetic.two_map]; rfl
theorem atInner (f : Fin n → Fin m) (u a b : Fin n) :
    rename f (inner u a b) = inner (f u) (f a) (f b) := by
  rw [inner,Line.rename_comp,SetArithmetic.three_map]; rfl
theorem atOrd (f : Fin n → Fin m) (u x : Fin n) : rename f (ord u x) = ord (f u) (f x) := by
  rw [ord,Line.rename_comp,SetArithmetic.two_map]; rfl

theorem atAsk (f : Fin n → Fin m) (u : Fin n) (p : HF.Formula (n+1)) :
    rename f (ask u p) = ask (f u) (rename (Fin.cases 0 (Fin.succ ∘ f)) p) := rfl

theorem inputs_map (f : Fin n → Fin m) (u k l : Fin n) :
    (inputs u k l).map (rename f) = inputs (f u) (f k) (f l) := by
  simp only [inputs,List.map_cons,List.map_nil,cut,low,down,first,next,firstRow,nextRow,
    Line.rename_ex,Line.rename_and,atBig,atInner,atOrd,rename]
  rfl

theorem later_map (f : Fin n → Fin m) (u a : Fin n) :
    rename f (later u a) = later (f u) (f a) := by
  simp only [later,pick,atAsk,Line.rename_and,atOrd,atInner,rename]
  rfl

theorem conclusion_map (f : Fin n → Fin m) (u : Fin n) :
    rename f (conclusion u) = conclusion (f u) := by
  simp only [conclusion,choose,atAsk,Line.rename_and,atOrd,later_map,rename]
  rfl

theorem laterDepth (u a : Fin n) : depth (later u a) ≤ 512 := by
  have i := depthInner
  have o := depthOrd
  simp only [later,pick,ask,ord,inner,depth_and,depth_rename,depth]
  omega

theorem conclusionDepth (u : Fin n) : depth (conclusion u) ≤ 530 := by
  have i := laterDepth u.succ.succ 0
  have o := depthOrd
  simp only [conclusion,choose,ask,ord,depth_and,depth_rename,depth]
  omega

end Q5Bounds.Frontend.SetProof.Measure
end

end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingMeasureBase
