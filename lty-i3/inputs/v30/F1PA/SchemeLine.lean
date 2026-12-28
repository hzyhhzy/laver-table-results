import F1PA.WriteName

/-! PA derivation generating the scheme line with the literal input
x+1. Both the name row and the theorem row use the same numeral test a. -/
namespace F1PA.ZF
open LTF.A.Model hiding slot
open LTF.A.Model.Sequence (V E Prov)
open LTF.B.FromTape.Source (impS)
open LaverReflection (T slot N inc tag exS andS someF tape)
open Laver.Arith (Term Form PA)
noncomputable section
variable {M : Type} [Ops M] {n : Nat}

def hasRow (k : Kind) (t : Term n) : Form n :=
  ((someF fun d => tape (rules k) d (slot 0)) 1).sub (fun _ => t)

theorem hasRow_iff (k : Kind) (ρ : Fin n → M) (t : Term n) :
    sat ρ (hasRow k t) ↔ Prov (step k) (val ρ t) := by
  rw [hasRow,sat_sub]
  exact tape_iff k (fun _ => val ρ t) (Sequence.stable_slot (by decide : 0 < 1))

def axiomCode (k : Kind) (a : T) :=
  exS (N 0) (andS a (extra k (N 0) (N 1)))

def instanceLine (k : Kind) : Form 1 := Form.ex
  ((hasRow k (tag 4 [inc (slot 0),N 0,slot 1] 2)).and
   (hasRow k (tag 5 [axiomCode k (slot 1)] 2)))

theorem instanceLine_iff (k : Kind) (x : M) :
    sat (Internal.push Internal.empty x) (instanceLine k) ↔
      ∃ a, Row k 4 [S x,num 0,a] ∧ TheoremOf k (sentence k a) := by
  rw [instanceLine,sat_ex]
  apply exists_congr
  intro a
  rw [sat_and,hasRow_iff,hasRow_iff]
  let ρ := Internal.values x a
  change Prov (step k) (V ρ (tag 4 [inc (slot 0),N 0,slot 1])) ∧
    Prov (step k) (V ρ (tag 5 [axiomCode k (slot 1)])) ↔ _
  rw [Sequence.v_tag,Sequence.v_tag]
  simp only [List.map,axiomCode,ZCode.v_ex,ZCode.v_and,same_body]
  exact Iff.rfl

theorem generate_line (k : Kind) : PA (.all (instanceLine k)) := by
  apply completeness
  intro A _ _ x
  apply (instanceLine_iff k x).mpr
  obtain ⟨a,t⟩ := (both_names k (S x)).1
  exact ⟨a,t.1,use_name t⟩

/-- Generates the scheme axiom and prepares the concrete calculation
for the same input. -/
theorem prepare_both :
    PA (.all ((instanceLine .seg).and (specialize2 Prepared calculationCode.lift args))) := by
  exact .gen (.pair (generate_line .seg).fresh calculation_prepared.fresh)

end
end F1PA.ZF
