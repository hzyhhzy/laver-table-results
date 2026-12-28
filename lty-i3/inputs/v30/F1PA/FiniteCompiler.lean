import F1PA.Replace
import F1PA.Ground

/-! Only the fixed universal ZF derivation needs a standard proof code.
The PA proof then treats all widths and source tapes uniformly. -/
namespace F1PA
open Laver.Arith (PA Form Proof)
open LTF.A.Model
noncomputable section

/-- One standard finite derivation. A pure ZF proof suffices because all
pure ZF rows are admitted by the Cone checker. No standardness assumption
is made on the proof subsequently being compiled. -/
def FixedProof : Prop :=
  ∃ d, StdN.sat (StdN.values (StdN.val StdN.empty (Scheme.uniform 0)) d) (Prf .cone)

namespace ZF
open LTF.B.FromTape.Source
variable {M : Type} [Ops M] [IsPA M]

theorem uniform_value :
    (num (StdN.val StdN.empty (Scheme.uniform 0)) : M) = allS (num 0) uniform := by
  have e : Ground.emb (M:=M) StdN.empty = Fin.elim0 := funext fun i => Fin.elim0 i
  rw [← Ground.value,e]
  exact LTF.B.FromTape.Readers.v_all (Fin.elim0 : Fin 0 → M) (LaverReflection.N 0)
    (LaverReflection.impS (extra .cone (LaverReflection.N 0) (LaverReflection.N 1))
      (extra .seg (LaverReflection.N 0) (LaverReflection.N 1)))

theorem finite_tape (k : Kind) (q d : Nat) (a : StdN.sat (StdN.values q d) (Prf k)) :
    sat (Internal.values (num q : M) (num d)) (Prf k) := by
  have e : Ground.emb (M:=M) (StdN.values q d) = Internal.values (num q) (num d) := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => cases i using Fin.cases with
      | zero => rfl
      | succ i => exact Fin.elim0 i
  rw [← e]
  exact Ground.lift _ _ (Ground.proof_good k) a

theorem fixed_in_model (h : FixedProof) : TheoremOf .cone (uniform (M:=M)) := by
  obtain ⟨d,g⟩ := h
  have a := finite_tape (M:=M) .cone _ d g
  rw [uniform_value] at a
  have p : TheoremOf .cone (allS (num 0) (uniform (M:=M))) :=
    (code_iff ..).mp ⟨num d,a⟩
  let u : Formula M .cone := ⟨uniform,of_all (typed p)⟩
  exact Formula.MP (Formula.univ u (num 0)) p

end ZF

theorem compile_proofs (u : FixedProof) : PA ProofTranslation :=
  ZF.translation_of_models (fun _ _ _ => ZF.fixed_in_model u)

theorem compile_reflection (u : FixedProof) : PA ((RF .cone).imp (RF .seg)) :=
  cone_seg (map_instance (tape_map (compile_proofs u)))

theorem along_manuscript (lowerProof : ReadBack .cone)
    (fixed : FixedProof) (run : ZFRun) : Target :=
  .pair (compose ((lower_iff .cone).mpr lowerProof) (compile_reflection fixed))
    (upper_of_zf run)

end
end F1PA
