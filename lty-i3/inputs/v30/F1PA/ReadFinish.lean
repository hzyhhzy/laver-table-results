import F1PA.ReadBlock

import LTF.H.Payload

namespace F1PA.Reading
open LTF.A.Model
open LTF.A.Model.Sequence (Prov Read Seen Good)
open LTF.B.FromTape.Source
noncomputable section
set_option maxHeartbeats 1100000
variable {M X : Type} [Ops M] {p q a b c h i j x y z m : M} {k : Kind}

open LTF.A.Model.Sequence (tag)
open F1PA.Internal (values)
variable [IsPA M]

section
open LaverReflection
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
theorem evaluation (d : LTF.H.TraceEval b a) : sat (values b a) Eval := by
  obtain ⟨B,c,n,hB,⟨hc,rows⟩,last⟩ := d
  suffices e : ∃ d B l c, d = pair B (pair l c) ∧ lt (num 1) B ∧ lt c (pow B l) ∧
      (∃ i, lt i l ∧ S i = l ∧ Sequence.Read B c i (Internal.tag 3 [b,a])) ∧
      ∀ i, lt i l → ∃ r, lt r B ∧ Sequence.Read B c i r ∧
        sat (Internal.ctx b a d B l c i r) (evalRule Internal.prior (slot 7) 8) by
    simp only [Eval,LaverReflection.trace,tape,two,three,someLt,everyLt,someF,each,eqn,both,
      less,arr,sat_and,sat_ex,sat,LaverReflection.tag,List.foldr,cons,digit,N,inc,plus,power,times,val]
    exact e
  refine ⟨pair B (pair (S n) c),B,S n,c,rfl,hB,hc,⟨n,lt_succ_self _,rfl,last⟩,?_⟩
  intro i hi
  obtain ⟨r,hr,t⟩ := rows i hi
  exact ⟨r,hr.1,hr,(Internal.step_ok ..).mpr t⟩
end

namespace Interpretation
variable (V : Interpretation M X)

/-- Only bounded formulas remain here. All witnesses of a realization
must be obtained in the same realization as the parameters. -/
def Realize : Prop :=
  ∀ a n p q f, Prov Sequence.Rule (tag 3 [a,n,p,q]) →
    Prov Tr.rules (tag 1 [n,q,f]) → V.Hit n f → ∃ s, Drops s n a ∧ Holds p s

structure Work (k : Kind) (B : M) : Prop where
  inhabited : ∃ s, V.good s
  theory : V.ZFData k
  schemes : V.Widths k B
  rowDef : Definable (V.CheckRow k)
  hitDef : Definable₂ V.Hit
  realize : V.Realize

theorem witness {B u f : M} (W : V.Work k B)
    (inst : Sequence.Instance b a u) (tr : Prov Tr.rules (tag 2 [num 0,u,f]))
    (trueZF : V.TrueAtAll f) : LTF.H.Payload b a := by
  obtain ⟨n,p,q,rfl,rfl,sub⟩ := inst
  obtain ⟨s,g⟩ := W.inhabited
  have initial : V.Hit (num 0) f :=
    ⟨s,g,fun i h => False.elim (not_lt_zero i h),trueZF _ g⟩
  obtain ⟨v,d,t⟩ := V.open_block W.hitDef tr initial
  rw [zero_add] at d t
  obtain ⟨z,tail,hit⟩ := W.realize a n p q v sub d t
  exact ⟨z,n,p,rfl,tail,hit⟩

end Interpretation

/-- Demand a work interpretation separately for each bound in the
outer model. Its carrier, names and admissible assignments can depend on B. -/
def Construction (k : Kind) : Prop :=
  ∀ (M : Type) [Ops M] [IsPA M], sat (Internal.empty (M:=M)) Tot →
    ∀ B : M, lt (num 1) B →
      ∃ (X : Type) (V : Interpretation M X), V.Work k B

theorem readback (C : Construction k) : ReadBack k := by
  intro A _ _ tot b a d u f evidence
  obtain ⟨inst,tr,pr⟩ := evidence
  obtain ⟨B,l,c,tape,i,hi,_,rt⟩ := (F1PA.ZF.code_iff k f).mp ⟨d,pr⟩
  obtain ⟨X,V,W⟩ := C A tot B tape.1
  have valid := V.row5 (V.sound_row W.theory W.schemes W.rowDef tape hi rt)
  have payload := V.witness W ((Internal.instance_iff ..).mp inst)
    ((Tr.translate_iff ..).mp tr) valid
  exact evaluation payload.trace

theorem positive (C : Construction .cone) : Laver.Arith.PA (Tot.imp (RF .seg)) :=
  compose ((lower_iff .cone).mpr (readback C)) reflection_translation

theorem assemble (C : Construction .cone) (z : ZFRun) : Target :=
  remaining (readback C) z

end
end F1PA.Reading

