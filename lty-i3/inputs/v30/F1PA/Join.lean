import F1PA.Displace

/-! Glue the generated instance of the numeral scheme to the *literal*
translation of the interval certificate, then read that certificate back
using exactly RF .seg. -/
namespace F1PA
open LTF.A.Model
open Laver.Arith (Form PA Proof)
open Internal (values push empty named filled)
noncomputable section
namespace Span
variable {M : Type} [Ops M] [IsPA M]

theorem generate (D : Sets.Lemma24) (x : M) :
    ∃ d u q, Internal.receives .seg (val empty code) (named (S x)) d u q := by
  obtain ⟨a,u,g,na,fa,w,tr,_,fg,link⟩ := ZF.link (S x)
  have step := ZF.instance_of_pure (derivation D) na
  have proof := ZF.relocate fa fg link step
  obtain ⟨d,checked⟩ := (ZF.code_iff .seg _).mpr proof
  exact ⟨d,filled u interval,output g,Internal.fill_instance interval w,result tr,checked⟩

def arguments : Laver.Arith.Term 1 :=
  LaverReflection.cons (LaverReflection.inc (LaverReflection.slot 0)) (LaverReflection.N 0) 1

theorem verified_pa (D : Sets.Lemma24) :
    PA (.all (specialize2 (verified .seg) code.lift arguments)) := by
  apply completeness
  intro A _ _ x
  obtain ⟨d,u,q,h⟩ := generate D x
  rw [Internal.specialization,Internal.val_push,verified,sat_ex]
  exact ⟨d,(Internal.check_iff ..).mpr ⟨u,q,h⟩⟩

theorem decode_pa :
    Proof [] ((specialize2 Eval code.lift arguments).imp Halt) := by
  apply Internal.complete₁
  intro A _ _ x
  rw [sat,Internal.specialization,Internal.val_push]
  exact read x

theorem reflection (D : Sets.Lemma24) : PA ((RF .seg).imp Tot) := by
  apply completeness
  intro M _ _ g x
  obtain ⟨d,u,q,h⟩ := generate D x
  exact read x ((Internal.rf_correct .seg).mp g _ _ d u q h)
end Span

/-- Two sufficient conditions, one for each direction. See Reverse.lean for the second. -/
theorem main_of_constructions (C : Reading.Construction .cone) (D : Sets.Lemma24) : Target :=
  Proof.pair (Reading.positive C) (Span.reflection D)

end
end F1PA
