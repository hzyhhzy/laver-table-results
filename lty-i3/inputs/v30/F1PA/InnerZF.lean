import F1PA.StandardMatrices
/-! From the checked outer schemes to ordinary ZF in the quotient.
Its natural numbers are not required to be the outer model. -/
namespace F1PA.Reading.Interpretation
open LTF.A.Model
open LTF.HUGE.Standard (PureZF TrueIn)
open LTF.HUGE.Standard.Template (ix View)
open LTF.B (Fm)
open LTF.B.FromTape.Source
open LTF.B.ZFHelpers (span above)
noncomputable section
set_option maxRecDepth 6600
set_option maxHeartbeats 2500000
variable {M X : Type} [Ops M] [IsPA M] {k : Kind}
variable (V : Interpretation M X)


theorem pure (e : ∃ s, V.good s) (z : V.ZFData k) : PureZF V.mem := by
  constructor
  · intro p f
    apply V.true_in e
    obtain ⟨a,b,h⟩ := f
    apply z.fixed
    refine ⟨a,b,?_⟩
    rw [val_closed,h]
    exact congrArg num (Sets.valNat StdN.empty _)
  · intro p
    apply V.true_in e
    rw [sep_code]
    have t := V.row0 (V.form_at (k:=k) p (Nat.le_refl _))
    exact V.separation_valid z t.1 t.2
  intro p
  apply V.true_in e
  rw [rep_code]
  have t := V.row0 (V.form_at (k:=k) p (Nat.le_refl _))
  exact V.replacement_valid z t.1 t.2

open LaverReflection (N)
open LTF.HUGE.Standard.Template (Slot)

theorem cone_view {s : M → X} (d : V.good s) (m : X) :
    V.holds (F1PA.ZF.body .cone) (put s (num 0) m) ↔ Sets.HasCone V.mem m := by
  have t : Slot (N 1) (standard (put s (num 0) m)) (N 0) m := ⟨by decide,here ..⟩
  exact V.view (V.update d _ _) (Sets.view_HasCone t)

theorem seg_view {s : M → X} (d : V.good s) (m : X) :
    V.holds (F1PA.ZF.body .seg) (put s (num 0) m) ↔ Sets.HasSeg V.mem m := by
  have t : Slot (N 1) (standard (put s (num 0) m)) (N 0) m := ⟨by decide,here ..⟩
  exact V.view (V.update d _ _) (Sets.view_HasSeg t)

end
end F1PA.Reading.Interpretation

