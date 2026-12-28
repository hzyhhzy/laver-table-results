import YarnI3.TapeTranslate
import YarnI3.PlainBound

/-! The numerical and Hilbert tape predicates agree on every natural number. Their ZFC + I3 ordinals coincide. -/
namespace YarnI3
open F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.B LTF.B.Fm
open LaverReflection (N T Z)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 9800
variable {X Y U : Type} {r : X → X → Prop} {s : Y → Y → Prop} {t : U → U → Prop}

namespace Hilbert
open LTF.B.ZFHelpers
open scoped LTF.HUGE.Finite
variable {a b c d : Fm} {x y i j : Nat}

open LTF.HUGE.Rows (plain TheoremAt)

theorem checker_iff (q : Nat) :
    (∃ d, Prf .zf d q = true) ↔ TheoremAt plain q := by
  refine ⟨?_,accepted⟩
  rintro ⟨d,h⟩
  obtain ⟨t,a,_,rfl,w⟩ := Prf_iff.mp h
  apply LTF.HUGE.Standard.completeness
  intro X r U s
  exact check_sound (satisfies_of_pure U) w s

theorem complete (p : Fm) : (∃ d, Prf .zf d p.code = true) ↔ LTF.HUGE.Standard.Valid p :=
  (checker_iff _).trans (Plain.proved_iff _)

theorem consequence_iff (D : YarnI3.Presentation) :
    (∃ d, D.Proves d) ↔ Plain.Consequence D :=
  (checker_iff _).trans (Plain.i3_iff _)

theorem sound_iff : Sound ↔ Plain.LogicalSound Plain.Consequence := by
  constructor
  · intro s D h
    obtain ⟨d,t⟩ := (consequence_iff D).mpr h
    exact s ⟨D,d,t⟩
  exact fun s d => s d.D (Plain.from_checker d.valid)

def toChecked (p : {D // Plain.Consequence D}) : Checked :=
  let h := (consequence_iff p.val).mpr p.property
  ⟨p.val,h.choose,h.choose_spec⟩

theorem PTO_eq_logical (S : Sound) (R : Plain.LogicalSound Plain.Consequence) :
    PTO S = Plain.ordinal R :=
  WO.type_eq.mpr ⟨WO.type_le.mp (Plain.le_logical S R),
    WO.sup_monotone toChecked (fun _ => WO.le_refl _)⟩

end Hilbert

end
end YarnI3
