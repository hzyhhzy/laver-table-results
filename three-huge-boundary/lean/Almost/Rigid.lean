import Almost.Actor

noncomputable section
open Cardinal Set
open scoped Classical
set_option linter.unusedSectionVars false
namespace ThreeHuge.Almost.Tower
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]

open Tree Seed Seed.Obj
variable {V : Seed O} (T : Tower V)

variable {a b : V.Raw}

/- Rigidity at the last ordinary point of the ultraproduct. -/
include T in
theorem rigid_high (ha : a ∈ low ⊤) (n : a ≠ V.base)
    (d : V.j V.s ≤ (label a).d) :
    (label a).d = V.j V.s ∧ (label a).c = V.j V.s := by
  have f := (Val.var a).face
  have l := ((Val.const V V.s).le f.dom).use d
  have dw : (label a).d = V.j V.s := by
    refine (f.dom.eq (Val.const V V.s)).read ?_
    refine V.U.mono₃ (low_good ha) (((Val.var a).eq (Val.base V)).neg.use n) l ?_
    intro x h ne e
    exact le_antisymm (T.endpt.max _ ((h.scope ne).trans_le le_top)) e
  refine ⟨dw,(f.crit.eq (Val.const V V.s)).read ?_⟩
  exact V.U.mono₃ (low_good ha) (((Val.var a).eq (Val.base V)).neg.use n)
    ((f.dom.eq (Val.const V V.s)).use dw)
    fun _ h ne e => (top_rigid V.big T.endpt h ne e).trans e

include T in
theorem rigid_mul (ha : a ∈ low ⊤) (n : a ≠ V.base)
    (d : V.j V.s ≤ (label a).d) (hb : b ∈ low ⊤) :
    mul a b = clipAt (V.j V.s) b := by
  have q := (T.wideOk.sound ⊤ a ha n)
  obtain ⟨e,c⟩ := T.rigid_high ha n d
  have h := q.rigid (c.trans e.symm)
  exact (op_reduce ha n hb e.le).symm.trans (h _ (e.symm ▸ clip_low hb (V.j V.s)))

include T in
theorem rigid_clip (ha : a ∈ low ⊤) (n : a ≠ V.base)
    (d : V.j V.s ≤ (label a).d) {z : V.Ord} (e : z ≤ V.j V.s) :
    clipAt z a = V.base := by
  have f := T.wideOk.sound ⊤ a ha n
  have lt : z < ⊤ := e.trans_lt (j_mono V T.endpt.lt)
  exact (f.view z lt).off (e.trans_eq (T.rigid_high ha n d).2.symm)

end ThreeHuge.Almost.Tower
