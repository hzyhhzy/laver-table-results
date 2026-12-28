import YarnI3.SentenceRank

/-! One common upper bound inside the yarn for every well-order derivable from a fixed sentence realized at a prescribed finite height. -/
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

open LTF.HUGE.Rows (TheoremAt plain)
open LTF.A.Model (S)
open YarnI3.Universal YarnI3.Dyadic
open scoped LTF.HUGE.Finite F1PA.Sets.World
attribute [local instance] World.pa
namespace Sentence
open ArrayRows
variable (P : Sentence) {H : Periods} {Q : YarnI3.Presentation → Prop}
  (wf : WellFounded (yarn H).lt) (h : P.Within H)

theorem permits (h : P.Within H) (p : ∀ D, Q D → P.Implies D) : Fixed.Admits H Q := by
  obtain ⟨m,v⟩ := h
  intro D d
  refine ⟨m,?_⟩
  intro J e
  obtain ⟨n,k⟩ := v J e
  exact ⟨n,p _ d (J.world n) k⟩

include wf h

theorem reliable : Plain.LogicalSound P.Implies :=
  Fixed.reliable wf (P.permits h fun _ t => t)

theorem strict (R : Plain.LogicalSound Q) (p : ∀ D, Q D → P.Implies D) :
    Plain.ordinal R < LTY H wf := by
  apply Classical.byContradiction
  intro bad
  apply P.no_abundance wf h
  intro f a k n _
  suffices ∃ U : SystemFor P.header H a (time a k) (c H (time a k + width a n)), U.Fast f by
    obtain ⟨U,g⟩ := this
    exact ⟨U.batch,g,U,rfl⟩
  apply (fast_for P.header ..).mpr
  apply Classical.byContradiction
  intro no
  apply bad
  apply WO.type_lt.mpr
  apply WO.sup_lt_iff.mpr
  let s := time a k
  let b := c H (time a k + width a n)
  refine ⟨(yarn H).pt s b,?_⟩
  rintro ⟨D,v⟩
  let d : BoundProofFor P.header := ⟨D,P.denial (p D v)⟩
  exact (budget H a).bound_of_exclusion wf (D.order (R D v)) (charge d f) s b
    (fun t => no ⟨d,t⟩)

theorem universal : Plain.ordinal (P.reliable wf h) < LTY H wf :=
  P.strict wf h _ (fun _ d => d)

theorem common : ∃ a : (yarn H).Point, ∀ D, ∀ d : P.Implies D,
    D.order (P.reliable wf h D d) ≤ ((yarn H).order wf).cut a := by
  obtain ⟨a,t⟩ := WO.sup_lt_iff.mp (WO.type_lt.mp (P.universal wf h))
  exact ⟨a,fun D d => t ⟨D,d⟩⟩

end Sentence

end
end YarnI3
