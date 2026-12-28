import YarnI3.ManyCaps

/-! The same critical limit and row diagram work for every standard width covered by the caps. -/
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

namespace Interval
open LTF.A.Model (Ops IsPA num add S lt le le_refl le_trans zero_le lt_succ_self
  numeral num_inj num_lt lt_succ lt_num_iff)
variable {M : Type} [Ops M] [IsPA M] {w : X}
  {A : F1PA.Sets.Presentation r w M} {D : Scheme A} {m : Nat}

namespace Caps
variable (C : Caps D m)

theorem geometry (B : D.Peak) {d : X}
    (L : ∀ i, le i (S (num m)) → ∀ y, At r d (A.bar i) y ↔ y = C.atIndex i) :
    F1PA.Sets.Grid.Geometry (C.rows B L) B.chain := by
  refine ⟨B.big,D.source,D.target,B.inside,D.frame,
    fun _ _ _ => ⟨_,(D.entry _ _ _ _).mpr rfl⟩,?_,?_,?_⟩
  · intro i n f h x p
    rw [(D.entry _ _ _ _).mp h]
    exact D.fixed i n x p
  · intro i n f g b h q e x y z u a t
    rw [(D.entry _ _ _ _).mp h,(D.entry _ _ _ _).mp q,(D.entry _ _ _ _).mp e]
    exact D.square i n x y z u a (B.rankBelow _ t)
  intro i t o
  obtain ⟨u,z,h,k,e⟩ := D.application i t (add t o) (LTF.A.Model.le_add_right ..)
  exact ⟨add t o,LTF.A.Model.le_add_left ..,_,_,_,u,z,(D.entry _ _ _ _).mpr rfl,
    (D.entry _ _ _ _).mpr rfl,(D.entry _ _ _ _).mpr rfl,h,k,e⟩

include C

theorem realizes : HasGeometry r (A.bar (num m)) := by
  obtain ⟨B⟩ := D.peak
  obtain ⟨d,L⟩ := C.list
  exact ⟨w,B.l,B.v,B.k,M,inferInstance,inferInstance,A,num m,D.grid d,C.rows B L,B.chain,
    rfl,C.geometry B L⟩

theorem segment (p : 0 < m) : HasSeg r (A.bar (num m)) := by
  have e : ¬Empty r (A.bar (num m)) :=
    fun h => h _ ((A.order (num 0) _).mpr (num_lt.mpr p))
  exact (C.realizes.rows.grid e).seg e

end Caps

end Interval

end
end YarnI3
