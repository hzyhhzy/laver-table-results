import YarnI3.WidthRows

/-! Use v30's stable pieces, internally elementary union, cofinal graphs and descent exclusion. No external induction over indices is needed. -/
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
open LTF.A.Model (Ops IsPA num add S mul lt le pair pow le_refl le_trans zero_le lt_succ_self)
variable {M I : Type} [Ops M] {w v k u b f g x y z l V : X} {Γ : Scope I X}
  {A : F1PA.Sets.Presentation r w M}

namespace Scheme
variable (D : Scheme A) [IsPA M]

theorem geometry (B : D.Peak) (L : D.Levels) :
    F1PA.Sets.Grid.Geometry (rows B L) B.chain := by
  refine ⟨B.big,D.source,D.target,B.inside,D.frame,
    fun _ _ _ => ⟨_,(D.entry _ _ _ _).mpr rfl⟩,?_,?_,?_⟩
  · intro i n f h x p
    rw [(D.entry _ _ _ _).mp h]
    exact D.fixed i n x p
  · intro i n f g b h m e x y z u a t
    rw [(D.entry _ _ _ _).mp h,(D.entry _ _ _ _).mp m,(D.entry _ _ _ _).mp e]
    exact D.square i n x y z u a (B.rankBelow _ t)
  intro i t o
  obtain ⟨u,z,h,k,e⟩ := D.application i t (add t o) (LTF.A.Model.le_add_right ..)
  exact ⟨add t o,LTF.A.Model.le_add_left ..,_,_,_,u,z,(D.entry _ _ _ _).mpr rfl,
    (D.entry _ _ _ _).mpr rfl,(D.entry _ _ _ _).mpr rfl,h,k,e⟩

include D

theorem has_geometry : HasGeometry r (A.bar (num 1)) := by
  obtain ⟨B⟩ := D.peak
  obtain ⟨L⟩ := D.levels
  exact ⟨w,B.l,B.v,B.k,M,inferInstance,inferInstance,A,num 1,D.grid L.high,rows B L,B.chain,
    rfl,D.geometry B L⟩

theorem has_seg : HasSeg r (A.bar (num 1)) := by
  have e : ¬Empty r (A.bar (num 1)) :=
    fun h => h _ ((A.order (num 0) _).mpr LTF.A.Model.zero_lt_one)
  exact (D.has_geometry.rows.grid e).seg e

end Scheme

end Interval

end
end YarnI3
