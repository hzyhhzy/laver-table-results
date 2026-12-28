import YarnI3.Offset

/-! Reindex the set-valued family by ordered pairs of internal naturals. Exact membership includes all representatives of each ordered pair. -/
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
variable {M I : Type} [Ops M] {w v k u b f g x y z l D V : X} {Γ : Scope I X}
  {A : F1PA.Sets.Presentation r w M}

def Tabulates (A : F1PA.Sets.Presentation r w M) (table : X) (rows : M → M → X) :=
  ∀ i n y, (∃ s, OP r s (A.bar i) (A.bar n) ∧ At r table s y) ↔ y = rows i n

theorem regroup (A : F1PA.Sets.Presentation r w M) (F : Frame r V)
    (m : ∀ i, r (A.bar i) V) (u : Maps r g w V) {rows : M → M → X}
    (read : ∀ i n, At r g (A.bar (index i n)) (rows i n)) :
    ∃ t, Tabulates A t rows := by
  obtain ⟨t,h⟩ := (table_def A g).set A.U V
  refine ⟨t,fun i n y => ?_⟩
  constructor
  · rintro ⟨s,d,p,e,k⟩
    obtain ⟨_,a,b,q,z,o,j,c⟩ := (h _).mp e
    obtain ⟨rfl,rfl⟩ := k.inj j
    obtain ⟨e₁,e₂⟩ := d.inj o
    obtain rfl := A.inj e₁
    obtain rfl := A.inj e₂
    exact u.1.unique c (read _ _)
  rintro rfl
  obtain ⟨s,d⟩ := ordered A.U (A.bar i) (A.bar n)
  obtain ⟨p,o⟩ := ordered A.U s (rows i n)
  exact ⟨s,d,p,(h p).mpr ⟨F.op_mem (F.op_mem (m _) (m _) d) (u.2 _ _ (read i n)) o,
    i,n,s,_,d,o,read i n⟩,o⟩

theorem Tabulates.entry {rows : M → M → X} (h : Tabulates A f rows)
    (G : Grid A) (e : G.table = f) (i n : M) (y : X) :
    G.entry i n y ↔ y = rows i n := by
  unfold Grid.entry
  rw [e]
  exact h _ _ _

end Interval

end
end YarnI3
