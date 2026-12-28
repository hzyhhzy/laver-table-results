import YarnI3.SemanticMap

/-! Semantic transport for the standard templates of the internal rank and satisfaction predicates. -/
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

namespace SemanticMap
variable (D : SemanticMap r s)

def triple (x y z : X) : Nat → X
  | 0 => x
  | 1 => y
  | _ => z

def quad (x y z w : X) : Nat → X
  | 0 => x
  | 1 => y
  | 2 => z
  | _ => w

theorem trans (x : X) : Trans r x ↔ Trans s (D.fn x) := by
  apply D.by_template (i := N 1) (φ := LaverReflection.transZ (N 0))
    (a := fun _ => x)
  · exact view_Trans ⟨by decide,rfl⟩
  exact view_Trans ⟨by decide,rfl⟩

theorem ordinal (x : X) : Ordinal r x ↔ Ordinal s (D.fn x) := by
  apply D.by_template (i := N 1) (φ := LaverReflection.ordinal (N 0))
    (a := fun _ => x)
  · exact view_Ordinal ⟨by decide,rfl⟩
  exact view_Ordinal ⟨by decide,rfl⟩

theorem limit (x : X) : Limit r x ↔ Limit s (D.fn x) := by
  apply D.by_template (i := N 1) (φ := LaverReflection.limitZ (N 0))
    (a := fun _ => x)
  · exact view_Limit ⟨by decide,rfl⟩
  exact view_Limit ⟨by decide,rfl⟩

theorem level (x y : X) : Level r x y ↔ Level s (D.fn x) (D.fn y) := by
  apply D.by_template (i := N 2) (φ := LaverReflection.level (N 0) (N 1))
    (a := vec x y)
  · exact view_Level ⟨by decide,rfl⟩ ⟨by decide,rfl⟩
  exact view_Level ⟨by decide,rfl⟩ ⟨by decide,rfl⟩

theorem sub (x y : X) : Sub r x y ↔ Sub s (D.fn x) (D.fn y) := by
  apply D.by_template (i := N 2) (φ := LaverReflection.subSet (N 0) (N 1))
    (a := vec x y)
  · exact view_Sub ⟨by decide,rfl⟩ ⟨by decide,rfl⟩
  exact view_Sub ⟨by decide,rfl⟩ ⟨by decide,rfl⟩

theorem successor (x y : X) : Succ r x y ↔ Succ s (D.fn x) (D.fn y) := by
  apply D.by_template (i := N 2) (φ := LaverReflection.succZ (N 0) (N 1))
    (a := vec x y)
  · exact view_Succ ⟨by decide,rfl⟩ ⟨by decide,rfl⟩
  exact view_Succ ⟨by decide,rfl⟩ ⟨by decide,rfl⟩

theorem natural (x : X) : NatSet r x ↔ NatSet s (D.fn x) := by
  apply D.by_template (i := N 1) (φ := LaverReflection.natZ (N 0))
    (a := fun _ => x)
  · exact view_NatSet ⟨by decide,rfl⟩
  exact view_NatSet ⟨by decide,rfl⟩

theorem omegaSet (x : X) : Omega r x ↔ Omega s (D.fn x) := by
  apply D.by_template (i := N 1) (φ := LaverReflection.omegaZ (N 0))
    (a := fun _ => x)
  · exact view_Omega ⟨by decide,rfl⟩
  exact view_Omega ⟨by decide,rfl⟩

theorem op (x y z : X) : OP r x y z ↔ OP s (D.fn x) (D.fn y) (D.fn z) := by
  apply D.by_template (i := N 3) (φ := LaverReflection.ordered (N 0) (N 1) (N 2))
    (a := triple x y z)
  · exact view_OP ⟨by decide,rfl⟩ ⟨by decide,rfl⟩ ⟨by decide,rfl⟩
  exact view_OP ⟨by decide,rfl⟩ ⟨by decide,rfl⟩ ⟨by decide,rfl⟩

theorem atPair (x y z : X) : At r x y z ↔ At s (D.fn x) (D.fn y) (D.fn z) := by
  apply D.by_template (i := N 3) (φ := LaverReflection.atZ (N 0) (N 1) (N 2))
    (a := triple x y z)
  · exact view_At ⟨by decide,rfl⟩ ⟨by decide,rfl⟩ ⟨by decide,rfl⟩
  exact view_At ⟨by decide,rfl⟩ ⟨by decide,rfl⟩ ⟨by decide,rfl⟩

theorem maps (x y z : X) : Maps r x y z ↔ Maps s (D.fn x) (D.fn y) (D.fn z) := by
  apply D.by_template (i := N 3) (φ := LaverReflection.maps (N 0) (N 1) (N 2))
    (a := triple x y z)
  · exact view_Maps ⟨by decide,rfl⟩ ⟨by decide,rfl⟩ ⟨by decide,rfl⟩
  exact view_Maps ⟨by decide,rfl⟩ ⟨by decide,rfl⟩ ⟨by decide,rfl⟩

theorem lang (x y : X) : Lang r x y ↔ Lang s (D.fn x) (D.fn y) := by
  apply D.by_template (i := N 2) (φ := LaverReflection.language (N 0) (N 1))
    (a := vec x y)
  · exact view_Lang ⟨by decide,rfl⟩ ⟨by decide,rfl⟩
  exact view_Lang ⟨by decide,rfl⟩ ⟨by decide,rfl⟩

theorem table (x y z w : X) : Table r x y z w ↔ Table s (D.fn x) (D.fn y) (D.fn z) (D.fn w) := by
  apply D.by_template (i := N 4) (φ := LaverReflection.satisfaction (N 0) (N 1) (N 2) (N 3))
    (a := quad x y z w)
  · exact view_Table ⟨by decide,rfl⟩ ⟨by decide,rfl⟩ ⟨by decide,rfl⟩ ⟨by decide,rfl⟩
  exact view_Table ⟨by decide,rfl⟩ ⟨by decide,rfl⟩ ⟨by decide,rfl⟩ ⟨by decide,rfl⟩

theorem transport (x y z w : X) : Transport r x y z w ↔ Transport s (D.fn x) (D.fn y) (D.fn z) (D.fn w) := by
  apply D.by_template (i := N 4) (φ := LaverReflection.transport (N 0) (N 1) (N 2) (N 3))
    (a := quad x y z w)
  · exact view_Transport ⟨by decide,rfl⟩ ⟨by decide,rfl⟩ ⟨by decide,rfl⟩ ⟨by decide,rfl⟩
  exact view_Transport ⟨by decide,rfl⟩ ⟨by decide,rfl⟩ ⟨by decide,rfl⟩ ⟨by decide,rfl⟩

theorem elementary (x y z : X) : Elem r x y z ↔ Elem s (D.fn x) (D.fn y) (D.fn z) := by
  apply D.by_template (i := N 3) (φ := LaverReflection.elementary (N 0) (N 1) (N 2))
    (a := triple x y z)
  · exact view_Elem ⟨by decide,rfl⟩ ⟨by decide,rfl⟩ ⟨by decide,rfl⟩
  exact view_Elem ⟨by decide,rfl⟩ ⟨by decide,rfl⟩ ⟨by decide,rfl⟩

theorem frame (U : PureZF s) {V : X} (B : Frame r V) : Frame s (D.fn V) := by
  obtain ⟨θ,m,g⟩ := B.ht
  exact ⟨U,_,(D.limit _).mp m,(D.level _ _).mp g⟩

end SemanticMap

end
end YarnI3
