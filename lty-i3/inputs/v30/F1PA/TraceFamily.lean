import F1PA.TraceWidth

/-! Recover a coherent enumeration from a definable family of actual
finite tables. This is a sufficient condition, separate from the question
of constructing the family from the single embedding. -/
namespace F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.B.Fm (setAt)
open LTF.A.Model (Ops IsPA num S le lt)
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 4500
variable {X M : Type} [Ops M] {r : X → X → Prop} {w v l k p g f u x y z a b c e j : X}
variable {n i h : Nat} {s t : Nat → X}
open LTF.A.Model (num_lt num_inj zero_le le_of_not_lt not_lt_of_le lt_succ lt_succ_self
  lt_of_le_of_lt le_refl lt_irrefl lt_of_lt_of_le le_of_lt le_trans lt_trans)
open LaverReflection (T Z N exZ allZ inSet onSet joinZ andS impS notZ memZ eqZ atZ succZ)
local infixr:40 " ∧ₛ " => joinZ andS
local infixr:30 " →ₛ " => joinZ impS

open LTF.A.Model (lt_trichotomy two_pow_pos pow_lt_pow_two)
open LTF.B (Fm)
open LTF.B.Fm (Holds)
open Machine (size)

structure SectionData (A : Presentation r w M) (k p : X) where
  height : M
  n : M
  θ : X
  g : X
  table : MemberTable A k p height n θ g

structure TraceFamily (A : Presentation r w M) (k p : X) where
  allowed : SectionData A k p → Prop
  formula : Fm
  params : Nat → X
  define : ∀ g, Holds r (setAt params 0 g) formula ↔ ∃ d, allowed d ∧ d.g = g
  realize : ∀ h, lt (num 0) h → ∃ d, allowed d ∧ d.height = h
  restrict : ∀ d e, allowed d → allowed e → le d.height e.height →
    ∀ a, lt (num 0) a → lt a (size d.n) → lt a (size e.n) → d.table.cp a = e.table.cp a

def MemberTraces : Prop :=
  ∀ (X : Type) (r : X → X → Prop) (w l v j k p : X), Core r w l v j k p →
    ∀ (M : Type) [Ops M] [IsPA M] (A : Presentation r w M),
    Nonempty (TraceFamily A k p)

namespace TraceFamily
variable {A : Presentation r w M} (F : TraceFamily A k p) [IsPA M]

theorem agree {d e : SectionData A k p} (s : F.allowed d) (t : F.allowed e)
    (dx : At r d.g a x) (ey : At r e.g a y) : x = y := by
  obtain ⟨b,rfl,bn,rfl⟩ := d.table.to_index dx
  have bm := (A.order _ _).mp (e.table.graph.dom ey)
  have eq := e.table.graph.unique ey (e.table.list b bm)
  rw [eq]
  by_cases l : le d.height e.height
  · exact F.restrict _ _ s t l _ (two_pow_pos b) (pow_lt_pow_two bn) (pow_lt_pow_two bm)
  · have h : le e.height d.height := le_of_not_lt (fun h => l (le_of_lt h))
    exact (F.restrict _ _ t s h _ (two_pow_pos b) (pow_lt_pow_two bm) (pow_lt_pow_two bn)).symm

def sections (C : Core r w l v j k p) : Sections A l k p where
  formula := F.formula
  params := F.params
  localGraph := by
    intro g hg
    obtain ⟨d,_,rfl⟩ := (F.define _).mp hg
    exact ⟨_,d.table.slice C⟩
  compatible := by
    intro g f hg hf a x y dx ey
    obtain ⟨d,s,rfl⟩ := (F.define _).mp hg
    obtain ⟨e,t,rfl⟩ := (F.define _).mp hf
    exact F.agree s t dx ey
  realize := by
    intro h ph
    obtain ⟨d,s,rfl⟩ := F.realize h ph
    exact ⟨d.n,d.θ,d.g,d.table.width C ph,d.table.height,(F.define _).mpr ⟨d,s,rfl⟩,
      d.table.slice C,d.table.local_value C⟩

end TraceFamily

theorem sections_from_traces (H : MemberTraces) : LocalTables := by
  intro X r w l v j k p C M _ _ A
  obtain ⟨F⟩ := H X r w l v j k p C M A
  exact ⟨F.sections C⟩

end
end F1PA.Sets

namespace F1PA

theorem upper_from_traces (H : Sets.MemberTraces) : Laver.Arith.PA ((RF .seg).imp Tot) :=
  upper_from_sections (Sets.sections_from_traces H)

theorem from_traces (C : Reading.Construction .cone) (H : Sets.MemberTraces) : Target :=
  from_sections C (Sets.sections_from_traces H)

end F1PA

