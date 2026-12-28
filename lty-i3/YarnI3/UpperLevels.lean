import YarnI3.UpperMarks

/-! Inside any possibly nonstandard model with the rank embedding, the levels can be chosen to be limits and the entire first-hit relation is total. -/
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

namespace Upper
open LTF.A.Model (Ops IsPA num S le lt zero_le lt_succ_self le_refl lt_of_le_of_lt
  lt_of_lt_of_le lt_trans le_trans le_of_lt lt_irrefl)
open F1PA.Machine (size)
variable {M : Type} [Ops M] [IsPA M] {w l v j k p g x y z : X}
  {A : F1PA.Sets.Presentation r w M} {i a b m n : M}

variable (C : Core r w l v j k p) (A : F1PA.Sets.Presentation r w M)

include C

theorem marked :
    ∃ T : Levels r w l k p, Detects A T ∧ ∀ b, Limit r (T.gamma A b) := by
  obtain ⟨F,B⟩ := family_limits C A
  obtain ⟨G,H⟩ := (F.sections C).merge C.2.2.1 C.2.1.1.1
  have closed : ∀ {i f a x y}, At r p i f → At r G a x → At r f x y → ∃ b, At r G b y := by
    intro i f a x y d q u
    obtain ⟨i',rfl⟩ := A.full i (C.powers.1.dom d)
    obtain ⟨b,rfl⟩ := A.full a (H.maps.1.dom q)
    obtain ⟨t,g,_⟩ := H.image C d q u
    exact ⟨_,g⟩
  let T : Levels r w l k p := ⟨G,H.maps,H.first,H.strict,closed⟩
  refine ⟨T,?_,?_⟩
  · intro i b z c f x y t d q u l query
    obtain ⟨a,ga,v⟩ := H.image C d q u
    have e : y = T.gamma A a := H.unique ga (T.at_gamma A _)
    have e' : t = T.gamma A z := H.unique l (T.at_gamma A _)
    rw [e,e']
    exact (v.hits query).trans ⟨T.grows A,T.compare A⟩
  intro b
  obtain ⟨g,hg,u⟩ := (H.at_iff ..).mp (T.at_gamma A b)
  exact B _ hg _ _ u

include A in
theorem first_all (i b : M) : ∃ t, F1PA.Machine.First i b (S t) := by
  obtain ⟨T,D,_⟩ := marked C A
  obtain ⟨f,d⟩ := C.powers.1.get (A.mem i)
  obtain ⟨t,_,q,_⟩ := T.search C A D b d
  exact ⟨t,q⟩

end Upper

end
end YarnI3
