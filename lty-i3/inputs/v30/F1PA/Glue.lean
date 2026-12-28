import F1PA.LocalTable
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


open LTF.A.Model (add le_add_left le_add_right)
namespace Sections
variable {A : Presentation r w M} {D : Sections A l k p} {G : X} [IsPA M]

theorem Merged.image (H : D.Merged G) (C : Core r w l v j k p) {i b : M}
    (d : At r p (A.bar i) f) (q : At r G (A.bar b) x) (a : At r f x y) :
    ∃ t, At r G (A.bar t) y ∧ Machine.Valuation i b t := by
  have yl := C.image_inside A d (H.maps.2 _ _ q) a
  obtain ⟨h,hb,θ,kθ,yθ⟩ := C.above A yl (add i b)
  have bh := lt_of_le_of_lt (le_add_left i b) hb
  have ih := lt_of_le_of_lt (le_add_right i b) hb
  obtain ⟨N,θ',g,hn,e,good,sl,act⟩ := D.realize h (lt_of_le_of_lt (zero_le _) hb)
  have eq := C.orbit.1.1.unique e kθ
  subst θ'
  obtain ⟨x',qx⟩ := sl.map.1.get ((A.order _ _).mpr (lt_of_lt_of_le bh hn))
  have same := H.unique ((H.at_iff ..).mpr ⟨g,good,qx⟩) q
  subst x'
  obtain ⟨t,c,l',gt,mul,pd,nd⟩ := act i b f x y ih d qx a yθ
  exact ⟨t,(H.at_iff ..).mpr ⟨_,good,gt⟩,N,c,l',mul,pd,nd⟩

theorem Merged.complete (H : D.Merged G) (C : Core r w l v j k p) :
    ∃ T : Levels r w l k p, Detects A T := by
  have closed : ∀ {i f a x y}, At r p i f → At r G a x → At r f x y → ∃ b, At r G b y := by
    intro i f a x y d q u
    obtain ⟨i',rfl⟩ := A.full i (C.powers.1.dom d)
    obtain ⟨b,rfl⟩ := A.full a (H.maps.1.dom q)
    obtain ⟨t,g,_⟩ := H.image C d q u
    exact ⟨_,g⟩
  let T : Levels r w l k p := ⟨G,H.maps,H.first,H.strict,closed⟩
  refine ⟨T,?_⟩
  intro i b z c f x y t d q u l query
  obtain ⟨a,ga,v⟩ := H.image C d q u
  have e : y = T.gamma A a := H.unique ga (T.at_gamma A _)
  have e' : t = T.gamma A z := H.unique l (T.at_gamma A _)
  rw [e,e']
  exact (v.hits query).trans ⟨T.grows A,T.compare A⟩

end Sections

theorem tables_from_sections (L : LocalTables) : TraceData := by
  intro X r w l v j k p C M _ _ A
  obtain ⟨D⟩ := L X r w l v j k p C M A
  obtain ⟨G,H⟩ := D.merge C.2.2.1 C.2.1.1.1
  exact H.complete C

end
end F1PA.Sets

namespace F1PA

theorem upper_from_sections (L : Sets.LocalTables) : Laver.Arith.PA ((RF .seg).imp Tot) :=
  upper_of_tables (Sets.tables_from_sections L)

theorem from_sections (C : Reading.Construction .cone) (L : Sets.LocalTables) : Target :=
  from_tables C (Sets.tables_from_sections L)

end F1PA

