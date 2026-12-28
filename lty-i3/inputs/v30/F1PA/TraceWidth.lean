import F1PA.TraceOrder

/-! Right powers act on the local enumeration. The bound h ≤ N follows
from the ordinary critical orbit using induction *inside* the model. -/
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

open LTF.A.Model (succ_le_of_lt zero_lt_succ lt_trichotomy lt_succ_self le_antisymm)
open Machine (size)

namespace Core
variable (C : Core r w l v j k p) (A : Presentation r w M) [IsPA M]
include C
theorem increasing {i h : M} (d : lt i h) (q : At r k (A.bar i) x)
    (s : At r k (A.bar h) y) : r x y := by
  obtain ⟨u,a,b,e,qa,qb,ab⟩ := C.rises A i
  have eu := e.unique A.U (A.next i)
  have ea := C.orbit.1.1.unique qa q
  subst u; subst a
  obtain ⟨t,kt,xt⟩ := C.later A (succ_le_of_lt d) ⟨b,qb,ab⟩
  exact C.orbit.1.1.unique kt s ▸ xt
end Core

namespace MemberTable
variable {A : Presentation r w M} {h n : M} {θ : X}
    (D : MemberTable A k p h n θ g) [IsPA M] (C : Core r w l v j k p)
include D C

theorem positive (ph : lt (num 0) h) : lt (num 0) n := by
  rcases zero_le n with u|u
  · exact u
  have r' := C.increasing A ph D.base D.height
  have e := (congrArg (fun t => D.cp (size t)) u).trans D.cap
  rw [D.at_start] at e
  rw [e] at r'
  exact (irreflexive A.U θ r').elim

theorem local_value : LocalValue A p h n θ g := by
  intro i b f x y ih d q u yy
  have bn := (A.order _ _).mp (D.graph.dom q)
  have eq := D.graph.unique q (D.list _ bn)
  subst x
  obtain ⟨c,Q,pc,cn⟩ := Machine.query_total i (le_of_lt bn)
  obtain ⟨a,pow,L⟩ := Q.out.2
  have ec := D.product i a _ c _ _ ih d pow L u yy
  rcases cn with lt'|eq'
  · obtain ⟨t,tn,m,nm⟩ := Machine.binary pc lt'
    have e := D.classify C ⟨pc,.inl lt'⟩ (le_of_lt tn) m nm
    rw [←ec,e]
    exact ⟨t,c,tn,D.list t tn,Q,m,nm⟩
  · rw [eq',D.cap] at ec
    exact (irreflexive A.U θ (ec.symm ▸ yy)).elim

theorem orbit_match (ph : lt (num 0) h) (i : M) (ih : lt i h) :
    Matched r (A.bar i) w k g := by
  apply A.bounded_induction (fun u => Matched r u w k g) h (match_cut A.U w k g) _ _ i ih
  · intro _
    have at0 := D.list _ (D.positive C ph)
    rw [D.at_start] at at0
    exact ⟨_,A.mem _,A.zero _,_,D.base,at0⟩
  rintro t ht ⟨a,aw,no,x,kx,gx⟩
  obtain ⟨b,rfl⟩ := A.full _ aw
  obtain ⟨y,z,ky,kz,jy⟩ := C.next_orbit A t
  have e := C.orbit.1.1.unique ky kx
  subst y
  have zh := C.increasing A ht kz D.height
  obtain ⟨u,c,un,gu,_⟩ := D.local_value C _ b j _ z ph (C.power_zero A) gx jy zh
  have bu : lt b u := by
    have xz := C.increasing A (lt_succ_self _) kx kz
    rcases lt_trichotomy b u with d|d|d
    · exact d
    · subst u
      have eq := D.graph.unique gx gu
      exact (irreflexive A.U z (eq ▸ xz)).elim
    · have zx := (D.slice C).ordered gu gx ((A.order _ _).mpr d)
      exact (irreflexive A.U x (C.2.1.1.2.1 _ (C.orbit.1.2 _ _ kx) _ zx _ xz)).elim
  have tb := le_of_not_lt (fun s => no ((A.order _ _).mpr s))
  exact ⟨_,A.mem _,fun e => not_lt_of_le (succ_le_of_lt (lt_of_le_of_lt tb bu))
    ((A.order _ _).mp e),_,kz,gu⟩

theorem width (ph : lt (num 0) h) : le h n := by
  apply le_of_not_lt
  intro nh
  obtain ⟨x,xw,no,y,_,q⟩ := D.orbit_match C ph n nh
  exact no (D.graph.dom q)

end MemberTable
end
end F1PA.Sets

