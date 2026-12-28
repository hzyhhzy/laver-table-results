import F1PA.MembershipTrace

/-! Construct both the actual generator and a higher restriction with
the same trace at each positive critical height. Identify its first
diagonal point directly from the orbit axiom. -/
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

open LTF.A.Model (zero_lt_succ)

structure Generator (r : X → X → Prop) (l v j a θ U R : X) : Prop where
  level : Level r θ U
  sub : Sub r U v
  trace : MemTrace r U j R
  first : FirstDiagonal r θ R a
  higher : ∃ η V f, r θ η ∧ r η l ∧ Level r η V ∧ Sub r U V ∧
    Restricted r j V f ∧ MemTrace r U f R

namespace Core
variable (C : Core r w l v j k p) (A : Presentation r w M) [IsPA M]
include C

theorem least_diagonal {h : M} (ph : lt (num 0) h) (q : At r k (A.bar (num 0)) a)
    (s : At r k (A.bar h) b) (L : Level r b u) (T : MemTrace r u j e) :
    FirstDiagonal r b e a := by
  have ab := C.increasing A ph q s
  have bv := C.orbit.1.2 _ _ s
  have ord := C.2.1.1
  have bt := ord.2.1 _ bv
  have au := L.contains A.U bt _ ab
  have F := C.2.2.2.2.1.1.1
  obtain ⟨x,y,kx,ky,jx⟩ := C.next_orbit A (num 0)
  have xy := C.increasing A (zero_lt_succ _) kx ky
  have eq := C.orbit.1.1.unique kx q
  subst x
  refine ⟨ab,(T.at_value A.U F au au jx).mpr xy,?_⟩
  obtain ⟨o,c,em,kc,_,_,fixed⟩ := C.orbit.2.1
  have z := em.unique A.U A.zero
  subst o
  have d := C.orbit.1.1.unique kc q
  subst c
  intro t ta
  have tu := L.contains A.U bt _ (bt _ ab t ta)
  exact fun tt => irreflexive A.U t ((T.at_value A.U F tu tu (fixed t ta)).mp tt)

theorem generator {h : M} (ph : lt (num 0) h) (q : At r k (A.bar (num 0)) a)
    (s : At r k (A.bar h) b) :
    ∃ U R, Generator r l v j a b U R := by
  have ord := C.2.1.1
  have bl := C.orbit.1.2 _ _ s
  obtain ⟨η,d⟩ := C.orbit.1.1.get (A.mem (S h))
  have bη := C.increasing A (lt_succ_self _) s d
  have ηl := C.orbit.1.2 _ _ d
  obtain ⟨f,F⟩ := C.2.2.2.1.ladder
  obtain ⟨U,u⟩ := F.get bl
  obtain ⟨V,t⟩ := F.get ηl
  have L := F.lower A.U ord bl u
  have uv := F.nested ord ηl bη u t
  have J := C.2.2.2.2.1.1.1
  obtain ⟨g,G⟩ := J.truncate A.U (F.subset ord.1 ηl t)
  obtain ⟨R,T⟩ := trace_exists A.U U j
  exact ⟨U,R,L,F.subset ord.1 bl u,T,C.least_diagonal A ph q s L T,
    η,V,g,bη,ηl,F.lower A.U ord ηl t,uv,G,T.same G J uv⟩

theorem generators {h : M} (ph : lt (num 0) h) :
    ∃ a b U R, At r k (A.bar (num 0)) a ∧ At r k (A.bar h) b ∧ Generator r l v j a b U R := by
  obtain ⟨a,q⟩ := C.orbit.1.1.get (A.mem (num 0))
  obtain ⟨b,s⟩ := C.orbit.1.1.get (A.mem h)
  obtain ⟨U,R,G⟩ := C.generator A ph q s
  exact ⟨_,_,U,R,q,s,G⟩
end Core

end
end F1PA.Sets

