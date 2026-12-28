import F1PA.Moving

/-! A smaller interface to the member-trace calculation. No stopping
claim, search termination, orbit indexing or iterate shift is part of it. -/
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

open LTF.A.Model (lt_trichotomy not_lt_zero succ_le_of_lt zero_lt_succ)
structure Levels (r : X → X → Prop) (w l k p : X) where
  graph : X
  maps : Maps r graph w l
  initial : ∀ o x, Empty r o → At r graph o x → At r k o x
  strict : ∀ {a b x y}, At r graph a x → At r graph b y → r a b → r x y
  closed : ∀ {i f a x y}, At r p i f → At r graph a x → At r f x y → ∃ b, At r graph b y

def Detects (A : Presentation r w M) (T : Levels r w l k p) :=
  ∀ i b z c f x y t, At r p (A.bar i) f → At r T.graph (A.bar b) x →
    At r f x y → At r T.graph (A.bar z) t → Machine.Query i b z c →
    (lt c (Machine.size z) ↔ r y t)

def TraceData : Prop :=
  ∀ (X : Type) (r : X → X → Prop) (w l v j k p : X), Core r w l v j k p →
    ∀ (M : Type) [Ops M] [IsPA M] (A : Presentation r w M),
    ∃ T : Levels r w l k p, Detects A T

namespace Levels
variable (T : Levels r w l k p) (C : Core r w l v j k p)
    (A : Presentation r w M)
def gamma (b : M) : X := Classical.choose (T.maps.1.get (A.mem b))
theorem at_gamma (b : M) : At r T.graph (A.bar b) (T.gamma A b) :=
  Classical.choose_spec (T.maps.1.get (A.mem b))

theorem inside (b : M) : r (T.gamma A b) l := T.maps.2 _ _ (T.at_gamma A b)
theorem grows {a b : M} (h : lt a b) : r (T.gamma A a) (T.gamma A b) :=
  T.strict (T.at_gamma A _) (T.at_gamma A _) ((A.order _ _).mpr h)

variable [IsPA M]

theorem compare {a b : M} (h : r (T.gamma A a) (T.gamma A b)) : lt a b := by
  rcases lt_trichotomy a b with d|rfl|d
  · exact d
  · exact (irreflexive A.U _ h).elim
  · obtain ⟨q,hq⟩ := pair A.U (T.gamma A a) (T.gamma A b)
    obtain ⟨x,hx,no⟩ := foundation A.U hq.left
    rcases (hq _).mp hx with rfl|rfl
    · exact (no _ (T.grows A d) hq.right).elim
    · exact (no _ h hq.left).elim

include C
theorem matched (n : M) : Matched r (A.bar n) w k T.graph := by
  apply A.induction_cut (fun a => Matched r a w k T.graph) (match_cut A.U w k T.graph) _ _ n
  · have g := T.at_gamma A (num 0)
    exact ⟨_,A.mem _,A.zero _,_,T.initial _ _ A.zero g,g⟩
  · rintro i ⟨a,aw,no,x,kx,gx⟩
    obtain ⟨b,rfl⟩ := A.full _ aw
    have ib := le_of_not_lt (fun h => no ((A.order _ _).mpr h))
    obtain ⟨x',y,kx',ky,jx⟩ := C.next_orbit A i
    have e := C.orbit.1.1.unique kx' kx
    subst x'
    obtain ⟨a,ga⟩ := T.closed (C.power_zero A) gx jx
    have aw := T.maps.1.dom ga
    obtain ⟨d,rfl⟩ := A.full _ aw
    obtain ⟨u,z,t,iu,kz,kt,zt⟩ := C.rises A i
    have eq := iu.unique A.U (A.next i)
    subst u
    have ez := C.orbit.1.1.unique kz kx
    have et := C.orbit.1.1.unique kt ky
    subst z; subst t
    have xy := T.maps.1.unique gx (T.at_gamma A b)
    have yy := T.maps.1.unique ga (T.at_gamma A d)
    rw [xy,yy] at zt
    have bd := T.compare A zt
    exact ⟨_,aw,fun h => not_lt_of_le (succ_le_of_lt (lt_of_le_of_lt ib bd))
      ((A.order _ _).mp h),_,ky,ga⟩

theorem index_exists (n : M) :
    ∃ b, le n b ∧ At r k (A.bar n) (T.gamma A b) := by
  obtain ⟨x,hx,no,a,ka,ga⟩ := T.matched C A n
  obtain ⟨b,rfl⟩ := A.full _ hx
  exact ⟨b,le_of_not_lt (fun h => no ((A.order _ _).mpr h)),
    T.maps.1.unique ga (T.at_gamma A b) ▸ ka⟩

theorem action {i : M} (b : M) (d : At r p (A.bar i) f) :
    ∃ t, le b t ∧ At r f (T.gamma A b) (T.gamma A t) := by
  have E := C.element A d
  have L := C.2.2.2.1
  have tr := C.2.1.1.1
  have bl := T.inside A b
  obtain ⟨y,fy⟩ := E.1.1.get (L.contains A.U tr _ bl)
  obtain ⟨z,gz⟩ := T.closed d (T.at_gamma A b) fy
  obtain ⟨t,rfl⟩ := A.full _ (T.maps.1.dom gz)
  have eq := T.maps.1.unique gz (T.at_gamma A t)
  subst y
  exact ⟨t,le_of_not_lt (fun e => E.nondecreasing A.U L tr bl fy (T.grows A e)),fy⟩

theorem search (D : Detects A T) {i : M} (b : M) (d : At r p (A.bar i) f) :
    ∃ t, le b t ∧ Machine.First i b (S t) ∧ At r f (T.gamma A b) (T.gamma A t) := by
  obtain ⟨t,bt,act⟩ := T.action C A b d
  have test {z c : M} (q : Machine.Query i b z c) : lt c (Machine.size z) ↔ lt t z :=
    (D _ _ _ _ _ _ _ _ d (T.at_gamma A _) act (T.at_gamma A _) q).trans
      ⟨T.compare A,T.grows A⟩
  have bs := le_of_lt (lt_succ.mpr bt)
  obtain ⟨c,q,_⟩ := Machine.query_total i bs
  refine ⟨t,bt,⟨⟨bs,?_⟩,c,q,(test q).mpr (lt_succ_self t)⟩,act⟩
  intro z bz zs
  obtain ⟨e,qe,_,bound⟩ := Machine.query_total i bz
  rcases bound with l|rfl
  · exact (not_lt_of_le (lt_succ.mp zs) ((test qe).mp l)).elim
  · exact qe

theorem critical (D : Detects A T) : Nonempty (Critical A.arithmetic l k p) := by
  let c (n : M) := Classical.choose (T.index_exists C A n)
  have e (n : M) : le n (c n) ∧ At r k (A.bar n) (T.gamma A (c n)) :=
    Classical.choose_spec (T.index_exists C A n)
  refine ⟨⟨T.gamma A,c,⟨_,T.maps.1,T.at_gamma A⟩,T.inside A,T.grows A,
    fun n => (e n).1,fun n => (e n).2,?_,?_⟩⟩
  · exact fun i n f h d => C.shift A h d (e _).2 (e _).2
  · intro i b f hb d
    obtain ⟨t,bt,q,act⟩ := T.search C A D b d
    exact ⟨t,lt_of_lt_of_le hb bt,q,act⟩

end Levels

theorem critical_of_tables (h : TraceData) : Lemma24 := by
  intro X r w l v j k p C M _ _ A
  obtain ⟨T,D⟩ := h X r w l v j k p C M A
  exact T.critical C A D

end
end F1PA.Sets

namespace F1PA
theorem upper_of_tables (T : Sets.TraceData) : Laver.Arith.PA ((RF .seg).imp Tot) :=
  Span.reflection (Sets.critical_of_tables T)
theorem from_tables (C : Reading.Construction .cone) (T : Sets.TraceData) : Target :=
  main_of_constructions C (Sets.critical_of_tables T)
end F1PA
