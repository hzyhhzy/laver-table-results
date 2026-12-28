import F1PA.GraphTests

/-! Arithmetic induction on an actual set cut out of omega. It is not
assumed that every element of M is a standard numeral. -/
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

namespace Presentation
variable (A : Presentation r w M)

theorem induction_cut (P : X → Prop)
    (defP : ∃ D, ∀ x, r x D ↔ r x w ∧ P x)
    (base : P (A.bar (num 0))) (step : ∀ i, P (A.bar i) → P (A.bar (S i)))
    (n : M) : P (A.bar n) := by
  obtain ⟨D,hD⟩ := defP
  have ind : Ind r D := by
    refine ⟨⟨_,(hD _).mpr ⟨A.mem _,base⟩,A.zero⟩,?_⟩
    intro x h
    obtain ⟨m,rfl⟩ := A.full _ ((hD x).mp h).1
    exact ⟨_,(hD _).mpr ⟨A.mem _,step _ ((hD _).mp h).2⟩,A.next _⟩
  exact ((hD _).mp (((A.omega _).mp (A.mem n)) D ind)).2
end Presentation

def Shift (r : X → X → Prop) (t w k p : X) :=
  ∀ n, r n w → ¬ r n t → ∃ u a b f, Succ r n u ∧ At r k n a ∧
    At r k u b ∧ At r p t f ∧ At r f a b
def shiftZ (t w k p : T) : Z :=
  onSet w fun n => notZ (memZ n t) →ₛ exZ fun u => exZ fun a => exZ fun b => exZ fun f =>
    succZ n u ∧ₛ atZ k n a ∧ₛ atZ k u b ∧ₛ atZ p t f ∧ₛ atZ f a b

theorem shift_cut (U : PureZF r) (w k p : X) :
    ∃ D, ∀ t, r t D ↔ r t w ∧ Shift r t w k p := by
  apply cut U w (i:=N 4) (s:=setAt (setAt (fun _ => w) 2 k) 3 p)
    (φ:=shiftZ (N 0) (N 1) (N 2) (N 3))
  intro t
  apply View.all; intro n
  apply View.imp (View.mem Slot.top ⟨by decide,rfl⟩)
  apply View.imp (View.mem Slot.top ⟨by decide,rfl⟩).neg
  apply View.ex; intro u
  apply View.ex; intro a
  apply View.ex; intro b
  apply View.ex; intro f
  apply View.both
  · exact view_Succ Slot.top.wk.wk.wk.wk Slot.top.wk.wk.wk
  apply View.both
  · exact view_At ⟨by decide,rfl⟩ Slot.top.wk.wk.wk.wk Slot.top.wk.wk
  apply View.both
  · exact view_At ⟨by decide,rfl⟩ Slot.top.wk.wk.wk Slot.top.wk
  apply View.both
  · exact view_At ⟨by decide,rfl⟩ ⟨by decide,rfl⟩ Slot.top
  exact view_At Slot.top Slot.top.wk.wk Slot.top.wk

namespace Core
variable (C : Core r w l v j k p) (A : Presentation r w M)
include C
theorem orbit : Orbit r w l j k := C.2.2.2.2.2.1
theorem powers : Powers r w l v j p := C.2.2.2.2.2.2

theorem next_orbit (n : M) : ∃ a b, At r k (A.bar n) a ∧ At r k (A.bar (S n)) b ∧
    At r j a b := by
  obtain ⟨u,x,y,nu,kx,ky,jx⟩ := C.orbit.2.2.1 _ (A.mem n)
  exact ⟨x,y,kx,nu.unique A.U (A.next _) ▸ ky,jx⟩

theorem next_power (i : M) : ∃ f g, At r p (A.bar i) f ∧ At r p (A.bar (S i)) g ∧
    Elem r f v v ∧ Applied r l j f g := by
  obtain ⟨u,f,g,nu,a,b,e,h⟩ := C.powers.2.2 _ (A.mem i)
  exact ⟨f,g,a,nu.unique A.U (A.next _) ▸ b,e,h⟩

theorem power_zero : At r p (A.bar (num 0)) j := by
  obtain ⟨o,d,h⟩ := C.powers.2.1
  exact d.unique A.U A.zero ▸ h

theorem element {i : M} (d : At r p (A.bar i) f) : Elem r f v v := by
  obtain ⟨g,_,h,_,e,_⟩ := C.next_power A i
  exact C.powers.1.unique h d ▸ e

variable [IsPA M]
theorem apply_shift {i n : M} (sh : Shift r (A.bar i) w k p)
    (h : le i n) (d : At r p (A.bar i) f) (a : At r k (A.bar n) x)
    (b : At r k (A.bar (S n)) y) : At r f x y := by
  obtain ⟨u,z,t,g,s,cz,ct,pg,gt⟩ :=
    sh _ (A.mem n) (fun e => not_lt_of_le h ((A.order _ _).mp e))
  have eq := s.unique A.U (A.next _)
  subst u
  rw [C.orbit.1.1.unique a cz,C.orbit.1.1.unique b ct,C.powers.1.unique d pg]
  exact gt

theorem shifts (i : M) : Shift r (A.bar i) w k p := by
  apply A.induction_cut (fun a => Shift r a w k p) (shift_cut A.U w k p) _ _ i
  · intro t tw _
    obtain ⟨n,rfl⟩ := A.full _ tw
    obtain ⟨x,y,a,b,h⟩ := C.next_orbit A n
    exact ⟨_,x,y,j,A.next n,a,b,C.power_zero A,h⟩
  · intro i ih t tw high
    obtain ⟨n,rfl⟩ := A.full _ tw
    have h : le (S i) n := le_of_not_lt fun e => high ((A.order _ _).mpr e)
    obtain ⟨m,rfl⟩ := LTF.A.Model.pos_is_succ (lt_of_lt_of_le (LTF.A.Model.zero_lt_succ _) h)
    have low : le i m := lt_succ.mp (lt_of_lt_of_le (lt_succ_self _) h)
    obtain ⟨x,y,kx,ky,jx⟩ := C.next_orbit A m
    obtain ⟨y',z,ky',kz,jy⟩ := C.next_orbit A (S m)
    have e := C.orbit.1.1.unique ky' ky
    subst y'
    obtain ⟨f,g,pf,pg,E,L⟩ := C.next_power A i
    have F := C.apply_shift A ih low pf kx ky
    have T := C.2.2.2.1.transitive C.2.1.1.1
    have H := A.commute T C.2.2.2.2.1 E.1.1 (C.element A pg).1.1 L jx jy F
    exact ⟨_,y,z,g,A.next _,ky,kz,pg,H⟩

theorem shift {i n : M} (h : le i n) (d : At r p (A.bar i) f) (a : At r k (A.bar n) x)
    (b : At r k (A.bar (S n)) y) : At r f x y :=
  C.apply_shift A (C.shifts A i) h d a b

end Core
end
end F1PA.Sets
