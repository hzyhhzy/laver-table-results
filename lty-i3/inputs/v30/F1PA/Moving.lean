import F1PA.OrbitStep

/-! Movement of the critical orbit and nondecrease on all ordinals
below l, by Foundation and by induction on the internal omega. -/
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

def downZ (a f : T) := exZ fun t => atZ f a t ∧ₛ memZ t a

theorem down_cut (U : PureZF r) (l f : X) :
    ∃ D, ∀ a, r a D ↔ r a l ∧ ∃ y, At r f a y ∧ r y a := by
  apply cut U l (i:=N 2) (s:=fun _ => f) (φ:=downZ (N 0) (N 1))
  intro x; apply View.ex; intro y
  apply View.both
  · exact view_At ⟨by decide,rfl⟩ ⟨by decide,rfl⟩ Slot.top
  exact View.mem Slot.top ⟨by decide,rfl⟩

theorem irreflexive (U : PureZF r) (a : X) : ¬r a a := by
  intro e
  obtain ⟨p,d⟩ := pair U a a
  obtain ⟨x,hx,min⟩ := foundation U d.left
  have q : x = a := ((d x).mp hx).elim id id
  subst x
  exact min a e hx

theorem Elem.nondecreasing (U : PureZF r) (L : Level r l v) (T : Trans r l)
    (E : Elem r f v v) (d : r x l) (p : At r f x y) : ¬r y x := by
  intro down
  obtain ⟨D,hD⟩ := down_cut U l f
  obtain ⟨a,ha,no⟩ := foundation U ((hD x).mpr ⟨d,y,p,down⟩)
  obtain ⟨al,b,ab,ba⟩ := (hD a).mp ha
  have bl := T a al b ba
  obtain ⟨c,bc⟩ := E.1.1.get (L.contains U T b bl)
  exact no b ba ((hD b).mpr ⟨bl,c,bc,E.preserves U bc ab ba⟩)

def risesZ (t k : T) := exZ fun u => exZ fun x => exZ fun y =>
  succZ t u ∧ₛ atZ k t x ∧ₛ atZ k u y ∧ₛ memZ x y
def Rises (r : X → X → Prop) (t k : X) :=
  ∃ u x y, Succ r t u ∧ At r k t x ∧ At r k u y ∧ r x y

theorem rise_cut (U : PureZF r) (w k : X) :
    ∃ D, ∀ t, r t D ↔ r t w ∧ Rises r t k := by
  apply cut U w (i:=N 2) (s:=fun _ => k) (φ:=risesZ (N 0) (N 1))
  intro t
  apply View.ex; intro u; apply View.ex; intro x; apply View.ex; intro y
  apply View.both (view_Succ ⟨by decide,rfl⟩ Slot.top.wk.wk)
  apply View.both (view_At ⟨by decide,rfl⟩ ⟨by decide,rfl⟩ Slot.top.wk)
  apply View.both (view_At ⟨by decide,rfl⟩ Slot.top.wk.wk Slot.top)
  exact View.mem Slot.top.wk Slot.top

namespace Core
variable (C : Core r w l v j k p) (A : Presentation r w M)
include C
theorem rises (n : M) : Rises r (A.bar n) k := by
  have E := C.2.2.2.2.1
  have K := C.orbit.1
  apply A.induction_cut (fun t => Rises r t k) (rise_cut A.U w k) _ _ n
  · obtain ⟨o,a,e,ka,_,moved,_⟩ := C.orbit.2.1
    have eq := e.unique A.U A.zero
    subst o
    obtain ⟨x,y,kx,ky,jx⟩ := C.next_orbit A (num 0)
    have q := K.1.unique ka kx
    subst a
    refine ⟨_,x,y,A.next _,kx,ky,?_⟩
    rcases C.2.1.1.2.2 x (K.2 _ _ kx) y (K.2 _ _ ky) with h|rfl|h
    · exact h
    · exact (moved jx).elim
    · exact (E.nondecreasing A.U C.2.2.2.1 C.2.1.1.1 (K.2 _ _ kx) jx h).elim
  · rintro i ⟨u,x,y,s,kx,ky,xy⟩
    have e := s.unique A.U (A.next i)
    subst u
    obtain ⟨a,b,ka,kb,jx⟩ := C.next_orbit A i
    obtain ⟨c,z,kc,kz,jy⟩ := C.next_orbit A (S i)
    have q := K.1.unique ka kx
    have q' := K.1.unique kb ky
    have q'' := K.1.unique kc ky
    subst a; subst b; subst c
    exact ⟨_,_,_,A.next _,ky,kz,E.preserves A.U jx jy xy⟩
end Core

def matchedZ (t w k g : T) :=
  inSet w fun n => notZ (memZ n t) ∧ₛ exZ fun a => atZ k t a ∧ₛ atZ g n a
def Matched (r : X → X → Prop) (t w k g : X) :=
  ∃ n, r n w ∧ ¬r n t ∧ ∃ a, At r k t a ∧ At r g n a

theorem match_cut (U : PureZF r) (w k g : X) :
    ∃ D, ∀ t, r t D ↔ r t w ∧ Matched r t w k g := by
  apply cut U w (i:=N 4) (s:=setAt (setAt (fun _ => w) 2 k) 3 g)
    (φ:=matchedZ (N 0) (N 1) (N 2) (N 3))
  intro t; apply View.ex; intro n
  apply View.both (View.mem Slot.top ⟨by decide,rfl⟩)
  apply View.both (View.mem Slot.top ⟨by decide,rfl⟩).neg
  apply View.ex; intro a
  apply View.both (view_At ⟨by decide,rfl⟩ ⟨by decide,rfl⟩ Slot.top)
  exact view_At ⟨by decide,rfl⟩ Slot.top.wk Slot.top

end
end F1PA.Sets
