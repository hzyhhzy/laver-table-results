import F1PA.TraceData
import F1PA.Valuation

/-! The critical orbit is strictly increasing at all indices of the
inner model. Thus every image under a right power fits in a sufficiently
high critical section, simultaneously with any prescribed parameters. -/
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
def tallerZ (u k x : T) := exZ fun y => atZ k u y ∧ₛ memZ x y
def taller (r : X → X → Prop) (u k x : X) := ∃ y, At r k u y ∧ r x y
def retainZ (u k x a : T) := notZ (memZ u a) →ₛ tallerZ u k x
def retain (r : X → X → Prop) (u k x a : X) := ¬ r u a → taller r u k x

theorem retain_cut (U : PureZF r) (w k x a : X) :
    ∃ D, ∀ u, r u D ↔ r u w ∧ retain r u k x a := by
  apply cut U w (i:=N 4) (s:=setAt (setAt (fun _ => k) 2 x) 3 a)
    (φ:=retainZ (N 0) (N 1) (N 2) (N 3))
  intro u
  apply View.imp (View.mem ⟨by decide,rfl⟩ ⟨by decide,rfl⟩).neg
  apply View.ex; intro y
  exact (view_At ⟨by decide,rfl⟩ ⟨by decide,rfl⟩ Slot.top).both
    (View.mem ⟨by decide,rfl⟩ Slot.top)

namespace Core
variable (C : Core r w l v j k p) (A : Presentation r w M) [IsPA M]
include C
theorem later {m n : M} (h : le m n) (b : taller r (A.bar m) k x) :
    taller r (A.bar n) k x := by
  suffices retain r (A.bar n) k x (A.bar m) from this (fun e => not_lt_of_le h ((A.order _ _).mp e))
  apply A.induction_cut (fun u => retain r u k x (A.bar m)) (retain_cut A.U w k x (A.bar m)) _ _ n
  · intro d
    have e := LTF.A.Model.le_antisymm (zero_le m)
      (le_of_not_lt (fun q => d ((A.order _ _).mpr q)))
    exact e.symm ▸ b
  · intro i ih d
    have mi := le_of_not_lt (fun q => d ((A.order _ _).mpr q))
    rcases mi with l|e
    · obtain ⟨a,ka,xa⟩ := ih (fun q => not_lt_of_le (lt_succ.mp l) ((A.order _ _).mp q))
      obtain ⟨u,c,e,s,kc,ke,ce⟩ := C.rises A i
      have eq := s.unique A.U (A.next i)
      have ac := C.orbit.1.1.unique ka kc
      subst u; subst c
      exact ⟨e,ke,C.2.1.1.2.1 _ (C.orbit.1.2 _ _ ke) _ ce _ xa⟩
    · exact e ▸ b

theorem above (xl : r x l) (m : M) :
    ∃ n, lt m n ∧ taller r (A.bar n) k x := by
  obtain ⟨a,aw,b,kb,xb⟩ := C.orbit.2.2.2 x xl
  obtain ⟨t,rfl⟩ := A.full _ aw
  exact ⟨S (add m t),lt_succ.mpr (le_add_right _ _),
    C.later A (le_of_lt (lt_succ.mpr (le_add_left _ _))) ⟨b,kb,xb⟩⟩

theorem image_inside {i : M} (d : At r p (A.bar i) f) (xl : r x l) (a : At r f x y) :
    r y l := by
  obtain ⟨n,h,b,kb,xb⟩ := C.above A xl i
  obtain ⟨c,e,kc,ke,_⟩ := C.next_orbit A n
  have eq := C.orbit.1.1.unique kc kb
  subst c
  have u := C.shift A (le_of_lt h) d kb ke
  exact C.2.1.1.1 _ (C.orbit.1.2 _ _ ke) _ ((C.element A d).preserves A.U a u xb)

end Core
end
end F1PA.Sets
