import YarnI3.Closure

/-! The quotient of numerical names. Representatives are used only up
to agreement in the selected filter. -/
namespace YarnI3
open YarnI3.Dyadic
open LTF.A.Model (Ops num add mul pow lt)
open LTF.HUGE.Finite
noncomputable section
set_option maxHeartbeats 2000000
variable {H : Periods} {P : Domain H}

structure Arithmetic (P : Domain H) where
  D : Digits P
  u : Rapid P

namespace Arithmetic

variable (A : Arithmetic P)

def rel : Setoid (Name P) where
  r := fun x y => A.u.yes (fun a => A.D.read a x = A.D.read a y)
  iseqv := ⟨fun _ => A.u.always fun _ => rfl,
    fun h => A.u.mono h fun _ t => t.symm,
    fun h k => A.u.mono (A.u.and h k) fun _ t => t.1.trans t.2⟩

def X := Quotient A.rel
def point (x : Name P) : A.X := Quotient.mk A.rel x

theorem onto (x : A.X) : ∃ y, A.point y = x := Quotient.exists_rep x
def rep (x : A.X) := Classical.choose (A.onto x)
theorem at_rep (x : A.X) : A.point (A.rep x) = x := Classical.choose_spec (A.onto x)

def atN (x : A.X) (a : Sample P) := A.D.read a (A.rep x)

def Real (x : A.X) (f : Sample P → Nat) := A.u.yes (fun a => A.atN x a = f a)

theorem point_real (x : Name P) : A.Real (A.point x) (fun a => A.D.read a x) :=
  Quotient.exact (A.at_rep (A.point x))

theorem eq_iff (x y : A.X) : x = y ↔ A.Real x (A.atN y) := by
  constructor
  · rintro rfl
    exact A.u.always fun _ => rfl
  intro h
  exact (A.at_rep x).symm.trans ((Quotient.sound (s := A.rel) h).trans (A.at_rep y))

theorem refl (x : A.X) : A.Real x (A.atN x) := (A.eq_iff _ _).mp rfl

variable {A} {x y : A.X} {f g : Sample P → Nat}

theorem Real.along (h : A.Real x f) (e : A.u.yes (fun a => f a = g a)) : A.Real x g :=
  A.u.mono (A.u.and h e) fun _ p => p.1.trans p.2

theorem Real.unique (h : A.Real x f) (k : A.Real y f) : x = y :=
  (A.eq_iff x y).mpr (h.along (A.u.mono k fun _ b => b.symm))

theorem Real.eq (h : A.Real x f) (k : A.Real y g) :
    x = y ↔ A.u.yes (fun a => f a = g a) := by
  constructor
  · rintro rfl
    exact A.u.mono (A.u.and h k) fun _ t => t.1.symm.trans t.2
  exact fun m => (h.along m).unique k

variable (A) {n : Nat}

theorem closed (F : (Fin n → Nat) → Nat) (v : Fin n → A.X) :
    ∃ y, A.Real y (fun a => F (fun i => A.atN (v i) a)) := by
  obtain ⟨z,h⟩ := A.D.standard_closed A.u F (A.rep ∘ v)
  exact ⟨_,(A.point_real z).along h⟩

theorem binary (F : Nat → Nat → Nat) (x y : A.X) :
    ∃ z, A.Real z (fun a => F (A.atN x a) (A.atN y a)) := by
  obtain ⟨z,h⟩ := A.D.binary A.u F (A.rep x) (A.rep y)
  exact ⟨_,(A.point_real z).along h⟩

theorem constant (k : Nat) : ∃ z, A.Real z (fun _ => k) := by
  obtain ⟨z,h⟩ := A.D.constant A.u k
  exact ⟨_,(A.point_real z).along h⟩

def bin (F : Nat → Nat → Nat) (x y : A.X) := Classical.choose (A.binary F x y)

instance ops : Ops A.X where
  num k := Classical.choose (A.constant k)
  add := A.bin Nat.add
  mul := A.bin Nat.mul
  pow := A.bin (· ^ ·)
  lt x y := A.u.yes fun a => A.atN x a < A.atN y a

theorem numeral (k : Nat) : A.Real (num k) (fun _ => k) := Classical.choose_spec (A.constant k)

variable {A}
theorem Real.bin (h : A.Real x f) (k : A.Real y g) (F : Nat → Nat → Nat) :
    A.Real (A.bin F x y) (fun a => F (f a) (g a)) :=
  (Classical.choose_spec (A.binary F x y)).along
    (A.u.mono (A.u.and h k) fun _ t => (congrArg (fun z => F z _) t.1).trans (congrArg (F _) t.2))

theorem Real.add (h : A.Real x f) (k : A.Real y g) :
    A.Real (add x y) (fun a => f a + g a) := h.bin k Nat.add

theorem Real.mul (h : A.Real x f) (k : A.Real y g) :
    A.Real (mul x y) (fun a => f a * g a) := h.bin k Nat.mul

theorem Real.pow (h : A.Real x f) (k : A.Real y g) :
    A.Real (pow x y) (fun a => f a ^ g a) := h.bin k (· ^ ·)

theorem Real.lt (h : A.Real x f) (k : A.Real y g) :
    lt x y ↔ A.u.yes (fun a => f a < g a) :=
  A.u.local_congr (A.u.mono (A.u.and h k) fun _ t => by rw [t.1,t.2])

end Arithmetic
end
end YarnI3
