import YarnI3.Fixation

/-! The ordinary label quotient. Representatives need not be canonically chosen. All ordinary relations below are independent of that choice. -/
namespace YarnI3
open YarnI3.Dyadic F1PA.Machine Scene LTF.HUGE.Finite Label
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {H : Periods} {P Q S T : Domain H} {W : Scene H} {i j k : W.Ix}
  {n m a q : Nat}

namespace SortOf
variable {A B C D : SortOf H} {u : Coordinated P}

def Obj (u : Coordinated P) := Quotient (Env.setoid u)

namespace Env

def point (x : Raw u) : Obj u := Quotient.mk (setoid u) x
theorem eq_point {x y : Raw u} : x.point = y.point ↔ x.Equiv y :=
  ⟨Quotient.exact,Quotient.sound (s := setoid u)⟩

theorem Same.symm {x y : Raw u} (a : x.Same y) : y.Same x := u.mono a fun _ e => e.symm
theorem Same.trans {x y z : Raw u} (a : x.Same y) (b : y.Same z) : x.Same z :=
  u.mono (u.and a b) fun _ t => t.1.trans t.2
theorem Same.refl (x : Raw u) : x.Same x := u.always fun _ => rfl

theorem Same.lower {x y a b : Raw u} (p : x.Same a) (q : y.Same b) : x.Lower y ↔ a.Lower b :=
  u.local_congr (u.mono (u.and p q) fun _ e => iff_of_eq (congrArg₂ Cell.below e.1 e.2))

theorem Same.le {x y a b : Raw u} (p : x.Same a) (q : y.Same b) : x.AtMost y ↔ a.AtMost b :=
  u.local_congr (u.mono (u.and p q) fun _ e => iff_of_eq (congrArg₂ Cell.le e.1 e.2))

theorem Same.congr {x y a b : Raw u} (p : x.Same a) (q : y.Same b) : x.Same y ↔ a.Same b :=
  ⟨fun h => p.symm.trans (h.trans q),fun h => p.trans (h.trans q.symm)⟩

end Env

namespace Obj
variable (x y z : Obj u)
theorem onto : ∃ a : Raw u, a.point = x := Quotient.exists_rep x
def rep := Classical.choose x.onto
@[simp] theorem point_rep : x.rep.point = x := Classical.choose_spec x.onto
theorem rep_eq (a : Raw u) : a.point.rep.Equiv a := Env.eq_point.mp (point_rep _)

def place := x.rep.place
def R := x.rep.R y.rep z.rep
def Lower := x.rep.Lower y.rep
def AtMost := x.rep.AtMost y.rep
def Same := x.rep.Same y.rep
def child (o x y : Obj u) := Env.child o.rep x.rep y.rep
def Num (p : Option Nat → Prop) := x.rep.HasNumber p

theorem eq_iff : x = y ↔ x.rep.Equiv y.rep := by rw [← Env.eq_point,x.point_rep,y.point_rep]

theorem read_at (x y z : Raw u) : x.point.R y.point z.point ↔ x.R y z :=
  (rep_eq x).read (rep_eq y) (rep_eq z)
theorem below_at (x y : Raw u) : x.point.Lower y.point ↔ x.Lower y :=
  (rep_eq x).lower (rep_eq y)
theorem le_at (x y : Raw u) : x.point.AtMost y.point ↔ x.AtMost y :=
  Env.Same.le (rep_eq x).1 (rep_eq y).1
theorem same_at (x y : Raw u) : x.point.Same y.point ↔ x.Same y :=
  Env.Same.congr (rep_eq x).1 (rep_eq y).1
theorem child_at (x y z : Raw u) : x.point.child y.point z.point ↔ Env.child x y z :=
  (rep_eq y).child (rep_eq z) (rep_eq x)
theorem num_at (x : Raw u) (p : Option Nat → Prop) : x.point.Num p ↔ x.HasNumber p :=
  u.local_congr (u.mono (rep_eq x).2.1 fun _ e => iff_of_eq (congrArg p e))

theorem same_rfl : x.Same x := Env.Same.refl _
theorem free : u.Free x.place := x.rep.free

end Obj

end SortOf

end
end YarnI3
