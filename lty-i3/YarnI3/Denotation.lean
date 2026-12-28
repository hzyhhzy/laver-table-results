import YarnI3.Creating

/-! Test semantics on a common selection of synchronized realizations. Arguments may be compound projections of earlier names. -/
namespace YarnI3
open YarnI3.Dyadic F1PA.Machine Scene LTF.HUGE.Finite Label
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {H : Periods} {P Q S T : Domain H} {W : Scene H} {i j k : W.Ix}
  {n m a q : Nat} {C : Nat → Nat → Nat} {D : W.Route i j} {E : W.Route j k}

abbrev NumArg (P : Domain H) := Argument P (Domain.number H)
abbrev ObjArg (P : Domain H) := Argument P (Label.space H)
abbrev PosArg (P : Domain H) := Argument P (Cell.space H)

namespace Argument
variable (v : Argument P Q) (r : Run P)

abbrev atRun := v.value r.toSample
theorem valid : (Q r.W).ok r.i (r.U 0) (v.atRun r) := v.ok r.toSample

theorem pair_at (w : Argument P S) : (v.pair w).atRun r = (v.atRun r,w.atRun r) :=
  v.pair_value w _

def cell (x : ObjArg P) : PosArg P := x.via (locate H)
theorem cell_at (x : ObjArg P) : x.cell.atRun r = Label.cell (x.atRun r) := rfl

end Argument

namespace Coordinated
variable (u : Coordinated P)

def test (v : Argument P Q) (t : Request Q) :=
  u.yes (fun r => (t.test r.W).holds r.i r.U (v.atRun r))

theorem test_iff (v : Argument P Q) (t : Request Q) :
    u.test v t ↔ u.rapid.check v t := Iff.rfl

theorem deny (v : Argument P Q) (t : Request Q) :
    u.test v t.reject ↔ ¬ u.test v t := u.rapid.check_reject v t

theorem both (v : Argument P Q) (s t : Request Q) :
    u.test v (s.both t) ↔ u.test v s ∧ u.test v t := u.iff_and

theorem flip (v : Argument P Q) {A : Request Q} {V : Signs Q} (h : V.Complement A)
    (g : u.test v A) (b : Bool) : u.test v (V.get (!b)) ↔ ¬ u.test v (V.get b) :=
  h.get (u := u.rapid.profile v) g b

def Full (x : ObjArg P) := u.yes (fun r => Label.full r.i r.U (x.atRun r))
def Free (d : PosArg P) := u.yes (fun r => Cell.free r.i r.U (d.atRun r))
def Below (d c : PosArg P) := u.yes (fun r => Cell.below (d.atRun r) (c.atRun r))
def Le (d c : PosArg P) := u.yes (fun r => Cell.le (d.atRun r) (c.atRun r))
def Same (d c : PosArg P) := u.yes (fun r => d.atRun r = c.atRun r)

def Reads (b : Bool) (z x y : ObjArg P) :=
  u.yes (fun r => value (z.atRun r) b r.U (x.atRun r) (y.atRun r))

theorem reading_test (b : Bool) (z x y : ObjArg P) :
    u.Reads b z x y ↔ u.test (z.pair (x.pair y)) ((signs H).get b) := by
  apply u.congr
  intro r
  rw [Argument.pair_at,Argument.pair_at]
  cases b <;> exact Iff.rfl

theorem read_neg {z x y : ObjArg P} (g : u.Full z) (h : u.Full x) (k : u.Full y) (b : Bool) :
    u.Reads (!b) z x y ↔ ¬ u.Reads b z x y := by
  rw [u.reading_test,u.reading_test]
  apply u.flip _ Label.complement _ b
  apply u.mono (u.and g (u.and h k))
  intro r a
  rw [Argument.pair_at,Argument.pair_at]
  exact a

variable {F : Clause Q}

def Sat (F : Clause Q) (b : Bool) (v : Argument P Q) (x y : ObjArg P) :=
  u.yes (fun r => ((F.origin b).test r.W).holds r.i r.U (v.atRun r,x.atRun r,y.atRun r))

theorem sat_iff (b : Bool) (v : Argument P Q) (x y : ObjArg P) :
    u.Sat F b v x y ↔ u.test (v.pair (x.pair y)) (F.signs.get b) := by
  apply u.congr
  intro r
  rw [Argument.pair_at,Argument.pair_at]
  exact Iff.rfl

theorem sat_neg {v : Argument P Q} {x y : ObjArg P} (g : u.test v F.active)
    (h : u.Full x) (k : u.Full y) (b : Bool) :
    u.Sat F (!b) v x y ↔ ¬ u.Sat F b v x y := by
  rw [u.sat_iff,u.sat_iff]
  apply u.flip _ F.complement _ b
  apply u.mono (u.and g (u.and h k))
  intro r a
  rw [Argument.pair_at,Argument.pair_at]
  exact a

end Coordinated

end
end YarnI3
