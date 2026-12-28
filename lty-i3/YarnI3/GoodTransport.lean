import YarnI3.ArithmeticIso

/-! The proof packet conditions transfer as a whole, without assuming an arithmetic definition for the relation. -/
namespace YarnI3.Universal
open LTF.A.Model
open Laver.Arith (Term Form)
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
variable {X Y : Type} [Ops X] [Ops Y] {n : Nat}

open PlainTest

namespace ArithIso
variable (D : ArithIso X Y)
theorem passes (x : X) : Match x ↔ Match (D.f x) :=
  (good_iff (ext x Fin.elim0)).symm.trans
    ((D.transfer (s := ext x Fin.elim0) (t := ext (D.f x) Fin.elim0)
      (fun i => Fin.cases rfl (fun j => j.elim0) i) (good 1)).trans
      (good_iff (ext (D.f x) Fin.elim0)))

theorem consistent (x y : X) : Same x y ↔ Same (D.f x) (D.f y) :=
  (common_iff (ext y (ext x Fin.elim0))).symm.trans
    ((D.transfer (s := ext y (ext x Fin.elim0)) (t := ext (D.f y) (ext (D.f x) Fin.elim0))
      (fun i => Fin.cases rfl (fun j => Fin.cases rfl (fun k => k.elim0) j) i) (common 2)).trans
      (common_iff (ext (D.f y) (ext (D.f x) Fin.elim0))))

theorem joined (x y : X) : Link x y ↔ Link (D.f x) (D.f y) :=
  (consecutive_iff (ext y (ext x Fin.elim0))).symm.trans
    ((D.transfer (s := ext y (ext x Fin.elim0)) (t := ext (D.f y) (ext (D.f x) Fin.elim0))
      (fun i => Fin.cases rfl (fun j => Fin.cases rfl (fun k => k.elim0) j) i) (consecutive 2)).trans
      (consecutive_iff (ext (D.f y) (ext (D.f x) Fin.elim0))))

def pull (R : X → X → Prop) (x y : Y) := R (D.g x) (D.g y)

theorem good {R : X → X → Prop} (e : Good R) : Good (D.pull R) where
  total := by
    intro i
    obtain ⟨a,h⟩ := e.total (D.g i)
    exact ⟨D.f a,by unfold pull; rwa [D.left]⟩
  single := fun _ _ _ a b => D.ginj (e.single _ _ _ a b)
  ok := by
    intro i x h
    have t := (D.passes _).mp (e.ok _ _ h)
    rwa [D.right] at t
  same := by
    intro i j x y h k
    have t := (D.consistent _ _).mp (e.same _ _ _ _ h k)
    rwa [D.right,D.right] at t
  link := by
    intro i x y h k
    unfold pull at k
    rw [D.back] at k
    have t := (D.joined _ _).mp (e.link _ _ _ h k)
    rwa [D.right,D.right] at t

end ArithIso

end
end YarnI3.Universal
