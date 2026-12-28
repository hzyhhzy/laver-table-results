import YarnI3.RowZF

/-! Any elementary map of the ordinary cut structures induces a map of the extensional quotients, independently of the chosen default labels. -/
namespace YarnI3
open F1PA.Labels F1PA.Labels.Board
open LTF.B LTF.B.Fm
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 9000
variable {X Y Z : Type} {B : Board X} {C : Board Y} {f : X → Y} {n : Nat}

namespace RowModel
open Rows
variable (M : RowModel B) (N : RowModel C)

abbrev IsMap (B : Board X) (C : Board Y) (f : X → Y) := B.Elementary C f B.child C.child

def send (E : IsMap B C f) : M.Set → N.Set :=
  Quotient.lift (fun x => N.val (f x.val))
    (fun x y h => (N.collapse.eq ((E.well _).mp x.property) ((E.well _).mp y.property)).mpr
      ((E.sim _ _).mp h))

variable {M N} (E : IsMap B C f)

theorem sent (M : RowModel B) (N : RowModel C) {x : X} (p : B.W x) :
    M.send N E (M.val x) = N.val (f x) := by
  unfold val
  rw [M.norm_good p]
  rfl

theorem faithful {x y : M.Set} (h : M.send N E x = M.send N E y) : x = y := by
  obtain ⟨a,p,rfl⟩ := M.collapse.onto x
  obtain ⟨b,q,rfl⟩ := M.collapse.onto y
  change M.send N E (M.val a) = M.send N E (M.val b) at h
  rw [M.sent E N p,M.sent E N q] at h
  exact (M.collapse.eq p q).mpr ((E.sim _ _).mpr
    ((N.collapse.eq ((E.well _).mp p) ((E.well _).mp q)).mp h))

theorem sends_mem (M : RowModel B) (N : RowModel C) (x y : M.Set) :
    M.mem x y ↔ N.mem (M.send N E x) (M.send N E y) := by
  obtain ⟨a,p,rfl⟩ := M.collapse.onto x
  obtain ⟨b,q,rfl⟩ := M.collapse.onto y
  change M.mem (M.val a) (M.val b) ↔ N.mem (M.send N E (M.val a)) (M.send N E (M.val b))
  rw [M.sent E N p,M.sent E N q]
  exact (M.collapse.mem p q).trans ((E.mem _ _).trans
    (N.collapse.mem ((E.well _).mp p) ((E.well _).mp q)).symm)

theorem elementary (M : RowModel B) (N : RowModel C) (p : Fm) (s : Nat → M.Set) :
    Holds M.mem s p ↔ Holds N.mem (fun i => M.send N E (s i)) p := by
  let T : RowModel C := ⟨N.rich,f M.o,(E.well _).mp M.good⟩
  have r (x : M.Set) : M.send N E x = M.send T E x := by
    obtain ⟨a,g,rfl⟩ := M.collapse.onto x
    have k := (E.well _).mp g
    exact (M.sent E N g).trans ((congrArg (Quotient.mk N.setoid)
      ((N.norm_good k).trans (T.norm_good k).symm)).trans (M.sent E T g).symm)
  have e : (fun i => M.send N E (s i)) = (fun i => M.send T E (s i)) := funext fun i => r (s i)
  rw [e]
  apply E
  apply formula (M := M) (N := T) rfl p (fun _ => s) (fun _ i => M.send T E (s i))
  intro i
  obtain ⟨a,g,h⟩ := M.collapse.onto (s i)
  refine ⟨_,_,.lit a,fun _ => h.symm,fun _ => ?_⟩
  rw [← h]
  exact M.sent E T g

end RowModel

end
end YarnI3
