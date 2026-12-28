import YarnBridge.DecodeTip

/-! Two formulas to be forced. Their compilation is uniform in the height and in the chosen proof of the ordinal bound. -/
namespace YarnBridge
open F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.B LTF.B.Fm
open LaverReflection (N T Z)
open LTF.CHOICE
open YarnI3 YarnI3.FiniteLift
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
variable {X Y U : Type} {r : X → X → Prop} {s : Y → Y → Prop} {t : U → U → Prop}

open LTF.CHOICE.Syntax
open LTF.HUGE.Standard.Template
namespace Coding
variable {i j k l m n o : Nat}
open Iteration
abbrev Formula := LTF.CHOICE.Syntax.Predicate

def initial (n : Nat) : Formula := fun r a =>
  ∃ V f, Level r (a 1) V ∧ Tree.Score r (a 0) V (a 2) f ∧ Tree.Room r f (a 3) n

def branch : Formula := fun r a =>
  ∃ V f p, Level r (a 1) V ∧ Tree.Score r (a 0) V (a 2) f ∧
    Found r (a 4) (a 5) (a 6) p ∧ At r f p (a 3)

theorem found : Coded (fun r a => Found r (a i) (a j) (a k) (a l)) := by
  unfold Found
  apply Coded.ex
  apply Coded.ex
  apply Coded.ex
  exact Coded.both level (Coded.both level (Coded.both elem (Coded.both subset node)))

theorem initCode (n : Nat) : Coded (initial n) := by
  unfold initial
  apply Coded.ex
  apply Coded.ex
  exact Coded.both level (Coded.both score (room n))

theorem branchCode : Coded branch := by
  unfold branch
  apply Coded.ex
  apply Coded.ex
  apply Coded.ex
  exact Coded.both level (Coded.both score (Coded.both found atGraph))

def forced {F : Formula} (h : Coded F) : Formula := h.compile.choose

theorem forcing {F : Formula} (h : Coded F) : Interprets F (forced h) := h.compile.choose_spec

def seven (a b c d e f g : X) : Nat → X := push (push (push (four d e f g) c) b) a

theorem duo : Coded (fun r a => Lift.Duo r (a i) (a j) (a k) (a l)) := by
  unfold Lift.Duo
  apply Coded.ex
  apply Coded.ex
  exact Coded.both Coded.op (Coded.both Coded.op Coded.double)

theorem pairName : Coded (fun r a => Lift.PairName r (a i) (a j) (a k) (a l)) := by
  unfold Lift.PairName
  apply Coded.ex
  apply Coded.ex
  exact Coded.both duo (Coded.both duo duo)

theorem trimGood : Coded (fun r a => Collapse.Trim.Good r (a i) (a j)) := by
  unfold Collapse.Trim.Good
  code_logic

theorem clean : Coded (fun r a => Collapse.Trim.Result r (a i) (a j) (a k)) := by
  unfold Collapse.Trim.Result
  apply Coded.ex
  exact Coded.both trimGood Coded.reads

end Coding

end
end YarnBridge
