import YarnBridge.Compile

/-! Uniform formulas for the tree, with the internal omega as a parameter. -/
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
open Coded

theorem subset : Coded (fun r a => Sub r (a i) (a j)) := by
  unfold F1PA.Sets.Sub
  apply Coded.all
  exact imp mem mem

theorem identity : Coded (fun r a => Tree.Ident r (a i) (a j)) := by
  unfold Tree.Ident
  apply ex
  apply both elem
  apply Coded.all
  exact imp mem atGraph

theorem good : Coded (fun r a => Tree.Good r (a i) (a j) (a k) (a l)) := by
  unfold Tree.Good
  apply both limit
  apply both limit
  apply both mem
  apply both mem
  apply ex
  apply ex
  apply both level
  apply both level
  apply both identity
  apply both elem
  apply ex
  exact both mem (neg atGraph)

theorem node : Coded (fun r a => Tree.Node r (a i) (a j) (a k) (a l)) := by
  unfold Tree.Node
  apply ex
  exact both Coding.op Coding.op

theorem follows : Coded (fun r a => Tree.Follows r (a i) (a j) (a k)) := by
  unfold Tree.Follows
  apply ex
  apply ex
  apply ex
  apply ex
  apply ex
  exact both node (both node (both good (both good subset)))

theorem followsForm (w : X) : Collapse.Formula r (Tree.Follows r w) := by
  intro Γ instScope x y hx hy
  apply (follows (i:=0) (j:=1) (k:=2)).pure (fun u => three w (x u) (y u))
  rintro (_|n)
  · exact .param w
  cases n
  · exact hx
  exact hy

end Coding

end
end YarnBridge
