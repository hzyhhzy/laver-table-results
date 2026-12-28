import YarnBridge.TreeSyntax

/-! A decreasing labeling of the whole vertex set suffices. We can move the labeling itself without any assumption that independent recursive calculations agree. -/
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

namespace Tree
def Score (r : X → X → Prop) (w V δ f : X) :=
  Maps r f V δ ∧ ∀ p q a b, At r f p a → At r f q b → Follows r w p q → r b a

def Room (r : X → X → Prop) (f a : X) : Nat → Prop
  | 0 => ∀ p x, At r f p x → r x a
  | n+1 => ∃ b, r b a ∧ Room r f b n

theorem first_room {V δ f w : X} (h : Score r w V δ f)
    (o : Limit r δ) (small : Collapse.RegularOn r V δ) :
    ∃ a, r a δ ∧ Room r f a 2 := by
  obtain ⟨b,m,k⟩ := small f (maps.mp h.1)
  obtain ⟨c,n,l⟩ := o.2.2 _ m
  obtain ⟨a,v,p⟩ := o.2.2 _ n
  exact ⟨a,v,c,p,b,l,k⟩
end Tree

open LTF.CHOICE.Syntax
namespace Coding
variable {i j k l : Nat}

theorem score : Coded (fun r a => Tree.Score r (a i) (a j) (a k) (a l)) := by
  unfold Tree.Score
  apply Coded.both Coding.maps
  apply Coded.all
  apply Coded.all
  apply Coded.all
  apply Coded.all
  exact Coded.imp atGraph (Coded.imp atGraph (Coded.imp follows Coded.mem))

theorem room (n : Nat) : Coded (fun r a => Tree.Room r (a i) (a j) n) := by
  induction n generalizing i j with
  | zero =>
    simp only [Tree.Room]
    apply Coded.all
    apply Coded.all
    exact Coded.imp atGraph Coded.mem
  | succ n ih =>
    simp only [Tree.Room]
    apply Coded.ex
    exact Coded.both Coded.mem ih

theorem move {P : Syntax.Predicate} (h : Coded P) (M : SemanticMap r s) (a : Nat → X) :
    P r a ↔ P s (fun j => M.fn (a j)) := h.move ((isElem M).asTV (a 0)) a

theorem sendScore (M : SemanticMap r s) {w V δ f : X} (h : Tree.Score r w V δ f) :
    Tree.Score s (M.fn w) (M.fn V) (M.fn δ) (M.fn f) :=
  (move (score (i:=0) (j:=1) (k:=2) (l:=3)) M (four w V δ f)).mp h

theorem sendRoom (M : SemanticMap r s) {f a : X} {n : Nat} (h : Tree.Room r f a n) :
    Tree.Room s (M.fn f) (M.fn a) n :=
  (move (room (i:=0) (j:=1) n) M (two f a)).mp h

theorem sendEdge (M : SemanticMap r s) {w x y : X} (h : Tree.Follows r w x y) :
    Tree.Follows s (M.fn w) (M.fn x) (M.fn y) :=
  (move (follows (i:=0) (j:=1) (k:=2)) M (three w x y)).mp h
end Coding

end
end YarnBridge
