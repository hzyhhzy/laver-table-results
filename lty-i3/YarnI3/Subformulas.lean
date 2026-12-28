import YarnI3.QuotientRows

/-! Substituting a definable binary predicate into a parallel ordinary formula. -/
namespace YarnI3
open F1PA.Labels F1PA.Labels.Board
open LTF.B LTF.B.Fm
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 9000
variable {X Y Z : Type} {B : Board X} {C : Board Y} {f : X → Y} {n : Nat}


namespace Rows
variable {a b : Vars X n → X} {c d : Vars Y n → Y}
variable {P : X → X → Prop} {Q : Y → Y → Prop}
variable {p : Vars X n → Prop} {q : Vars Y n → Prop}

abbrev Same (B : Board X) (C : Board Y) (f : X → Y) {n}
    (p : Vars X n → Prop) (q : Vars Y n → Prop) :=
  B.Mirror C f B.child C.child p q

def InLine (B : Board X) (C : Board Y) (f : X → Y) (P : X → X → Prop) (Q : Y → Y → Prop) :=
  ∀ {n} {a b : Vars X n → X} {c d : Vars Y n → Y}, Parallel f a c → Parallel f b d →
    Same B C f (fun e => P (a e) (b e)) (fun e => Q (c e) (d e))

theorem extend (g : InLine B C f P Q) (m : B.Mirror C f P Q p q) : Same B C f p q := by
  induction m with
  | id a b => exact .id a b
  | mem a b => exact .mem a b
  | tri a b c => exact .tri a b c
  | extra a b => exact g a b
  | neg _ h => exact .neg h
  | both _ _ h k => exact .both h k
  | either _ _ h k => exact .either h k
  | arr _ _ h k => exact .arr h k
  | iff _ _ h k => exact .iff h k
  | ex _ h => exact .ex h
  | all _ h => exact .all h

theorem arg (m : Parallel f a c) : Arg a ∧ Arg c := by
  cases m <;> constructor <;> first | exact .lit _ | exact .pos _

theorem expressions (m : Same B C f p q) : B.Expr p ∧ C.Expr q := by
  induction m with
  | id a b => exact ⟨.id (arg a).1 (arg b).1,.id (arg a).2 (arg b).2⟩
  | mem a b | extra a b => exact ⟨.mem (arg a).1 (arg b).1,.mem (arg a).2 (arg b).2⟩
  | tri a b c => exact ⟨.tri (arg a).1 (arg b).1 (arg c).1,.tri (arg a).2 (arg b).2 (arg c).2⟩
  | neg _ h => exact ⟨.neg h.1,.neg h.2⟩
  | both _ _ h k => exact ⟨.both h.1 k.1,.both h.2 k.2⟩
  | either _ _ h k => exact ⟨.either h.1 k.1,.either h.2 k.2⟩
  | arr _ _ h k => exact ⟨.arr h.1 k.1,.arr h.2 k.2⟩
  | iff _ _ h k => exact ⟨.iff h.1 k.1,.iff h.2 k.2⟩
  | ex _ h => exact ⟨.ex h.1,.ex h.2⟩
  | all _ h => exact ⟨.all h.1,.all h.2⟩

theorem line (g : InLine B C f P Q) (I : B.Inclusion C f) :
    B.Elementary C f P Q ∧ B.Square P ∧ C.Square Q := by
  have t := expressions (g (.pos (0 : Fin 2)) (.pos 1))
  exact ⟨fun _ _ m => I.elem _ _ (extend g m),fun s => I.small.square s _ t.1,
    fun s => I.big.square s _ t.2⟩

theorem down (m : Parallel f a c) :
    Parallel f (n := n+1) (fun e => a (base e)) (fun e => c (base e)) := by
  cases m with
  | pos i => exact .pos i.succ
  | lit x => exact .lit x

end Rows

end
end YarnI3
