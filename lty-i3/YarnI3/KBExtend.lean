import YarnI3.TraceTheory

/-! Prefix extension on standard numbers. The last digit has no obligation to continue: a strict drop allows the next countdown to be chosen freely. -/
namespace YarnI3
open F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.B LTF.B.Fm
open LaverReflection (N T Z)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 9800
variable {X Y U : Type} {r : X → X → Prop} {s : Y → Y → Prop} {t : U → U → Prop}

namespace Bounded.KB
open YarnI3.Dyadic
open LTF.A.Model (pair num lt)
open scoped LTF.HUGE.Finite
variable {m i b e j c d u v w : Nat} {H : Periods}

def Ends (m i b e u : Nat) :=
  Node m u ∧ ∃ B E, B 0 < m ∧ RunTo B E (i+1) ∧
    Records B E (i+1) u ∧ B i = b ∧ E i = e

def append (f : Nat → Nat) (i a j : Nat) := if j = i+1 then a else f j

theorem append_now (f : Nat → Nat) {i j a : Nat} (l : j ≤ i) :
    append f i a j = f j := ite_eq_right (by omega)

theorem append_last (f : Nat → Nat) (i a : Nat) : append f i a (i+1) = a :=
  ite_eq_left rfl

theorem Ends.extend (q : Ends m i b e u) (s : Upper.TailStep i b e c d) :
    ∃ v, Ends m (i+1) c d v ∧ Less v u := by
  obtain ⟨_,B,E,start,r,h,rfl,rfl⟩ := q
  have start' : append B i c 0 < m := by rw [append_now _ (Nat.zero_le _)]; exact start
  have new : RunTo (append B i c) (append E i d) (i+2) := by
    intro j l
    have k : j ≤ i := by omega
    rw [append_now _ k,append_now _ k]
    rcases Nat.eq_or_lt_of_le k with rfl|k
    · rw [append_last,append_last]
      exact s
    rw [append_now _ k,append_now _ k]
    exact r j (by omega)
  obtain ⟨v,N,g⟩ := coded_to new start'
  refine ⟨v,⟨N,_,_,start',new,g,append_last ..,append_last ..⟩,?_⟩
  apply grows (b:=append B i c) (e:=append E i d) (n:=i+1) _ g
  refine ⟨fun j k => ?_,h.2⟩
  rw [append_now _ (Nat.le_of_lt_succ k),append_now _ (Nat.le_of_lt_succ k)]
  exact h.1 _ k

theorem Ends.wait (q : Ends m i b e u) (H : Periods) (l : i ≤ j) (a : j ≤ i+e) :
    ∃ v, Ends m j ((yarn H).push i j b) (i+e-j) v ∧ (v = u ∨ Less v u) := by
  induction l with
  | refl =>
    rw [Tower.push_refl,Nat.add_sub_cancel_left]
    exact ⟨_,q,.inl rfl⟩
  | @step j h ih =>
    obtain ⟨v,g,t⟩ := ih (by omega)
    have s : Upper.TailStep j ((yarn H).push i j b) (i+e-j)
        ((yarn H).push i (j+1) b) (i+e-(j+1)) := by
      rw [Tower.push_step _ h]
      exact ⟨_,first_hit H _ _,.inr ⟨rfl,show i+e-(j+1) < i+e-j by omega⟩⟩
    obtain ⟨w,f,o⟩ := g.extend s
    refine ⟨w,f,.inr ?_⟩
    rcases t with rfl|t
    · exact o
    exact Less.trans f.1 g.1 q.1 o t

end Bounded.KB

end
end YarnI3
