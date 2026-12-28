import YarnI3.KBExtend

/-! A marker above every possible countdown at a fixed point. For every predecessor, find another such marker strictly below the first. -/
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

def Ready (H : Periods) (m : Nat) (x : (yarn H).Point) (u : Nat) :=
  Node m u ∧ ∃ i b, x = (yarn H).pt i b ∧ ∀ e, ∃ v, Ends m i b e v ∧ Less v u

variable {x y : (yarn H).Point}

theorem start_ready (H : Periods) (p : b < m) : ∃ u, Ready H m ((yarn H).pt 0 b) u := by
  let B := fun _ : Nat => b
  have empty : RunTo B (fun _ => 0) 0 := fun i k => (Nat.not_lt_zero _ k).elim
  obtain ⟨u,N,r⟩ := coded_to empty p
  refine ⟨u,N,0,b,rfl,fun e => ?_⟩
  let E := fun _ : Nat => e
  have first : RunTo B E 1 := fun _ k => by omega
  obtain ⟨v,M,h⟩ := coded_to first p
  exact ⟨v,⟨M,B,E,p,first,h,rfl,rfl⟩,grows (b:=B) (e:=E) (n:=0)
    ⟨fun _ k => (Nat.not_lt_zero _ k).elim,r.2⟩ h⟩

theorem later_position (p : (yarn H).lt y ((yarn H).pt i b)) :
    ∃ j c, i ≤ j ∧ y = (yarn H).pt (j+1) c ∧ c < (yarn H).push i (j+1) b := by
  obtain ⟨l,d,rfl⟩ := (yarn H).repr y
  let j := max l i
  have a : l ≤ j+1 := by omega
  have z : i ≤ j+1 := by omega
  have h := (yarn H).stage_eq a d
  rw [h,(yarn H).stage_eq z b,Tower.at_lt] at p
  exact ⟨j,_,Nat.le_max_right _ _,h,p⟩

theorem Ready.lower (h : Ready H m x u) (p : (yarn H).lt y x) :
    ∃ v, Ready H m y v ∧ Less v u := by
  obtain ⟨N,i,b,rfl,q⟩ := h
  obtain ⟨j,c,l,rfl,step⟩ := later_position p
  obtain ⟨w,g,o⟩ := q j
  obtain ⟨v,k,t⟩ := g.wait H l (by omega)
  have rel : Less v u := t.elim (fun e => e.symm ▸ o) (fun r => Less.trans k.1 g.1 N r o)
  refine ⟨v,⟨k.1,j+1,c,rfl,fun e => k.extend ?_⟩,rel⟩
  rw [Tower.push_step _ l] at step
  exact ⟨_,first_hit H _ _,.inl step⟩

end Bounded.KB

end
end YarnI3
