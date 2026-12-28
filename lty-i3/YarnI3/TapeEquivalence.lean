import YarnI3.TapeLogic

/-! Proof-preserving changes of formulas, with both directions checked against the tape calculus. -/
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

namespace Hilbert
open LTF.B.ZFHelpers
open scoped LTF.HUGE.Finite
variable {a b c d : Fm} {x y i j : Nat}

theorem chain (p : Der (.imp a b)) (q : Der (.imp b c)) : Der (.imp a c) :=
  ((S a b c).mp ((K _ _).mp q)).mp p

theorem neg_imp (p : Der (.imp a b)) : Der (.imp (.neg b) (.neg a)) := by
  apply Hyp.done
  apply Hyp.discharge
  apply deny
  exact Hyp.contra (Hyp.mp (.base p) (.hyp List.mem_cons_self)) (.hyp (by simp))

theorem swap (a b : Fm) : Der (.imp (.imp a (.neg b)) (.imp b (.neg a))) := by
  apply Hyp.done
  apply Hyp.discharge
  apply Hyp.discharge
  apply deny
  exact Hyp.contra (a:=b) (.hyp (by simp)) (Hyp.mp (a:=a) (.hyp (by simp)) (.hyp (by simp)))

theorem mono (p : Der (.imp c a)) (q : Der (.imp b d)) :
    Der (.imp (.imp a b) (.imp c d)) := by
  apply Hyp.done
  apply Hyp.discharge
  apply Hyp.discharge
  exact .mp (.base q) (.mp (.hyp (by simp)) (.mp (.base p) (.hyp List.mem_cons_self)))

theorem inst (p : a.safe x y = true) : Der (.imp (.all x a) (a.sub x y)) :=
  ax (.inst x y a) (by simp [Origin.read,p])

theorem reduce (i : Nat) (a : Fm) : Der (.imp (.all i a) a) := by
  simpa only [sub_self] using inst (safe_self i a)

theorem quantify (p : Der (.imp a b)) (h : a.free i = false) :
    Der (.imp a (.all i b)) :=
  (ax (.dist i a b) (by simp [Origin.read,h])).mp (p.gen i)

structure Eqv (a b : Fm) : Prop where
  f : Der (.imp a b)
  g : Der (.imp b a)

namespace Eqv

theorem refl (a : Fm) : Eqv a a := ⟨self a,self a⟩
theorem symm (p : Eqv a b) : Eqv b a := ⟨p.g,p.f⟩
theorem trans (p : Eqv a b) (q : Eqv b c) : Eqv a c := ⟨chain p.f q.f,chain q.g p.g⟩
theorem neg (p : Eqv a b) : Eqv (.neg a) (.neg b) := ⟨neg_imp p.g,neg_imp p.f⟩
theorem imp (p : Eqv a b) (q : Eqv c d) : Eqv (.imp a c) (.imp b d) :=
  ⟨mono p.g q.f,mono p.f q.g⟩
theorem both (p : Eqv a b) (q : Eqv c d) : Eqv (andF a c) (andF b d) :=
  (p.imp q.neg).neg
theorem commute (a b : Fm) : Eqv (andF a b) (andF b a) :=
  (Eqv.neg ⟨swap a b,swap b a⟩)
theorem iff (p : Eqv a b) (q : Eqv c d) : Eqv (iffF a c) (iffF b d) :=
  (p.imp q).both (q.imp p)
theorem all (i : Nat) (p : Eqv a b) : Eqv (.all i a) (.all i b) :=
  ⟨quantify (chain (reduce i a) p.f) (by simp [free]),
   quantify (chain (reduce i b) p.g) (by simp [free])⟩
theorem ex (i : Nat) (p : Eqv a b) : Eqv (exF i a) (exF i b) :=
  (all i p.neg).neg

theorem bind (u : a.safe x y = true) (v : b.safe y x = true)
    (r : a.sub x y = b) (s : b.sub y x = a)
    (h : a.free y = false) (k : b.free x = false) : Eqv (.all x a) (.all y b) := by
  have o := inst u
  have t := inst v
  rw [r] at o
  rw [s] at t
  exact ⟨quantify o (by simp [free,h]),quantify t (by simp [free,k])⟩

theorem existsBind (u : a.safe x y = true) (v : b.safe y x = true)
    (r : a.sub x y = b) (s : b.sub y x = a)
    (h : a.free y = false) (k : b.free x = false) : Eqv (exF x a) (exF y b) :=
  (bind (a:=.neg a) (b:=.neg b) (x:=x) (y:=y) u v (congrArg Fm.neg r)
    (congrArg Fm.neg s) h k).neg

end Eqv

end Hilbert

end
end YarnI3
