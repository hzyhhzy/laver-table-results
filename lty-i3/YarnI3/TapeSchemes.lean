import YarnI3.TapeEquivalence

/-! Alpha conversion of the matrix axioms when a proof supplies a loose numerical span bound. -/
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

def sepAt (p : Fm) (u v : Nat) :=
  all u (exF v (all 0 (iffF (mem 0 v) (andF (mem 0 u) p))))

def uniqueAt (p : Fm) (t : Nat) :=
  exF 1 (andF p (exF t (andF (eq t 1) (all 1 (imp p (eq 1 t))))))

def repAt (p : Fm) (u v t : Nat) :=
  all u (imp (all 0 (imp (mem 0 u) (uniqueAt p t)))
    (exF v (all 1 (iffF (mem 1 v) (exF 0 (andF (mem 0 u) p))))))

private theorem eqFalse {i j : Nat} (h : i ≠ j) : (i == j) = false := by simp [h]
private theorem neqTrue {i j : Nat} (h : i ≠ j) : (i != j) = true := by simp [h]

private theorem safeAbove {p : Fm} {x y : Nat} (l : span p ≤ x) :
    p.safe x y = true := safe_not_free (above l) y
private theorem subAbove {p : Fm} {x y : Nat} (l : span p ≤ x) :
    p.sub x y = p := sub_not_free (above l) y

private theorem sepChange {p : Fm} {u v i j : Nat}
    (g : 1 < u) (h : span p ≤ u) (k : u < v) (l : v < i) (w : i < j) :
    Eqv (sepAt p u v) (sepAt p i j) := by
  refine Eqv.trans (b:=sepAt p i v) ?_ ?_
  · apply Eqv.bind <;>
      simp (disch := omega) [andF,iffF,exF,safe,free,sub,eqFalse,neqTrue,
        ite_eq_right,subAbove,safeAbove,above]
  apply Eqv.all
  apply Eqv.existsBind <;>
    simp (disch := omega) [andF,iffF,safe,free,sub,eqFalse,neqTrue,
      ite_eq_right,subAbove,safeAbove,above]

private theorem repChange {p : Fm} {u v t i j k : Nat}
    (g : 1 < u) (h : span p ≤ u) (e : u < v) (f : v < t) (l : t < i)
    (w : i < j) (z : j < k) : Eqv (repAt p u v t) (repAt p i j k) := by
  refine Eqv.trans (b:=repAt p i v t) ?_ ?_
  · apply Eqv.bind <;>
      simp (disch := omega) [uniqueAt,andF,iffF,exF,safe,free,sub,eqFalse,neqTrue,
        ite_eq_right,subAbove,safeAbove,above]
  apply Eqv.all
  apply Eqv.imp
  · apply Eqv.all
    apply Eqv.imp (Eqv.refl _)
    apply Eqv.ex
    apply Eqv.both (Eqv.refl _)
    apply Eqv.existsBind <;>
      simp (disch := omega) [andF,safe,free,sub,eqFalse,neqTrue,
        ite_eq_right,subAbove,safeAbove,above]
  apply Eqv.existsBind <;>
    simp (disch := omega) [andF,iffF,exF,safe,free,sub,eqFalse,neqTrue,
      ite_eq_right,subAbove,safeAbove,above]

theorem sepEqv {p : Fm} {h : Nat} (e : span p ≤ h) :
    Eqv (separation p) (sepAt p (h+2) (h+3)) := by
  change Eqv (sepAt p (span p+2) (span p+3)) _
  refine Eqv.trans (b:=sepAt p (h+4) (h+5)) ?_ (Eqv.symm ?_) <;>
    apply sepChange <;> omega

theorem repEqv {p : Fm} {h : Nat} (e : span p ≤ h) :
    Eqv (replacement p) (repAt p (h+2) (h+3) (h+4)) := by
  change Eqv (repAt p (span p+2) (span p+3) (span p+4)) _
  refine Eqv.trans (b:=repAt p (h+5) (h+6) (h+7)) ?_ (Eqv.symm ?_) <;>
    apply repChange <;> omega

theorem openBound {p : Fm} (n : Nat) (g : Der (bindBelow p n)) : Der p := by
  induction n with
  | zero => exact g
  | succ n ih =>
    apply ih
    rw [bindBelow] at g
    split at g
    · exact (reduce _ _).mp g
    exact g

theorem separationAt {p : Fm} {h} (e : span p ≤ h) : Der (sepAt p (h+2) (h+3)) :=
  (sepEqv e).f.mp (openBound (span (separation p)) (zax (.sep p)))

theorem replacementAt {p : Fm} {h} (e : span p ≤ h) : Der (repAt p (h+2) (h+3) (h+4)) :=
  (repEqv e).f.mp (openBound (span (replacement p)) (zax (.repl p)))

end Hilbert

end
end YarnI3
