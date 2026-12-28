import YarnI3.BinaryTests
import YarnI3.Omega

/-! Auxiliary tests can compare an internal function computed by pointwise arithmetic with a set-theoretic graph. -/
namespace YarnI3
open YarnI3.Dyadic F1PA.Machine Scene LTF.HUGE.Finite Label
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {H : Periods} {P Q T : Domain H} {W : Scene H} {i j k : W.Ix}
  {n m a q : Nat} {C : Nat → Nat → Nat} {D : W.Route i j} {E : W.Route j k}

namespace ArrayRows
variable {G : Matrix H} {b : Bool} {U V : Col}

open Concrete SortOf
variable {u : Coordinated (names H)}

namespace Model
variable (M : Model H)

open LTF.A.Model (S le lt pair mul)

open F1PA.Sets
abbrev checks (H : Periods) :=
  (((number H).prod (number H)).prod (obj H)).prod (obj H)

def outcome (H : Periods) (F : Nat → Nat → Nat) : Atom (checks H) where
  test := fun a => Atom.digit a.1.2 = some a.1.1.2 ∧
    Atom.digit a.2 = some (F a.1.1.1 a.1.1.2)
  shift := by
    intro W i j D u v a g s
    change (Atom.digit (Label.move D u v a.1.2) = _ ∧ Atom.digit (Label.move D u v a.2) = _) ↔ _
    rw [Atom.digit_shift g.1.2 s,Atom.digit_shift g.2 s]
    rfl
  same := by
    intro W i u a b _ _ t
    have l : a.1.1.1 = b.1.1.1 := t.1.1.1
    have r : a.1.1.2 = b.1.1.2 := t.1.1.2
    rw [Atom.digit_same t.1.2,Atom.digit_same t.2,l,r]

abbrev withNum (A : SortOf H) := (A.prod (number H)).prod (number H)
abbrev withTwo (A : SortOf H) := ((withNum A).prod (obj H)).prod (obj H)

def removeBase (A : SortOf H) : Term (withTwo A) (checks H) :=
  let y := Term.snd (A.prod (number H)) (number H)
  let x := (Term.snd A (number H)).prev (number H)
  let t := Term.snd (withNum A) (obj H)
  let u := Term.snd ((withNum A).prod (obj H)) (obj H)
  ((((x.pair y).prev _).pair t).prev _).pair u

def keepBase (A : SortOf H) : Term (withTwo A) (A.prod (SortOf.pair H)) :=
  let a := (Term.fst A (number H)).prev (number H)
  let t := Term.snd (withNum A) (obj H)
  let u := Term.snd ((withNum A).prod (obj H)) (obj H)
  ((a.prev _).prev _).pair ((t.prev _).pair u)

variable {A : SortOf H} (v : Env M.u A)
def context (x i : M.arith.X) :=
  (v.pair (Env.numeral (M.arg x))).pair (Env.numeral (M.arg i))

theorem formula_at (x i : M.arith.X) (t u : Raw M.u) (G : Formula (A.prod (SortOf.pair H))) :
    (((M.context v x i).pair t).pair u).holds (G.pull (keepBase A)) ↔
      (v.pair (t.pair u)).holds G := by
  rw [Env.pull]
  apply Env.by_value
  intro r
  let a := ((M.context v x i).pair t).pair u
  change ((a.val r).1.1.1.1,((a.val r).1.2,(a.val r).2)) = (v.pair (t.pair u)).val r
  simp only [a,context,Env.at_pair]
  rfl

theorem outcome_at (x i : M.arith.X) (t u : Raw M.u) (F : Nat → Nat → Nat) :
    (((M.context v x i).pair t).pair u).holds ((outcome H F).form.pull (removeBase A)) ↔
      t.bottom (M.arg i) ∧ u.bottom (M.arg (M.arith.bin F x i)) := by
  rw [Env.pull,Atom.meaning]
  unfold Env.bottom
  apply Iff.trans _ M.u.iff_and
  apply M.u.local_congr
  have e : M.u.yes (fun r => M.digit (M.arith.bin F x i) r =
      F (M.digit x r) (M.digit i r)) := (M.arith.refl x).bin (M.arith.refl i) F
  apply M.u.mono e
  intro r b
  let a := ((M.context v x i).pair t).pair u
  change (Atom.digit (a.val r).1.2 = some (a.val r).1.1.2 ∧
      Atom.digit (a.val r).2 = some (F (a.val r).1.1.1.2 (a.val r).1.1.2)) ↔
    Atom.digit (t.label r) = some (M.digit i r) ∧
      Atom.digit (u.label r) = some (M.digit (M.arith.bin F x i) r)
  rw [b]
  simp only [a,context,Env.at_pair]
  rfl

end Model

end ArrayRows

end
end YarnI3
