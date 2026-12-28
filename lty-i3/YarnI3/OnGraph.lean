import YarnI3.BinaryDigits

/-! Evaluating any expressed set-theoretic graph along a pointwise numerical operation gives an observable predicate, with a possibly nonstandard fixed operand. -/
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
theorem observed_along {q : Obj M.u → Obj M.u → Prop} (d : Binary q)
    (x : M.arith.X) (F : Nat → Nat → Nat) :
    M.arith.Observed (fun i => q (M.betaN i) (M.betaN (M.arith.bin F x i))) := by
  obtain ⟨A,v,G,p⟩ := d
  let L := (outcome H F).form.pull (removeBase A)
  let J := G.pull (keepBase A)
  apply (M.numeric_formula (v.pair (Env.numeral (M.arg x))) (L.and J).ex.ex).congr
  intro i
  let w := M.context v x i
  have k (t u : Raw M.u) : ((w.pair t).pair u).holds (L.and J) ↔
      (t.bottom (M.arg i) ∧ u.bottom (M.arg (M.arith.bin F x i))) ∧ q t.point u.point :=
    (((w.pair t).pair u).and L J).trans (and_congr (M.outcome_at v x i t u F)
      ((M.formula_at v x i t u G).trans (p _ _)))
  constructor
  · intro h
    obtain ⟨t,r⟩ := (w.ex (covers_object H) _).mp h
    obtain ⟨u,l⟩ := ((w.pair t).ex (covers_object H) _).mp r
    obtain ⟨⟨a,b⟩,g⟩ := (k t u).mp l
    rw [M.by_digit a,M.by_digit b] at g
    exact g
  intro h
  apply (w.ex (covers_object H) _).mpr
  refine ⟨M.rawN i,((w.pair (M.rawN i)).ex (covers_object H) _).mpr ?_⟩
  exact ⟨M.rawN _,(k _ _).mpr ⟨⟨M.bottomN _,M.bottomN _⟩,h⟩⟩

theorem observed_set (n : Nat) {p : M.N n → M.N n → Prop} (h : Expressed (M.R n) p)
    (x : M.arith.X) (F : Nat → Nat → Nat) :
    M.arith.Observed (fun i => p (M.bar n i) (M.bar n (M.arith.bin F x i))) := by
  obtain ⟨q,d,k⟩ := M.set_binary n h
  exact (M.observed_along d x F).congr fun i =>
    (k (M.numeralLabel n i) (M.numeralLabel n _)).symm

end Model

end ArrayRows

end
end YarnI3
