import YarnI3.OnGraph

/-! Concrete graphs of the three recursions, using the original v30 templates and their freshness checks. -/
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
open LTF.HUGE.Standard.Template
open LaverReflection (Z addZ mulZ powZ)
open LTF.B.Fm (setAt)
open scoped F1PA.Sets.World
variable {X : Type} {r : X → X → Prop}

theorem expressed_left (P : X → X → X → Prop) (q : Z)
    (h : ∀ s, View r (LaverReflection.N 3) s q (P (s 2) (s 0) (s 1))) (x : X) :
    Expressed r (P x) := by
  let v := h (fun _ => x)
  exact ⟨v.choose,fun _ => x,fun y z =>
    (h (setAt (setAt (fun _ => x) 0 y) 1 z)).atForm v.choose_spec.1⟩

theorem sum_expr (x : X) : Expressed r (F1PA.Sets.Sum r x) :=
  expressed_left _ (addZ (LaverReflection.N 2) (LaverReflection.N 0) (LaverReflection.N 1)) (fun _ =>
    view_Sum ⟨by decide,rfl⟩ ⟨by decide,rfl⟩ ⟨by decide,rfl⟩) x

theorem product_expr (x : X) : Expressed r (Times r x) :=
  expressed_left _ (mulZ (LaverReflection.N 2) (LaverReflection.N 0) (LaverReflection.N 1)) (fun _ =>
    view_Times ⟨by decide,rfl⟩ ⟨by decide,rfl⟩ ⟨by decide,rfl⟩) x

theorem exp_expr (x : X) : Expressed r (Exponent r x) :=
  expressed_left _ (powZ (LaverReflection.N 2) (LaverReflection.N 0) (LaverReflection.N 1)) (fun _ =>
    view_Exponent ⟨by decide,rfl⟩ ⟨by decide,rfl⟩ ⟨by decide,rfl⟩) x

theorem sums (n : Nat) (x y z : M.arith.X) :
    F1PA.Sets.Sum (M.R n) (M.bar n x) (M.bar n y) (M.bar n z) ↔
      M.toNat n z = (M.world n).plus (M.toNat n x) (M.toNat n y) := by
  let A := M.world n
  have h := A.plus_ok (M.toNat n x) (M.toNat n y)
  constructor
  · intro g
    exact Subtype.ext (F1PA.Sets.Sum.unique A.U A.W (A.nat (M.toNat n y)) g h)
  intro e
  change F1PA.Sets.Sum A.rel (M.toNat n x).val (M.toNat n y).val (M.toNat n z).val
  rw [e]; exact h

theorem products (n : Nat) (x y z : M.arith.X) :
    Times (M.R n) (M.bar n x) (M.bar n y) (M.bar n z) ↔
      M.toNat n z = (M.world n).times (M.toNat n x) (M.toNat n y) := by
  let A := M.world n
  have h := A.times_ok (M.toNat n x) (M.toNat n y)
  constructor
  · intro g
    exact Subtype.ext (Times.unique A.U A.W (M.nat n x) (M.nat n y) g h)
  intro e
  change Times A.rel (M.toNat n x).val (M.toNat n y).val (M.toNat n z).val
  rw [e]; exact h

theorem powers (n : Nat) (x y z : M.arith.X) :
    Exponent (M.R n) (M.bar n x) (M.bar n y) (M.bar n z) ↔
      M.toNat n z = (M.world n).power (M.toNat n x) (M.toNat n y) := by
  let A := M.world n
  have h := A.power_ok (M.toNat n x) (M.toNat n y)
  constructor
  · intro g
    exact Subtype.ext (Exponent.unique A.U A.W (M.nat n x) (M.nat n y) g h)
  intro e
  change Exponent A.rel (M.toNat n x).val (M.toNat n y).val (M.toNat n z).val
  rw [e]; exact h

end Model

end ArrayRows

end
end YarnI3
