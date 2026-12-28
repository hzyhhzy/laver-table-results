import YarnBridge.LocalAligned

/-! The forcing predicates for an initial bound and for a lifted vertex have a single ambient formula, uniformly over all internal indices. -/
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

open scoped F1PA.Sets.World
attribute [local instance] World.pa
variable {A : World X} (C : Witness A)

open LTF.A.Model (num S le lt le_refl zero_le lt_succ_self)

namespace Define
open LTF.CHOICE.Syntax
variable {C} {D E : Type} {Γ : F1PA.Sets.Scope D X} {Δ : F1PA.Sets.Scope E X}
  {i j : D → A.NatIn} {x y z b g q : D → C.Ground} {I : Iteration C}
open Coding

variable (I)

theorem reserveArgs (d : Inside A.rel Γ i) (v : Inside A.rel Γ x) :
    Inputs A.rel Γ (fun e => I.reserveArgs (i e) (x e)) := by
  have h := base I d
  exact (((Inputs.const (check h v)).push (check h (height C (succ d)))).push
    (check h (height C d))).push (check h (.param (omega C)))

theorem nodeArgs (d : Inside A.rel Γ i) (v : Inside A.rel Γ x) (u : Inside A.rel Γ y) :
    Inputs A.rel Γ (fun e => I.nodeArgs (i e) (x e) (y e)) := by
  have h := base I (succ (succ d))
  have w := ((Inputs.const u).push (check h (height C (succ d)))).push (check h (height C d))
  exact ((((w.push (check h v)).push (check h (height C (succ (succ (succ d)))))).push
    (check h (height C (succ (succ d))))).push (check h (.param (omega C))))

theorem force {P : Syntax.Predicate} (k : Coded P)
    (d : Inside A.rel Γ i) {a : D → Nat → C.Ground} (v : Inputs A.rel Γ a) (u : Inside A.rel Γ x) :
    Local A.rel Γ (fun e => atName (forced k) (I.Q (i e)) (a e) (x e)) :=
  (((v.push (graph I d)).push (base I d)).push u).coded (omega C) (forcing k).code

theorem start (v : Inside A.rel Γ x) :
    Local A.rel Γ (fun e => I.Start (x e)) := by
  let i := (num 0 : A.NatIn)
  let R := fun e p => C.mem p (I.Q i).base ∧
    atName (forced (initCode 2)) (I.Q i) (I.reserveArgs i (x e)) p
  have w : Local A.rel Γ (fun e => ∃ p, R e p) := by
    apply exInside (omega C)
    exact (Inside.bind.mem (.param (I.Q i).base)).both
      (force I (initCode 2) (.param i) (reserveArgs I (.param i) v.wk) Inside.bind)
  exact w.change (fun _ => ⟨fun ⟨p,m,h⟩ => ⟨⟨p,m⟩,h⟩,fun ⟨p,h⟩ => ⟨_,p.property,h⟩⟩)

theorem gate (d : Inside A.rel Γ i) (n : Nat) (v : Inside A.rel Γ x) :
    Local A.rel Γ (fun e => I.Gate (i e) n (x e)) := by
  let R := fun e p => C.mem p (I.Q (S (i e))).base ∧ CompatibleAt I (i e) p ∧
    atName (forced (initCode n)) (I.Q (S (i e))) (I.reserveArgs (S (i e)) (x e)) p
  have w : Local A.rel Γ (fun e => ∃ p, R e p) := by
    apply exInside (omega C)
    exact (Inside.bind.mem (base I (succ d)).wk).both ((compatible I d.wk Inside.bind).both
      (force I (initCode n) (succ d).wk (reserveArgs I (succ d).wk v.wk) Inside.bind))
  exact w.change (fun _ => ⟨fun ⟨p,m,g,h⟩ => ⟨⟨p,m⟩,(alignment _).mp g,h⟩,
    fun ⟨p,g,h⟩ => ⟨_,p.property,(alignment _).mpr g,h⟩⟩)

theorem active (d : Inside A.rel Γ i) (v : Inside A.rel Γ x) :
    Local A.rel Γ (fun e => I.Active (i e) (x e)) := by
  let R := fun e p t => C.mem p (I.Q (S (S (i e)))).base ∧ CompatibleAt I (S (i e)) p ∧
    CleanPairs C (I.Q (S (i e))).base t ∧
    atName (forced branchCode) (I.Q (S (S (i e)))) (I.nodeArgs (i e) (x e) t) p
  have w : Local A.rel Γ (fun e => ∃ p t, R e p t) := by
    apply exInside (omega C)
    apply exInside (omega C)
    exact (Inside.bind.wk.mem (base I (succ (succ d))).wk.wk).both
      ((compatible I (succ d).wk.wk Inside.bind.wk).both
        ((cleanPairs (base I (succ d)).wk.wk Inside.bind).both
          (force I branchCode (succ (succ d)).wk.wk
            (nodeArgs I d.wk.wk v.wk.wk Inside.bind) Inside.bind.wk)))
  exact w.change (fun _ => ⟨fun ⟨p,t,m,g,h⟩ => ⟨⟨p,m⟩,t,(alignment _).mp g,h⟩,
    fun ⟨p,t,g,h⟩ => ⟨_,t,p.property,(alignment _).mpr g,h⟩⟩)

end Define

end
end YarnBridge
