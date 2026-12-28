import F1PA.SetLanguage

namespace F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.A.Model (Ops IsPA num S add mul pow lt val sat)
open Laver.Arith (Term Form)
open LaverReflection (T Z N inc exZ ex₂ allZ eqZ memZ joinZ andS impS notZ natZ finiteZ addZ mulZ powZ)
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 1100000
variable {X M : Type} [Ops M] {r : X → X → Prop} {w l v j k p : X} {n : Nat}
variable {i a b c : T} {s : Nat → X} {x y z : X}

namespace Presentation
open LTF.A.Model (Definable₂ join)
open LTF.B.Fm (setAt)
variable (A : Presentation r w M)

def someNat (t : T → Z) := notZ (allZ fun a => joinZ impS (natZ a) (notZ (t a)))

theorem existential {t : T → Z} {P : M → Prop}
    (body : ∀ x, View r (inc i) (put s i (A.bar x)) (t i) (P x)) :
    View r i s (someNat t) (∃ x, P x) :=
  (A.universal (t:=fun j => notZ (t j)) (P:=fun x => ¬ P x)
    (fun x => (body x).neg)).neg.changeProp (by grind)

def params (ρ : Fin n → M) (u : Nat) : X :=
  if h : u-1 < n then A.bar (ρ ⟨u-1,h⟩) else w
def indices (j : Fin n) := N (j.val + 1)
def binaryZ (a : T) (p : Form (n+2)) : Z :=
  someNat fun x => someNat fun y => joinZ andS (LaverReflection.ordered a x y)
    (evalF (Fin.cases x (Fin.cases y indices)) p)

theorem env_params (ρ : Fin n → M) (z : X) :
    A.Slots (N (n+1)) (setAt (A.params ρ) 0 z) indices ρ := by
  intro j
  change j.val + 1 < n + 1 ∧ setAt (A.params ρ) 0 z (j.val+1) = _
  exact ⟨Nat.succ_lt_succ j.isLt,by simp [setAt,params,j.isLt]⟩

theorem fresh_pair (ρ : Fin n → M) (P : M → M → Prop) (p : Form (n+2))
    (valP : ∀ e : Fin 2 → M, sat (join ρ e) p ↔ P (e 0) (e 1)) (z : X) :
    View r (N (n+1)) (setAt (A.params ρ) 0 z) (binaryZ (N 0) p)
      (∃ x y, OP r z (A.bar x) (A.bar y) ∧ P x y) := by
  have hz : Slot (N (n+1)) (setAt (A.params ρ) 0 z) (N 0) z :=
    ⟨Nat.zero_lt_succ _,rfl⟩
  apply A.existential
  intro x
  apply A.existential
  intro y
  apply View.both (view_OP hz.wk.wk Slot.top.wk Slot.top)
  let e : Fin 2 → M := Fin.cases x (Fin.cases y Fin.elim0)
  apply View.changeProp _ (valP e)
  apply A.formula
  intro j
  cases j using Fin.cases with
  | zero => exact Slot.top.wk
  | succ j =>
    cases j using Fin.cases with
    | zero => exact Slot.top
    | succ j => exact (A.env_params ρ z j).wk.wk

/-- Arithmetic comprehension on the inner omega follows by separation
from a double power set, including parameters of the formula. -/
theorem binary (P : M → M → Prop) (d : Definable₂ P) :
    ∃ D, ∀ i b, At r D (A.bar i) (A.bar b) ↔ P i b := by
  obtain ⟨l,defP⟩ := d
  have cov : LTF.A.Model.Cover l l.get := fun x hx => by
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp hx
    exact ⟨j,hj⟩
  obtain ⟨p,v⟩ := defP l.get cov
  obtain ⟨B,hB⟩ := pair_space A.U w
  obtain ⟨D,hD⟩ := cut A.U B (A.fresh_pair l.get P p v)
  refine ⟨D,fun i b => ?_⟩
  constructor
  · rintro ⟨z,hz,k⟩
    obtain ⟨_,x,y,g,h⟩ := (hD z).mp hz
    obtain ⟨rfl,rfl⟩ : i = x ∧ b = y := ⟨A.inj (k.inj g).1,A.inj (k.inj g).2⟩
    exact h
  · intro h
    obtain ⟨z,k⟩ := ordered A.U (A.bar i) (A.bar b)
    exact ⟨z,(hD z).mpr ⟨hB z _ _ (A.mem _) (A.mem _) k,i,b,k,h⟩,k⟩

def arithmetic : Arithmetic r w M :=
  ⟨A.bar,A.mem,A.full,A.zero,A.next,fun i m => (A.plus i m _).mpr rfl,A.binary⟩

end Presentation

end
end F1PA.Sets

