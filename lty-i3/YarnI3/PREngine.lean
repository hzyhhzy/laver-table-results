import YarnI3.InternalGraph
import F1PA.MixedArithmetic
import LTF.HUGE.Natural

/-! The same primitive-recursive programs will be evaluated externally in the natural numbers and by the compiled formula on the full omega of a model. -/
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

namespace Bounded
open LTF.A.Model (Ops IsPA num S le lt zero_le lt_succ_self le_refl lt_of_le_of_lt
  lt_of_lt_of_le lt_trans le_trans le_of_lt lt_irrefl add mul pow DP DT Definable Definable₂
  dt_var dt_const dt_add dt_mul dt_pow dp_eq dp_lt dp_and dp_or dp_imp dp_all dp_ex dp_not)
open scoped F1PA.Sets.World LTF.HUGE.Finite
attribute [local instance] World.pa
variable {M : Type} [Ops M] [IsPA M] {n k : Nat}

structure Engine (M : Type) [Ops M] where
  run : {n : Nat} → PR n → (Fin n → M) → M → Prop
  zero : ∀ {n} (x : Fin n → M), run .zero x (num 0)
  arg : ∀ {n} (x : Fin n → M) (i : Fin n), run (.arg i) x (x i)
  succ : ∀ {n} {x : Fin n → M} {p : PR n} {u : M}, run p x u → run (.succ p) x (S u)
  rename : ∀ {n k} {p : PR n} {x : Fin k → M} {u : M} (f : Fin n → Fin k),
    run p (fun i => x (f i)) u → run (p.rename f) x u
  loop : ∀ {n} {x : Fin n → M} {p q : PR n} {d : PR (n+2)} {m : M} (a : M → M),
    Definable₂ (fun i y => a i = y) → run p x m → run q x (a (num 0)) →
    (∀ i, run d (cons i (cons (a i) x)) (a (S i))) → run (.loop p q d) x (a m)

def natural : Engine Nat where
  run p x y := p.eval x = y
  zero _ := rfl
  arg _ _ := rfl
  succ h := congrArg Nat.succ h
  rename f h := (PR.eval_rename _ f _).trans h
  loop := by
    intro n x p q d m a _ hp hq step
    rw [PR.eval,hp]
    clear hp
    induction m with
    | zero => exact hq
    | succ i ih =>
      change d.eval (cons i (cons _ x)) = a (i+1)
      rw [ih]
      exact step i

theorem graph_rename (p : PR n) (f : Fin n → Fin k) (x : Fin k → X) (y : X) :
    (p.rename f).Graph r x y ↔ p.Graph r (fun i => x (f i)) y := by
  induction p generalizing k y with
  | zero | arg => rfl
  | succ p ih =>
    rw [PR.rename,PR.Graph,PR.Graph]
    exact exists_congr fun y => and_congr_left fun _ => ih f x y
  | loop p q d hp hq hd =>
    rw [PR.rename,PR.Graph,PR.Graph]
    have step (i b : X) : (fun j => cons i (cons b x) (PR.up (PR.up f) j)) =
        cons i (cons b (fun j => x (f j))) := by
      funext j
      cases j using Fin.cases with
      | zero => rfl
      | succ j => cases j using Fin.cases <;> rfl
    unfold Iterate
    simp only [hp,hq,hd,step]

variable (A : World X)
def Actual (p : PR n) (x : Fin n → A.NatIn) (y : A.NatIn) :=
  ∀ z, p.Graph A.rel (fun j => (x j).val) z ↔ z = y.val

theorem history (a : A.NatIn → A.NatIn) (da : Definable₂ (fun i y => a i = y)) (m : A.NatIn) :
    ∃ f, Fn A.rel f (S m).val ∧ ∀ i, le i m → At A.rel f i.val (a i).val := by
  obtain ⟨f,⟨t,_⟩,e⟩ := Inner.binary_map A (S m).val (nice A.U A.W (A.nat (S m))).2.1
    (fun i y => lt i (S m) ∧ a i = y)
    (dp_and (dp_lt (dt_var 0) (dt_const _)) da) (fun _ _ h => h.1)
    (fun i h => ⟨a i,⟨h,rfl⟩,fun _ u => u.2⟩)
  exact ⟨f,t,fun i h => (e _ _).mpr ⟨LTF.A.Model.lt_succ.mpr h,rfl⟩⟩

end Bounded

end
end YarnI3
