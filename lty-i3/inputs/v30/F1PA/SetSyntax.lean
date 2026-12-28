import F1PA.ArithmeticCut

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

namespace Syntax
open Presentation
def trivial : Nat → Unit := fun _ => ()
def R : Unit → Unit → Prop := fun _ _ => False
def Built (i : T) (p : Z) := ∃ P, View R i trivial p P
def Var (i a : T) := Slot i trivial a ()

variable {u t : Z}
theorem both (p : Built i u) (q : Built i t) : Built i (joinZ andS u t) := by
  obtain ⟨_,d⟩ := p; obtain ⟨_,e⟩ := q
  exact ⟨_,d.both e⟩
theorem arrow (p : Built i u) (q : Built i t) : Built i (joinZ impS u t) := by
  obtain ⟨_,d⟩ := p; obtain ⟨_,e⟩ := q
  exact ⟨_,d.imp e⟩
theorem neg (p : Built i u) : Built i (notZ u) := by
  obtain ⟨_,d⟩ := p; exact ⟨_,d.neg⟩
theorem put_unit (i : T) (x : Unit) : put trivial i x = trivial :=
  funext fun _ => Subsingleton.elim _ _
theorem ex {t : T → Z} (p : Built (inc i) (t i)) : Built i (exZ t) := by
  obtain ⟨P,d⟩ := p
  refine ⟨∃ _ : Unit, P,View.ex ?_⟩
  intro x; rw [put_unit]; exact d
theorem all {t : T → Z} (p : Built (inc i) (t i)) : Built i (allZ t) := by
  obtain ⟨P,d⟩ := p
  refine ⟨∀ _ : Unit, P,View.all ?_⟩
  intro x; rw [put_unit]; exact d
theorem top : Var (inc i) i := ⟨Nat.lt_succ_self _,rfl⟩
theorem Var.wk (h : Var i a) : Var (inc i) a := ⟨Nat.lt_succ_of_lt h.1,rfl⟩

theorem finite (n : Nat) (h : Var i a) : Built i (finiteZ n a) := by
  induction n generalizing i a with
  | zero => exact ⟨_,view_Empty h⟩
  | succ n ih =>
    rw [finiteZ]
    apply ex
    exact both (ih top) ⟨_,view_Succ top h.wk⟩

theorem term {σ : Fin n → T} (t : Term n) (s : ∀ j, Var i (σ j)) (h : Var i a) :
    Built i (evalT σ t a) := by
  induction t generalizing i a with
  | var j => exact ⟨_,View.eq h (s j)⟩
  | num j => exact finite j h
  | add t u ht hu =>
    rw [evalT]
    apply ex; apply ex
    apply both (ht (fun j => (s j).wk.wk) top.wk)
    apply both (hu (fun j => (s j).wk.wk) top)
    exact ⟨_,view_Sum top.wk top h.wk.wk⟩
  | mul t u ht hu =>
    rw [evalT]
    apply ex; apply ex
    apply both (ht (fun j => (s j).wk.wk) top.wk)
    apply both (hu (fun j => (s j).wk.wk) top)
    exact ⟨_,view_Times top.wk top h.wk.wk⟩
  | pow t u ht hu =>
    rw [evalT]
    apply ex; apply ex
    apply both (ht (fun j => (s j).wk.wk) top.wk)
    apply both (hu (fun j => (s j).wk.wk) top)
    exact ⟨_,view_Exponent top.wk top h.wk.wk⟩

theorem formula {σ : Fin n → T} (p : Form n) (s : ∀ j, Var i (σ j)) : Built i (evalF σ p) := by
  induction p generalizing i with
  | eq t u | lt t u =>
    rw [evalF]
    apply ex; apply ex
    apply both (term t (fun j => (s j).wk.wk) top.wk)
    apply both (term u (fun j => (s j).wk.wk) top)
    first | exact ⟨_,View.eq top.wk top⟩ | exact ⟨_,View.mem top.wk top⟩
  | neg p hp => exact neg (hp s)
  | imp p q hp hq => exact arrow (hp s) (hq s)
  | all p hp =>
    rw [evalF]
    apply all
    apply arrow ⟨_,view_NatSet top⟩
    apply hp
    intro j
    cases j using Fin.cases with
    | zero => exact top
    | succ j => exact (s j).wk
end Syntax

theorem omega_exists (U : PureZF r) (x : X) : ∃ w, Omega r w := by
  have v : View r (N 0) (fun _ => x) LaverReflection.fixedZF[5] (∃ a, Ind r a) := by
    apply View.ex
    intro a
    exact view_Ind Slot.top
  obtain ⟨a,ha⟩ := fixedView U _ (List.getElem_mem _) v
  have d (z : X) : View r (N 1) (LTF.B.Fm.setAt (fun _ => x) 0 z)
      (natZ (N 0)) (NatSet r z) := view_NatSet ⟨by decide,rfl⟩
  obtain ⟨w,hw⟩ := cut U a d
  exact ⟨w,fun z => (hw z).trans ⟨fun h => h.2,fun h => ⟨h a ha,h⟩⟩⟩

end
end F1PA.Sets

