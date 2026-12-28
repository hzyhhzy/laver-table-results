import F1PA.SetSchemes

namespace F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.B (Fm holds_iffF holds_exF holds_andF)
open LTF.B.Fm (Holds setAt)
open LaverReflection (T Z N)
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {X : Type} {r : X → X → Prop} {x y z a b c d e f g h k i j l m n o p s t u v w : X}

open LTF.HUGE.Finite
open LTF.A.Model (val sat)
open Laver.Arith (Term Form)
open LaverReflection (fixedZF)

theorem valNat {n : Nat} (ρ : StdN.Env n) (t : Term n) : val ρ t = StdN.val ρ t := by
  induction t with
  | var | num => rfl
  | add a b ha hb | mul a b ha hb | pow a b ha hb =>
    rw [val,StdN.val,ha,hb]; rfl

theorem satNat {n : Nat} (ρ : StdN.Env n) (q : Form n) : sat ρ q ↔ StdN.sat ρ q := by
  induction q with
  | eq a b | lt a b => rw [sat,StdN.sat,valNat,valNat] <;> rfl
  | neg _ h => exact not_congr (h ρ)
  | imp _ _ h k => exact imp_congr (h ρ) (k ρ)
  | all _ h => exact forall_congr' fun x => h (StdN.push ρ x)

theorem fixedView (U : PureZF r) (s : Nat → X) {a : Z} {P : Prop}
    (mem : a ∈ fixedZF) (v : View r (N 0) s a P) : P := by
  obtain ⟨A,c,t⟩ := v
  exact t.mp (U.fixed A ⟨a,mem,c.trans (valNat StdN.empty _).symm⟩ s)

theorem ext (U : PureZF r) (h : ∀ z, r z a ↔ r z b) : a = b := by
  have v : View r (N 0) (fun _ => a) fixedZF[0]
      (∀ x y, (∀ z, r z x ↔ r z y) → x = y) := by
    apply View.all
    intro x
    apply View.all
    intro y
    apply View.imp
    · apply View.all
      intro z
      exact (View.mem Slot.top Slot.top.wk.wk).iff (View.mem Slot.top Slot.top.wk)
    · exact View.eq Slot.top.wk Slot.top
  exact fixedView U _ (List.getElem_mem _) v a b h

theorem empty (U : PureZF r) (x : X) : ∃ o, Empty r o := by
  have v : View r (N 0) (fun _ => x) fixedZF[1] (∃ o, Empty r o) := by
    apply View.ex
    intro o
    exact view_Empty Slot.top
  exact fixedView U _ (List.getElem_mem _) v

theorem pair (U : PureZF r) (a b : X) : ∃ p, Pair r p a b := by
  have v : View r (N 0) (fun _ => a) fixedZF[2] (∀ x y, ∃ p, Pair r p x y) := by
    apply View.all
    intro x
    apply View.all
    intro y
    apply View.ex
    intro p
    exact view_Pair Slot.top Slot.top.wk.wk Slot.top.wk
  exact fixedView U _ (List.getElem_mem _) v a b

theorem union (U : PureZF r) (a : X) : ∃ u, ∀ x, r x u ↔ ∃ b, r b a ∧ r x b := by
  have v : View r (N 0) (fun _ => a) fixedZF[3]
      (∀ A, ∃ u, ∀ x, r x u ↔ ∃ b, r b A ∧ r x b) := by
    apply View.all
    intro A
    apply View.ex
    intro u
    apply View.all
    intro x
    apply View.iff (View.mem Slot.top Slot.top.wk)
    apply View.ex
    intro b
    exact (View.mem Slot.top Slot.top.wk.wk.wk).both (View.mem Slot.top.wk Slot.top)
  exact fixedView U _ (List.getElem_mem _) v a

theorem foundation (U : PureZF r) (h : r b a) : ∃ x, r x a ∧ ∀ y, r y x → ¬ r y a := by
  have v : View r (N 0) (fun _ => a) fixedZF[6]
      (∀ A, ¬ Empty r A → ∃ x, r x A ∧ ∀ y, r y x → ¬ r y A) := by
    apply View.all
    intro A
    apply View.imp (view_Empty Slot.top).neg
    apply View.ex
    intro x
    apply View.both (View.mem Slot.top Slot.top.wk)
    apply View.all
    intro y
    exact (View.mem Slot.top Slot.top.wk).imp (View.mem Slot.top Slot.top.wk.wk).neg
  exact fixedView U _ (List.getElem_mem _) v a fun e => e b h

open LTF.B.ZFHelpers (separation span above)

/-- Only first-order definable predicates may be separated. The ambient
set and the result occupy fresh names, even if the matrix uses binders. -/
theorem cut (U : PureZF r) (a : X) {P : X → Prop} {i : T} {s : Nat → X} {φ : Z}
    (v : ∀ x, View r i (setAt s 0 x) φ (P x)) :
    ∃ b, ∀ x, r x b ↔ r x a ∧ P x := by
  obtain ⟨p,c,_⟩ := v a
  have k := U.separationFor p s
  simp only [separation,Holds,holds_exF,holds_iffF,holds_andF] at k
  obtain ⟨b,hb⟩ := k a
  refine ⟨b,fun x => ?_⟩
  have q := hb x
  have e : Holds r (setAt (setAt (setAt s (span p + 2) a) (span p + 2 + 1) b) 0 x) p ↔ P x := by
    refine (Fm.holds_congr p ?_).trans ((v x).atForm c)
    intro j hj
    have lt : j < span p := by
      apply Classical.byContradiction
      intro hn
      rw [above (Nat.le_of_not_gt hn)] at hj
      contradiction
    simp [setAt,show j ≠ span p + 2 + 1 by omega,show j ≠ span p + 2 by omega]
  rw [e] at q
  simpa [setAt] using q

end
end F1PA.Sets

