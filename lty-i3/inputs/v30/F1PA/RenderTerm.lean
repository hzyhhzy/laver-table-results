import F1PA.RenderSyntax

/-! Truth of the term translation with the precise slots used on tape. -/
namespace F1PA.Span
open LTF.A.Model
open Laver.Arith (Term Form Sub)
open F1PA.Internal (empty push values)
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
variable {M : Type} [Ops M] {n h : Nat}
open LaverReflection (T N inc exS andS impS negS allS equal member natZ
  addZ mulZ powZ finiteZ)
open LTF.HUGE.Standard.Template
open LTF.B (Fm)
open LTF.B.Fm (Holds setAt)
open F1PA.Sets hiding empty
variable {X : Type} {r : X → X → Prop} {s : Nat → X}
variable {p q i j : T} {P Q : Prop}
variable {w : X} (A : Presentation r w M) {ρ : Fin n → M} {z : Nat}

def Fits (h : Nat) (s : Nat → X) (ρ : Fin n → M) :=
  ∀ j, j.val < h → s (index h j.val) = A.bar (ρ j)

variable {A}
theorem Fits.temp (a : Fits A h s ρ) (d : h ≤ z) (x : X) :
    Fits A h (setAt s z x) ρ := by
  intro j hj
  have f : index h j.val ≠ z := by unfold index; omega
  rw [setAt,ite_eq_right f]; exact a _ hj
theorem Fits.next (a : Fits A h s ρ) (x : M) :
    Fits A (h+1) (setAt s h (A.bar x)) (push ρ x) := by
  intro j hj
  cases j using Fin.cases with
  | zero =>
    change setAt s h (A.bar x) (h+1-1) = A.bar x
    simp [setAt]
  | succ j =>
    change j.val+1 < h+1 at hj
    change setAt s h (A.bar x) (h+1-(j.val+1+1)) = A.bar (ρ j)
    rw [show h+1-(j.val+1+1) = index h j.val by unfold index; omega]
    exact a.temp (Nat.le_refl h) _ j (by omega)

theorem ixN (n : Nat) : ix (N n) = n := rfl

theorem hslot (s : Nat → X) (z : Nat) : Slot (inc (N z)) s (N z) (s z) :=
  ⟨Nat.lt_succ_self _,rfl⟩

theorem calc_bin {x y : X} {op : T → T → T → T → T}
    {P : X → X → X → Prop}
    (L : ∀ a b, Shows r (setAt (setAt s (z+1) a) (z+2) b) p (a = x))
    (R : ∀ a b, Shows r (setAt (setAt s (z+1) a) (z+2) b) q (b = y))
    (O : ∀ a b, Shows r (setAt (setAt s (z+1) a) (z+2) b)
      (op (inc (N z)) (inc (inc (N z))) (N z) (inc (inc (inc (N z))))) (P a b (s z))) :
    Shows r s (bin z p q op) (P x y (s z)) := by
  have v : Shows r s (bin z p q op) (∃ a b, a = x ∧ b = y ∧ P a b (s z)) := by
    apply Shows.ex
    intro a; apply Shows.ex; intro b
    exact (L a b).both ((R a b).both (O a b))
  exact v.change (by simp)

variable (A)
theorem term_true (t : Term n) (d : Fits A h s ρ) (hz : h ≤ z) (g : okTerm h t = true) :
    Shows r s (tm h z t) (s z = A.bar (val ρ t)) := by
  induction t generalizing s z with
  | var j =>
    have e := d j (of_decide_eq_true g)
    exact (Shows.eq (r:=r) (s:=s) (N z) (N (index h j.val))).change
      (by rw [ixN,ixN,e,val])
  | num k => exact A.literal k (hslot s z)
  | add t u l b =>
    obtain ⟨g₁,g₂⟩ := Bool.and_eq_true _ _ |>.mp g
    rw [tm,val]
    apply Shows.change _ (A.plus _ _ _)
    apply calc_bin (P:=Sum r)
    · intro a c
      apply Shows.change (l (z:=z+1) ((d.temp (by omega : h ≤ z+1) a).temp
        (by omega : h ≤ z+2) c) (by omega) g₁)
      simp [setAt]
    · intro a c
      apply Shows.change (b (z:=z+2) ((d.temp (by omega : h ≤ z+1) a).temp
        (by omega : h ≤ z+2) c) (by omega) g₂)
      simp [setAt]
    · intro a c
      exact view_Sum (Slot.top (i:=inc (N z)) (s:=s) (x:=a)).wk
        Slot.top (hslot s z).wk.wk
  | mul t u l b =>
    obtain ⟨g₁,g₂⟩ := Bool.and_eq_true _ _ |>.mp g
    rw [tm,val]
    apply Shows.change _ (A.times _ _ _)
    apply calc_bin (P:=Times r)
    · intro a c
      apply Shows.change (l (z:=z+1) ((d.temp (by omega : h ≤ z+1) a).temp
        (by omega : h ≤ z+2) c) (by omega) g₁)
      simp [setAt]
    · intro a c
      apply Shows.change (b (z:=z+2) ((d.temp (by omega : h ≤ z+1) a).temp
        (by omega : h ≤ z+2) c) (by omega) g₂)
      simp [setAt]
    · intro a c
      exact view_Times (Slot.top (i:=inc (N z)) (s:=s) (x:=a)).wk
        Slot.top (hslot s z).wk.wk
  | pow t u l b =>
    obtain ⟨g₁,g₂⟩ := Bool.and_eq_true _ _ |>.mp g
    rw [tm,val]
    apply Shows.change _ (A.power _ _ _)
    apply calc_bin (P:=Exponent r)
    · intro a c
      apply Shows.change (l (z:=z+1) ((d.temp (by omega : h ≤ z+1) a).temp
        (by omega : h ≤ z+2) c) (by omega) g₁)
      simp [setAt]
    · intro a c
      apply Shows.change (b (z:=z+2) ((d.temp (by omega : h ≤ z+1) a).temp
        (by omega : h ≤ z+2) c) (by omega) g₂)
      simp [setAt]
    · intro a c
      exact view_Exponent (Slot.top (i:=inc (N z)) (s:=s) (x:=a)).wk
        Slot.top (hslot s z).wk.wk

end
end F1PA.Span
