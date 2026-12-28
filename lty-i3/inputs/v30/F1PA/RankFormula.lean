import F1PA.OrbitCofinal
/-! From internally coded elementarity to all individual external first-order
tests, uniformly in the two domains. -/
namespace F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.B.Fm (setAt)
open LaverReflection (T Z N allZ exZ eqZ atZ memZ)
open LTF.A.Model (Ops IsPA num S le lt le_refl lt_succ_self)
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
variable {X M I : Type} {r : X → X → Prop} {w v l k p g f u x y z a b c e j : X}
variable {Γ : (I → X) → Prop} {P Q : I → Prop}
variable [Ops M]
variable {θ δ η U V W R G H Y d q o s t : X}
variable {a' b' c' f' g' : X}
variable {B D F J K : X}

open LTF.B (Fm)
open LTF.B.Fm (Holds)

abbrev InSet (r : X → X → Prop) (v : X) := {x : X // r x v}
def Rel (r : X → X → Prop) (v : X) (x y : InSet r v) : Prop := r x.val y.val

def confined (r : X → X → Prop) (v : X) (s : Nat → X) : Fm → Prop
  | .eq i j => s i = s j
  | .mem i j => r (s i) (s j)
  | .neg b => ¬confined r v s b
  | .imp b c => confined r v s b → confined r v s c
  | .all i b => ∀ x, r x v → confined r v (setAt s i x) b

def arity : Fm → Nat
  | .eq i j | .mem i j => max (i+1) (j+1)
  | .neg b => arity b
  | .imp b c => max (arity b) (arity c)
  | .all i b => max (i+1) (arity b)

theorem confined_iff (b : Fm) (s : Nat → InSet r v) :
    confined r v (fun i => (s i).val) b ↔ Holds (Rel r v) s b := by
  induction b generalizing s with
  | eq i j => exact ⟨Subtype.ext,fun h => congrArg Subtype.val h⟩
  | mem i j => rfl
  | neg b ih => exact not_congr (ih s)
  | imp b c h k => exact imp_congr (h s) (k s)
  | all i b ih =>
    have t (y : InSet r v) :
        confined r v (setAt (fun i => (s i).val) i y.val) b ↔
        Holds (Rel r v) (setAt s i y) b := by
      rw [← ih]
      have e : setAt (fun i => (s i).val) i y.val =
          fun k => (setAt s i y k).val := by
        funext k
        simp only [setAt]
        split <;> rfl
      rw [e]
    exact ⟨fun p x => (t x).mp (p x.val x.property),fun p x h => (t ⟨x,h⟩).mpr (p _)⟩

namespace Presentation
variable [IsPA M] (A : Presentation r w M)
theorem test_external (b : Fm) {n : Nat} (q : arity b ≤ n) :
    A.Test n (fun V s => confined r V s b) := by
  induction b with
  | eq i j => rw [arity] at q; exact Test.eq (i:=i) (h:=j) A (Nat.le_trans (Nat.le_max_left _ _) q) (Nat.le_trans (Nat.le_max_right _ _) q)
  | mem i j => rw [arity] at q; exact Test.mem (i:=i) (h:=j) A (Nat.le_trans (Nat.le_max_left _ _) q) (Nat.le_trans (Nat.le_max_right _ _) q)
  | neg b h =>
    rw [arity] at q
    exact (h q).neg.change (fun _ _ => by rw [confined])
  | imp b c h k =>
    rw [arity] at q
    exact ((h (Nat.le_trans (Nat.le_max_left _ _) q)).imp (k (Nat.le_trans (Nat.le_max_right _ _) q))).change
      (fun _ _ => by rw [confined])
  | all i b h =>
    rw [arity] at q
    exact ((h (Nat.le_trans (Nat.le_max_right _ _) q)).all (show i < n from Nat.le_trans (Nat.le_max_left _ _) q)).change
      (fun _ _ => by rw [confined])

include A
theorem carry_external (E : Elem r f v u) (s : Nat → InSet r v) (t : Nat → InSet r u)
    (h : ∀ i, At r f (s i).val (t i).val) (b : Fm) :
    Holds (Rel r v) s b ↔ Holds (Rel r u) t b := by
  rw [← confined_iff,← confined_iff]
  exact (A.test_external b (Nat.le_refl _)).transfer E (fun i _ => h i)

theorem carry_view (E : Elem r f v u) {s : Nat → InSet r v} {t : Nat → InSet r u}
    (h : ∀ i, At r f (s i).val (t i).val) {i : T} {φ : Z} {P Q : Prop}
    (a : View (Rel r v) i s φ P) (b : View (Rel r u) i t φ Q) : P ↔ Q := by
  obtain ⟨B,c,d⟩ := a
  exact d.symm.trans ((A.carry_external E s t h B).trans (b.atForm c))
end Presentation

theorem Core.orbit_reflects (C : Core r w l v j k p) [IsPA M] (A : Presentation r w M)
    {i : M} (h : At r k (A.bar i) θ) (q : At r k (A.bar (S i)) η)
    (L : Level r θ U) (s t : Nat → InSet r v)
    (d : ∀ n, ((s n).val = θ ∧ (t n).val = η) ∨
      ((s n).val = (t n).val ∧ r (s n).val U)) (b : Fm) :
    Holds (Rel r v) s b ↔ Holds (Rel r v) t b := by
  obtain ⟨f,m⟩ := C.powers.1.get (A.mem i)
  apply A.carry_external (C.element A m)
  intro n
  rcases d n with ⟨x,y⟩|⟨e,w⟩
  · rw [x,y]
    exact C.shift A (le_refl _) m h q
  rw [← e]
  exact C.power_fixes_rank A h L m _ w

end
end F1PA.Sets

