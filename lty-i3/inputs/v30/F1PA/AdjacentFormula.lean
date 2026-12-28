import F1PA.CarryLevel
/-! Elementarity of the literal inclusion for any fixed external formula.
This does not quantify over the set model's internal formula codes. -/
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
variable {A : Presentation r w M}
variable {α β γ δ' ρ σ τ φ χ ψ ζ ξ μ ν ι π : InSet r V}

open LTF.B (Fm)
open LTF.B.Fm (Holds)

def boundedFm : Fm → Fm
  | .eq i j => .eq (i+1) (j+1)
  | .mem i j => .mem (i+1) (j+1)
  | .neg a => .neg (boundedFm a)
  | .imp a b => .imp (boundedFm a) (boundedFm b)
  | .all i a => .all (i+1) (.imp (.mem (i+1) 0) (boundedFm a))

def reserve (a : X) (b : Nat → X) : Nat → X
  | 0 => a
  | i+1 => b i

theorem confined_bound (T : Trans r v) (u : r U v) (s : Nat → X) (b : Fm) :
    confined r v (reserve U s) (boundedFm b) ↔ confined r U s b := by
  induction b generalizing s with
  | eq i j | mem i j => rfl
  | neg b ih => exact not_congr (ih s)
  | imp b c h k => exact imp_congr (h s) (k s)
  | all i b ih =>
    have q (x : X) : setAt (reserve U s) (i+1) x = reserve U (setAt s i x) := by
      funext j
      cases j <;> simp [reserve,setAt]
    have t (x : X) : setAt s i x i = x := by simp [setAt]
    simp only [boundedFm,confined,q,reserve,t]
    exact ⟨fun h x hx => (ih _).mp (h x (T _ u _ hx) hx),
      fun h x _ hx => (ih _).mpr (h x hx)⟩

theorem Core.adjacent_formula (C : Core r w l v j k p) [IsPA M] (A : Presentation r w M)
    {i : M} (h : At r k (A.bar i) θ) (q : At r k (A.bar (S i)) η)
    (L : Level r θ U) (H : Level r η V) (s : Nat → X) (hs : ∀ n, r (s n) U) (b : Fm) :
    confined r U s b ↔ confined r V s b := by
  obtain ⟨f,d⟩ := C.powers.1.get (A.mem i)
  have up := C.power_level A h q L H d
  have e := C.element A d
  have T := C.2.2.2.1.transitive C.2.1.1.1
  rw [← confined_bound T (e.1.1.dom up),← confined_bound T (e.1.2 _ _ up)]
  apply (A.test_external (boundedFm b) (Nat.le_refl _)).transfer e
  intro n _
  cases n with
  | zero => exact up
  | succ n => exact C.power_fixes_rank A h L d _ (hs n)

theorem Core.adjacent_holds (C : Core r w l v j k p) [IsPA M] (A : Presentation r w M)
    {i : M} (h : At r k (A.bar i) θ) (q : At r k (A.bar (S i)) η)
    (L : Level r θ U) (H : Level r η V) (s : Nat → InSet r U) (b : Fm) :
    Holds (Rel r U) s b ↔ Holds (Rel r V)
      (fun n => ⟨(s n).val,H.below A.U (C.limits A q).1
        (C.increasing A (lt_succ_self _) h q) L _ (s n).property⟩) b := by
  rw [← confined_iff,← confined_iff]
  exact C.adjacent_formula A h q L H _ (fun n => (s n).property) b

end
end F1PA.Sets
