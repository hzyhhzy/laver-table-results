import YarnBridge.Collect

/-! Full separation and replacement in an arbitrary ground or generic quotient presented by Hu's Base with infinity. -/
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

open LTF.B.ZFHelpers
open LTF.HUGE.Standard (TrueIn)

theorem holdsPure {Γ : Type} [LTF.CHOICE.Scope X Γ] (p : Fm)
    (a : Γ → Nat → X) (d : ∀ j, SlotVar id (fun z => a z j)) :
    TypedPure r id (fun z => Holds r (a z) p) := by
  induction p generalizing Γ with
  | eq i j => exact .eq (d i) (d j)
  | mem i j => exact .mem (d i) (d j)
  | neg p ih => exact .neg (ih a d)
  | imp p q h k => exact .imp (h a d) (k a d)
  | all i p ih =>
    simp only [Holds]
    apply TypedPure.all
    apply ih (fun z : X × Γ => setAt (a z.2) i z.1)
    intro j
    by_cases h : j = i
    · simp only [h,setAt,ite_true]
      exact .top
    simp only [setAt,ite_eq_right h]
    exact (d j).wk

theorem singlePure (v : Nat → X) (p : Fm) :
    TypedPure r id (fun x => Holds r (setAt v 0 x) p) := by
  apply holdsPure p (fun x => setAt v 0 x)
  intro j
  cases j with
  | zero => exact .root
  | succ i => exact .param (v (i+1))

def Holds₂ (r : X → X → Prop) (v : Nat → X) (p : Fm) (x y : X) :=
  Holds r (setAt (setAt v 0 x) 1 y) p

theorem doublePure (v : Nat → X) (p : Fm) : Poset.Binary r (Holds₂ r v p) := by
  intro Γ _ x y a b
  apply holdsPure p (fun z => setAt (setAt v 0 (x z)) 1 (y z))
  intro j
  match j with
  | 0 => exact a
  | 1 => exact b
  | i+2 => exact .param (v (i+2))

variable (B : Base r)

include B
theorem basic (inf : ∃ a, Ind r a) : F1PA.Reading.Interpretation.Basic r := by
  obtain ⟨a,h⟩ := inf
  obtain ⟨o,_,z⟩ := h.1
  refine ⟨B.ext,⟨o,z⟩,B.rows.two,B.union,B.power,⟨a,h⟩,?_⟩
  exact fun x k => B.foundation x (Classical.byContradiction fun n => k fun y m => n ⟨y,m⟩)

theorem cutImage {P : X → X → Prop} (d : Poset.Binary r P) (a : X)
    (g : ∀ x, r x a → ∃ y, P x y ∧ ∀ z, P x z → z = y) :
    ∃ b, ∀ y, r y b ↔ ∃ x, r x a ∧ P x y := by
  obtain ⟨b,h⟩ := B.collect P d a
  have t : TypedPure r id (fun y => ∃ x, r x a ∧ P x y) :=
    .ex (.both (.mem .top (.param a)) (d .top (.wk .root)))
  obtain ⟨c,k⟩ := B.sep _ t b
  refine ⟨c,fun y => (k y).trans ⟨And.right,fun e => ⟨?_,e⟩⟩⟩
  obtain ⟨x,m,u⟩ := e
  obtain ⟨z,l,v⟩ := h _ m ⟨y,u⟩
  obtain ⟨w,_,eq⟩ := g x m
  exact ((eq z v).trans (eq y u).symm) ▸ l

omit B in
private theorem bound {p : Fm} {i} (h : p.free i = true) : i < span p :=
  Nat.lt_of_not_le fun u => by rw [above u] at h; contradiction

theorem sep (p : Fm) : TrueIn r (separation p) := by
  intro s
  simp only [separation,Holds,holds_exF,holds_iffF,holds_andF]
  intro a
  obtain ⟨b,h⟩ := B.sep _ (singlePure s p) a
  refine ⟨b,fun x => ?_⟩
  have e : Holds r (setAt (setAt (setAt s (span p + 2) a) (span p + 2 + 1) b) 0 x) p ↔
      Holds r (setAt s 0 x) p := by
    apply holds_congr
    intro i hi
    have := bound hi
    simp [setAt,show i ≠ span p + 2 + 1 by omega,show i ≠ span p + 2 by omega]
  rw [e]
  simpa [setAt] using h x

theorem replacementFor (p : Fm) : TrueIn r (replacement p) := by
  intro s
  simp only [replacement,uniqueOutput,Holds,holds_exF,holds_iffF,holds_andF]
  intro a h
  have g : ∀ x, r x a → ∃ y, Holds₂ r s p x y ∧
      ∀ z, Holds₂ r s p x z → z = y := by
    intro x m
    obtain ⟨y,k,t,e,v⟩ := h x (by simpa [setAt] using m)
    have l : t = y := by simpa [setAt] using e
    subst t
    refine ⟨y,?_,fun z w => ?_⟩
    · refine (holds_congr p ?_).mp k
      intro i hi
      have := bound hi
      simp [setAt,show i ≠ span p + 2 by omega]
    have q := v z
    have d : Holds₂ r s p x z → z = y := by
      intro u
      have r := q (by
        refine (holds_congr p ?_).mp u
        intro i hi
        have := bound hi
        by_cases j : i = 1
        · simp [setAt,j]
        simp [setAt,j,show i ≠ span p + 2 by omega,show i ≠ span p + 4 by omega])
      simpa [setAt] using r
    exact d w
  obtain ⟨b,k⟩ := cutImage B (doublePure s p) a g
  refine ⟨b,fun y => ?_⟩
  refine Iff.trans ?_ ((k y).trans ?_)
  · simp [setAt]
  apply exists_congr
  intro x
  apply and_congr
  · simp [setAt]
  refine holds_congr p ?_
  intro i hi
  have := bound hi
  by_cases j : i = 1
  · simp [setAt,j]
  simp [setAt,j,show i ≠ span p + 2 by omega,show i ≠ span p + 2 + 1 by omega]

theorem pure (inf : ∃ a, Ind r a) : PureZF r :=
  ⟨checked_fixed (basic B inf),sep B,replacementFor B⟩

end
end YarnBridge
