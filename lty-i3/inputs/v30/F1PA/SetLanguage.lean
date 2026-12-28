import F1PA.SetProduct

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

/-- An arithmetic presentation at omega. Only the graphs of the
three operations are required, with their literal set-theoretic meanings. -/
structure Presentation (r : X → X → Prop) (w : X) (M : Type) [Ops M] where
  bar : M → X
  U : PureZF r
  omega : Omega r w
  mem : ∀ x, r (bar x) w
  full : ∀ z, r z w → ∃ x, z = bar x
  inj : ∀ {a b}, bar a = bar b → a = b
  numeral : ∀ k, (num (k+1) : M) = S (num k)
  zero : Empty r (bar (num 0))
  next : ∀ i, Succ r (bar i) (bar (S i))
  order : ∀ a b, r (bar a) (bar b) ↔ lt a b
  plus : ∀ a b z, Sum r (bar a) (bar b) z ↔ z = bar (add a b)
  times : ∀ a b z, Times r (bar a) (bar b) z ↔ z = bar (mul a b)
  power : ∀ a b z, Exponent r (bar a) (bar b) z ↔ z = bar (pow a b)

namespace Presentation
variable (A : Presentation r w M)
local infixr:40 " ∧ₛ " => joinZ andS
local infixr:30 " →ₛ " => joinZ impS

def lift₂ (u v : T → Z) (R : T → T → Z) : Z :=
  ex₂ fun x y => u x ∧ₛ v y ∧ₛ R x y

def evalT (σ : Fin n → T) : Term n → T → Z
  | .var j, z => eqZ z (σ j)
  | .num k, z => finiteZ k z
  | .add t u, z => lift₂ (evalT σ t) (evalT σ u) (fun a b => addZ a b z)
  | .mul t u, z => lift₂ (evalT σ t) (evalT σ u) (fun a b => mulZ a b z)
  | .pow t u, z => lift₂ (evalT σ t) (evalT σ u) (fun a b => powZ a b z)

def evalF : {n : Nat} → (Fin n → T) → Form n → Z
  | _,σ,.eq t u => lift₂ (evalT σ t) (evalT σ u) eqZ
  | _,σ,.lt t u => lift₂ (evalT σ t) (evalT σ u) memZ
  | _,σ,.neg p => notZ (evalF σ p)
  | _,σ,.imp p q => evalF σ p →ₛ evalF σ q
  | _,σ,.all p => allZ fun x => natZ x →ₛ evalF (Fin.cases x σ) p

theorem combine {u v : T → Z} {R : T → T → Z} {P : X → X → Prop}
    (hu : ∀ x' y', View r (inc (inc i)) (put (put s i x') (inc i) y') (u i) (x' = x))
    (hv : ∀ x' y', View r (inc (inc i)) (put (put s i x') (inc i) y') (v (inc i)) (y' = y))
    (hr : ∀ x' y', View r (inc (inc i)) (put (put s i x') (inc i) y') (R i (inc i)) (P x' y')) :
    View r i s (lift₂ u v R) (P x y) := by
  have h : View r i s (lift₂ u v R) (∃ a b, a = x ∧ b = y ∧ P a b) := by
    apply View.ex
    intro a
    apply View.ex
    intro b
    exact (hu a b).both ((hv a b).both (hr a b))
  exact h.changeProp (by simp)

theorem universal {t : T → Z} {P : M → Prop}
    (body : ∀ x, View r (inc i) (put s i (A.bar x)) (t i) (P x)) :
    View r i s (allZ fun x => natZ x →ₛ t x) (∀ x, P x) := by
  obtain ⟨B,c,_⟩ := body (num 0)
  let Q := fun z => LTF.B.Fm.Holds r (put s i z) B
  have v : View r i s (allZ fun x => natZ x →ₛ t x) (∀ z, NatSet r z → Q z) := by
    apply View.all
    intro z
    exact (view_NatSet Slot.top).imp ⟨B,c,Iff.rfl⟩
  apply v.changeProp
  constructor
  · exact fun h x => ((body x).atForm c).mp (h _ ((A.omega _).mp (A.mem x)))
  · intro h z hz
    obtain ⟨x,rfl⟩ := A.full z ((A.omega _).mpr hz)
    exact ((body x).atForm c).mpr (h x)

theorem literal (k : Nat) (h : Slot i s a x) :
    View r i s (finiteZ k a) (x = A.bar (num k)) := by
  induction k generalizing i s a x with
  | zero =>
    exact (view_Empty h).changeProp ⟨fun e => e.unique A.U A.zero,fun e => e.symm ▸ A.zero⟩
  | succ k ih =>
    have v : View r i s (finiteZ (k+1) a) (∃ y, y = A.bar (num k) ∧ Succ r y x) := by
      rw [finiteZ]
      apply View.ex
      intro y
      exact (ih Slot.top).both (view_Succ Slot.top h.wk)
    apply v.changeProp
    rw [A.numeral]
    constructor
    · rintro ⟨y,rfl,j⟩
      exact j.unique A.U (A.next _)
    · rintro rfl
      exact ⟨_,rfl,A.next _⟩

def Slots (i : T) (s : Nat → X) (σ : Fin n → T) (ρ : Fin n → M) :=
  ∀ j, Slot i s (σ j) (A.bar (ρ j))

theorem term {σ : Fin n → T} {ρ : Fin n → M} (t : Term n)
    (env : A.Slots i s σ ρ) (hz : Slot i s c z) :
    View r i s (evalT σ t c) (z = A.bar (val ρ t)) := by
  induction t generalizing i s c z with
  | var j => exact View.eq hz (env j)
  | num k => exact A.literal k hz
  | add t u ht hu =>
    rw [evalT,val]
    apply View.changeProp _ (A.plus _ _ z)
    apply combine (P := fun a b => Sum r a b z)
    · intro x y; exact ht (fun j => (env j).wk.wk) Slot.top.wk
    · intro x y; exact hu (fun j => (env j).wk.wk) Slot.top
    · intro x y; exact view_Sum Slot.top.wk Slot.top hz.wk.wk
  | mul t u ht hu =>
    rw [evalT,val]
    apply View.changeProp _ (A.times _ _ z)
    apply combine (P := fun a b => Times r a b z)
    · intro x y; exact ht (fun j => (env j).wk.wk) Slot.top.wk
    · intro x y; exact hu (fun j => (env j).wk.wk) Slot.top
    · intro x y; exact view_Times Slot.top.wk Slot.top hz.wk.wk
  | pow t u ht hu =>
    rw [evalT,val]
    apply View.changeProp _ (A.power _ _ z)
    apply combine (P := fun a b => Exponent r a b z)
    · intro x y; exact ht (fun j => (env j).wk.wk) Slot.top.wk
    · intro x y; exact hu (fun j => (env j).wk.wk) Slot.top
    · intro x y; exact view_Exponent Slot.top.wk Slot.top hz.wk.wk

theorem formula {σ : Fin n → T} {ρ : Fin n → M} (p : Form n) (env : A.Slots i s σ ρ) :
    View r i s (evalF σ p) (sat ρ p) := by
  induction p generalizing i s with
  | eq t u =>
    rw [evalF,sat]
    apply View.changeProp _ (show A.bar (val ρ t) = A.bar (val ρ u) ↔ val ρ t = val ρ u from
      ⟨A.inj,congrArg A.bar⟩)
    apply combine
    · intro x y; exact A.term t (fun j => (env j).wk.wk) Slot.top.wk
    · intro x y; exact A.term u (fun j => (env j).wk.wk) Slot.top
    · intro x y; exact View.eq Slot.top.wk Slot.top
  | lt t u =>
    rw [evalF,sat]
    apply View.changeProp _ (A.order _ _)
    apply combine
    · intro x y; exact A.term t (fun j => (env j).wk.wk) Slot.top.wk
    · intro x y; exact A.term u (fun j => (env j).wk.wk) Slot.top
    · intro x y; exact View.mem Slot.top.wk Slot.top
  | neg p hp => exact (hp env).neg
  | imp p q hp hq => exact (hp env).imp (hq env)
  | all p hp =>
    rw [evalF,sat]
    apply A.universal
    intro x
    apply hp
    intro j
    cases j using Fin.cases with
    | zero => exact Slot.top
    | succ j => exact (env j).wk

end Presentation

end
end F1PA.Sets

