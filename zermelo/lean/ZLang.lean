import ZOmegaGraph

/-! Pure first-order language, with two atoms and no named constants.
    α is a supply of free variable names. A binder adds a fresh name. -/
set_option autoImplicit false
namespace Zerm

inductive SF : Type → Type 1
  | eq {α : Type} (x y : α) : SF α
  | mem {α : Type} (x y : α) : SF α
  | neg {α : Type} (a : SF α) : SF α
  | conj {α : Type} (a b : SF α) : SF α
  | ex {α : Type} (a : SF (Option α)) : SF α

def bind {α D : Type} (v : α → D) (x : D) : Option α → D
  | none => x
  | some i => v i

namespace SF
variable {α β : Type}

def ren {α β : Type} (f : α → β) : SF α → SF β
  | .eq x y => .eq (f x) (f y)
  | .mem x y => .mem (f x) (f y)
  | .neg a => .neg (a.ren f)
  | .conj a b => .conj (a.ren f) (b.ren f)
  | .ex a => .ex (a.ren (Option.map f))

def wk (a : SF α) := a.ren some
def imp (a b : SF α) := (a.conj b.neg).neg
def disj (a b : SF α) := a.neg.imp b
def iffF (a b : SF α) := (a.imp b).conj (b.imp a)
def all (a : SF (Option α)) := a.neg.ex.neg
def bot : SF α := .ex (.neg (.eq none none))
end SF

structure World where
  D : Type
  mem : D → D → Prop

namespace World
variable {α β : Type} (W : World)
def sat : {α : Type} → SF α → (α → W.D) → Prop
  | _,.eq a b,e => e a = e b
  | _,.mem a b,e => W.mem (e a) (e b)
  | _,.neg a,e => ¬ sat a e
  | _,.conj a b,e => sat a e ∧ sat b e
  | _,.ex a,e => ∃ x, sat a (bind e x)

def trueS (a : SF Empty) : Prop := W.sat a Empty.elim

theorem sat_ren (a : SF α) (ρ : α → β) (v : β → W.D) (w : α → W.D)
    (e : ∀ i, v (ρ i) = w i) : W.sat (a.ren ρ) v ↔ W.sat a w := by
  induction a generalizing β with
  | eq | mem => simp only [SF.ren,sat,e]
  | neg _ ih => exact not_congr (ih _ _ _ e)
  | conj _ _ l r => exact and_congr (l _ _ _ e) (r _ _ _ e)
  | ex a ih =>
    simp only [SF.ren,sat]
    apply exists_congr
    intro x
    apply ih
    rintro (_|i)
    · rfl
    · exact e i

theorem sat_wk (a : SF α) (v : α → W.D) (x : W.D) :
    W.sat a.wk (bind v x) ↔ W.sat a v :=
  W.sat_ren _ _ _ _ (fun _ => rfl)
theorem sat_imp (a b : SF α) (e : α → W.D) :
    W.sat (a.imp b) e ↔ (W.sat a e → W.sat b e) := by
  simp [SF.imp,sat]
theorem sat_disj (a b : SF α) (e : α → W.D) :
    W.sat (a.disj b) e ↔ W.sat a e ∨ W.sat b e := by
  rw [SF.disj,sat_imp,sat]
  exact Classical.or_iff_not_imp_left.symm
theorem sat_iff (a b : SF α) (e : α → W.D) :
    W.sat (a.iffF b) e ↔ (W.sat a e ↔ W.sat b e) := by
  rw [SF.iffF,sat,sat_imp,sat_imp]
  exact ⟨fun v => ⟨v.1,v.2⟩,fun v => ⟨v.mp,v.mpr⟩⟩
theorem sat_all (a : SF (Option α)) (e : α → W.D) :
    W.sat a.all e ↔ ∀ x, W.sat a (bind e x) := by
  simp [SF.all,sat]
theorem notBot (e : α → W.D) : ¬ W.sat SF.bot e := fun ⟨_,h⟩ => h rfl

def Zero (x : W.D) := ∀ y, ¬W.mem y x
def Next (x y : W.D) := ∀ t, W.mem t y ↔ W.mem t x ∨ t = x
def Sub (x y : W.D) := ∀ t, W.mem t x → W.mem t y
def Ind (w : W.D) :=
  (∃ z, W.Zero z ∧ W.mem z w) ∧ ∀ x, W.mem x w → ∃ y, W.Next x y ∧ W.mem y w
def Omega (w : W.D) := W.Ind w ∧ ∀ v, W.Ind v → W.Sub w v
def Natural (x : W.D) := ∃ w, W.Omega w ∧ W.mem x w

structure Z : Prop where
  ext : ∀ X Y, (∀ T, W.mem T X ↔ W.mem T Y) → X = Y
  empty : ∃ X, W.Zero X
  pair : ∀ X Y, ∃ Z, ∀ W', W.mem W' Z ↔ W' = X ∨ W' = Y
  union : ∀ X, ∃ Z, ∀ Y, W.mem Y Z ↔ ∃ T, W.mem T X ∧ W.mem Y T
  power : ∀ X, ∃ Z, ∀ Y, W.mem Y Z ↔ W.Sub Y X
  infinity : ∃ w, W.Ind w
  foundation : ∀ X, (∃ Y, W.mem Y X) → ∃ Y, W.mem Y X ∧ ∀ T, W.mem T Y → ¬W.mem T X
  separation : ∀ {α : Type} (a : SF (Option α)) (e : α → W.D) (X : W.D),
    ∃ Z, ∀ Y, W.mem Y Z ↔ W.mem Y X ∧ W.sat a (bind e Y)

end World
end Zerm
