import ZAxioms
/-! Finitary classical natural deduction with equality. Each binder adds
    a fresh variable. No semantic consequence rule. A theory may include
    a non-effective family of true arithmetic axioms. -/
set_option autoImplicit false
namespace Zerm
open FiniteTypes (VN Ctx)

abbrev Theory := ∀ {α : Type}, SF α → Prop
abbrev Context (α : Type) := List (SF α)
def extend {α : Type} (Γ : Context α) : Context (Option α) := Γ.map SF.wk
def SF.atName {α} (a : SF (Option α)) (x : α) := a.ren (bind id x)

/-- In the last rule every free arithmetic parameter must be a
    natural number. Equivalently, add the universally closed true
    bounded formulas and instantiate them at natural numbers. -/
inductive Derive (T : Theory) (plus : Bool) : {α : Type} → Context α → SF α → Prop
  | hyp {α} {Γ : Context α} {a : SF α} : a ∈ Γ → Derive T plus Γ a
  | ax {α} {Γ : Context α} {a : SF α} : T a → Derive T plus Γ a
  | thin {α} {Γ Δ : Context α} {a} :
      (∀ b, b ∈ Γ → b ∈ Δ) → Derive T plus Γ a → Derive T plus Δ a
  | subst {α β} (ρ : α → β) {Γ : Context α} {a : SF α} :
      Derive T plus Γ a → Derive T plus (Γ.map (SF.ren ρ)) (a.ren ρ)
  | cut {α} {Γ : Context α} {a b : SF α} :
      Derive T plus Γ a → Derive T plus (a::Γ) b → Derive T plus Γ b
  | conj {α} {Γ : Context α} {a b : SF α} :
      Derive T plus Γ a → Derive T plus Γ b → Derive T plus Γ (a.conj b)
  | left {α} {Γ : Context α} {a b : SF α} : Derive T plus Γ (a.conj b) → Derive T plus Γ a
  | right {α} {Γ : Context α} {a b : SF α} : Derive T plus Γ (a.conj b) → Derive T plus Γ b
  | neg {α} {Γ : Context α} {a : SF α} : Derive T plus (a::Γ) SF.bot → Derive T plus Γ a.neg
  | contra {α} {Γ : Context α} {a b : SF α} :
      Derive T plus Γ a → Derive T plus Γ a.neg → Derive T plus Γ b
  | classical {α} {Γ : Context α} {a : SF α} :
      Derive T plus (a.neg::Γ) SF.bot → Derive T plus Γ a
  | ex {α} {Γ : Context α} {a : SF (Option α)} (x : α) :
      Derive T plus Γ (a.atName x) → Derive T plus Γ a.ex
  | witness {α} {Γ : Context α} {a : SF (Option α)} {b : SF α} :
      Derive T plus Γ a.ex → Derive T plus (a::extend Γ) b.wk → Derive T plus Γ b
  | fresh {α} {Γ : Context α} {a : SF α} : Derive T plus (extend Γ) a.wk → Derive T plus Γ a
  | refl {α} {Γ : Context α} (x : α) : Derive T plus Γ (.eq x x)
  | congr {α} {Γ : Context α} {x y} (a : SF (Option α)) :
      Derive T plus Γ (.eq x y) → Derive T plus Γ (a.atName x) → Derive T plus Γ (a.atName y)
  | arithmetic {α} {Γ : Context α} {g : Ctx} {a : ZOmega.Form g} (v : VN g → α) :
      plus = true → OnlyNat g → ZOmega.Bounded a →
      (∀ e, ZOmega.standardModel.sat a e) →
      (∀ i, SF.natural (v i) ∈ Γ) → Derive T plus Γ ((SF.arith id a).ren v)

namespace World
variable (W : World) {α : Type}
def models (Γ : Context α) (e : α → W.D) := ∀ a, a ∈ Γ → W.sat a e
def satisfies (T : Theory) := ∀ {α : Type} {a : SF α}, T a → ∀ e, W.sat a e

theorem sat_at (a : SF (Option α)) (x : α) (e : α → W.D) :
    W.sat (a.atName x) e ↔ W.sat a (bind e (e x)) :=
  W.sat_ren _ _ _ _ (by rintro (_|i) <;> rfl)

variable {W}
theorem models.cons {Γ : Context α} {e : α → W.D} {a}
    (h : W.models Γ e) (g : W.sat a e) : W.models (a::Γ) e := by
  intro b t
  rcases List.mem_cons.mp t with rfl|t
  · exact g
  exact h _ t

theorem models.ext {Γ : Context α} {e : α → W.D}
    (h : W.models Γ e) (x : W.D) : W.models (extend Γ) (bind e x) := by
  intro b t
  obtain ⟨a,l,rfl⟩ := List.mem_map.mp t
  exact (W.sat_wk _ _ _).mpr (h _ l)
end World

theorem Derive.sound {T : Theory} {plus : Bool} {α} {Γ : Context α} {a : SF α}
    (d : Derive T plus Γ a) (W : World) (u : Nonempty W.D) (z : W.satisfies T)
    (extra : plus = true → W.TruePiOne) (e : α → W.D) (h : W.models Γ e) :
    W.sat a e := by
  induction d with
  | hyp k => exact h _ k
  | ax b => exact z b e
  | thin m _ f => exact f e (fun _ k => h _ (m _ k))
  | subst ρ _ f =>
    apply (W.sat_ren _ ρ e (e ∘ ρ) (fun _ => rfl)).mpr
    apply f
    intro a k
    exact (W.sat_ren _ ρ e (e ∘ ρ) (fun _ => rfl)).mp
      (h _ (List.mem_map.mpr ⟨a,k,rfl⟩))
  | cut _ _ f g => exact g e (h.cons (f e h))
  | conj _ _ f g => exact ⟨f e h,g e h⟩
  | left _ f => exact (f _ h).1
  | right _ f => exact (f _ h).2
  | neg _ f => exact fun p => W.notBot e (f _ (h.cons p))
  | contra _ _ f g => exact ((g _ h) (f _ h)).elim
  | classical _ f => exact Classical.byContradiction fun p => W.notBot e (f _ (h.cons p))
  | ex x _ f => exact ⟨_,(W.sat_at _ _ _).mp (f _ h)⟩
  | witness _ _ f g =>
    obtain ⟨x,l⟩ := f e h
    exact (W.sat_wk _ _ x).mp (g _ ((h.ext x).cons l))
  | fresh _ f =>
    obtain ⟨x⟩ := u
    exact (W.sat_wk _ _ x).mp (f _ (h.ext x))
  | refl => exact rfl
  | @congr α Γ x y a _ _ f g =>
    have t : e x = e y := f _ h
    have p := (W.sat_at a _ _).mp (g _ h)
    rw [t] at p
    exact (W.sat_at a _ _).mpr p
  | arithmetic v k c b trueStd j =>
    exact (W.sat_ren _ v e (e ∘ v) (fun _ => rfl)).mpr
      (extra k c b trueStd (e ∘ v) (fun i => (W.sat_natural _ _).mp (h _ (j i))))

def Proves (T : Theory) (plus : Bool) (a : SF Empty) := Derive T plus [] a

theorem Proves.sound {T : Theory} {plus : Bool} {a : SF Empty}
    (d : Proves T plus a) (W : World) (u : Nonempty W.D) (z : W.satisfies T)
    (extra : plus = true → W.TruePiOne) : W.trueS a :=
  Derive.sound d W u z extra Empty.elim (fun _ k => nomatch k)
end Zerm
