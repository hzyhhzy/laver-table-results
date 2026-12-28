import F1PA.ComprehendTranslation
namespace F1PA.Labels
open F1PA.Reading
open LTF.A.Model
open Board
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500
variable {X Y Z M I J : Type} {n : Nat}
namespace Cut

variable {A : Space X} {E : Block A Z} {Γ : Slots I X} {u v x y z a b c d : X}
variable [Ops M] {K : Chain A M}


theorem Local.reindex {P : I → Z → Prop} (v : Local E Γ P) {Δ : Slots J X}
    (a : J → I) (h : ∀ x, Γ x → Δ (x ∘ a)) : Local E Δ (fun j => P (a j)) := by
  induction v generalizing J with
  | eq x y => exact .eq (h _ x) (h _ y)
  | mem x y => exact .mem (h _ x) (h _ y)
  | low x y => exact .low (h _ x) (h _ y)
  | tri x y z => exact .tri (h _ x) (h _ y) (h _ z)
  | valid c => exact .valid (h _ c)
  | extra c x y => exact .extra (h _ c) (h _ x) (h _ y)
  | neg _ d => exact .neg (d a h)
  | both _ _ d e => exact .both (d a h) (e a h)
  | either _ _ d e => exact .either (d a h) (e a h)
  | arr _ _ d e => exact .arr (d a h) (e a h)
  | iff _ _ d e => exact .iff (d a h) (e a h)
  | ex _ d =>
    apply Local.ex
    apply d (Δ:=Up Δ) (fun j => (a j.1,j.2))
    intro x u
    cases u with
    | here => exact Up.here
    | prev v => exact Up.prev (h _ v)
  | all _ d =>
    apply Local.all
    apply d (Δ:=Up Δ) (fun j => (a j.1,j.2))
    intro x u
    cases u with
    | here => exact Up.here
    | prev v => exact Up.prev (h _ v)

/-- Only the geometry needed for (9) at the first cut. The admissible
first-coordinate bounds are cells below y₀ whose shifts are below y₀. -/
structure Cells (K : Chain A M) where
  cell : X → X
  le : X → X → Prop
  zero : X
  zero_low : A.below zero (K.y (num 0))
  zero_ok : le (cell zero) (cell zero)
  prior : ∀ s, A.below s (K.y (num 0)) → ∀ x, A.child x s → le (cell x) (cell s)
  next : ∀ t, cell t = K.y (num 0) → A.below t (K.y (S (num 0)))
  positive : ∀ t, cell t = K.y (num 0) → ∀ x, A.child x t ↔ A.read t zero x

/-- Instance d = cell(s), c = y₀ of (9). Here s < y₀ so it is fixed
by h. In particular the shifted first argument is an *input* of P. -/
def Record (B : Cells K) (E : Block A Z) :=
  ∀ {P : X × X → Z → Prop}, Local E Pair P → ∀ p s,
    A.below s (K.y (num 0)) → ∃ t, B.cell t = K.y (num 0) ∧ ∀ x y,
      A.read t x y ↔ B.le (B.cell x) (B.cell s) ∧ A.below y (K.y (num 0)) ∧ P (A.h x,y) p

variable {B : Cells K}

theorem Record.unary (R : Record B E) {P : X → Z → Prop} (e : Local E One P) (p : Z) :
    ∃ t, A.below t (K.y (S (num 0))) ∧ ∀ x, A.child x t ↔ A.below x (K.y (num 0)) ∧ P x p := by
  have d : Local E Pair (fun j => P j.2) := by
    apply e.reindex Prod.snd
    intro f h
    cases h with
    | self => exact .snd
    | lit x => exact .lit x
  obtain ⟨t,h,k⟩ := R d p B.zero B.zero_low
  refine ⟨t,B.next t h,fun x => (B.positive t h x).trans ((k _ _).trans ?_)⟩
  exact ⟨And.right,fun q => ⟨B.zero_ok,q⟩⟩

theorem Record.binary (R : Record B E) {P : X × X → Z → Prop} (e : Local E Pair P)
    (p : Z) (s : X) (h : A.below s (K.y (num 0))) :
    ∃ t, A.below t (K.y (S (num 0))) ∧ ∀ x y, A.child x s → A.child y s →
      (A.read t x y ↔ P (x,y) p) := by
  obtain ⟨t,b,k⟩ := R e p s h
  refine ⟨t,B.next t b,?_⟩
  intro x y u v
  rw [k,K.fix _ (A.closed _ _ _ u h)]
  exact ⟨fun z => z.2.2,fun g => ⟨B.prior s h _ u,A.closed _ _ _ v h,g⟩⟩
end Cut
end
end F1PA.Labels
