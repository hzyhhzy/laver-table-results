import YarnI3.Order

/-!
The supremum of a small family of well-orders. A position is a pair
(index, point of the corresponding order). Positions with equal predecessor
ranks are identified. No ordinal strength or boundedness assumption is used.
-/
namespace YarnI3.WO
namespace SumRank
variable {I : Type} {D : I → WO}

abbrev Pos (D : I → WO) := (i : I) × (D i).α

def weak (p q : Pos D) : Prop := Fits (D p.1) (D q.1) p.2 q.2

theorem weak.refl (p : Pos D) : weak p p := Fits.refl p.2

theorem weak.trans {p q r : Pos D} (f : weak p q) (g : weak q r) : weak p r :=
  Fits.trans f g

theorem weak.total (p q : Pos D) : weak p q ∨ weak q p := by
  classical
  by_cases f : weak p q
  · exact .inl f
  obtain ⟨_,l,g⟩ := Fits.compare p.2 q.2 f
  exact .inr (g.up l)

def same (D : I → WO) : Setoid (Pos D) where
  r p q := weak p q ∧ weak q p
  iseqv := ⟨fun p => ⟨.refl p,.refl p⟩,fun h => ⟨h.2,h.1⟩,
    fun f g => ⟨f.1.trans g.1,g.2.trans f.2⟩⟩

abbrev Pt (D : I → WO) := Quotient (same D)

def atPt (i : I) (a : (D i).α) : Pt D := Quotient.mk (same D) ⟨i,a⟩

def lt (x y : Pt D) : Prop :=
  Quotient.lift₂ (fun p q => ¬ weak q p)
    (by
      intro a b c d ac bd
      apply propext
      exact not_congr ⟨fun h => bd.2.trans (h.trans ac.1),fun h => bd.1.trans (h.trans ac.2)⟩)
    x y

theorem linear (D : I → WO) : Linear (lt (D := D)) := by
  classical
  constructor
  · intro x
    induction x using Quotient.inductionOn with
    | _ x => exact fun h => h (weak.refl x)
  · intro x y z
    induction x, y, z using Quotient.inductionOn₃ with
    | _ p q r =>
      change (¬ weak q p) → (¬ weak r q) → ¬ weak r p
      intro f g u
      exact f (((weak.total q r).resolve_right g).trans u)
  · intro x y
    induction x, y using Quotient.inductionOn₂ with
    | _ p q =>
      by_cases h : weak q p
      · by_cases g : weak p q
        · exact .inr (.inl (Quotient.sound ⟨g,h⟩))
        exact .inr (.inr g)
      exact .inl h

theorem lower {i : I} {a : (D i).α} {x : Pt D} (l : lt x (atPt i a)) :
    ∃ b, (D i).rel b a ∧ (x = atPt i b ∨ lt x (atPt i b)) := by
  induction x using Quotient.inductionOn with
  | _ p =>
    obtain ⟨b,h,k⟩ := Fits.compare (A := D i) (B := D p.1) a p.2 l
    refine ⟨b,h,?_⟩
    by_cases g : Fits (D i) (D p.1) b p.2
    · exact .inl (Quotient.sound ⟨k,g⟩)
    exact .inr g

theorem wellFounded (D : I → WO) : WellFounded (lt (D := D)) := by
  constructor
  intro x
  induction x using Quotient.inductionOn with
  | _ p =>
    obtain ⟨i,a⟩ := p
    change Acc lt (atPt i a)
    induction a using (D i).wf.induction with
    | h a ih =>
      constructor
      intro z l
      obtain ⟨b,k,e|e⟩ := lower l
      · exact e.symm ▸ ih b k
      exact (ih b k).inv e

end SumRank

open SumRank

def sup {I : Type} (D : I → WO) : WO :=
  ⟨Pt D, SumRank.lt, linear D, wellFounded D⟩

variable {I : Type} {D : I → WO} {A B : WO}

def inclusion (D : I → WO) (i : I) : Emb (D i) (sup D) :=
  ⟨atPt i, fun l h => Fits.not_back h l⟩

theorem le_sup (D : I → WO) (i : I) : D i ≤ sup D := ⟨inclusion D i⟩

theorem rank_at (i : I) (a : (D i).α) :
    Fits (sup D) (D i) (atPt i a) a := by
  induction a using (D i).wf.induction with
  | h a ih =>
    apply Fits.step
    intro x l
    obtain ⟨b,k,e|e⟩ := lower l
    · exact ⟨b,k,e.symm ▸ ih b k⟩
    obtain ⟨c,g,u⟩ := (ih b k).down e
    exact ⟨c,(D i).lin.trans g k,u⟩

theorem sup_le (h : ∀ i, D i ≤ A) : sup D ≤ A := by
  apply le_iff.mpr
  intro x
  induction x using Quotient.inductionOn with
  | _ p =>
    obtain ⟨i,a⟩ := p
    obtain ⟨b,l⟩ := le_iff.mp (h i) a
    exact ⟨b,(rank_at i a).trans l⟩

theorem sup_le_iff : sup D ≤ A ↔ ∀ i, D i ≤ A :=
  ⟨fun h i => le_trans (le_sup D i) h,sup_le⟩

theorem sup_lt_iff : sup D < A ↔ ∃ a, ∀ i, D i ≤ A.cut a := by
  exact exists_congr fun _ => sup_le_iff

theorem lt_sup_iff : A < sup D ↔ ∃ i, A < D i := by
  constructor
  · intro p
    obtain ⟨i,u⟩ := Classical.not_forall.mp (mt sup_le (lt_iff.mp p))
    exact ⟨i,lt_iff.mpr u⟩
  · rintro ⟨i,h⟩
    exact lt_le h (le_sup D i)

theorem sup_monotone {J : Type} {E : J → WO} (f : I → J)
    (h : ∀ i, D i ≤ E (f i)) : sup D ≤ sup E :=
  sup_le fun i => le_trans (h i) (le_sup _ (f i))

/-- A concrete ordinal is the equivalence class of a small well-order
under mutual embeddability. -/
def equi : Setoid WO where
  r A B := A ≤ B ∧ B ≤ A
  iseqv := ⟨fun A => ⟨le_refl A,le_refl A⟩,fun h => ⟨h.2,h.1⟩,
    fun f g => ⟨le_trans f.1 g.1,le_trans g.2 f.2⟩⟩

def Ordinal := Quotient equi

def typeOf (A : WO) : Ordinal := Quotient.mk equi A

instance : LE Ordinal where
  le := Quotient.lift₂ (s₁ := equi) (s₂ := equi) (fun A B => A ≤ B)
    (fun _ _ _ _ ac bd => propext
      ⟨fun f => le_trans ac.2 (le_trans f bd.1),fun f => le_trans ac.1 (le_trans f bd.2)⟩)

instance : LT Ordinal where
  lt := Quotient.lift₂ (s₁ := equi) (s₂ := equi) (fun A B => A < B)
    (fun _ _ _ _ ac bd => propext
      ⟨fun f => le_lt ac.2 (lt_le f bd.1),fun f => le_lt ac.1 (lt_le f bd.2)⟩)

theorem type_lt : typeOf A < typeOf B ↔ A < B := Iff.rfl
theorem type_le : typeOf A ≤ typeOf B ↔ A ≤ B := Iff.rfl

theorem type_eq : typeOf A = typeOf B ↔ A ≤ B ∧ B ≤ A :=
  ⟨fun h => Quotient.exact h,fun h => Quotient.sound h⟩

theorem supremum_spec (D : I → WO) (b : Ordinal) :
    typeOf (sup D) ≤ b ↔ ∀ i, typeOf (D i) ≤ b := by
  induction b using Quotient.inductionOn with
  | _ B => exact sup_le_iff

end YarnI3.WO
