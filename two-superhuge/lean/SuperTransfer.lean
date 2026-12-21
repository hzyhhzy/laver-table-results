import ThreeHuge.Measure

/-! # A finite-type Łoś argument

A representation identifies a type with the entire ultraproduct of a family
of local types. Normal sampling of the source of an arrow makes the same
true of the function type. Only the finite types occurring in the measure
definition will be needed.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Cardinal Ordinal ThreeHuge Set
universe u v w
namespace Q5Bounds.Targets

variable {ι : Type u} {U : Ultra ι}

def Valid (U : Ultra ι) (p : Prop) (q : ι → Prop) : Prop :=
  U.many fun i => p ↔ q i

namespace Valid
variable {a b : Prop} {f g : ι → Prop}

theorem iff_many (h : Valid U a f) : a ↔ U.many f :=
  ⟨fun x => U.mono h (fun _ e => e.mp x), fun p => U.const (U.mono₂ h p fun _ e => e.mpr)⟩

theorem of_iff (h : a ↔ U.many f) : Valid U a f := by
  by_cases e : a
  · exact U.mono (h.mp e) fun _ x => iff_of_true e x
  · exact U.mono ((U.ultra f).resolve_left (mt h.mpr e)) fun _ x => iff_of_false e x

theorem const (U : Ultra ι) (a : Prop) : Valid U a (fun _ => a) :=
  U.pure fun _ => Iff.rfl

theorem and (h : Valid U a f) (k : Valid U b g) : Valid U (a ∧ b) (fun i => f i ∧ g i) :=
  U.mono₂ h k fun _ x y => and_congr x y

theorem imp (h : Valid U a f) (k : Valid U b g) : Valid U (a → b) (fun i => f i → g i) :=
  U.mono₂ h k fun _ x y => imp_congr x y

theorem iff (h : Valid U a f) (k : Valid U b g) : Valid U (a ↔ b) (fun i => f i ↔ g i) :=
  U.mono₂ h k fun _ x y => iff_congr x y

theorem neg (h : Valid U a f) : Valid U (¬a) (fun i => ¬f i) :=
  U.mono h fun _ x => not_congr x

theorem or (h : Valid U a f) (k : Valid U b g) : Valid U (a ∨ b) (fun i => f i ∨ g i) :=
  U.mono₂ h k fun _ x y => or_congr x y

theorem congr (h : Valid U a f) (e : U.many fun i => f i ↔ g i) : Valid U a g :=
  U.mono₂ h e fun _ x y => x.trans y

theorem agree (h : Valid U a f) (k : Valid U b g) (e : U.many fun i => f i ↔ g i) :
    a ↔ b :=
  U.const (U.mono₃ h k e fun _ x y z => x.trans (z.trans y.symm))

end Valid

/-- The smallness requirement for a source type, expressed as simultaneous selection. -/
def Sample (U : Ultra ι) (A : Type u) := ∃ D : ι → Set A, Normal U univ D

theorem sample_of_bound {O A : Type u} [LinearOrder O] {s : O} {D : ι → Set O}
    (n : Normal U (Iio s) D) (h : #A ≤ width s) : Sample U A := by
  obtain ⟨c⟩ := h
  refine ⟨fun i => {a | (c a).val ∈ D i}, fun _ _ _ => trivial,
    fun a _ => n.fine _ (c a).property, ?_⟩
  intro F hF
  have r : U.many fun i => ∀ j ∈ D i, ∀ a, (c a).val = j → F i a := by
    apply n.diag
    intro j _
    by_cases h : ∃ a, (c a).val = j
    · obtain ⟨a,ha⟩ := h
      apply U.mono (hF a trivial)
      intro i hi b hb
      rwa [c.injective (Subtype.ext (hb.trans ha.symm))]
    exact U.pure fun _ a ha => (h ⟨a,ha⟩).elim
  exact U.mono r fun _ hi a ha => hi _ ha a rfl

structure Rep (U : Ultra ι) (A : Type v) (B : ι → Type v) where
  pt : Nonempty A
  val : A → (i : ι) → B i
  sep : ∀ {a b}, U.many (fun i => val a i = val b i) → a = b
  onto : ∀ f : (i : ι) → B i, ∃ a, U.many fun i => val a i = f i

namespace Rep
variable {A : Type v} {B : ι → Type v} (R : Rep U A B)

def Matches (a : A) (f : ∀ i, B i) : Prop :=
  U.many fun i => R.val a i = f i

theorem self (a : A) : R.Matches a (R.val a) := U.pure fun _ => rfl

theorem eq (a b : A) : Valid U (a = b) (fun i => R.val a i = R.val b i) :=
  Valid.of_iff ⟨by rintro rfl; exact R.self _, R.sep⟩

include R in
theorem somePoint (i : ι) : Nonempty (B i) :=
  R.pt.elim fun a => ⟨R.val a i⟩

theorem choose {q : (i : ι) → B i → Prop} (h : U.many fun i => ∃ b, q i b) :
    ∃ a : A, U.many fun i => q i (R.val a i) := by
  letI : ∀ i, Nonempty (B i) := R.somePoint
  obtain ⟨a,e⟩ := R.onto (fun i => Classical.epsilon (q i))
  exact ⟨a,U.mono₂ h e fun i hi he => he.symm ▸ Classical.epsilon_spec hi⟩

theorem ex {p : A → Prop} {q : (i : ι) → B i → Prop}
    (h : ∀ a, Valid U (p a) (fun i => q i (R.val a i))) :
    Valid U (∃ a, p a) (fun i => ∃ b, q i b) := by
  apply Valid.of_iff
  constructor
  · rintro ⟨a,ha⟩
    exact U.mono ((h a).iff_many.mp ha) fun i hi => ⟨_,hi⟩
  · intro he
    obtain ⟨a,ha⟩ := R.choose he
    exact ⟨a,(h a).iff_many.mpr ha⟩

theorem all {p : A → Prop} {q : (i : ι) → B i → Prop}
    (h : ∀ a, Valid U (p a) (fun i => q i (R.val a i))) :
    Valid U (∀ a, p a) (fun i => ∀ b, q i b) := by
  apply Valid.of_iff
  constructor
  · intro hp
    apply U.by_contra
    intro he
    obtain ⟨a,ha⟩ := R.choose (q:=fun i b => ¬q i b) (U.mono he fun _ => not_forall.mp)
    exact U.not_both ((h a).iff_many.mp (hp a)) ha
  · intro he a
    exact (h a).iff_many.mpr (U.mono he fun i hi => hi _)

def truth (U : Ultra ι) : Rep U Prop (fun _ => Prop) where
  pt := ⟨True⟩
  val p _ := p
  sep h := U.const h
  onto f := by
    rcases U.ultra f with h | h
    · exact ⟨True, U.mono h fun _ he => (eq_true he).symm⟩
    · exact ⟨False, U.mono h fun _ he => (eq_false he).symm⟩

theorem truth_iff {p : Prop} {f : ι → Prop} :
    (truth U).Matches p f ↔ Valid U p f :=
  ⟨fun h => U.mono h fun _ e => Iff.of_eq e,fun h => U.mono h fun _ e => propext e⟩

end Rep

namespace Rep
variable {A : Type u} {B : ι → Type u} {C : Type v} {E : ι → Type v}
  (R : Rep U A B) (S : Rep U C E) (h : Sample U A)

theorem ext_many {F G : (i : ι) → B i → E i}
    (e : ∀ a, U.many fun i => F i (R.val a i) = G i (R.val a i)) :
    U.many fun i => F i = G i := by
  apply U.by_contra
  intro bad
  have h : U.many fun i => ∃ y, F i y ≠ G i y := by
    apply U.mono bad
    intro i hi
    exact not_forall.mp fun hf => hi (funext hf)
  obtain ⟨a,ha⟩ := R.choose h
  exact U.not_both (e a) ha

include h in
theorem lift_fn (f : A → C) : ∃ F : (i : ι) → B i → E i,
    ∀ a, U.many fun i => F i (R.val a i) = S.val (f a) i := by
  obtain ⟨D,n⟩ := h
  have inj : U.many fun i => ∀ a ∈ D i, ∀ b ∈ D i, R.val a i = R.val b i → a = b :=
    n.diag₂ n fun a _ b _ =>
      U.mono (R.eq a b) fun _ e => e.mpr
  let F : (i : ι) → B i → E i := fun i y =>
    if hy : ∃ a ∈ D i, R.val a i = y then S.val (f hy.choose) i
    else Classical.choice (S.somePoint i)
  refine ⟨F,fun a => U.mono₂ inj (n.fine a trivial) ?_⟩
  intro i hi ha
  have yes : ∃ b ∈ D i, R.val b i = R.val a i := ⟨a,ha,rfl⟩
  dsimp only [F]
  rw [dif_pos yes, hi _ yes.choose_spec.1 a ha yes.choose_spec.2]

def arrow : Rep U (A → C) (fun i => B i → E i) where
  pt := ⟨fun _ => Classical.choice S.pt⟩
  val f := (R.lift_fn S h f).choose
  sep := by
    intro f g e
    funext a
    apply S.sep
    apply U.mono₃ e ((R.lift_fn S h f).choose_spec a) ((R.lift_fn S h g).choose_spec a)
    intro i hfg hf hg
    exact hf.symm.trans ((congrFun hfg (R.val a i)).trans hg)
  onto := by
    intro F
    choose f hf using fun a => S.onto (fun i => F i (R.val a i))
    exact ⟨f,R.ext_many fun a => U.mono₂ ((R.lift_fn S h f).choose_spec a)
      (hf a) fun _ x y => x.trans y⟩

theorem beta (f : A → C) (a : A) :
    U.many fun i => (R.arrow S h).val f i (R.val a i) = S.val (f a) i :=
  (R.lift_fn S h f).choose_spec a

theorem app {f : A → C} {F : ∀ i, B i → E i} {a : A} {g : ∀ i, B i}
    (e : (R.arrow S h).Matches f F) (d : R.Matches a g) :
    S.Matches (f a) (fun i => F i (g i)) :=
  U.mono₃ (R.beta S h f a) e d fun i b x y => by dsimp only; rw [← y, ← x, b]

theorem lam {f : A → C} {F : ∀ i, B i → E i}
    (e : ∀ a, S.Matches (f a) (fun i => F i (R.val a i))) :
    (R.arrow S h).Matches f F :=
  R.ext_many fun a => U.mono₂ (R.beta S h f a) (e a) fun _ x y => x.trans y

def subsets : Rep U (Set A) (fun i => Set (B i)) :=
  R.arrow (truth U) h

theorem mem {t : Set A} {T : ∀ i, Set (B i)} {a : A} {g : ∀ i, B i}
    (e : (R.subsets h).Matches t T) (d : R.Matches a g) :
    Valid U (a ∈ t) (fun i => g i ∈ T i) :=
  truth_iff.mp (R.app (truth U) h e d)

theorem setOf {t : Set A} {T : ∀ i, Set (B i)}
    (e : ∀ a, Valid U (a ∈ t) (fun i => R.val a i ∈ T i)) :
    (R.subsets h).Matches t T :=
  R.lam (truth U) h fun a => truth_iff.mpr (e a)

#print axioms arrow
end Rep
end Q5Bounds.Targets

