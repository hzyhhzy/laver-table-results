import SuperTransfer
import ThreeHuge.Standard

/-! # A 2-huge witness on an arbitrary initial segment

The local assertion uses only the order on that segment, two distinguished
points and four finite types over it. No rank or satisfaction predicate
occurs in the assertion.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Cardinal Ordinal ThreeHuge ThreeHuge.Standard Set
universe u v w
namespace Q5Bounds.Targets

variable {X : Type u} [LinearOrder X]

def Lists (x : Set X) (d : X) : Prop :=
  ∃ f : X → X, (∀ a, a < d → f a ∈ x) ∧
    (∀ b, b ∈ x → ∃ a, a < d ∧ f a = b) ∧
    ∀ a, a < d → ∀ b, b < d → a < b → f a < f b

theorem lists_iff {x : Set X} {d : X} : Lists x d ↔ HasType x d := by
  constructor
  · rintro ⟨f,h,k,e⟩
    let g : Iio d → x := fun a => ⟨f a.val,h _ a.property⟩
    have m : StrictMono g := fun a b ab => e _ a.property _ b.property ab
    have sur : Function.Surjective g := by
      intro b
      obtain ⟨a,r,s⟩ := k _ b.property
      exact ⟨⟨a,r⟩,Subtype.ext s⟩
    exact ⟨⟨Equiv.ofBijective g ⟨m.injective,sur⟩,fun {_ _} => m.le_iff_le⟩⟩
  · rintro ⟨e⟩
    let f : X → X := fun a => if h : a < d then (e ⟨a,h⟩).val else d
    have ev (a : X) (ha : a < d) : f a = (e ⟨a,ha⟩).val := dif_pos ha
    refine ⟨f,fun a ha => (ev a ha).symm ▸ (e ⟨a,ha⟩).property,?_,?_⟩
    · intro b hb
      let a := e.symm ⟨b,hb⟩
      exact ⟨a.val,a.property,(ev a.val a.property).trans
        (congrArg Subtype.val (e.apply_symm_apply ⟨b,hb⟩))⟩
    intro a ha b hb ab
    rw [ev a ha, ev b hb]
    exact e.strictMono (show (⟨a,ha⟩ : Iio d) < ⟨b,hb⟩ from ab)

abbrev Tests (X : Type u) := Set (Set X)
abbrev Weights (X : Type u) := Set (Tests X)

def FilterPart (W : Weights X) : Prop :=
  (fun _ => True) ∈ W ∧
  ¬ (fun _ => False) ∈ W ∧
  (∀ p q : Tests X, p ∈ W → (∀ x, x ∈ p → x ∈ q) → q ∈ W) ∧
  (∀ p q : Tests X, p ∈ W → q ∈ W → (fun x => x ∈ p ∧ x ∈ q) ∈ W) ∧
  ∀ p : Tests X, p ∈ W ∨ (fun x => x ∉ p) ∈ W

def NormalPart (W : Weights X) : Prop :=
  (∀ a, (fun x => a ∈ x) ∈ W) ∧
  ∀ A : X → Tests X, (∀ a, A a ∈ W) →
    (fun x => ∀ a, a ∈ x → x ∈ A a) ∈ W

def CompletePart (W : Weights X) (k : X) : Prop :=
  ∀ d, d < k → ∀ A : X → Tests X, (∀ a, a < d → A a ∈ W) →
      (fun x => ∀ a, a < d → x ∈ A a) ∈ W

def TypePart (W : Weights X) (k l : X) : Prop :=
  (fun x => Lists (fun a => a ∈ x ∧ a < l) k ∧ Lists x l) ∈ W

def Hit (k l : X) : Prop :=
  ∃ W : Weights X, FilterPart W ∧ NormalPart W ∧ CompletePart W k ∧ TypePart W k l

/-- A version usable directly with the set-theoretic operations in ThreeHuge. -/
theorem hit_iff {k l : X} : Hit k l ↔
    ∃ w : Ultra (Set X), Normal w univ id ∧
    (∀ d, d < k → ∀ P : Iio d → Set (Set X), (∀ a, w.many (P a)) →
      w.many fun x => ∀ a, x ∈ P a) ∧
    w.many (fun x => HasType (x ∩ Iio l) k ∧ HasType x l) := by
  constructor
  · rintro ⟨W,⟨a,b,c,d,e⟩,⟨f,n⟩,m,h⟩
    let w : Ultra (Set X) := ⟨W,a,b,fun {p q} => c p q,fun {p q} => d p q,e⟩
    refine ⟨w,⟨fun _ => subset_univ _,fun i _ => f i,
      fun P hp => n (fun i x => P x i) (fun i => hp _ trivial)⟩,?_,?_⟩
    · intro t ht P hp
      let A : X → Tests X := fun i => if h : i < t then P ⟨i,h⟩ else ∅
      have he (i : X) (hi : i < t) : A i = P ⟨i,hi⟩ := dif_pos hi
      have z : w.many (fun x => ∀ i, i < t → x ∈ A i) :=
        m t ht A (by intro i hi; rw [he i hi]; exact hp _)
      refine w.mono z ?_
      intro x hx i
      exact (he i i.property) ▸ hx _ i.property
    · exact w.mono (show w.many (fun x => Lists (x ∩ Iio l) k ∧ Lists x l) from h)
        fun _ z => ⟨lists_iff.mp z.1,lists_iff.mp z.2⟩
  · rintro ⟨w,n,m,h⟩
    refine ⟨w.many,⟨w.top,w.no,fun _ _ => w.mono,fun _ _ => w.both,w.ultra⟩,
      ⟨fun i => n.fine i trivial, fun A ha => n.diag (fun x i => x ∈ A i)
        (fun i _ => ha i)⟩,?_,?_⟩
    · intro t ht A hA
      have e := m t ht (fun i => A i.val) (fun i => hA _ i.property)
      exact w.mono e fun _ hx i hi => hx ⟨i,hi⟩
    · exact w.mono h fun _ z => ⟨lists_iff.mpr z.1,lists_iff.mpr z.2⟩

#print axioms hit_iff
end Q5Bounds.Targets
