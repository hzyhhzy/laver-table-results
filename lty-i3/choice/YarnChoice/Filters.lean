import YarnChoice.Levels

/-! The projected filters of one outer filter agree at every pair
of levels. Genericity is proved for each specified ground set, not
for the collection of all external subsets of an internal order. -/
namespace YarnChoice.Levels.Admissible
open LTF.CHOICE.Lift
variable {I : Type} {L : Levels I} {A : L.Admissible}
  {i j k : I} {G : A.Node → Prop} {t u : A.Node}

def Slice (G : A.Node → Prop) (i : I) (p : L.C i) :=
  ∃ t, G t ∧ ∃ a : Reaches i t, (L.Q i).le ((L.cut a).down t.last) p

def Meets (G : A.Node → Prop) (B : A.Node → Prop) :=
  ∀ t, G t → A.forcing.DenseBelow t B → ∃ u, G u ∧ B u

def Cofinal (G : A.Node → Prop) := ∀ i, ∃ t, G t ∧ Reaches i t

theorem cofinal_of_meets (f : Filter A.forcing G)
    (m : ∀ i, Meets G (Reaches i)) : Cofinal G := by
  obtain ⟨t,h⟩ := f.inhabited
  exact fun i => m i t h (level_dense _ _)

theorem slice_entry (a : Reaches i t) (h : G t) :
    Slice G i ((L.cut a).down t.last) := ⟨t,h,a,(L.Q _).refl _⟩

theorem slice_filter (f : Filter A.forcing G) (c : Cofinal G) (i : I) :
    Filter (L.Q i) (Slice G i) := by
  obtain ⟨t,h,a⟩ := c i
  refine ⟨⟨_,slice_entry a h⟩,?_,?_⟩
  · rintro p q l ⟨s,g,b,k⟩
    exact ⟨s,g,b,(L.Q _).trans k l⟩
  rintro p q ⟨s,g,b,k⟩ ⟨u,m,d,l⟩
  obtain ⟨v,j,sv,uv⟩ := f.meet g m
  obtain ⟨e,x⟩ := later sv b
  obtain ⟨_,y⟩ := later uv d
  exact ⟨_,slice_entry e j,(L.Q _).trans x k,(L.Q _).trans y l⟩

theorem slice_meets {B : L.C i → Prop} (m : Meets G (A.Pull i B))
    {p} (hp : Slice G i p) (d : (L.Q i).DenseBelow p B) :
    ∃ q, Slice G i q ∧ B q := by
  obtain ⟨t,h,a,l⟩ := hp
  obtain ⟨v,g,b,e⟩ := m _ h (pull_dense a (d.restrict l))
  exact ⟨_,slice_entry b g,e⟩

/-- All prefix generics are read from the same outer filter.
The forward implication uses its directedness to go high enough. -/
theorem slice_project (f : Filter A.forcing G) (c : Cofinal G)
    (a : L.before i j) (p : L.C i) : Slice G i p ↔
    ∃ q, Slice G j q ∧ (L.Q i).le ((L.cut a).down q) p := by
  constructor
  · rintro ⟨t,h,b,k⟩
    obtain ⟨u,g,d⟩ := c j
    obtain ⟨v,w,x,y⟩ := f.meet h g
    obtain ⟨_,m⟩ := later x b
    obtain ⟨e,_⟩ := later y d
    refine ⟨_,slice_entry e w,?_⟩
    rw [L.cascade a e v.last]
    exact (L.Q _).trans m k
  rintro ⟨q,⟨t,h,d,k⟩,l⟩
  refine ⟨t,h,L.compose a d,?_⟩
  rw [← L.cascade a d t.last]
  exact (L.Q _).trans ((L.cut a).mono k) l

def Principal (G : A.Node → Prop) :=
  ∀ i (p : L.C i), Meets G (A.Pull i (fun q => (L.Q i).le q p))

theorem saturated (f : Filter A.forcing G) (c : Cofinal G) (m : Principal G)
    {p q : L.C i} (h : Slice G i p) (e : (L.Q i).Ensures p q) : Slice G i q := by
  obtain ⟨_,g,l⟩ := slice_meets (m i q) h e
  exact (slice_filter f c i).up l g

def Captures (A : L.Admissible) (a : L.before i j) (φ : L.C i → L.C j) :=
  ∀ (t : A.Node) (b : Reaches j t), Aligned (L.cut a) φ ((L.cut b).down t.last)

/-- Pointwise images are contained in the next generic. Agreement with
the ground forcing relation is used only for the principal dense rows. -/
theorem inclusion (f : Filter A.forcing G) (c : Cofinal G) (m : Principal G)
    {a : L.before i j} {φ : L.C i → L.C j} (cap : A.Captures a φ)
    {p : L.C i} (h : Slice G i p) : Slice G j (φ p) := by
  obtain ⟨q,g,l⟩ := (slice_project f c a p).mp h
  obtain ⟨t,r,b,k⟩ := g
  have e := cap t b _ _ ((L.Q j).refl _) ((L.Q _).trans ((L.cut a).mono k) l)
  exact saturated f c m (slice_entry b r) e

end YarnChoice.Levels.Admissible
