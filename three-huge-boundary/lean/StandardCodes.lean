import StandardNumbers
import MeasurePresentation
import Mathlib.SetTheory.ZFC.Ordinal

/-!
# Set codes for small indexed families and functions

Both directions are needed. An arbitrary internal graph satisfying the
first-order map formula is read as a function. Conversely each external
function on small represented sets has a set of Kuratowski pairs for its graph.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Q5Bounds.StandardReading
open LaverWA0 VonNeumannArithmetic AxiomReading

universe u
variable {I J : Type u} {X Y g : ZFSet.{u}} {e : I → ZFSet.{u}} {f : J → ZFSet.{u}}

structure Presents (e : I → ZFSet.{u}) (X : ZFSet.{u}) : Prop where
  inj : Function.Injective e
  covers : ∀ z, z ∈ X ↔ ∃ i, e i = z

def image (e : I → ZFSet.{u}) (p : Set I) := ZFSet.range (fun i : p => e i.val)

theorem mem_image {p : Set I} {z : ZFSet.{u}} :
    z ∈ image e p ↔ ∃ i ∈ p, e i = z := by
  rw [image,ZFSet.mem_range]
  exact ⟨fun ⟨i,h⟩ => ⟨i.val,i.property,h⟩,fun ⟨i,t,h⟩ => ⟨⟨i,t⟩,h⟩⟩

theorem in_image (he : Function.Injective e) (p : Set I) (i : I) :
    e i ∈ image e p ↔ i ∈ p := by
  rw [mem_image]
  exact ⟨fun ⟨j,b,w⟩ => he w ▸ b, fun b => ⟨i,b,rfl⟩⟩

theorem image_injective (he : Function.Injective e) : Function.Injective (image e) := by
  intro p q h
  exact Set.ext fun i => by rw [← in_image he p,← in_image he q,h]

theorem image_sub {p q : Set I} (he : Function.Injective e) :
    Sub mem (image e p) (image e q) ↔ p ⊆ q := by
  constructor
  · exact fun h i t => (in_image he q i).mp (h _ ((in_image he p i).mpr t))
  · intro h z hz
    obtain ⟨i,t,rfl⟩ := mem_image.mp hz
    exact (in_image he q i).mpr (h t)

theorem Presents.has (h : Presents e X) (i : I) : e i ∈ X :=
  (h.covers _).mpr ⟨i,rfl⟩

theorem Presents.full (h : Presents e X) : image e Set.univ = X := by
  apply ZFSet.ext
  intro z
  rw [mem_image,h.covers]
  simp

theorem Presents.sub (h : Presents e X) (p : Set I) : Sub mem (image e p) X := by
  rw [← h.full, image_sub h.inj]
  exact Set.subset_univ _

theorem Presents.subset (h : Presents e X) {a : ZFSet.{u}} (ha : Sub mem a X) :
    ∃ p, image e p = a := by
  refine ⟨{i | e i ∈ a},ZFSet.ext ?_⟩
  intro z
  rw [mem_image]
  constructor
  · rintro ⟨i,b,rfl⟩
    exact b
  · intro b
    obtain ⟨i,rfl⟩ := (h.covers z).mp (ha _ b)
    exact ⟨i,b,rfl⟩

theorem represents (he : Function.Injective e) (p : Set I) :
    Presents (fun i : p => e i.val) (image e p) :=
  ⟨fun _ _ eq => Subtype.ext (he eq), fun _ => ZFSet.mem_range⟩

theorem represents_subsets (h : Presents e X) (p : Set (Set I)) :
    Presents (fun i : p => image e i.val) (image (image e) p) :=
  represents (image_injective h.inj) p

def Describes (g : ZFSet.{u}) (e : I → ZFSet.{u}) (f : J → ZFSet.{u})
    (r : I → J) : Prop :=
  ∀ x y, Entry mem g x y ↔ ∃ i, e i = x ∧ f (r i) = y

theorem Describes.get {r : I → J} (w : Describes g e f r) (i : I) :
    Entry mem g (e i) (f (r i)) := (w _ _).mpr ⟨i,rfl,rfl⟩

private theorem source {x y : ZFSet.{u}} (m : GraphMap mem g X Y) (a : Entry mem g x y) :
    x ∈ X := by
  obtain ⟨x',y',l,_,b⟩ := m.2.2 _ ((entry_iff _ _ _).mp a)
  exact (ZFSet.pair_inj.mp ((ordered_iff _ _ _).mp b)).1.symm ▸ l

theorem read_map (hx : Presents e X) (hy : Presents f Y) (m : GraphMap mem g X Y) :
    ∃ r : I → J, Describes g e f r := by
  have h (i : I) : ∃ j, Entry mem g (e i) (f j) := by
    obtain ⟨z,a,b⟩ := m.2.1 _ (hx.has i)
    obtain ⟨j,rfl⟩ := (hy.covers _).mp a
    exact ⟨j,b⟩
  choose r hr using h
  refine ⟨r,fun x y => ?_⟩
  constructor
  · intro j
    obtain ⟨i,rfl⟩ := (hx.covers x).mp (source m j)
    exact ⟨i,rfl,m.1 _ _ _ (hr i) j⟩
  · rintro ⟨i,rfl,rfl⟩
    exact hr i

theorem make_map (hx : Presents e X) (hy : Presents f Y) (r : I → J) :
    ∃ g, GraphMap mem g X Y ∧ Describes g e f r := by
  let g := ZFSet.range (fun i => ZFSet.pair (e i) (f (r i)))
  have w : Describes g e f r := by
    intro x y
    rw [entry_iff]
    simp only [g,ZFSet.mem_range,ZFSet.pair_inj]
  refine ⟨g,⟨?_,?_,?_⟩,w⟩
  · intro x y z b c
    obtain ⟨i,rfl,rfl⟩ := (w _ _).mp b
    obtain ⟨j,eq,rfl⟩ := (w _ _).mp c
    rw [hx.inj eq]
  · intro x b
    obtain ⟨i,rfl⟩ := (hx.covers _).mp b
    exact ⟨_,hy.has (r i),w.get i⟩
  · intro p b
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp b
    exact ⟨_,_,hx.has i,hy.has (r i),(ordered_iff _ _ _).mpr rfl⟩

theorem read_equiv (hx : Presents e X) (hy : Presents f Y) (m : Bij mem g X Y) :
    ∃ r : I ≃ J, Describes g e f r := by
  obtain ⟨r,w⟩ := read_map hx hy m.1
  have h : Function.Bijective r := by
    constructor
    · intro i j eq
      have l := w.get i
      rw [eq] at l
      exact hx.inj (m.2.2 _ _ _ l (w.get j))
    · intro j
      obtain ⟨x,_,a⟩ := m.2.1 _ (hy.has j)
      obtain ⟨i,_,b⟩ := (w _ _).mp a
      exact ⟨i,hy.inj b⟩
  exact ⟨Equiv.ofBijective r h,w⟩

theorem make_equiv (hx : Presents e X) (hy : Presents f Y) (r : I ≃ J) :
    ∃ g, Bij mem g X Y ∧ Describes g e f r := by
  obtain ⟨g,m,w⟩ := make_map hx hy r
  refine ⟨g,⟨m,?_,?_⟩,w⟩
  · intro y b
    obtain ⟨j,rfl⟩ := (hy.covers _).mp b
    obtain ⟨i,rfl⟩ := r.surjective j
    exact ⟨_,hx.has i,w.get i⟩
  · intro x y z a b
    obtain ⟨i,rfl,rfl⟩ := (w _ _).mp a
    obtain ⟨j,rfl,eq⟩ := (w _ _).mp b
    rw [r.injective (hy.inj eq)]

#print axioms read_equiv
#print axioms make_equiv
end Q5Bounds.StandardReading
end
