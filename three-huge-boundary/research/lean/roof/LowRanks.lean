import ThreeHuge.Standard
import Rich.Height

/-! Two cuts of an increasing enumeration, using only order on the measured set. -/
noncomputable section
open Cardinal Set
open scoped Classical
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ThreeHuge
universe u
variable {O : Type u} [LinearOrder O] [WellFoundedLT O]


namespace Slice

/-- The enumeration of D takes i to y. -/
def AtRank (D : Set O) (i y : O) : Prop :=
  y ∈ D ∧ HasType (D ∩ Iio y) i

/-- y is the supremum of the values of the enumeration strictly before i. -/
structure UpTo (D : Set O) (i y : O) : Prop where
  bound : ∀ j, j < i → ∃ v, AtRank D j v ∧ v ≤ y
  cofinal : ∀ z, z < y → ∃ j, j < i ∧ ∃ v, AtRank D j v ∧ z < v

/-- The two conditions on the order type t of D. No ordinal operation
other than enumeration, supremum, and comparison occurs. -/
inductive Target where
  | eight
  | sixteen

def Reaches (r : Target) (D : Set O) (k t : O) : Prop :=
  ∃ a b c, UpTo D k a ∧
  (match r with
   | .eight => UpTo D a b ∧ AtRank D b c
   | .sixteen => AtRank D a b ∧ UpTo D b c) ∧ c ≤ t

variable {P : Type u} [LinearOrder P] [WellFoundedLT P] {e : O → P}
  (he : StrictMono e) (ep : ∀ i, Standard.pos (e i) = Standard.pos i)
  {D : Set O} {i y : O}

/- The enumeration and suprema commute with embeddings onto initial segments. -/
include he ep in
theorem forward (h : HasType D i) : HasType (e '' D) (e i) := by
  obtain ⟨f⟩ := h
  apply Standard.typed
  rw [Standard.image_type e he, ep]
  exact f.toRelIsoLT.ordinalType_congr.symm

include he ep in
theorem rank (h : AtRank D i y) : AtRank (e '' D) (e i) (e y) := by
  have f : (e '' D) ∩ Iio (e y) = e '' (D ∩ Iio y) := by
    ext z
    constructor
    · rintro ⟨⟨w,hw,rfl⟩,l⟩
      exact ⟨w,⟨hw,he.lt_iff_lt.mp l⟩,rfl⟩
    · rintro ⟨w,⟨hw,l⟩,rfl⟩
      exact ⟨⟨w,hw,rfl⟩,he l⟩
  exact ⟨⟨y,h.1,rfl⟩,f.symm ▸ forward he ep h.2⟩

variable {s : P} (er : range e = Iio s)
include he ep er in
theorem up (h : UpTo D i y) : UpTo (e '' D) (e i) (e y) := by
  have lift (z : P) (x : O) (l : z < e x) : ∃ j, e j = z := by
    change z ∈ range e
    have hs : e x < s := by
      change e x ∈ Iio s
      rw [←er]
      exact mem_range_self x
    rw [er];exact l.trans hs
  constructor
  · intro z l
    obtain ⟨j,rfl⟩ := lift z i l
    obtain ⟨v,q,r⟩ := h.bound j (he.lt_iff_lt.mp l)
    exact ⟨e v,rank he ep q,he.monotone r⟩
  · intro z l
    obtain ⟨j,rfl⟩ := lift z y l
    obtain ⟨k,lk,v,q,r⟩ := h.cofinal j (he.lt_iff_lt.mp l)
    exact ⟨e k,he lk,e v,rank he ep q,he r⟩

include he ep er in
theorem liftTarget {r : Target} (h : Reaches r D i y) :
    Reaches r (e '' D) (e i) (e y) := by
  obtain ⟨a,b,c,l,p,t⟩ := h
  refine ⟨e a,e b,e c,up he ep er l,?_,he.monotone t⟩
  cases r with
  | eight => exact ⟨up he ep er p.1,rank he ep p.2⟩
  | sixteen => exact ⟨rank he ep p.1,up he ep er p.2⟩
end Slice
end ThreeHuge
