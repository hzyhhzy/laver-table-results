import SuperView
import SuperWindow

/-! # A common collapse for the two adjacent pairs of initial segments

For a selected set D i, r i is the rank in D i on selected points. Off
that set it is arbitrary. The same maps compare the large cut with its
first image and the first image with the critical cut.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Cardinal Ordinal ThreeHuge ThreeHuge.Standard Set
universe u v w
namespace Q5Bounds.Targets

variable {ι O : Type u} [LinearOrder O] [WellFoundedLT O] [OrderBot O] [OrderTop O]
variable {U : Ultra ι} {D : ι → Set O} {k l s : O}
variable {r : ι → O → O}

structure Slice (f : O → O) (A : Set O) (z : O) : Prop where
  inside : ∀ x ∈ A, f x < z
  back : ∀ y, y < z → ∃ x ∈ A, f x = y
  order : ∀ a ∈ A, ∀ b ∈ A, a < b ↔ f a < f b
  rank : ∀ x ∈ A, HasType (A ∩ Iio x) (f x)

namespace Slice
variable {f : O → O} {A : Set O} {x y z : O}

theorem exists_of_type (h : HasType A z) : ∃ f, Slice f A z := by
  obtain ⟨q⟩ := h
  let f := fun a => if ha : a ∈ A then (q.symm ⟨a,ha⟩).val else ⊥
  have ev (a : O) (ha : a ∈ A) : f a = (q.symm ⟨a,ha⟩).val := dif_pos ha
  refine ⟨f,?_,?_,?_,?_⟩
  · intro a ha
    rw [ev a ha]
    exact (q.symm ⟨a,ha⟩).property
  · intro b hb
    let a := q ⟨b,hb⟩
    exact ⟨a.val,a.property,(ev _ a.property).trans
      (congrArg Subtype.val (q.symm_apply_apply ⟨b,hb⟩))⟩
  · intro a ha b hb
    rw [ev a ha,ev b hb]
    exact (q.symm.lt_iff_lt (x:=⟨a,ha⟩) (y:=⟨b,hb⟩)).symm
  · intro a ha
    rw [ev a ha]
    exact HasType.restrict q ⟨a,ha⟩

theorem cut (u : Slice f A z) (h : x ∈ A) : Slice f (A ∩ Iio x) (f x) := by
  refine ⟨fun a ha => (u.order a ha.1 x h).mp ha.2,?_,
    fun a ha b hb => u.order a ha.1 b hb.1,?_⟩
  · intro b hb
    obtain ⟨a,ha,rfl⟩ := u.back _ (hb.trans (u.inside x h))
    exact ⟨a,⟨ha,(u.order a ha x h).mpr hb⟩,rfl⟩
  intro a ha
  rw [inter_assoc,inter_eq_self_of_subset_right
    (Iio_subset_Iio (show a < x from ha.2).le)]
  exact u.rank a ha.1

theorem compare (u : Slice f A z) (hx : x ∈ A) (hy : y ∈ A) :
    x = y ↔ f x = f y := by
  refine ⟨congrArg f,fun e => ?_⟩
  exact le_antisymm (le_of_not_gt fun a => ((u.order _ hy _ hx).mp a).ne e.symm)
    (le_of_not_gt fun a => ((u.order _ hx _ hy).mp a).ne e)

end Slice

structure Ranks (U : Ultra ι) (D : ι → Set O) (k l s : O) (r : ι → O → O) : Prop where
  pair : Duo U D k l s
  full : U.many fun i => Slice (r i) (D i) l

theorem Duo.ranks (v : Duo U D k l s) : ∃ r, Ranks U D k l s r := by
  have t : U.many fun i => ∃ f, Slice f (D i) l :=
    U.mono v.shape fun _ h => Slice.exists_of_type h.2
  obtain ⟨r,hr⟩ := U.exists_choice t
  exact ⟨r,v,hr⟩

namespace Ranks
variable (v : Ranks U D k l s r)
include v

theorem middle : U.many fun i => Slice (r i) (D i ∩ Iio l) k := by
  refine U.mono₃ v.full (v.pair.normal.fine l v.pair.ls) v.pair.shape ?_
  intro i u h g
  have e := (u.rank _ h).unique g.1
  exact e ▸ u.cut h

theorem fixed {a : O} (ha : a < k) : U.many fun i => r i a = a := by
  have h := ha.trans (v.pair.kl.trans v.pair.ls)
  have m := v.pair.complete a ha (fun z i => z.val ∈ D i)
    fun z => v.pair.normal.fine z.val ((show z.val < a from z.property).trans h)
  apply U.mono₃ v.full (v.pair.normal.fine a h) m
  intro i u hi hm
  have e : D i ∩ Iio a = Iio a :=
    inter_eq_self_of_subset_right (fun x hx => hm ⟨x,hx⟩)
  apply (u.rank a hi).unique
  rw [e]
  exact ⟨OrderIso.refl _⟩

theorem lt {a b : O} (ha : a < s) (hb : b < s) :
    Valid U (a < b) (fun i => r i a < r i b) :=
  U.mono₃ v.full (v.pair.normal.fine a ha) (v.pair.normal.fine b hb)
    fun _ u x y => u.order a x b y

theorem low {a : O} (ha : a < l) : U.many fun i => r i a < k :=
  U.mono₂ v.middle (v.pair.normal.fine a (ha.trans v.pair.ls))
    fun _ u h => u.inside a ⟨h,ha⟩
end Ranks

#print axioms Ranks.fixed
end Q5Bounds.Targets
