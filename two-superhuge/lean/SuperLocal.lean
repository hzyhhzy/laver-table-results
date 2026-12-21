import SuperRank

/-! # Transfer at an arbitrary bounded height

A height t strictly below the last cut has room for all finite types
used by Window.hit. The exceptional indices where the local interval
is empty are replaced by the original interval, on a null set only.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Cardinal Ordinal ThreeHuge ThreeHuge.Standard Set
universe u v w
namespace Q5Bounds.Targets

variable {ι O : Type u} [LinearOrder O] [WellFoundedLT O] [OrderBot O] [OrderTop O]
variable {U : Ultra ι} {D : ι → Set O} {k l s a b t : O}
variable {r : ι → O → O}

theorem spot_at (ab : a < b) (bt : b < t) :
    Spot a b t ↔ Hit (⟨a,ab.trans bt⟩ : Iio t) ⟨b,bt⟩ := by
  constructor
  · rintro ⟨_,_,_,h⟩
    exact h
  exact fun p => ⟨_,_,ab,p⟩

theorem spot_inside (p : Spot a b t) : a < b ∧ b < t :=
  ⟨p.choose_spec.choose_spec.1,p.choose_spec.choose⟩

namespace Ranks
variable (v : Ranks U D k l s r)
include v

theorem intervals (ht : t < s) (nz : ⊥ < t) {z : ι → O}
    (h : ∀ i, ⊥ < z i) (hz : U.many fun i => r i t = z i) :
    ∃ P : Window U (Iio t) (fun i => Iio (z i)),
      ∀ x : Iio t, U.many fun i => (P.r.val x i).val = r i x.val := by
  let n := v.pair.normal.inside ht.le
  have slice : U.many fun i => Slice (r i) (D i ∩ Iio t) (z i) := by
    refine U.mono₃ v.full (v.pair.normal.fine t ht) hz ?_
    intro i u hi eq
    exact eq ▸ u.cut hi
  let f : Iio t → (i : ι) → Iio (z i) := fun x i =>
    if ha : r i x.val < z i then ⟨r i x.val,ha⟩ else ⟨⊥,h i⟩
  have fval (x : Iio t) : U.many fun i => (f x i).val = r i x.val := by
    apply U.mono₂ slice (n.fine _ x.property)
    intro i w hx
    have lt := w.inside _ hx
    simp only [f,dif_pos lt]
  have sep : ∀ {x y : Iio t}, U.many (fun i => f x i = f y i) → x = y := by
    intro x y e
    have eq : U.many fun i => r i x.val = r i y.val :=
      U.mono₃ (fval x) e (fval y) fun i hx he hy =>
        hx.symm.trans ((congrArg Subtype.val he).trans hy)
    apply Subtype.ext
    obtain ⟨i,⟨w,hi⟩,hx,hy⟩ :=
      U.together (U.both slice eq) (U.both (n.fine _ x.property) (n.fine _ y.property))
    exact (w.compare hx hy).mpr hi
  have onto : ∀ g : (i : ι) → Iio (z i), ∃ x, U.many fun i => f x i = g i := by
    intro g
    have b' : U.many fun i => ∃ x ∈ D i ∩ Iio t, r i x = (g i).val :=
      U.mono slice fun i w => w.back _ (g i).property
    obtain ⟨x,hx,e⟩ := n.witness (P:=fun i x => r i x = (g i).val) b'
    exact ⟨⟨x,hx⟩,U.mono₂ (fval ⟨x,hx⟩) e fun _ u w => Subtype.ext (u.trans w.2)⟩
  let R : Rep U (Iio t) (fun i => Iio (z i)) := ⟨⟨⟨⊥,nz⟩⟩,f,sep,onto⟩
  have lg := v.pair.large
  have h0 := lg.init _ ht
  have h1 := lg.pow h0
  have h2 := lg.pow h1
  refine ⟨⟨R,?_,sample_of_bound v.pair.normal h0.le,sample_of_bound v.pair.normal h1.le,
    sample_of_bound v.pair.normal h2.le⟩,fval⟩
  intro x y
  refine (v.lt ((show x.val < t from x.property).trans ht)
    ((show y.val < t from y.property).trans ht)).congr ?_
  apply U.mono₂ (fval x) (fval y)
  intro i hx hy
  change r i x.val < r i y.val ↔ (f x i).val < (f y i).val
  rw [hx,hy]

theorem transfer_inside (ab : a < b) (bt : b < t) (ht : t < s) :
    Valid U (Spot a b t) (fun i => Spot (r i a) (r i b) (r i t)) := by
  have nz : ⊥ < t := bot_le.trans_lt bt
  let z := fun i => if ⊥ < r i t then r i t else t
  have h : ∀ i, ⊥ < z i := by
    intro i
    dsimp [z]
    split
    · assumption
    exact nz
  have bl := (v.lt (bt.trans ht) ht).iff_many.mp bt
  have al := (v.lt (ab.trans (bt.trans ht)) (bt.trans ht)).iff_many.mp ab
  have hz : U.many fun i => r i t = z i :=
    U.mono bl fun i l => (if_pos (bot_le.trans_lt l)).symm
  obtain ⟨P,eq⟩ := v.intervals ht nz h hz
  let x : Iio t := ⟨a,ab.trans bt⟩
  let y : Iio t := ⟨b,bt⟩
  rw [spot_at ab bt]
  refine (P.hit x y).congr ?_
  apply U.mono₃ (U.both (eq x) (eq y)) (U.both al bl) hz
  intro i ei le ez
  have ord : (P.r.val x i).val < (P.r.val y i).val :=
    ei.1.trans_lt (le.1.trans_eq ei.2.symm)
  have e : Hit (P.r.val x i) (P.r.val y i) ↔
      Spot (P.r.val x i).val (P.r.val y i).val (z i) :=
    (spot_at ord (P.r.val y i).property).symm
  exact e.trans (by rw [ei.1,ei.2,← ez])

theorem spot (ha : a < s) (hb : b < s) (ht : t < s) :
    Valid U (Spot a b t) (fun i => Spot (r i a) (r i b) (r i t)) := by
  by_cases h : a < b ∧ b < t
  · exact v.transfer_inside h.1 h.2 ht
  have n := ((v.lt ha hb).and (v.lt hb ht)).neg.iff_many.mp h
  exact U.mono n fun _ p => iff_of_false (mt spot_inside h) (mt spot_inside p)

#print axioms spot
end Ranks
end Q5Bounds.Targets
