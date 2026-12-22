import Boundary.Mass

noncomputable section
open Cardinal Set Ordinal
open scoped Classical
set_option linter.unusedSectionVars false
namespace ThreeHuge.Descent
open Standard Almost
universe u
variable {κ μ ν τ : Cardinal.{u}} {U : Ultra (Set (Points τ))}

namespace Collapse
variable (C : Collapse κ μ ν τ U)


/-- The lower order types at the collapsed copy of ν. -/
theorem types {k l m : Points τ} (hk : pos k = κ.ord)
    (hl : pos l = μ.ord) (hm : pos m = ν.ord) :
    U.many fun x => ∀ d, pos d = μ.ord → (C.filterAt x d).many fun z =>
      typeLT ↥(z ∩ below ν κ) = pos (C.p x k) ∧ typeLT ↥z = κ.ord := by
  have lm := pos_lt.mp (hl.trans_lt ((ord_lt_ord.mpr C.v.two).trans_eq hm.symm))
  have w : U.many fun x => (C.filterAt x (C.p x m)).many fun z =>
      typeLT ↥(z ∩ below ν κ) = pos (C.p x k) ∧ typeLT ↥z = κ.ord := by
    apply (C.eval m (fun x z =>
      typeLT ↥(z ∩ below ν κ) = pos (C.p x k) ∧ typeLT ↥z = κ.ord)).mpr
    refine U.mono C.v.types fun y r => ?_
    rw [init_type hl,init_type hm] at r
    have h₁ := C.type_tr (r.1.trans hk.symm)
    have h₂ := C.type_tr (r.2.1.trans hl.symm)
    refine U.mono₃ (U.both h₁ h₂) (C.stages hl hm) (C.tr_cut (y ∩ Iio m) l) fun x h s e => ?_
    rw [inter_assoc,inter_eq_self_of_subset_right (Iio_subset_Iio lm.le)] at e
    dsimp only
    rw [init_type s.1,← e]
    exact ⟨h.1,h.2.trans s.1⟩
  refine U.mono₂ w (C.stages hl hm) fun x a b d e => ?_
  have q : d = C.p x m := typein_injective _ (e.trans b.2.symm)
  exact q.symm ▸ a

theorem size {l m : Points τ} (hl : pos l = μ.ord) (hm : pos m = ν.ord) :
    U.many fun x => ∀ d, (C.filterAt x d).many fun z => typeLT ↥z < μ.ord := by
  apply C.allPos
  intro d
  apply (C.eval d (fun _ z => typeLT ↥z < μ.ord)).mpr
  refine U.mono₂ C.v.types (C.v.fine d) fun y v hd => ?_
  have w : typeLT ↥(y ∩ Iio d) < pos m := (segment_type hd).trans_lt
    ((typein_lt_type ((· < ·) : y → y → Prop) ⟨d,hd⟩).trans_eq (v.2.2.trans hm.symm))
  exact U.mono₂ (C.tr_small w) (C.stages hl hm) fun _ e q => e.trans_eq q.2

/-- A section in the smaller cardinal is represented by a point below m. -/
theorem represent {l m : Points τ} (hl : pos l = μ.ord) (hm : pos m = ν.ord)
    (f : Set (Points τ) → Points μ) :
    ∃ i, i < m ∧ U.many fun x => pos (f x) = pos (C.p x i) := by
  obtain ⟨x,_,b⟩ := U.exists_mem (C.stages hl hm)
  obtain ⟨g,_,_,gp⟩ := Standard.line b
  obtain ⟨i,eq⟩ := C.repr (fun x => g (f x))
  have e : U.many fun x => pos (f x) = pos (C.p x i) :=
    U.mono eq fun z h => (gp _).symm.trans (congrArg pos h)
  refine ⟨i,?_,e⟩
  obtain ⟨y,⟨v,hi,hm'⟩,w,fm⟩ :=
    U.together (U.both C.valid (U.both (C.v.fine i) (C.v.fine m))) (U.both e (C.stages hl hm))
  have it : C.p y i < C.p y m := pos_lt.mp (w.symm.trans_lt
    ((typein_lt_type ((· < ·) : Points μ → Points μ → Prop) (f y)).trans_eq
      ((type_toType _).trans fm.2.symm)))
  simpa only [v.right _ hi,v.right _ hm'] using v.strict it

theorem catchUp {l m : Points τ} (hl : pos l = μ.ord) (hm : pos m = ν.ord) :
    U.many fun x => ∀ d, ∀ f : Set (Points ν) → Points μ, ∃ t, d ≤ t ∧
      (C.filterAt x t).many fun z => pos (f (z ∩ Iio d)) < typeLT ↥z := by
  haveI := nonempty_points (C.v.uncountable.trans C.v.one)
  haveI := nonempty_points (((C.v.uncountable.trans C.v.one).trans C.v.two).trans C.v.three)
  apply C.allPos
  intro d
  apply every
  intro f
  choose b bm eq using fun y : Set (Points τ) =>
    C.represent hl hm (fun x => f x (C.tr x (y ∩ Iio d)))
  have hit : U.many fun y => ∃ i ∈ y, pos (b y) = typeLT ↥(y ∩ Iio i) := by
    refine U.mono C.v.types fun y h => ?_
    exact exists_pos ((pos_lt.mpr (bm y)).trans_eq (hm.trans h.2.2.symm))
  obtain ⟨i,_,big⟩ := C.normal.witness hit
  have lim := isSuccLimit_ord (inaccessible_of_measure C.v).aleph0_lt.le
  have lt := lim.succ_lt ((typein_lt_type ((· < ·) : Points τ → Points τ → Prop) (max d i)).trans_eq
    (type_toType _))
  obtain ⟨t,ht⟩ := typein_surj ((· < ·) : Points τ → Points τ → Prop)
    (lt.trans_eq (type_toType _).symm)
  have late : max d i < t := pos_lt.mp ((Order.lt_succ _).trans_eq ht.symm)
  have dt := (le_max_left d i).trans_lt late
  have it := (le_max_right d i).trans_lt late
  have h := (C.eval t (fun x z => pos (f x (z ∩ Iio (C.p x d))) < typeLT ↥z)).mpr (by
    refine U.mono₃ big C.v.types (C.v.fine t) fun y a r ty => ?_
    have lo : pos (b y) < typeLT ↥(y ∩ Iio t) := by
      have iy : i ∈ y := a.1
      rw [a.2,segment_type iy,segment_type ty]
      exact pos_lt.mpr it
    have hi : typeLT ↥(y ∩ Iio t) < pos m := (segment_type ty).trans_lt
      ((typein_lt_type ((· < ·) : y → y → Prop) ⟨t,ty⟩).trans_eq (r.2.2.trans hm.symm))
    refine U.mono₃ (C.tr_strict lo hi) (eq y) (C.tr_cut (y ∩ Iio t) d) fun x p q e => ?_
    rw [inter_assoc,inter_eq_self_of_subset_right (Iio_subset_Iio dt.le)] at e
    dsimp only
    rw [← e]
    exact q.trans_lt p)
  exact U.mono₂ h (C.ordered dt) fun x hx dx => ⟨C.p x t,dx.le,hx⟩

end Collapse
end ThreeHuge.Descent
