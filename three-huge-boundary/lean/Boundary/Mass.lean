import Boundary.Votes
import Boundary.Orders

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


theorem project_one {d t : Points τ} (dt : d ≤ t)
    (P : Set (Points τ) → Set (Points ν) → Prop) :
    U.many fun x => (C.filterAt x (C.p x d)).many (P x) ↔
      (C.filterAt x (C.p x t)).many (fun z => P x (z ∩ Iio (C.p x d))) := by
  have l := stable U (fun x => (C.filterAt x (C.p x d)).many (P x))
  have r := stable U (fun x => (C.filterAt x (C.p x t)).many (fun z => P x (z ∩ Iio (C.p x d))))
  refine U.mono₂ l r fun x a b => (a.trans ?_).trans b.symm
  rw [C.eval d P,C.eval t (fun u z => P u (z ∩ Iio (C.p u d)))]
  apply equiv U
  refine U.pure fun y => equiv U (U.mono (C.tr_cut (y ∩ Iio t) d) fun z h => ?_)
  rw [inter_assoc,inter_eq_self_of_subset_right (Iio_subset_Iio dt)] at h
  rw [h]

theorem coherent : U.many fun x => Coherent (C.filterAt x) := by
  have a : U.many fun x => ∀ d, (C.filterAt x d).many fun z => z ⊆ Iio d := by
    apply C.allPos
    intro d
    apply (C.eval d (fun x z => z ⊆ Iio (C.p x d))).mpr
    refine U.pure fun y => U.mono (C.tr_cut y d) fun x e => ?_
    rw [e]
    exact inter_subset_right
  have b : U.many fun x => ∀ d t, d ≤ t → ∀ P : Set (Points ν) → Prop,
      ((C.filterAt x d).many P ↔ (C.filterAt x t).many fun z => P (z ∩ Iio d)) := by
    apply C.allPos
    intro d
    apply C.allPos
    intro t
    by_cases h : d ≤ t
    · have r := every (P:=fun x (P : Set (Points ν) → Prop) =>
          (C.filterAt x (C.p x d)).many P ↔
          (C.filterAt x (C.p x t)).many fun z => P (z ∩ Iio (C.p x d))) (C.project_one h)
      exact U.mono r fun _ a _ => a
    · exact U.mono (C.ordered (lt_of_not_ge h)) fun _ a l => (a.not_ge l).elim
  exact U.mono₂ a b fun _ p q => ⟨p,q⟩

theorem fine : U.many fun x => ∀ d i, i < d → (C.filterAt x d).many fun z => i ∈ z := by
  apply C.allPos
  intro d
  apply C.under d
  intro i hi
  refine (C.eval d (fun x z => C.p x i ∈ z)).mpr ?_
  refine U.mono (C.v.fine i) fun y h => ?_
  exact U.mono (C.tr_mem i (y ∩ Iio d)) fun _ e => e.mpr ⟨h,hi⟩

abbrev Tests (ν : Cardinal.{u}) := Points ν → Set (Set (Points ν))

theorem diagonal : U.many fun x => ∀ d (A : Tests ν),
    (∀ i, i < d → (C.filterAt x d).many (A i)) →
      (C.filterAt x d).many (fun z => ∀ i ∈ z, z ∈ A i) := by
  apply C.allPos
  intro d
  apply every
  intro A
  apply U.by_contra
  intro fail
  have lo := U.mono fail fun _ f => (Classical.not_imp.mp f).1
  have f : U.many fun y => ∀ i ∈ y, i < d → U.many
      fun x => C.tr x (y ∩ Iio d) ∈ A x (C.p x i) := by
    refine C.normal.diag _ fun i _ => ?_
    by_cases h : i < d
    · have a := (C.eval d (fun x => A x (C.p x i))).mp
        (U.mono₂ lo (C.ordered h) fun x t p => t _ p)
      exact U.mono a fun _ w _ => w
    · exact U.pure fun _ t => (h t).elim
  have w := (C.eval d (fun x z => ∀ i ∈ z, z ∈ A x i)).mpr (by
    refine U.mono f fun y h => ?_
    apply C.allPos
    intro i
    have m := C.tr_mem i (y ∩ Iio d)
    by_cases p : i ∈ y ∩ Iio d
    · exact U.mono (h i p.1 p.2) fun _ a _ => a
    · exact U.mono m fun _ e a => (p (e.mp a)).elim)
  exact U.not_both w (U.mono fail fun _ z => (Classical.not_imp.mp z).2)

theorem intersections {k : Points τ} (hk : pos k = κ.ord) :
    U.many fun x => ∀ d a, a < C.p x k → ∀ (A : Tests ν),
      (∀ i, i < a → (C.filterAt x d).many (A i)) →
      (C.filterAt x d).many (fun z => ∀ i, i < a → z ∈ A i) := by
  apply C.allPos
  intro d
  apply C.under k
  intro a ha
  apply every
  intro A
  apply U.by_contra
  intro fail
  have lo := U.mono fail fun _ f => (Classical.not_imp.mp f).1
  have sm := (initial hk C.v.uncountable).init a ha
  rw [← card_pos k,hk,card_ord] at sm
  have f := C.v.complete (Iio a) sm
    (fun i => {y | U.many fun x => C.tr x (y ∩ Iio d) ∈ A x (C.p x i.val)})
    (fun i => (C.eval d (fun x => A x (C.p x i.val))).mp
      (U.mono₂ lo (C.ordered i.property) fun x t p => t _ p))
  have w := (C.eval d (fun x z => ∀ i, i < C.p x a → z ∈ A x i)).mpr (by
    refine U.mono f fun y h => ?_
    exact C.under a (fun i hi => h ⟨i,hi⟩))
  exact U.not_both w (U.mono fail fun _ z => (Classical.not_imp.mp z).2)

theorem complete {k : Points τ} (hk : pos k = κ.ord) :
    U.many fun x => ∀ d, ∀ (α : Type u), #α < width (C.p x k) →
      ∀ A : α → Set (Set (Points ν)), (∀ i, (C.filterAt x d).many (A i)) →
        (C.filterAt x d).many fun z => ∀ i, z ∈ A i := by
  refine U.mono (C.intersections hk) fun x h d α lt A good => ?_
  have l : (#α).ord < pos (C.p x k) :=
    (ord_lt_ord.mpr lt).trans_le (ord_card_le (pos (C.p x k)))
  obtain ⟨a,ha⟩ := typein_surj ((· < ·) : Points ν → Points ν → Prop)
    (l.trans (typein_lt_type _ _))
  have small := pos_lt.mp (ha.trans_lt l)
  have same : #(Iio a) = #α := by
    change (pos a).card = #α
    rw [show pos a = (#α).ord from ha,card_ord]
  obtain ⟨g⟩ := Cardinal.eq.mp same
  let B : Tests ν := fun i => if t : i < a then A (g ⟨i,t⟩) else univ
  refine (C.filterAt x d).mono (h d a small B ?_) ?_
  · intro i hi
    rw [show B i = A (g ⟨i,hi⟩) by simp only [B,dif_pos hi]]
    exact good _
  · intro z hz i
    obtain ⟨b,rfl⟩ := g.surjective i
    have lt' : b.val < a := b.property
    simpa only [B,dif_pos lt'] using hz b.val lt'

end Collapse
end ThreeHuge.Descent
