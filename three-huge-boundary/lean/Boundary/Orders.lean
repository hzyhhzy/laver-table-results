import Boundary.Section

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


/- A fixed order isomorphism restricts to the seed, almost everywhere. -/
include C in
theorem restriction {a b : Set (Points τ)} (f : a ≃o b) :
    U.many fun x => typeLT ↥(x ∩ a) = typeLT ↥(x ∩ b) := by
  have kept {a b : Set (Points τ)} (g : a ≃o b) :
      U.many fun x => ∀ y : a, y.val ∈ x → (g y).val ∈ x := by
    have h := C.normal.diag
      (fun x i => ∀ hi : i ∈ a, (g ⟨i,hi⟩).val ∈ x) (by
        intro i _
        by_cases hi : i ∈ a
        · exact U.mono (C.v.fine (g ⟨i,hi⟩).val) fun _ h _ => h
        · exact U.pure fun _ h => (hi h).elim)
    exact U.mono h fun _ k y hy => k _ hy y.property
  refine U.mono₂ (kept f) (kept f.symm) fun x u v => ?_
  let g : ↥(x ∩ a) → ↥(x ∩ b) := fun y =>
    let z : b := f ⟨y.val,y.property.2⟩
    ⟨z.val,u _ y.property.1,z.property⟩
  have ord : StrictMono g := by
    intro y z lt
    exact f.strictMono (show (⟨y.val,y.property.2⟩ : a) < ⟨z.val,z.property.2⟩ from lt)
  have bij : Function.Bijective g := by
    refine ⟨ord.injective,fun y => ?_⟩
    let z : b := ⟨y.val,y.property.2⟩
    refine ⟨⟨(f.symm z).val,v z y.property.1,(f.symm z).property⟩,?_⟩
    apply Subtype.ext
    exact congrArg (fun w : b => w.val) (f.apply_symm_apply z)
  let w : ↥(x ∩ a) ≃o ↥(x ∩ b) :=
    ⟨Equiv.ofBijective g bij,fun {_ _} => ord.le_iff_le⟩
  exact w.toRelIsoLT.ordinalType_congr

theorem type_tr {a : Set (Points τ)} {t : Points τ} (h : typeLT ↥a = pos t) :
    U.many fun x => typeLT ↥(C.tr x a) = pos (C.p x t) := by
  obtain ⟨f⟩ := typed h
  refine U.mono₃ C.valid (C.v.fine t) (C.restriction f) fun x ok i e => ?_
  have c : C.e x '' C.tr x a = x ∩ a := by
    rw [tr,Set.image_preimage_eq_inter_range,ok.range,Set.inter_comm]
  rw [ok.type t i,e,← c,image_type _ ok.strict]

theorem tr_small {a : Set (Points τ)} {t : Points τ} (h : typeLT ↥a < pos t) :
    U.many fun x => typeLT ↥(C.tr x a) < pos (C.p x t) := by
  obtain ⟨i,hi⟩ := typein_surj ((· < ·) : Points τ → Points τ → Prop)
    (h.trans (typein_lt_type _ _))
  have e : i < t := pos_lt.mp (hi.trans_lt h)
  exact U.mono₂ (C.type_tr (t:=i) hi.symm) (C.ordered e)
    fun _ ht lt => ht.trans_lt (pos_lt.mpr lt)

theorem tr_strict {a : Set (Points τ)} {i t : Points τ}
    (h : pos i < typeLT ↥a) (s : typeLT ↥a < pos t) :
    U.many fun x => pos (C.p x i) < typeLT ↥(C.tr x a) := by
  obtain ⟨j,hj⟩ := typein_surj ((· < ·) : Points τ → Points τ → Prop)
    (s.trans (typein_lt_type _ _))
  have e : i < j := pos_lt.mp (h.trans_eq hj.symm)
  exact U.mono₂ (C.type_tr (t:=j) hj.symm) (C.ordered e)
    fun _ ht lt => (pos_lt.mpr lt).trans_eq ht.symm

theorem init_type {a : Cardinal.{u}} {d : Points τ} (h : pos d = a.ord) :
    below τ a = Iio d := by
  ext z
  change pos z < _ ↔ z < d
  rw [← h, pos_lt]

theorem stages {l m : Points τ} (hl : pos l = μ.ord) (hm : pos m = ν.ord) :
    U.many fun x => pos (C.p x l) = κ.ord ∧ pos (C.p x m) = μ.ord := by
  refine U.mono₃ C.valid (U.both (C.v.fine l) (C.v.fine m)) C.v.types fun x ok e z => ?_
  rw [ok.type _ e.1,ok.type _ e.2,← init_type hl,← init_type hm]
  exact ⟨z.1,z.2.1⟩

theorem p_fixes {k : Points τ} (hk : pos k = κ.ord)
    {i : Points τ} (hi : i < k) :
    U.many fun x => pos (C.p x i) = pos i := by
  have card := (initial hk C.v.uncountable).init i hi
  rw [← card_pos k,hk,card_ord] at card
  have large := C.v.complete (Iio i) card (fun z => {x | z.val ∈ x}) (fun z => C.v.fine z.val)
  refine U.mono₃ C.valid (C.v.fine i) large fun x ok hx v => ?_
  rw [ok.type i hx, inter_eq_self_of_subset_right (show Iio i ⊆ x from fun j he => v ⟨j,he⟩)]
  rfl

include C in
theorem next_card {k : Points τ} (hk : pos k = κ.ord)
    {i : Points τ} (hi : i < k) :
    ∃ j, j < k ∧ width i < width j := by
  have h := (initial hk C.v.uncountable).init i hi
  rw [← card_pos k,hk,card_ord] at h
  have e := (four_inaccessible C.v).1.isStrongPrelimit h
  obtain ⟨j,hj,q⟩ := point ((ord_lt_ord.mpr e).trans_eq hk.symm)
  refine ⟨j,hj,?_⟩
  rw [← card_pos j,q,card_ord]
  exact Cardinal.cantor _

theorem smaller {k : Points τ} (hk : pos k = κ.ord) :
    U.many fun x => Initial (C.p x k) := by
  have step : U.many fun x => ∀ a, a < C.p x k → width a < width (C.p x k) := by
    apply C.under k
    intro i hi
    obtain ⟨j,hj,q⟩ := C.next_card hk hi
    refine U.mono₃ (C.p_fixes hk hi) (C.p_fixes hk hj) (C.ordered hj) fun x a b t => ?_
    have e : width (C.p x i) < width (C.p x j) := by
      rw [← card_pos,← card_pos,a,b]
      exact q
    exact e.trans_le (mk_le_mk_of_subset (Iio_subset_Iio t.le))
  obtain ⟨i,hi,e⟩ := point ((ord_lt_ord.mpr C.v.uncountable).trans_eq hk.symm)
  refine U.mono₃ (C.p_fixes hk hi) (C.ordered hi) step fun x a b t => ⟨?_,t⟩
  have q := t _ b
  rwa [← card_pos (C.p x i),a,e,card_ord] at q

end Collapse
end ThreeHuge.Descent
