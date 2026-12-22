import Almost.Measure
import Almost.FullLimit

noncomputable section
open Cardinal Set Ordinal
open scoped Classical
namespace ThreeHuge.Almost
universe u
open Standard
variable {κ μ ν τ : Cardinal.{u}} {U : Ultra (Set (Points τ))}
variable {A : Type u} [LinearOrder A] [WellFoundedLT A]

theorem segment_type {x : Set A} {i : A} (hi : i ∈ x) :
    typeLT ↥(x ∩ Iio i) = pos (⟨i,hi⟩ : x) := by
  let f : x → A := Subtype.val
  have e : f '' (Iio (⟨i,hi⟩ : x)) = x ∩ Iio i := by
    ext z
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨a.property,ha⟩
    · rintro ⟨a,b⟩
      exact ⟨⟨z,a⟩,b,rfl⟩
  rw [← e]
  exact image_type f (fun _ _ h => h) _

theorem exists_pos {x : Set A} {o : Ordinal.{u}} (h : o < typeLT ↥x) :
    ∃ i ∈ x, o = typeLT ↥(x ∩ Iio i) := by
  obtain ⟨i,hi⟩ := typein_surj ((· < ·) : x → x → Prop) h
  exact ⟨i.val,i.property,hi.symm.trans (segment_type i.property).symm⟩

def system (U : Ultra (Set (Points τ))) (d : Points τ) :=
  push U (fun x => x ∩ Iio d)

theorem project (v : ThreeHugeMeasure κ μ ν τ U) :
    AlmostThreeHugeMeasure κ μ ν τ (system U) := by
  have big := inaccessible_of_measure v
  have l : ℵ₀ ≤ τ := big.aleph0_lt.le
  have ne : Nonempty (Points τ) := by
    obtain ⟨a,ha⟩ := typein_surj ((· < ·) : Points τ → Points τ → Prop)
      ((ord_lt_ord.mpr v.three).trans_eq (type_toType _).symm)
    exact ⟨a⟩
  refine ⟨⟨?_,?_⟩,v.uncountable,v.one,v.two,v.three,big,?_,?_,?_,?_,?_,?_⟩
  · exact fun d => U.pure fun x => inter_subset_right
  · intro d t dt P
    change U.many (fun x => P (x ∩ Iio d)) ↔ U.many (fun x => P (x ∩ Iio t ∩ Iio d))
    simp only [inter_assoc,inter_eq_self_of_subset_right (Iio_subset_Iio dt)]
  · intro d α h p hp
    exact v.complete α h (fun a => {x | x ∩ Iio d ∈ p a}) hp
  · exact fun d i h => U.mono (v.fine i) fun x hx => ⟨hx,h⟩
  · intro d p hp
    have q : ∀ i, U.many (fun x => i < d → x ∩ Iio d ∈ p i) := by
      intro i
      by_cases lt : i < d
      · exact U.mono (hp i lt) fun x hx _ => hx
      · exact U.pure fun _ h => (lt h).elim
    have w := v.normal (fun i => {x | i < d → x ∩ Iio d ∈ p i}) q
    exact U.mono w fun x hx i hi => hx i hi.1 hi.2
  · intro d hd
    have e : Iio d = below τ ν := by
      ext a
      exact (pos_lt (x:=a) (y:=d)).symm.trans (by rw [hd]; rfl)
    have sub : below τ μ ⊆ Iio d :=
      fun _ h => pos_lt.mp ((show _ < μ.ord from h).trans ((ord_lt_ord.mpr v.two).trans_eq hd.symm))
    refine U.mono v.types fun x hx => ?_
    change typeLT ↥(x ∩ Iio d ∩ below τ μ) = κ.ord ∧ typeLT ↥(x ∩ Iio d) = μ.ord
    rw [inter_assoc,inter_eq_self_of_subset_right sub,e]
    exact ⟨hx.1,hx.2.1⟩
  · intro d
    refine U.mono₂ v.types (v.fine d) fun x hx hd => ?_
    exact (segment_type hd).trans_lt
      ((typein_lt_type ((· < ·) : x → x → Prop) ⟨d,hd⟩).trans_eq hx.2.2)
  · intro d f
    have N : Normal U univ id :=
      ⟨fun _ => subset_univ _,fun i _ => v.fine i,
        fun P b => v.normal (fun i => {x | P x i}) (fun i => b i (mem_univ i))⟩
    have hit : U.many fun x => ∃ i ∈ x, pos (f (x ∩ Iio d)) = typeLT ↥(x ∩ Iio i) :=
      U.mono v.types fun x hx => exists_pos ((typein_lt_self _).trans_eq hx.2.2.symm)
    obtain ⟨i,_,eq⟩ := N.witness
      (P:=fun x i => pos (f (x ∩ Iio d)) = typeLT ↥(x ∩ Iio i)) hit
    have lt := (isSuccLimit_ord l).succ_lt (typein_lt_self (max d i))
    obtain ⟨t,ht⟩ := typein_surj ((· < ·) : Points τ → Points τ → Prop)
      (lt.trans_eq (type_toType _).symm)
    have late : max d i < t := pos_lt.mp ((Order.lt_succ _).trans_eq ht.symm)
    have dt := (le_max_left d i).trans late.le
    have it := (le_max_right d i).trans_lt late
    refine ⟨t,dt,U.mono₂ eq (v.fine t) fun x hx tx => ?_⟩
    change pos (f (x ∩ Iio t ∩ Iio d)) < typeLT ↥(x ∩ Iio t)
    rw [inter_assoc,inter_eq_self_of_subset_right (Iio_subset_Iio dt),hx.2,
      segment_type (show i ∈ x from hx.1),segment_type tx]
    exact pos_lt.mpr it

end ThreeHuge.Almost

namespace ThreeHuge
universe u
/-- Ordinary 3-huge suffices for the tower hypothesis, with the same four
cardinals. No instance of period existence is used in this comparison. -/
theorem H3_implies_AH3 (h : H3.{u}) : AH3.{u} := by
  obtain ⟨k,l,m,s,U,v⟩ := h
  exact ⟨k,l,m,s,Almost.system U,Almost.project v⟩

#print axioms H3_implies_AH3
end ThreeHuge
