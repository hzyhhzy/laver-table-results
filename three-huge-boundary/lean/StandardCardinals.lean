import StandardCodes

/-! # Initial ordinals in the internal uncountability test -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Q5Bounds.StandardReading
open LaverWA0 VonNeumannArithmetic AxiomReading ThreeHuge.Standard Cardinal Ordinal

universe u
variable {o : Ordinal.{u}} {X : ZFSet.{u}}

def enc {o : Ordinal.{u}} (i : o.ToType) := (pos i).toZFSet

theorem ordinalLine (o : Ordinal.{u}) : Presents (enc (o:=o)) o.toZFSet where
  inj := fun _ _ h => typein_injective (· < ·) (toZFSet_injective h)
  covers z := by
    rw [mem_toZFSet_iff]
    constructor
    · rintro ⟨a,h,rfl⟩
      have t : a < typeLT o.ToType := by rwa [type_toType]
      obtain ⟨i,hi⟩ := typein_surj (· < ·) t
      exact ⟨i,congrArg Ordinal.toZFSet hi⟩
    · rintro ⟨i,rfl⟩
      have t : pos i < typeLT o.ToType := typein_lt_type (· < ·) _
      rw [type_toType] at t
      exact ⟨_,t,rfl⟩

theorem enc_lt {x y : o.ToType} : enc x ∈ enc y ↔ x < y :=
  toZFSet_mem_toZFSet_iff.trans pos_lt

theorem isOrd : AxiomReading.Ord mem X ↔ X.IsOrdinal := by
  have t (a : ZFSet.{u}) : Trans mem a ↔ a.IsTransitive :=
    ⟨fun h x b _ c => h x b _ c,fun h x b _ c => h x b c⟩
  rw [ZFSet.isOrdinal_iff_forall_mem_isTransitive]
  simp only [AxiomReading.Ord,t,mem]

theorem num_ordinal (n : Nat) : num.{u} n = (n : Ordinal.{u}).toZFSet := by
  induction n with
  | zero => rw [num,Nat.cast_zero,toZFSet_zero]
  | succ n ih => rw [num,ih,Nat.cast_succ,toZFSet_add_one]

theorem read_omega (x : ZFSet.{u}) :
    mem x (Ordinal.omega0.{u}).toZFSet ↔ ∀ a, InductiveSet mem a → mem x a := by
  have w := (AxiomReading.readNumber mem (0 : Fin 1) (fun _ => x)).symm.trans
    (number_iff (0 : Fin 1) (fun _ => x))
  rw [w,mem,mem_toZFSet_iff]
  constructor
  · rintro ⟨a,t,rfl⟩
    obtain ⟨n,rfl⟩ := lt_omega0.mp t
    exact ⟨n,(num_ordinal n).symm⟩
  · rintro ⟨n,rfl⟩
    exact ⟨_,natCast_lt_omega0 n,(num_ordinal n).symm⟩

theorem card_copy (I : Type u) : Nonempty ((#I).ord.ToType ≃ I) := by
  rw [← Cardinal.eq,mk_toType,card_ord]

theorem uncountable_iff (x : ZFSet.{u}) :
    AxiomReading.Uncountable mem x ↔ ∃ κ : Cardinal.{u}, ℵ₀ < κ ∧ κ.ord.toZFSet = x := by
  constructor
  · rintro ⟨hx,⟨w,hw,h⟩,initial⟩
    obtain ⟨a,rfl⟩ := ZFSet.isOrdinal_iff_mem_range_toZFSet.mp (isOrd.mp hx)
    have hw' : w = (Ordinal.omega0.{u}).toZFSet := ZFSet.ext fun z => (h z).trans (read_omega z).symm
    rw [hw'] at hw
    have ha : a.card.ord = a := by
      apply (ord_card_le a).eq_of_not_lt
      intro lt
      obtain ⟨e⟩ := card_copy a.ToType
      rw [mk_toType] at e
      obtain ⟨g,b,_⟩ := make_equiv (ordinalLine _) (ordinalLine _) e
      exact initial _ (toZFSet_mem_toZFSet_iff.mpr lt) ⟨g,b⟩
    refine ⟨a.card,?_,congrArg Ordinal.toZFSet ha⟩
    rw [← ord_lt_ord,ord_aleph0,ha]
    exact toZFSet_mem_toZFSet_iff.mp hw
  · rintro ⟨κ,h,rfl⟩
    refine ⟨isOrd.mpr (ZFSet.isOrdinal_iff_mem_range_toZFSet.mpr ⟨_,rfl⟩),
      ⟨(Ordinal.omega0.{u}).toZFSet,toZFSet_mem_toZFSet_iff.mpr ?_,read_omega⟩,?_⟩
    · rwa [← ord_aleph0,ord_lt_ord]
    · rintro b hb ⟨g,hg⟩
      obtain ⟨o,t,rfl⟩ := mem_toZFSet_iff.mp hb
      obtain ⟨e,_⟩ := read_equiv (ordinalLine o) (ordinalLine κ.ord) hg
      have w := mk_congr e
      rw [mk_toType,mk_toType,card_ord] at w
      exact (lt_ord.mp t).ne w

#print axioms uncountable_iff
end Q5Bounds.StandardReading
end
