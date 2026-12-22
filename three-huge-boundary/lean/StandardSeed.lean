import StandardCardinals

/-! # The domain of the ultrafilter as a set of pointed seeds -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Q5Bounds.StandardReading
open ThreeHuge (Points)
open AxiomReading ThreeHuge.Standard Cardinal Ordinal Set
universe u

theorem initialLine {o : Ordinal.{u}} (b : o.ToType) :
    Presents (fun i : Iio b => enc i.val) (enc b) := by
  refine ⟨fun _ _ h => Subtype.ext ((ordinalLine o).inj h),fun z => ?_⟩
  constructor
  · intro h
    have hb : enc b ∈ o.toZFSet := (ordinalLine o).has b
    have t : o.toZFSet.IsTransitive :=
      (ZFSet.isOrdinal_iff_forall_mem_isTransitive.mp
        (ZFSet.isOrdinal_iff_mem_range_toZFSet.mpr ⟨o,rfl⟩)).1
    obtain ⟨a,rfl⟩ := ((ordinalLine o).covers z).mp (t _ hb h)
    exact ⟨⟨a,enc_lt.mp h⟩,rfl⟩
  · rintro ⟨a,rfl⟩
    exact enc_lt.mpr a.property

variable {κ τ : Cardinal.{u}}

theorem seed_iff (s : Set (Points τ)) :
    Seed mem (image enc s) κ.ord.toZFSet ↔ MeasurePresentation.Seed κ s := by
  have hs := represents (ordinalLine τ.ord).inj s
  constructor
  · rintro ⟨B,hB,g,hg,inc,y,ent,ent2⟩
    obtain ⟨b,t,rfl⟩ := mem_image.mp hB
    obtain ⟨f,w⟩ := read_equiv (initialLine b) hs hg
    obtain ⟨a,h,ha⟩ := (w _ _).mp ent
    obtain ⟨u,hu,hub⟩ := (w _ _).mp ent2
    have lt : ∀ i j : Iio b, f i < f j ↔ i < j := by
      intro i j
      have eq := inc _ _ _ _ (w.get i) (w.get j)
      exact (enc_lt.symm.trans (eq.symm.trans enc_lt))
    let e : Iio b ≃o s := OrderIso.ofRelIsoLT ⟨f,@lt⟩
    exact ⟨a.val,toZFSet_injective h,b,t,e,u.val,a.property,u.property,
      (ordinalLine τ.ord).inj (ha.trans hu.symm),(ordinalLine τ.ord).inj hub⟩
  · rintro ⟨a,ha,b,t,f,c,l,k,h,hc⟩
    obtain ⟨g,hg,w⟩ := make_equiv (initialLine b) hs f.toEquiv
    refine ⟨enc b,(in_image (ordinalLine τ.ord).inj s b).mpr t,g,hg,?_,?_⟩
    · intro x y u v j k
      obtain ⟨i,rfl,rfl⟩ := (w _ _).mp j
      obtain ⟨m,rfl,rfl⟩ := (w _ _).mp k
      exact enc_lt.trans (f.lt_iff_lt.symm.trans enc_lt.symm)
    · exact ⟨enc c, (w _ _).mpr ⟨⟨a,l⟩,congrArg Ordinal.toZFSet ha,congrArg enc h⟩,
        (w _ _).mpr ⟨⟨c,k⟩,rfl,congrArg enc hc⟩⟩

abbrev Seeds (κ τ : Cardinal.{u}) := {s : Set (Points τ) // MeasurePresentation.Seed κ s}
def seedSet (κ τ : Cardinal.{u}) := image (image (enc (o:=τ.ord))) (MeasurePresentation.Seed κ)
def seedName (i : Seeds κ τ) := image enc i.val

theorem seedLine (κ τ : Cardinal.{u}) : Presents (seedName (κ:=κ) (τ:=τ)) (seedSet κ τ) :=
  represents_subsets (ordinalLine τ.ord) (MeasurePresentation.Seed κ)

theorem seed_domain_iff (D : ZFSet.{u}) :
    Domain mem D κ.ord.toZFSet τ.ord.toZFSet ↔ seedSet κ τ = D := by
  have full : Domain mem (seedSet κ τ) κ.ord.toZFSet τ.ord.toZFSet := by
    intro x
    constructor
    · intro h
      obtain ⟨s,hs,rfl⟩ := mem_image.mp h
      exact ⟨(ordinalLine τ.ord).sub s,(seed_iff s).mpr hs⟩
    · rintro ⟨sub,hs⟩
      obtain ⟨s,rfl⟩ := (ordinalLine τ.ord).subset sub
      exact mem_image.mpr ⟨s,(seed_iff s).mp hs,rfl⟩
  exact ⟨fun h => ZFSet.ext fun z => (full z).trans (h z).symm,fun h => h ▸ full⟩

#print axioms seed_domain_iff
end Q5Bounds.StandardReading
end
