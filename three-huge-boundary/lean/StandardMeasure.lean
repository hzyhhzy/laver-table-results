import StandardSeed
import StandardUltra

/-!
# Semantic check of the entire 3-huge axiom

The object-language sentence in the proof-length theorem is true in V
exactly when a normal fine complete measure with the three specified order
types exists there. No existence assumption is used for this equivalence.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Q5Bounds.StandardReading
open LaverWA0 VonNeumannArithmetic AxiomReading Cardinal Ordinal
open ThreeHuge (Points)
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder Q5.Lower

universe u
variable {κ τ : Cardinal.{u}} {w : ThreeHuge.Ultra (Seeds κ τ)}

theorem fine_iff :
    Fine mem (SetCode seedName w) τ.ord.toZFSet ↔ ∀ a : Points τ, w.many fun i => a ∈ i.val := by
  have h := ordinalLine τ.ord
  have d := seedLine κ τ
  constructor
  · intro f a
    obtain ⟨x,hx,b⟩ := f _ (h.has a)
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    refine w.mono hp ?_
    intro i t
    exact (in_image h.inj i.val a).mp (b _ ((in_image d.inj p i).mpr t))
  · intro f x hx
    obtain ⟨a,rfl⟩ := (h.covers x).mp hx
    let p : Set (Seeds κ τ) := fun i => a ∈ i.val
    refine ⟨image seedName p,(u_member d.inj _).mpr (f a),?_⟩
    intro z b
    obtain ⟨i,t,rfl⟩ := mem_image.mp b
    exact (in_image h.inj i.val a).mpr t

theorem normal_iff [Nonempty (Points τ)] :
    Normal mem (SetCode seedName w) τ.ord.toZFSet ↔
      MeasurePresentation.Presses w (fun i => i.val) := by
  have h := ordinalLine τ.ord
  have d := seedLine κ τ
  constructor
  · intro n f mf
    let p : Set (Seeds κ τ) := fun i => f i ∈ i.val
    obtain ⟨g,m,b⟩ := make_map (represents d.inj p) h (fun i => f i.val)
    have reg : ∀ x a, Entry mem g x a → mem a x := by
      intro x a t
      obtain ⟨i,rfl,rfl⟩ := (b _ _).mp t
      exact (in_image h.inj i.val.val (f i.val)).mpr i.property
    obtain ⟨a,y,ha,hy,_,j⟩ := n _ ((u_member d.inj p).mpr mf) _ m reg
    obtain ⟨v,rfl⟩ := (h.covers _).mp ha
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
    refine ⟨v,w.mono hq ?_⟩
    intro i t
    obtain ⟨i',eq,eq'⟩ := (b _ _).mp (j _ ((in_image d.inj _ i).mpr t))
    exact (congrArg f (d.inj eq)).symm.trans (h.inj eq')
  · intro price x hx g mg reg
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨r,j⟩ := read_map (represents d.inj p) h mg
    let f (i : Seeds κ τ) := if t : i ∈ p then r ⟨i,t⟩ else Classical.arbitrary (Points τ)
    have on (i : Seeds κ τ) (t : i ∈ p) : f i = r ⟨i,t⟩ := dif_pos t
    have hr : w.many fun i => f i ∈ i.val := by
      refine w.mono hp ?_
      intro i t
      rw [on i t]
      exact (in_image h.inj i.val _).mp (reg _ _ (j.get ⟨i,t⟩))
    obtain ⟨a,ha⟩ := price f hr
    let q : Set (Seeds κ τ) := fun i => i ∈ p ∧ f i = a
    refine ⟨enc a,image seedName q,h.has a,(u_member d.inj q).mpr (w.both hp ha),
      (image_sub d.inj).mpr (fun _ t => t.1),?_⟩
    intro s hs
    obtain ⟨i,t,rfl⟩ := mem_image.mp hs
    exact (j _ _).mpr ⟨⟨i,t.1⟩,rfl,congrArg enc ((on i t.1).symm.trans t.2)⟩

theorem pointed_iff (hk : ℵ₀ < κ) (lt : κ < τ) :
    PointedMeasure mem κ.ord.toZFSet τ.ord.toZFSet ↔ MeasurePresentation.PointedMeasure κ τ := by
  have m : κ.ord.toZFSet ∈ τ.ord.toZFSet := toZFSet_mem_toZFSet_iff.mpr (ord_lt_ord.mpr lt)
  obtain ⟨a,_⟩ := ((ordinalLine τ.ord).covers _).mp m
  haveI : Nonempty (Points τ) := ⟨a⟩
  have d := seedLine κ τ
  constructor
  · rintro ⟨_,_,_,D,U,hD,hU,f,c,n⟩
    have eq := (seed_domain_iff D).mp hD
    subst D
    obtain ⟨v,rfl⟩ := of_ultra d hU
    exact ⟨v,(complete_iff d).mp c,fine_iff.mp f,normal_iff.mp n⟩
  · rintro ⟨v,c,f,n⟩
    exact ⟨m,(uncountable_iff _).mpr ⟨_,hk,rfl⟩,(uncountable_iff _).mpr ⟨_,hk.trans lt,rfl⟩,
      _,_,(seed_domain_iff _).mpr rfl,to_ultra d v,fine_iff.mpr f,(complete_iff d).mpr c,normal_iff.mpr n⟩

theorem three_huge_iff :
    threeHugeSentence.satisfies (Env.empty (M:=V.{u})) ↔
      ThreeHuge.H3.{u} := by
  rw [readThreeHuge]
  change (∃ k t, PointedMeasure mem.{u} k t) ↔ _
  constructor
  · rintro ⟨k,t,m⟩
    obtain ⟨κ,hk,rfl⟩ := (uncountable_iff k).mp m.2.1
    obtain ⟨τ,_,rfl⟩ := (uncountable_iff t).mp m.2.2.1
    have lt : κ < τ := ord_lt_ord.mp (toZFSet_mem_toZFSet_iff.mp m.1)
    obtain ⟨μ,ν,U,t⟩ := (MeasurePresentation.measure_iff hk lt).mp ((pointed_iff hk lt).mp m)
    exact ⟨κ,μ,ν,τ,U,t⟩
  · rintro ⟨κ,μ,ν,τ,U,v⟩
    have hk := v.uncountable
    have lt := v.one.trans (v.two.trans v.three)
    exact ⟨_,_,(pointed_iff hk lt).mpr
      ((MeasurePresentation.measure_iff hk lt).mpr ⟨μ,ν,U,v⟩)⟩

#print axioms three_huge_iff
end Q5Bounds.StandardReading
end
