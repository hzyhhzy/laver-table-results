import StandardSchemes

/-! # Reading both quantifiers of the extra axiom in the ordinary set universe

The outer variable fixes a single critical point. The last quantified height is
the second image. The separate first-image theorem compares these two ways of
saying that the targets are unbounded.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Cardinal Ordinal ThreeHuge
universe u
namespace Q5Bounds
namespace AxiomReading
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open LaverWA0 WholenessProof VonNeumannArithmetic Q5.Lower

def Often {A : Type u} (r : A → A → Prop) (k : A) : Prop :=
  ∀ b, Ord r b → ∃ t, r b t ∧ PointedMeasure r k t

def Many {A : Type u} (r : A → A → Prop) : Prop :=
  ∀ a, Ord r a → ∃ k, r a k ∧ Often r k

theorem readUnbounded (M : Structure.{0,0,0,u} lang) :
    superTwoSentence.satisfies (Env.empty (M:=M)) ↔ Many (Rel M) := by
  rw [superTwoSentence,readPure]
  simp only [Two.unbounded,Two.cofinal,eval_all,eval_imp,readOrd,eval_ex,eval_and,eval_mem,readAt]
  rfl

#print axioms readUnbounded
end AxiomReading

namespace Targets
open MeasurePresentation
/-- The standard measure with both image cardinals named.
The two order types are κ and μ respectively, on a common set of measure one. -/
structure Pair (κ μ τ : Cardinal.{u}) : Prop where
  unct : ℵ₀ < κ
  one : κ < μ
  two : μ < τ
  measure : ∃ w : Ultra (Set (Points τ)), Complete κ w ∧
    (∀ a : Points τ, w.many fun s => a ∈ s) ∧
    (∀ A : Points τ → Set (Set (Points τ)), (∀ a, w.many (A a)) →
      w.many fun s => ∀ a ∈ s, s ∈ A a) ∧
    w.many (fun s => typeLT ↥(s ∩ below τ μ) = κ.ord ∧ typeLT ↥s = μ.ord)

def Last (κ : Cardinal.{u}) : Prop :=
  ∀ β : Ordinal.{u}, ∃ μ τ : Cardinal.{u}, β < τ.ord ∧ Pair κ μ τ

/-- The usual super-2-huge quantifiers. The FIRST image must exceed β. -/
def First (κ : Cardinal.{u}) : Prop :=
  ∀ β : Ordinal.{u}, ∃ μ τ : Cardinal.{u}, β < μ.ord ∧ Pair κ μ τ

def ManyLast : Prop := ∀ α : Ordinal.{u}, ∃ κ : Cardinal.{u}, α < κ.ord ∧ Last κ

def ManyFirst : Prop := ∀ α : Ordinal.{u}, ∃ κ : Cardinal.{u}, α < κ.ord ∧ First κ

theorem First.last {κ : Cardinal.{u}} (p : First κ) : Last κ := by
  intro b
  obtain ⟨l,t,h,m⟩ := p b
  exact ⟨l,t,h.trans (ord_lt_ord.mpr m.two),m⟩

end Targets

namespace StandardReading
open AxiomReading Targets Q5.Lower

private theorem decodePair (k t : ZFSet.{u}) (p : PointedMeasure mem k t) :
    ∃ κ μ τ : Cardinal.{u}, κ.ord.toZFSet = k ∧ τ.ord.toZFSet = t ∧ Pair κ μ τ := by
  obtain ⟨κ,hk,rfl⟩ := (uncountable_iff k).mp p.2.1
  obtain ⟨τ,_,rfl⟩ := (uncountable_iff t).mp p.2.2.1
  have lt := ord_lt_ord.mp (toZFSet_mem_toZFSet_iff.mp p.1)
  obtain ⟨μ,a,b,u⟩ := (MeasurePresentation.measure_iff hk lt).mp ((pointed_iff hk lt).mp p)
  exact ⟨κ,μ,τ,rfl,rfl,hk,a,b,u⟩

private theorem encodePair {κ μ τ : Cardinal.{u}} (h : Pair κ μ τ) :
    PointedMeasure mem κ.ord.toZFSet τ.ord.toZFSet :=
  (pointed_iff h.unct (h.one.trans h.two)).mpr
    ((MeasurePresentation.measure_iff h.unct (h.one.trans h.two)).mpr ⟨μ,h.one,h.two,h.measure⟩)

private theorem ordRep (α : Ordinal.{u}) : AxiomReading.Ord mem α.toZFSet :=
  isOrd.mpr (ZFSet.isOrdinal_iff_mem_range_toZFSet.mpr ⟨α,rfl⟩)

theorem last_iff :
    superTwoSentence.satisfies (YesMetaZFC.Logic.FirstOrder.Env.empty (M:=V.{u})) ↔
      ManyLast.{u} := by
  rw [readUnbounded]
  change Many mem.{u} ↔ _
  constructor
  · intro h α
    obtain ⟨k,gt,o⟩ := h _ (ordRep α)
    obtain ⟨t,_,p⟩ := o _ (ordRep α)
    obtain ⟨κ,_,_,rfl,_,_⟩ := decodePair _ _ p
    refine ⟨κ,toZFSet_mem_toZFSet_iff.mp gt,?_⟩
    intro β
    obtain ⟨s,bs,g⟩ := o _ (ordRep β)
    obtain ⟨k',l',t',e,rfl,u⟩ := decodePair _ _ g
    have eq : k' = κ := ord_injective (toZFSet_injective e)
    subst k'
    exact ⟨l',t',toZFSet_mem_toZFSet_iff.mp bs,u⟩
  · intro h a ha
    obtain ⟨α,rfl⟩ := ZFSet.isOrdinal_iff_mem_range_toZFSet.mp (isOrd.mp ha)
    obtain ⟨κ,ak,k⟩ := h α
    refine ⟨κ.ord.toZFSet,toZFSet_mem_toZFSet_iff.mpr ak,?_⟩
    intro b hb
    obtain ⟨β,rfl⟩ := ZFSet.isOrdinal_iff_mem_range_toZFSet.mp (isOrd.mp hb)
    obtain ⟨μ,τ,gt,t⟩ := k β
    exact ⟨τ.ord.toZFSet,toZFSet_mem_toZFSet_iff.mpr gt,encodePair t⟩

theorem super_models_last : Models V.{u} ZFCsuperTwo ↔ ManyLast.{u} := by
  constructor
  · exact fun h => last_iff.mp (h _ (Or.inr rfl))
  · rintro h s ((p|rfl)|rfl)
    · cases p with
      | core a => exact core_valid a
      | sep φ => exact separation_valid φ
      | collect φ => exact collection_valid φ
    · exact choice_valid
    · exact last_iff.mpr h

#print axioms super_models_last
end StandardReading
end Q5Bounds
end