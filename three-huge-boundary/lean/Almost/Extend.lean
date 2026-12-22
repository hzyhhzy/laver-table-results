import ThreeHuge.Measure
import Mathlib.Order.Zorn

noncomputable section
open Set
open scoped Classical
namespace ThreeHuge.Almost
universe u

/-- Only finite intersections are required on the full index space. -/
structure Base {I : Type u} (B : Set (Set I)) : Prop where
  top : univ ∈ B
  no : ∅ ∉ B
  up : ∀ {A C}, A ∈ B → A ⊆ C → C ∈ B
  both : ∀ {A C}, A ∈ B → C ∈ B → A ∩ C ∈ B

namespace Base
variable {I : Type u} {B : Set (Set I)}

theorem decide_one (m : Maximal (fun B : Set (Set I) => Base B) B) (P : Set I) :
    P ∈ B ∨ Pᶜ ∈ B := by
  have h := m.1
  apply or_iff_not_imp_right.mpr
  intro e
  let C := {Y : Set I | ∃ X ∈ B, X ∩ P ⊆ Y}
  have sub : B ⊆ C := fun X hx => ⟨X,hx,inter_subset_left⟩
  have w : Base C := by
    refine ⟨sub h.top,?_,?_,?_⟩
    · rintro ⟨X,b,q⟩
      exact e (h.up b fun i x y => q ⟨x,y⟩)
    · rintro _ _ ⟨X,b,q⟩ w
      exact ⟨X,b,q.trans w⟩
    · rintro _ _ ⟨X,b,q⟩ ⟨Y,c,r⟩
      exact ⟨X ∩ Y,h.both b c,fun _ s =>
        ⟨q ⟨s.1.1,s.2⟩,r ⟨s.1.2,s.2⟩⟩⟩
  have back : C ⊆ B := m.2 w sub
  exact back ⟨_,h.top,inter_subset_right⟩

theorem extend (h : Base B) :
    ∃ U : Ultra I, ∀ A ∈ B, U.many (fun x => x ∈ A) := by
  let S : Set (Set (Set I)) := {D | Base D}
  have closed : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ D ∈ S, ∀ s ∈ c, s ⊆ D := by
    intro c hc chain ne
    obtain ⟨s,hs⟩ := ne
    have prop : ∀ t ∈ c, Base t := fun _ h => hc h
    refine ⟨⋃₀ c,?_,fun _ h => subset_sUnion_of_mem h⟩
    refine ⟨subset_sUnion_of_mem hs (prop _ hs).top,?_,?_,?_⟩
    · intro q
      obtain ⟨t,ht,v⟩ := mem_sUnion.mp q
      exact (prop _ ht).no v
    · intro _ _ q r
      obtain ⟨t,ht,v⟩ := mem_sUnion.mp q
      exact subset_sUnion_of_mem ht ((prop _ ht).up v r)
    · intro _ _ q r
      obtain ⟨t,ht,v⟩ := mem_sUnion.mp q
      obtain ⟨u,hu,w⟩ := mem_sUnion.mp r
      by_cases e : t = u
      · subst u
        exact subset_sUnion_of_mem ht ((prop _ ht).both v w)
      rcases chain ht hu e with e|e
      · exact subset_sUnion_of_mem hu ((prop _ hu).both (e v) w)
      · exact subset_sUnion_of_mem ht ((prop _ ht).both v (e w))
  obtain ⟨M,b,m⟩ := zorn_subset_nonempty S closed B h
  have y : Base M := m.1
  let U : Ultra I :=
    { many := fun p => {x | p x} ∈ M
      top := y.top
      no := y.no
      mono := fun a q => y.up a fun i u => q i u
      both := fun a b => y.both a b
      ultra := fun p => decide_one m {x | p x} }
  exact ⟨U,fun _ a => b a⟩

end Base
end ThreeHuge.Almost
