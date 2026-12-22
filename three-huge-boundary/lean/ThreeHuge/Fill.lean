import ThreeHuge.Hull

noncomputable section
open Cardinal
open scoped Classical
set_option linter.unusedSectionVars false
namespace ThreeHuge.Tree
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]

open Set
namespace Sampling
variable {ι : Type u} {U : Ultra ι} {I : ι → Set O} {P : ι → Set (Tree O)}
  (u : Sampling U I P) {t : O} {p : Face O} {g : Tree O → Tree O} {r : O → Tree O}
include u

theorem global (h : U.many fun x => Local (I x) (P x) t p g r) : Recipe t p g r := by
  obtain ⟨_,v⟩ := U.exists_mem h
  refine ⟨⟨⟨v.cd,v.dt,?_,?_,?_,?_,?_⟩,?_,v.unit,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · intro i hi
    obtain ⟨_,e,k⟩ := U.together h (u.coord i)
    exact e.into i k hi
  · intro i hi
    obtain ⟨_,e,k⟩ := U.together h (u.coord i)
    exact e.stop i k hi
  · intro i hi
    obtain ⟨_,e,k⟩ := U.together h (u.coord i)
    exact e.fixed i k hi
  · intro i j l q
    obtain ⟨_,e,k,n⟩ := U.together h (U.both (u.coord i) (u.coord j))
    exact e.mono _ k _ n l q
  · intro z hz hzd
    obtain ⟨_,e,k⟩ := U.together h (u.coord z)
    obtain ⟨i,_,hi,ht⟩ := e.crosses z k hz hzd
    exact ⟨i,hi,ht⟩
  · intro eq b hb
    obtain ⟨_,e,k⟩ := U.together h (u.domain b hb)
    exact e.rigid eq b k
  · intro b hb c hc
    obtain ⟨_,e,k,n⟩ := U.together h (U.both (u.domain _ hb) (u.domain _ hc))
    exact e.hom _ k _ n
  · intro b hb
    obtain ⟨_,e,k⟩ := U.together h (u.domain _ hb)
    exact e.crit _ k
  · intro b hb i hi
    obtain ⟨_,e,k,n⟩ := U.together h (U.both (u.domain _ hb) (u.coord i))
    exact e.action _ k _ n hi
  · intro z hz
    obtain ⟨_,e,k⟩ := U.together h (u.coord z)
    refine ⟨e.off _ k hz,e.on _ k hz,e.cutCrit _ k hz,?_,?_⟩
    · intro l i
      obtain ⟨_,w,n,m⟩ := U.together h (U.both (u.coord z) (u.coord i))
      exact w.cutDom _ n hz l _ m
    · intro l i
      obtain ⟨_,w,n,m⟩ := U.together h (U.both (u.coord z) (u.coord i))
      exact w.cutAct _ n hz l _ m
  · intro z hz i hi
    obtain ⟨_,e,k,n⟩ := U.together h (U.both (u.coord z) (u.coord i))
    exact e.coh _ k hz _ n hi
  · intro z hz b hb
    obtain ⟨_,e,k,n⟩ := U.together h (U.both (u.coord z) (u.domain _ hb))
    exact e.proj _ k hz _ n
  · intro b hb
    obtain ⟨_,e,k⟩ := U.together h (u.domain _ hb)
    exact (e.child _ k).2
  · intro z hz
    obtain ⟨_,e,k⟩ := U.together h (u.coord z)
    exact (e.cuts _ k hz).2

def Missing (A : Set O) (B : Set (Tree O)) (t d c : O)
    (f : O → O) (g : Tree O → Tree O) (r : O → Tree O) : Prop :=
  Local A B t ⟨d,c,f⟩ g r ∧ ¬ ∃ a, Seen A B t ⟨d,c,f⟩ g r a

omit u in
theorem transfer_missing {A : Set O} {B : Set (Tree O)} {d c : O}
    {f f' : O → O} {g' : Tree O → Tree O} {r' : O → Tree O}
    (v : Missing A B t d c f g r) (sel : Selected A B)
    (ef : ∀ i ∈ A, f i = f' i) (eg : ∀ b ∈ pieces B d, g b = g' b)
    (er : ∀ z ∈ A, z < t → r z = r' z) :
    Missing A B t d c f' g' r' := by
  refine ⟨v.1.congr sel ef eg er,?_⟩
  rintro ⟨a,h⟩
  exact v.2 ⟨a,h.mem,h.ne,h.dom,h.crit,fun i hi => (h.act i hi).trans (ef i hi).symm,
    fun b hb => (h.app b hb).trans (eg b hb).symm,
    fun z hz l => (h.proj z hz l).trans (er z hz l).symm⟩

theorem filled (small : ∀ z : O, #(X z) ≤ #O) :
    U.many fun x => Filled (I x) (P x) := by
  apply U.by_contra
  intro h
  have h₀ : U.many fun x => ∃ t ∈ I x, ∃ d ∈ I x, ∃ c ∈ I x,
      ∃ f g r, Missing (I x) (P x) t d c f g r := by
    apply U.mono h
    intro x hn
    simp only [Filled,not_forall] at hn
    obtain ⟨t,⟨d,c,f⟩,g,r,l,n⟩ := hn
    exact ⟨t,l.height,d,l.dom,c,l.critIn,f,g,r,l,n⟩
  obtain ⟨z,_,hz⟩ := u.line.witness h₀
  obtain ⟨d,_,hd⟩ := u.line.witness (U.mono hz fun _ e => e.2)
  obtain ⟨c,_,hc⟩ := u.line.witness (U.mono hd fun _ e => e.2)
  obtain ⟨F,hf⟩ := U.exists_choice (U.mono hc fun _ e => e.2)
  obtain ⟨G,hg⟩ := U.exists_choice hf
  obtain ⟨R,hR⟩ := U.exists_choice hg
  obtain ⟨f,ef⟩ := u.line.functions u.line F (U.mono hR fun _ m => m.1.maps)
  obtain ⟨g,eg⟩ := (u.trees.restrict (X d)).functions u.trees G
    (U.mono hR fun _ m b hb => (m.1.child b hb).1)
  obtain ⟨r,er⟩ := (u.line.restrict (Iio z)).functions u.trees R
    (U.mono hR fun _ m i hi => (m.1.cuts i hi.1 hi.2).1)
  have hm : U.many fun x => Missing (I x) (P x) z d c f g r :=
    U.mono₃ (U.both hR u.selected) (U.both ef eg) er
      fun _ ms e h' => transfer_missing ms.1 ms.2 e.1 e.2 fun i hi l => h' i ⟨hi,l⟩
  have req := u.global (t:=z) (p:=⟨d,c,f⟩) (g:=g) (r:=r) (U.mono hm fun _ e => e.1)
  obtain ⟨a,ha,⟨na,eq,tab⟩,cut⟩ := req.realize (small d)
  obtain ⟨x,miss,hx⟩ := U.together hm (u.domain a ha)
  have dom : a.dom = d := congrArg Face.d eq
  refine miss.2 ⟨a,hx,na,dom,congrArg Face.c eq,?_,?_,fun z _ l => cut z l⟩
  · intro i _
    exact congrArg (fun p : Face O => p.f i) eq
  · intro b hb
    exact (op_small (hb.2.1.trans_eq dom.symm)).trans (tab b hb.2)

end Sampling
end ThreeHuge.Tree
