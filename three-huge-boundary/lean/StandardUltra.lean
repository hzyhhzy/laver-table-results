import StandardCardinals

/-! # Transport of the internal filter formula and its completeness -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Q5Bounds.StandardReading
open AxiomReading Cardinal Ordinal

universe u
variable {I : Type u} {e : I → ZFSet.{u}} {D U : ZFSet.{u}}
  {w : ThreeHuge.Ultra I} {κ : Cardinal.{u}}

def SetCode (e : I → ZFSet.{u}) (w : ThreeHuge.Ultra I) :=
  image (image e) (w.many : Set (Set I))

theorem u_member (he : Function.Injective e) (p : Set I) :
    image e p ∈ SetCode e w ↔ w.many p := in_image (image_injective he) _ _

theorem u_line (h : Presents e D) (w : ThreeHuge.Ultra I) :
    Presents (fun p : {p : Set I // w.many p} => image e p.val) (SetCode e w) :=
  represents_subsets h w.many

theorem of_ultra (h : Presents e D) (m : Ultra mem U D) :
    ∃ w : ThreeHuge.Ultra I, SetCode e w = U := by
  obtain ⟨top,proper,up,meet,ultra⟩ := m
  have lift {z} (hz : z ∈ U) : ∃ p, image e p = z := h.subset (proper z hz).1
  have mono (p q : Set I) (hp : image e p ∈ U) (pq : p ⊆ q) : image e q ∈ U :=
    up _ _ hp ((image_sub h.inj).mpr pq) (h.sub q)
  have ex : ∃ w : ThreeHuge.Ultra I, ∀ p : Set I, w.many p ↔ image e p ∈ U := by
    refine ⟨⟨fun p => image e p ∈ U,?_,?_,?_,?_,?_⟩,fun _ => Iff.rfl⟩
    · exact h.full.symm ▸ top
    · intro bad
      obtain ⟨y,hy⟩ := (proper _ bad).2
      obtain ⟨_,f,_⟩ := mem_image.mp hy
      exact f
    · intro p q a b
      exact mono p q a fun i t => b i t
    · intro p q a b
      obtain ⟨z,hz,c,d⟩ := meet _ _ a b
      obtain ⟨t,rfl⟩ := lift hz
      exact mono t _ hz fun _ r => ⟨(image_sub h.inj).mp c r,(image_sub h.inj).mp d r⟩
    · intro p
      rcases ultra _ (h.sub p) with t | ⟨y,hy,c⟩
      · exact Or.inl t
      obtain ⟨b,rfl⟩ := lift hy
      exact Or.inr (mono b _ hy fun i r s => c _ ((in_image h.inj b i).mpr r)
        ((in_image h.inj p i).mpr s))
  obtain ⟨v,hv⟩ := ex
  refine ⟨v,ZFSet.ext ?_⟩
  intro z
  constructor
  · intro hz
    obtain ⟨p,r,rfl⟩ := mem_image.mp hz
    exact (hv p).mp r
  · intro hz
    obtain ⟨p,rfl⟩ := lift hz
    exact (u_member h.inj p).mpr ((hv p).mpr hz)

theorem to_ultra (h : Presents e D) (w : ThreeHuge.Ultra I) : Ultra mem (SetCode e w) D := by
  have inU (p : Set I) := u_member (w:=w) h.inj p
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact h.full ▸ (inU Set.univ).mpr w.top
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨i,t⟩ := w.exists_mem hp
    exact ⟨h.sub p,_,(in_image h.inj p i).mpr t⟩
  · intro x y hx xy hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨q,rfl⟩ := h.subset hy
    exact (inU q).mpr (w.mono hp fun _ b => (image_sub h.inj).mp xy b)
  · intro x y hx hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
    exact ⟨image e (p ∩ q),(inU _).mpr (w.both hp hq),
      (image_sub h.inj).mpr Set.inter_subset_left,(image_sub h.inj).mpr Set.inter_subset_right⟩
  · intro x sub
    obtain ⟨p,rfl⟩ := h.subset sub
    rcases w.ultra p with l | r
    · exact Or.inl ((inU _).mpr l)
    refine Or.inr ⟨image e pᶜ,(inU _).mpr r,?_⟩
    intro z j k
    obtain ⟨i,t,rfl⟩ := mem_image.mp j
    exact t ((in_image h.inj p i).mp k)

theorem complete_iff (h : Presents e D) :
    Complete mem (SetCode e w) κ.ord.toZFSet ↔ MeasurePresentation.Complete κ w := by
  constructor
  · intro c α lt A hA
    obtain ⟨r⟩ := card_copy α
    have l : (#α).ord.toZFSet ∈ κ.ord.toZFSet := toZFSet_mem_toZFSet_iff.mpr (ord_lt_ord.mpr lt)
    let f : (#α).ord.ToType → {p : Set I // w.many p} := fun i => ⟨A (r i),hA _⟩
    obtain ⟨g,m,j⟩ := make_map (ordinalLine _) (u_line h w) f
    obtain ⟨x,hx,b⟩ := c _ l g m
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    refine w.mono hp ?_
    intro i t a
    obtain ⟨v,rfl⟩ := r.surjective a
    exact (image_sub h.inj).mp (b _ _ (j.get v)) t
  · intro c b hb g mg
    obtain ⟨o,l,rfl⟩ := mem_toZFSet_iff.mp hb
    obtain ⟨f,j⟩ := read_map (ordinalLine o) (u_line h w) mg
    have small : #o.ToType < κ := (mk_toType o).trans_lt (lt_ord.mp l)
    let p : Set I := fun i => ∀ v, i ∈ (f v).val
    have hp : w.many p := c o.ToType small (fun v => (f v).val) fun v => (f v).property
    refine ⟨image e p,(u_member h.inj _).mpr hp,?_⟩
    intro i y ij
    obtain ⟨v,_,rfl⟩ := (j _ _).mp ij
    exact (image_sub h.inj).mpr fun _ t => t v

#print axioms of_ultra
#print axioms to_ultra
#print axioms complete_iff
end Q5Bounds.StandardReading
end
