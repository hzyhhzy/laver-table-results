import SuperDuo

/-! # Moving the same measure among isomorphic ordinal lines

The local test at a point s uses the type of predecessors of s. The public
measure definition uses the initial ordinal of the cardinal represented by
s. Each change of index set is along a specified increasing bijection.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Cardinal Ordinal ThreeHuge ThreeHuge.Standard Set
universe u v w
namespace Q5Bounds.Targets

open Q5Bounds.MeasurePresentation
variable {ι O X : Type u} [LinearOrder O] [WellFoundedLT O] [OrderBot O] [OrderTop O]
variable [LinearOrder X] [WellFoundedLT X]
variable {U : Ultra ι} {D : ι → Set O} {k l s : O}

def View (e : X → O) (k l : O) : Prop :=
  ∃ w : Ultra (Set X), Normal w univ id ∧ Complete (width k) w ∧
    w.many fun x => typeLT ↥(x ∩ (e ⁻¹' Iio l)) = pos k ∧ typeLT ↥x = pos l

theorem cutImage (e : X → O) (x : Set X) (z : O) :
    e '' x ∩ Iio z = e '' (x ∩ (e ⁻¹' Iio z)) := by
  ext a
  constructor
  · rintro ⟨⟨b,hb,rfl⟩,hl⟩
    exact ⟨b,⟨hb,hl⟩,rfl⟩
  · rintro ⟨b,⟨hb,hl⟩,rfl⟩
    exact ⟨⟨b,hb,rfl⟩,hl⟩

theorem View.realize {e : X → O} (v : View e k l) (he : StrictMono e)
    (er : range e = Iio s) (h : Initial k) (kl : k < l) (ls : l < s) :
    ∃ w : Ultra (Set X), Duo w (fun x => e '' x) k l s := by
  obtain ⟨w,n,m,r⟩ := v
  refine ⟨w,h,kl,ls,⟨?_,?_,?_⟩,?_,?_⟩
  · intro x
    rw [← er]
    exact Set.image_subset_range _ _
  · intro a ha
    rw [← er] at ha
    obtain ⟨b,rfl⟩ := ha
    exact w.mono (n.fine b trivial) fun _ hb => ⟨b,hb,rfl⟩
  · intro F hF
    have z := n.diag (fun i b => F i (e b)) (fun b _ =>
      hF _ (by rw [← er]; exact mem_range_self b))
    apply w.mono z
    rintro i hi _ ⟨b,hb,rfl⟩
    exact hi b hb
  · exact fun d hd => m _ (h.init _ hd)
  apply w.mono r
  intro x hx
  refine ⟨typed ?_,typed ?_⟩
  · rw [cutImage,image_type e he,hx.1]
  exact (image_type e he x).trans hx.2

theorem Duo.view (v : Duo U D k l s) (e : X → O) (he : StrictMono e) (er : range e = Iio s) :
    View e k l := by
  let p : ι → Set X := fun i => e ⁻¹' D i
  have eq (i : ι) : e '' p i = D i :=
    Set.image_preimage_eq_of_subset (by rw [er]; exact v.normal.sub i)
  let w := push U p
  refine ⟨w,⟨fun _ => subset_univ _,?_,?_⟩,?_,?_⟩
  · intro a _
    exact v.normal.fine (e a) (by rw [← er]; exact mem_range_self a)
  · intro A hA
    have c := v.normal.diag (fun i z => ∀ a, e a = z → A (p i) a) (by
      intro z hz
      rw [← er] at hz
      obtain ⟨b,rfl⟩ := hz
      have b' : U.many fun i => A (p i) b := hA b trivial
      exact U.mono b' fun i hi a ha => by rw [he.injective ha]; exact hi)
    exact U.mono c fun _ hi a ha => hi _ ha a rfl
  · intro α h P hP
    exact v.complete_small h (fun a i => p i ∈ P a) hP
  · change U.many (fun i => typeLT ↥(p i ∩ (e ⁻¹' Iio l)) = pos k ∧ typeLT ↥(p i) = pos l)
    apply U.mono v.shape
    intro i hi
    constructor
    · rw [← image_type e he,← cutImage,eq]
      exact position hi.1
    · rw [← image_type e he,eq]
      exact position hi.2

theorem complete_of_cut {w : Ultra (Set X)} {d : X}
    (c : ∀ t, t < d → ∀ P : Iio t → Set (Set X), (∀ a, w.many (P a)) →
      w.many fun x => ∀ a, x ∈ P a) : Complete (width d) w := by
  intro α h P hp
  have e : (#α).ord < pos d := (ord_lt_ord.mpr h).trans_le (ord_card_le (pos d))
  obtain ⟨t,eq⟩ := point e
  have ht : t < d := eq.1
  have m : #α = width t := by rw [← card_pos t,eq.2,card_ord]
  obtain ⟨e⟩ := Cardinal.eq.mp m
  have z := c t ht (fun a => P (e.symm a)) (fun _ => hp _)
  exact w.mono z fun _ h a => by simpa only [e.symm_apply_apply] using h (e a)

theorem positionX {B : Set X} {a : X} (h : HasType B a) : typeLT ↥B = pos a := by
  obtain ⟨e⟩ := h
  exact e.toRelIsoLT.ordinalType_congr.symm

theorem cut_pos (d : Iio s) : pos d = pos d.val := by
  have e : StrictMono (fun a : Iio s => a.val) := fun _ _ h => h
  have eq : (fun a : Iio s => a.val) '' Iio d = Iio d.val := by
    ext x
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ha
    · intro hx
      exact ⟨⟨x,(show x < d.val from hx).trans d.property⟩,hx,rfl⟩
  have z := image_type _ e (Iio d)
  rw [eq] at z
  exact z.symm

def Spot (k l s : O) : Prop :=
  ∃ (a : k < s) (b : l < s), k < l ∧ Hit (⟨k,a⟩ : Iio s) ⟨l,b⟩

theorem Spot.duo (hk : Initial k) (h : Spot k l s) :
    ∃ w : Ultra (Set (Iio s)), Duo w (fun x => Subtype.val '' x) k l s := by
  obtain ⟨a,b,kl,p⟩ := h
  obtain ⟨w,n,m,r⟩ := hit_iff.mp p
  let e := fun x : Iio s => x.val
  have z : View e k l := by
    have c := complete_of_cut m
    have q : width (⟨k,a⟩ : Iio s) = width k := congrArg Ordinal.card (cut_pos ⟨k,a⟩)
    rw [q] at c
    refine ⟨w,n,c,w.mono r fun x hx =>
      ⟨(positionX hx.1).trans (cut_pos _),(positionX hx.2).trans (cut_pos _)⟩⟩
  exact z.realize (fun _ _ ht => ht) Subtype.range_val hk kl b

theorem Duo.spot (v : Duo U D k l s) : Spot k l s := by
  let a : Iio s := ⟨k,v.kl.trans v.ls⟩
  let b : Iio s := ⟨l,v.ls⟩
  have hk : pos a = (width k).ord := (cut_pos a).trans (initOrd v.first)
  have h := initial hk v.first.unct
  obtain ⟨w,n,c,r⟩ := v.view (fun x : Iio s => x.val) (fun _ _ h => h) Subtype.range_val
  refine ⟨a.property,b.property,v.kl,hit_iff.mpr ⟨w,n,?_,?_⟩⟩
  · intro t ht
    have lt := h.init t ht
    rw [← card_pos a,hk,card_ord] at lt
    exact c _ lt
  · exact w.mono r fun _ x =>
      ⟨typed (x.1.trans (cut_pos a).symm),typed (x.2.trans (cut_pos b).symm)⟩

variable {κ μ τ : Cardinal.{u}}

theorem range_cut {e : Points τ → O} (ep : ∀ i, pos (e i) = pos i) (hl : pos l = μ.ord) :
    e ⁻¹' Iio l = below τ μ := by
  ext x
  change e x < l ↔ pos x < μ.ord
  rw [← pos_lt,ep,hl]

theorem Pair.duo (p : Pair κ μ τ) (hk : pos k = κ.ord) (hl : pos l = μ.ord)
    (hs : pos s = τ.ord) :
    ∃ (w : Ultra (Set (Points τ))) (D : Set (Points τ) → Set O), Duo w D k l s := by
  obtain ⟨e,he,er,ep⟩ := line hs
  obtain ⟨w,c,f,n,t⟩ := p.measure
  have h : View e k l := by
    refine ⟨w,⟨fun _ => subset_univ _,fun a _ => f a,fun A h =>
      n (fun a i => A i a) (fun a => h a trivial)⟩,?_,?_⟩
    · rw [← card_pos k,hk,card_ord]
      exact c
    · apply w.mono t
      intro x hx
      have q := congrArg (fun B : Set (Points τ) => typeLT ↥(x ∩ B)) (range_cut ep hl)
      exact ⟨q.trans (hx.1.trans hk.symm),hx.2.trans hl.symm⟩
  have kl : k < l := pos_lt.mp (hk.trans_lt ((ord_lt_ord.mpr p.one).trans_eq hl.symm))
  have ls : l < s := pos_lt.mp (hl.trans_lt ((ord_lt_ord.mpr p.two).trans_eq hs.symm))
  obtain ⟨u,hu⟩ := h.realize he er (initial hk p.unct) kl ls
  exact ⟨u,_,hu⟩

theorem Duo.pair (v : Duo U D k l s) : Pair (width k) (width l) (width s) := by
  obtain ⟨e,he,er,ep⟩ := line (initOrd v.last)
  obtain ⟨w,n,c,t⟩ := v.view e he er
  refine ⟨v.first.unct,v.second.init _ v.kl,v.last.init _ v.ls,w,c,fun a => n.fine a trivial,
    fun A h => n.diag (fun i a => i ∈ A a) (fun a _ => h a),?_⟩
  apply w.mono t
  intro x hx
  have q := congrArg (fun B : Set (Points (width s)) => typeLT ↥(x ∩ B))
    (range_cut ep (initOrd v.second))
  exact ⟨q.symm.trans (hx.1.trans (initOrd v.first)),hx.2.trans (initOrd v.second)⟩

theorem Spot.pair (h : Spot k l s) (hk : Initial k) :
    Pair (width k) (width l) (width s) := by
  obtain ⟨_,v⟩ := h.duo hk
  exact v.pair

#print axioms Duo.spot
#print axioms Spot.pair
#print axioms Pair.duo
end Q5Bounds.Targets

