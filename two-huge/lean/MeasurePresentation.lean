import ThreeHuge.Standard

/-!
# The pointed seed and the two order-type equations

This is a semantic check of the measure convention in Two.Theory.
A variable height selected from the seed becomes constant on a set
of measure one. The proof also shows that this intermediate height
is an initial ordinal. No large cardinal is assumed in this file.
-/
set_option autoImplicit false
noncomputable section
open Cardinal Set Ordinal ThreeHuge ThreeHuge.Standard
open scoped Classical

universe u
namespace Q5Bounds.MeasurePresentation

variable {O : Type u} [LinearOrder O] [WellFoundedLT O]

/-- The increasing enumeration takes the position a to its own domain
height b. The witness b belongs to the enumerated subset. -/
def Pointed (a : O) (s : Set O) : Prop :=
  ∃ b ∈ s, ∃ f : Iio b ≃o s, ∃ h : a < b, (f ⟨a,h⟩).val = b

variable {a b : O} {U : Ultra (Set O)}


omit [WellFoundedLT O] in
/-- Restrict the enumeration of a seed at an element of that seed.
This is the restriction argument of ThreeHuge.Order on a line without
an assumed top or bottom. -/
private theorem rankCut {s : Set O} (q : Iio a ≃o s) (x : s) :
    HasType (s ∩ Iio x.val) (q.symm x).val := by
  let f : Iio (q.symm x).val → ↥(s ∩ Iio x.val) := fun i => by
    let y : Iio a := ⟨i.val,(show i.val < (q.symm x).val from i.property).trans
      (q.symm x).property⟩
    exact ⟨(q y).val, (q y).property, show q y < x from
      (q.strictMono (show y < q.symm x from i.property)).trans_eq (q.apply_symm_apply x)⟩
  let g : ↥(s ∩ Iio x.val) → Iio (q.symm x).val := fun i =>
    ⟨(q.symm ⟨i.val,i.property.1⟩).val, show q.symm ⟨i.val,i.property.1⟩ < q.symm x from
      q.symm.strictMono i.property.2⟩
  refine ⟨⟨⟨f,g,?_,?_⟩,?_⟩⟩
  · intro i
    apply Subtype.ext
    dsimp [g,f]
    rw [q.symm_apply_apply]
  · intro i
    apply Subtype.ext
    dsimp [g,f]
    rw [q.apply_symm_apply]
  · intro i j
    exact q.le_iff_le

private theorem position {s : Set O} (h : HasType s a) : typeLT ↥s = pos a := by
  obtain ⟨e⟩ := h
  exact e.toRelIsoLT.ordinalType_congr.symm

private theorem samePoint (e : pos a = pos b) : a = b :=
  le_antisymm (le_of_not_gt fun l => (pos_lt.mpr l).ne e.symm)
    (le_of_not_gt fun l => (pos_lt.mpr l).ne e)

omit [WellFoundedLT O] in
private theorem initialHeight (v : Normal U univ id)
    (ha : Initial a) (ab : a < b)
    (h : U.many fun s => HasType (s ∩ Iio b) a) : Initial b := by
  refine ⟨ha.unct.trans_le (mk_le_mk_of_subset (Iio_subset_Iio ab.le)),?_⟩
  intro t lt
  by_contra bad
  obtain ⟨f⟩ := (Cardinal.le_def _ _).mp (le_of_not_gt bad)
  have c := v.diag (fun s y => ∀ h : y < b, (f ⟨y,h⟩).val ∈ s) (by
    intro y _
    by_cases hy : y < b
    · exact U.mono (v.fine (f ⟨y,hy⟩).val trivial) fun _ p _ => p
    · exact U.pure (fun _ h => (hy h).elim))
  obtain ⟨s,⟨⟨q⟩,ht⟩,hc⟩ := U.together (U.both h (v.fine t trivial)) c
  let r : ↥(s ∩ Iio b) := ⟨t,ht,lt⟩
  obtain ⟨e⟩ := rankCut q r
  let g : ↥(s ∩ Iio b) → ↥((s ∩ Iio b) ∩ Iio r.val) := fun y =>
    let z := f ⟨y.val,y.property.2⟩
    ⟨z.val,⟨hc y.val y.property.1 y.property.2, (show z.val < t from z.property).trans lt⟩,
      z.property⟩
  have inj : Function.Injective g := by
    intro i j h
    have d : f ⟨i.val,i.property.2⟩ = f ⟨j.val,j.property.2⟩ :=
      Subtype.ext (congrArg (fun x : ↥((s ∩ Iio b) ∩ Iio r.val) => x.val) h)
    exact Subtype.ext (congrArg (fun x : Iio b => x.val) (f.injective d))
  exact (ha.init (q.symm r).val (q.symm r).property).not_ge
    (mk_le_of_injective (e.symm.injective.comp (inj.comp q.injective)))

/-- Normality makes the intermediate ordinal constant on a measure-one
set. Fineness supplies this point in the converse direction. -/
theorem two_types (v : Normal U univ id) (ha : Initial a) :
    U.many (Pointed a) ↔ ∃ b, a < b ∧ Initial b ∧
      U.many (fun s => HasType (s ∩ Iio b) a ∧ HasType s b) := by
  haveI : Nonempty O := ⟨a⟩
  constructor
  · intro h
    obtain ⟨z,_,w⟩ := v.witness
      (P:=fun s z => ∃ f : Iio z ≃o s, ∃ t : a < z, (f ⟨a,t⟩).val = z) h
    have l : a < z := U.const (U.mono w fun _ e => e.2.choose_spec.choose)
    have h' : U.many fun s => HasType (s ∩ Iio z) a ∧ HasType s z := by
      refine U.mono w ?_
      rintro s ⟨_,q,t,eq⟩
      have r := rankCut q (q ⟨a,t⟩)
      rw [q.symm_apply_apply,eq] at r
      exact ⟨r,⟨q⟩⟩
    exact ⟨z,l,initialHeight v ha l (U.mono h' fun _ e => e.1),h'⟩
  · rintro ⟨z,l,_,h⟩
    refine U.mono₂ h (v.fine z trivial) ?_
    rintro s ⟨a',⟨q⟩⟩ hz
    let r : s := ⟨z,hz⟩
    have p : (q.symm r).val = a :=
      samePoint ((position (rankCut q r)).symm.trans (position a'))
    refine ⟨z,hz,q,l,?_⟩
    have t : q.symm r = ⟨a,l⟩ := Subtype.ext p
    rw [← t,q.apply_symm_apply]


private theorem initialOrdinal (h : Initial a) : pos a = (width a).ord := by
  refine le_antisymm (le_of_not_gt ?_) (ord_card_le (pos a))
  intro l
  obtain ⟨z,hz⟩ := typein_surj ((· < ·) : O → O → Prop)
    (l.trans (typein_lt_type _ a))
  change pos z = (width a).ord at hz
  have small := h.init z (pos_lt.mp (hz.trans_lt l))
  have eq : width z = width a := by
    rw [← card_pos,hz,card_ord]
  exact small.ne eq

variable {κ μ τ : Cardinal.{u}}

private theorem pointOfCard (h : κ < τ) :
    ∃ a : Points τ, pos a = κ.ord := by
  have h' : κ.ord < typeLT (Points τ) := (ord_lt_ord.mpr h).trans_eq (type_toType _).symm
  exact typein_surj ((· < ·) : Points τ → Points τ → Prop) h'

private theorem below_eq {b : Points τ} (h : pos b = μ.ord) : below τ μ = Iio b := by
  ext i
  change pos i < μ.ord ↔ i < b
  rw [← h,pos_lt]

/-- A semantic reading of the set used in Two.orderType, on the initial
ordinal of τ. A point is named by its ordinal position in that line. -/
def Seed (κ : Cardinal.{u}) (s : Set (Points τ)) :=
  ∃ a : Points τ, pos a = κ.ord ∧ Pointed a s

/-- The pointed presentation is equivalent to the usual two fixed
order-type equations under the same normal fine ultrafilter. A completeness
requirement on U can be kept unchanged on both sides. -/
theorem seed_iff_types {U : Ultra (Set (Points τ))}
    (v : Normal U univ id) (hk : ℵ₀ < κ) (h : κ < τ) :
    U.many (Seed κ) ↔
      ∃ μ : Cardinal.{u}, κ < μ ∧ μ < τ ∧
        U.many (fun s => typeLT ↥(s ∩ below τ μ) = κ.ord ∧ typeLT ↥s = μ.ord) := by
  obtain ⟨a,ha⟩ := pointOfCard h
  have hm : U.many (Seed κ) ↔ U.many (Pointed a) := by
    constructor
    · intro ht
      refine U.mono ht ?_
      rintro s ⟨x,hx,q⟩
      exact samePoint (hx.trans ha.symm) ▸ q
    · exact fun ht => U.mono ht fun s q => ⟨a,ha,q⟩
  rw [hm,two_types v (initial ha hk)]
  constructor
  · rintro ⟨b,ab,hb,w⟩
    have pb := initialOrdinal hb
    refine ⟨width b,ord_lt_ord.mp ?_,ord_lt_ord.mp ?_,?_⟩
    · rw [← ha,← pb]
      exact pos_lt.mpr ab
    · rw [← pb]
      exact (typein_lt_type _ b).trans_eq (type_toType _)
    · rw [below_eq pb]
      exact U.mono w fun _ z => ⟨(position z.1).trans ha,(position z.2).trans pb⟩
  · rintro ⟨m,km,mt,w⟩
    obtain ⟨b,pb⟩ := pointOfCard mt
    rw [below_eq pb] at w
    refine ⟨b,pos_lt.mp ?_,initial pb (hk.trans km),?_⟩
    · rw [ha,pb]
      exact ord_lt_ord.mpr km
    · exact U.mono w fun _ z =>
        ⟨typed (z.1.trans ha.symm),typed (z.2.trans pb.symm)⟩


section Measures

variable {I J : Type u}

def push (w : Ultra I) (f : I → J) : Ultra J where
  many p := w.many fun i => p (f i)
  top := w.top
  no := w.no
  mono h k := w.mono h fun i => k (f i)
  both h k := w.both h k
  ultra p := w.ultra (fun i => p (f i))

def Complete (κ : Cardinal.{u}) (w : Ultra I) : Prop :=
  ∀ α : Type u, #α < κ → ∀ A : α → Set I, (∀ i, w.many (A i)) →
    w.many fun x => ∀ i, x ∈ A i

def Presses {X : Type u} (w : Ultra I) (D : I → Set X) : Prop :=
  ∀ f : I → X, (w.many fun i => f i ∈ D i) → ∃ a, w.many fun i => f i = a

theorem forward {w : Ultra I} (f : I → J)
    {X : Type u} {D : I → Set X} {E : J → Set X}
    (v : Normal w univ D) (c : Complete κ w)
    (eq : w.many fun i => E (f i) = D i) :
    Normal (push w f) univ E ∧ Complete κ (push w f) := by
  constructor
  · refine ⟨fun _ => subset_univ _,?_,?_⟩
    · intro a ha
      change w.many fun i => a ∈ E (f i)
      exact w.mono₂ (v.fine a ha) eq fun _ h e => e.symm ▸ h
    · intro P h
      change w.many fun i => ∀ a ∈ E (f i), P (f i) a
      have u := v.diag (fun i a => P (f i) a) h
      exact w.mono₂ u eq fun i p e a ha => p a (e ▸ ha)
  · intro α h A p
    exact c α h (fun a i => A a (f i)) p

theorem diagonal {w : Ultra I} {X : Type u} [Nonempty X] {D : I → Set X}
    (fine : ∀ a, w.many fun i => a ∈ D i) (press : Presses w D) :
    Normal w univ D := by
  refine ⟨fun _ => subset_univ _,fun a _ => fine a,?_⟩
  intro P h
  apply w.by_contra
  intro bad
  have neg : w.many fun i => ∃ a, a ∈ D i ∧ ¬ P i a := by
    refine w.mono bad ?_
    intro i hi
    by_contra e
    exact hi (fun a ha => Classical.byContradiction fun p => e ⟨a,ha,p⟩)
  obtain ⟨f,hf⟩ := w.exists_choice neg
  obtain ⟨a,e⟩ := press f (w.mono hf fun _ t => t.1)
  obtain ⟨i,⟨b,r⟩,t⟩ := w.together (w.both hf e) (h a trivial)
  exact b.2 (r.symm ▸ t)

/-- A fine complete ultrafilter on exactly the sets satisfying the pointed
seed condition, with normality stated as pressing down. -/
def PointedMeasure (κ τ : Cardinal.{u}) : Prop :=
  ∃ w : Ultra {s : Set (Points τ) // Seed κ s},
    Complete κ w ∧ (∀ a : Points τ, w.many fun i => a ∈ i.val) ∧
      Presses w (fun i => i.val)

/-- The usual normal fine ultrafilter on all subsets of the last cardinal,
concentrating on two specified order types. -/
def TwoHugeMeasure (κ τ : Cardinal.{u}) : Prop :=
  ∃ μ : Cardinal.{u}, κ < μ ∧ μ < τ ∧ ∃ w : Ultra (Set (Points τ)),
    Complete κ w ∧ (∀ a : Points τ, w.many fun s => a ∈ s) ∧
      (∀ A : Points τ → Set (Set (Points τ)), (∀ a, w.many (A a)) →
        w.many fun s => ∀ a ∈ s, s ∈ A a) ∧
      w.many (fun s => typeLT ↥(s ∩ below τ μ) = κ.ord ∧ typeLT ↥s = μ.ord)

theorem measure_iff (hk : ℵ₀ < κ) (h : κ < τ) :
    PointedMeasure κ τ ↔ TwoHugeMeasure κ τ := by
  obtain ⟨a,_⟩ := pointOfCard h
  haveI : Nonempty (Points τ) := ⟨a⟩
  let S := {s : Set (Points τ) // Seed κ s}
  constructor
  · rintro ⟨w,c,f,p⟩
    let e : S → Set (Points τ) := fun x => x.val
    have v : Normal w univ e := diagonal f p
    obtain ⟨n,d⟩ := forward (E:=id) e v c (w.pure fun _ => rfl)
    have t : (push w e).many (Seed κ) := w.pure fun x => x.property
    obtain ⟨m,km,mt,y⟩ := (seed_iff_types n hk h).mp t
    refine ⟨m,km,mt,push w e,d,fun i => n.fine i trivial,?_,y⟩
    intro A u
    exact n.diag (fun s i => s ∈ A i) (fun i _ => u i)
  · rintro ⟨m,km,mt,w,c,f,d,t⟩
    have v : Normal w univ id := by
      refine ⟨fun _ => subset_univ _,fun i _ => f i,?_⟩
      intro P z
      exact d (fun i s => P s i) fun i => z i trivial
    have onSeed := (seed_iff_types v hk h).mpr ⟨m,km,mt,t⟩
    obtain ⟨s,hs⟩ := w.exists_mem onSeed
    let r : Set (Points τ) → S := fun x => if hx : Seed κ x then ⟨x,hx⟩ else ⟨s,hs⟩
    have hr : w.many fun x => (r x).val = x := by
      refine w.mono onSeed ?_
      intro x hx
      dsimp only [r]
      rw [dif_pos hx]
    obtain ⟨n,q⟩ := forward (E:=fun i : S => i.val) r v c hr
    refine ⟨push w r,q,fun i => n.fine i trivial,?_⟩
    intro g l
    obtain ⟨b,_,hb⟩ := n.fixed l
    exact ⟨b,hb⟩

end Measures

#print axioms measure_iff
#print axioms seed_iff_types
#print axioms two_types
end Q5Bounds.MeasurePresentation
end
