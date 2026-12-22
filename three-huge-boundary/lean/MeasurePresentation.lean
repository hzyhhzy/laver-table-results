import ThreeHuge.Standard

/-!
# The pointed seed and the three order-type equations

This is a semantic check of the measure convention in Two.Theory.
Two intermediate heights selected from a seed are constant on a set
of measure one, and both are initial ordinals. No large cardinal is assumed in this file.
-/
set_option autoImplicit false
noncomputable section
open Cardinal Set Ordinal ThreeHuge ThreeHuge.Standard
open scoped Classical

universe u
namespace Q5Bounds.MeasurePresentation

variable {O : Type u} [LinearOrder O] [WellFoundedLT O]

/-- On the selected seed the increasing enumeration takes a to b and b to c,
where the domain is the initial segment below c. -/
def Pointed (a : O) (s : Set O) : Prop :=
  ∃ c ∈ s, ∃ f : Iio c ≃o s, ∃ b, ∃ h : a < c, ∃ k : b < c,
    (f ⟨a,h⟩).val = b ∧ (f ⟨b,k⟩).val = c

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

private theorem enumerate {s : Set O} {c : O} (q : Iio c ≃o s)
    (ab : a < c) (hb : b ∈ s) (h : HasType (s ∩ Iio b) a) : (q ⟨a,ab⟩).val = b := by
  let r : s := ⟨b,hb⟩
  have p : (q.symm r).val = a :=
    samePoint ((position (rankCut q r)).symm.trans (position h))
  have t : q.symm r = ⟨a,ab⟩ := Subtype.ext p
  rw [← t,q.apply_symm_apply]

/-- Normality fixes both members of the seed. In the converse direction
fineness makes both target points available at once. -/
theorem three_types (v : Normal U univ id) (ha : Initial a) :
    U.many (Pointed a) ↔ ∃ b c, a < b ∧ b < c ∧ Initial b ∧ Initial c ∧
      U.many (fun s => HasType (s ∩ Iio b) a ∧ HasType (s ∩ Iio c) b ∧ HasType s c) := by
  haveI : Nonempty O := ⟨a⟩
  constructor
  · intro h
    obtain ⟨c,_,w⟩ := v.witness
      (P:=fun s c => ∃ f : Iio c ≃o s, ∃ b, ∃ l : a < c, ∃ k : b < c,
        (f ⟨a,l⟩).val = b ∧ (f ⟨b,k⟩).val = c) h
    let P := fun (s : Set O) (b : O) => a < b ∧ b < c ∧
      HasType (s ∩ Iio b) a ∧ HasType (s ∩ Iio c) b ∧ HasType s c
    have ww : U.many (fun s => ∃ b ∈ s, P s b) := by
      refine U.mono w ?_
      rintro s ⟨_,q,b,l,k,eq,e⟩
      have ab : a < b := by
        have hk : (q ⟨a,l⟩).val < (q ⟨b,k⟩).val := by rw [eq,e];exact k
        exact (q.lt_iff_lt).mp hk
      have hb : b ∈ s := eq ▸ (q ⟨a,l⟩).property
      have r := rankCut q (q ⟨a,l⟩)
      have r' := rankCut q (q ⟨b,k⟩)
      rw [q.symm_apply_apply,eq] at r
      rw [q.symm_apply_apply,e] at r'
      exact ⟨b,hb,ab,k,r,r',⟨q⟩⟩
    obtain ⟨b,_,u⟩ := v.witness (P:=P) ww
    have ab : a < b := U.const (U.mono u fun _ d => d.2.1)
    have bc : b < c := U.const (U.mono u fun _ d => d.2.2.1)
    have hb := initialHeight v ha ab (U.mono u fun _ d => d.2.2.2.1)
    have hc := initialHeight v hb bc (U.mono u fun _ d => d.2.2.2.2.1)
    exact ⟨b,c,ab,bc,hb,hc,U.mono u fun _ d => d.2.2.2⟩
  · rintro ⟨b,c,ab,bc,_,_,h⟩
    refine U.mono₂ h (U.both (v.fine b trivial) (v.fine c trivial)) ?_
    rintro s ⟨x,y,⟨q⟩⟩ ⟨hb,hc⟩
    exact ⟨c,hc,q,b,ab.trans bc,bc,enumerate q (ab.trans bc) hb x,enumerate q bc hc y⟩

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

/-- The exact three order-type equations of the standard measure. -/
theorem seed_iff_types {U : Ultra (Set (Points τ))}
    (v : Normal U univ id) (hk : ℵ₀ < κ) (h : κ < τ) :
    U.many (Seed κ) ↔
      ∃ μ ν : Cardinal.{u}, κ < μ ∧ μ < ν ∧ ν < τ ∧
        U.many (fun s => typeLT ↥(s ∩ below τ μ) = κ.ord ∧
          typeLT ↥(s ∩ below τ ν) = μ.ord ∧ typeLT ↥s = ν.ord) := by
  obtain ⟨a,ha⟩ := pointOfCard h
  have hm : U.many (Seed κ) ↔ U.many (Pointed a) := by
    constructor
    · intro ht
      refine U.mono ht ?_
      rintro s ⟨x,hx,q⟩
      exact samePoint (hx.trans ha.symm) ▸ q
    · exact fun ht => U.mono ht fun s q => ⟨a,ha,q⟩
  rw [hm,three_types v (initial ha hk)]
  constructor
  · rintro ⟨b,c,ab,bc,hb,hc,w⟩
    have pb := initialOrdinal hb
    have pc := initialOrdinal hc
    refine ⟨width b,width c,ord_lt_ord.mp ?_,ord_lt_ord.mp ?_,ord_lt_ord.mp ?_,?_⟩
    · rw [← ha,← pb]; exact pos_lt.mpr ab
    · rw [← pb,← pc]; exact pos_lt.mpr bc
    · rw [← pc];exact (typein_lt_type _ c).trans_eq (type_toType _)
    · rw [below_eq pb,below_eq pc]
      exact U.mono w fun _ z =>
        ⟨(position z.1).trans ha,(position z.2.1).trans pb,(position z.2.2).trans pc⟩
  · rintro ⟨m,n,km,mn,nt,w⟩
    obtain ⟨b,pb⟩ := pointOfCard (mn.trans nt)
    obtain ⟨c,pc⟩ := pointOfCard nt
    rw [below_eq pb,below_eq pc] at w
    refine ⟨b,c,pos_lt.mp ?_,pos_lt.mp ?_,initial pb (hk.trans km),
      initial pc ((hk.trans km).trans mn),?_⟩
    · rw [ha,pb];exact ord_lt_ord.mpr km
    · rw [pb,pc];exact ord_lt_ord.mpr mn
    · exact U.mono w fun _ z => ⟨typed (z.1.trans ha.symm),
        typed (z.2.1.trans pb.symm),typed (z.2.2.trans pc.symm)⟩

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

/-- The normal fine measure in the existence theorem for q(5) is exactly
the measure described by the two-step seed presentation. -/
theorem measure_iff (hk : ℵ₀ < κ) (h : κ < τ) :
    PointedMeasure κ τ ↔ ∃ μ ν U, ThreeHugeMeasure κ μ ν τ U := by
  obtain ⟨a,_⟩ := pointOfCard h
  haveI : Nonempty (Points τ) := ⟨a⟩
  let S := {s : Set (Points τ) // Seed κ s}
  constructor
  · rintro ⟨w,c,f,p⟩
    let e : S → Set (Points τ) := fun x => x.val
    have v : Normal w univ e := diagonal f p
    obtain ⟨n,d⟩ := forward (E:=id) e v c (w.pure fun _ => rfl)
    have t : (push w e).many (Seed κ) := w.pure fun x => x.property
    obtain ⟨m,l,km,ml,lt,y⟩ := (seed_iff_types n hk h).mp t
    refine ⟨m,l,push w e,hk,km,ml,lt,d,fun i => n.fine i trivial,?_,y⟩
    intro A u
    exact n.diag (fun s i => s ∈ A i) (fun i _ => u i)
  · rintro ⟨m,l,w,_,km,ml,lt,c,f,d,t⟩
    have v : Normal w univ id := by
      refine ⟨fun _ => subset_univ _,fun i _ => f i,?_⟩
      intro P z
      exact d (fun i s => P s i) fun i => z i trivial
    have onSeed := (seed_iff_types v hk h).mpr ⟨m,l,km,ml,lt,t⟩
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
#print axioms three_types
end Q5Bounds.MeasurePresentation
end
