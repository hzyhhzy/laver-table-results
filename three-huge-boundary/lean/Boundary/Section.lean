import Almost.Projection

noncomputable section
open Cardinal Set Ordinal
open scoped Classical
set_option linter.unusedSectionVars false
namespace ThreeHuge.Descent
open Standard Almost
universe u
variable {κ μ ν τ : Cardinal.{u}} {U : Ultra (Set (Points τ))}


/-- Choose a section of a family of counterexamples, then take its
contrapositive. No completeness beyond finitary ultrafilter laws is used. -/
theorem every {I A : Type u} [Nonempty A] {W : Ultra I} {P : I → A → Prop}
    (h : ∀ f : I → A, W.many fun x => P x (f x)) :
    W.many fun x => ∀ a, P x a := by
  apply W.by_contra
  intro neg
  have ex : W.many fun x => ∃ a, ¬ P x a :=
    W.mono neg fun _ hn => not_forall.mp hn
  obtain ⟨f,hf⟩ := W.exists_choice ex
  exact W.not_both (h f) hf

theorem stable {I : Type u} (W : Ultra I) (P : I → Prop) :
    W.many fun x => (P x ↔ W.many P) := by
  rcases W.ultra P with hp|hn
  · exact W.mono hp fun _ hx => iff_of_true hx hp
  · exact W.mono hn fun _ hx => iff_of_false hx (fun p => W.not_both p hn)

theorem equiv {I : Type u} (W : Ultra I) {P Q : I → Prop}
    (h : W.many (fun x => P x ↔ Q x)) : W.many P ↔ W.many Q :=
  ⟨fun a => W.mono₂ h a fun _ e p => e.mp p,fun b => W.mono₂ h b fun _ e q => e.mpr q⟩

structure Copy (x : Set (Points τ)) (e : Points ν → Points τ) (p : Points τ → Points ν) : Prop where
  strict : StrictMono e
  range : Set.range e = x
  right : ∀ i ∈ x, e (p i) = i

/-- On a set of full measure the selected part of τ has order type ν. -/
structure Collapse (κ μ ν τ : Cardinal.{u}) (U : Ultra (Set (Points τ))) where
  v : ThreeHugeMeasure κ μ ν τ U
  e : Set (Points τ) → Points ν → Points τ
  p : Set (Points τ) → Points τ → Points ν
  valid : U.many fun x => Copy x (e x) (p x)

namespace Copy
variable {x : Set (Points τ)} {e : Points ν → Points τ} {p : Points τ → Points ν}

theorem mem (a : Copy x e p) (i) : e i ∈ x := by
  rw [← a.range]
  exact mem_range_self _

theorem left (a : Copy x e p) (i) : p (e i) = i :=
  a.strict.injective (a.right _ (a.mem i))

theorem image (a : Copy x e p) (i) (hi : i ∈ x) :
    e '' Iio (p i) = x ∩ Iio i := by
  ext z
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact ⟨a.mem _, (a.strict hj).trans_eq (a.right _ hi)⟩
  · rintro ⟨hz,hz'⟩
    exact ⟨p z,a.strict.lt_iff_lt.mp (by rwa [a.right _ hz,a.right _ hi]),a.right _ hz⟩

theorem type (a : Copy x e p) (i) (hi : i ∈ x) :
    pos (p i) = typeLT ↥(x ∩ Iio i) := by rw [← a.image i hi,image_type e a.strict]; rfl
end Copy

theorem nonempty_points {k : Cardinal.{u}} (h : ℵ₀ < k) : Nonempty (Points k) := by
  obtain ⟨a,ha⟩ := typein_surj ((· < ·) : Points k → Points k → Prop)
      ((ord_lt_ord.mpr h).trans_eq (type_toType _).symm)
  exact ⟨a⟩

theorem exists_collapse (v : ThreeHugeMeasure κ μ ν τ U) :
    Nonempty (Collapse κ μ ν τ U) := by
  haveI := nonempty_points ((v.uncountable.trans v.one).trans v.two)
  haveI := nonempty_points (((v.uncountable.trans v.one).trans v.two).trans v.three)
  have h : U.many fun x => ∃ e p, Copy (ν:=ν) x e p := by
    refine U.mono v.types fun x hx => ?_
    have w : typeLT (Points ν) = typeLT ↥x := (type_toType _).trans hx.2.2.symm
    obtain ⟨r⟩ := type_eq.mp w
    let a := OrderIso.ofRelIsoLT r
    let e : Points ν → Points τ := fun i => (a i).val
    have s : StrictMono e := fun _ _ l => a.strictMono l
    have t : range e = x := by
      ext z
      constructor
      · rintro ⟨i,rfl⟩
        exact (a i).property
      · intro hz
        obtain ⟨i,b⟩ := a.surjective ⟨z,hz⟩
        exact ⟨i,congrArg Subtype.val b⟩
    refine ⟨e,Function.invFun e,s,t,?_⟩
    intro i hi
    rw [← t] at hi
    exact Function.invFun_eq hi
  obtain ⟨e,he⟩ := U.exists_choice h
  obtain ⟨p,hp⟩ := U.exists_choice he
  exact ⟨⟨v,e,p,hp⟩⟩

namespace Collapse
variable (C : Collapse κ μ ν τ U)
include C
theorem line : Nonempty (Points ν) :=
  nonempty_points ((C.v.uncountable.trans C.v.one).trans C.v.two)
theorem normal : Normal U univ id :=
  ⟨fun _ => subset_univ _,fun i _ => C.v.fine i,
   fun P h => C.v.normal (fun i => {x | P x i}) (fun i => h i (mem_univ _))⟩

theorem ordered {i d : Points τ} (lt : i < d) :
    U.many fun x => C.p x i < C.p x d := by
  refine U.mono₃ C.valid (C.v.fine i) (C.v.fine d) fun x ok hi hd => ?_
  exact ok.strict.lt_iff_lt.mp (by rwa [ok.right _ hi,ok.right _ hd])

theorem repr (f : Set (Points τ) → Points ν) :
    ∃ i, U.many fun x => f x = C.p x i := by
  obtain ⟨i,_,q⟩ := C.normal.fixed (f:=fun x => C.e x (f x))
    (U.mono C.valid fun x h => h.mem (f x))
  exact ⟨i,U.mono₂ C.valid q fun x h y => (h.left (f x)).symm.trans (congrArg (C.p x) y)⟩

theorem allPos {P : Set (Points τ) → Points ν → Prop}
    (h : ∀ i, U.many fun x => P x (C.p x i)) :
    U.many fun x => ∀ a, P x a := by
  haveI := C.line
  apply every
  intro f
  obtain ⟨i,v⟩ := C.repr f
  exact U.mono₂ (h i) v fun _ a b => b.symm ▸ a

theorem under {P : Set (Points τ) → Points ν → Prop} (d : Points τ)
    (h : ∀ i, i < d → U.many fun x => P x (C.p x i)) :
    U.many fun x => ∀ a, a < C.p x d → P x a := by
  apply C.allPos
  intro i
  by_cases b : i < d
  · exact U.mono (h i b) fun _ f _ => f
  refine U.mono₃ C.valid (C.v.fine i) (C.v.fine d) fun x ok hi hd lt => ?_
  exact False.elim (b (by simpa only [ok.right _ hi,ok.right _ hd] using ok.strict lt))

/-- Inverse image along the increasing enumeration of the seed. -/
def tr (x a : Set (Points τ)) : Set (Points ν) := C.e x ⁻¹' a

theorem tr_mem (i : Points τ) (a : Set (Points τ)) :
    U.many fun x => C.p x i ∈ C.tr x a ↔ i ∈ a :=
  U.mono₂ C.valid (C.v.fine i) fun x ok hi => by
    change C.e x (C.p x i) ∈ a ↔ _
    rw [ok.right _ hi]

theorem tr_cut (a : Set (Points τ)) (d : Points τ) :
    U.many fun x => C.tr x (a ∩ Iio d) = C.tr x a ∩ Iio (C.p x d) := by
  refine U.mono₂ C.valid (C.v.fine d) fun x ok hd => ?_
  ext y
  change _ ∧ C.e x y < d ↔ _ ∧ y < C.p x d
  exact and_congr_right fun _ => by
    rw [← ok.strict.lt_iff_lt,ok.right _ hd]

end Collapse
end ThreeHuge.Descent
