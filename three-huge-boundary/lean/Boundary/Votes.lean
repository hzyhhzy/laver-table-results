import Boundary.Section

noncomputable section
open Cardinal Set Ordinal
open scoped Classical
set_option linter.unusedSectionVars false
namespace ThreeHuge.Descent
open Standard Almost
universe u
variable {κ μ ν τ : Cardinal.{u}} {U : Ultra (Set (Points τ))}

namespace Collapse
variable (C : Collapse κ μ ν τ U)

/-
Each measure in the tower is small enough to code below τ. The tower
itself need not fit below τ. For each coordinate we let the seed vote
on tests and prove the exact truth rule under the outer ultrafilter.
-/

variable {A : Type u}

include C in
theorem sample (f : A ↪ Points τ) (p : Set (Points τ) → A → Prop)
    (h : ∀ a, U.many fun x => p x a) :
    U.many fun x => ∀ a, f a ∈ x → p x a := by
  have r := C.normal.diag (fun x i => ∀ a, f a = i → p x a) (by
    intro i _
    by_cases w : ∃ a, f a = i
    · obtain ⟨b,rfl⟩ := w
      exact U.mono (h b) fun x hx a ha => f.injective ha ▸ hx
    · exact U.pure fun x a ha => (w ⟨a,ha⟩).elim)
  exact U.mono r fun x hx a ha => hx (f a) ha a rfl

include C in
theorem codes (d : Points τ) :
    #(Set (Iio d)) < #(Points τ) ∧ #(Set (Set (Iio d))) < #(Points τ) := by
  have s := inaccessible_of_measure C.v
  have h : width d < τ := by
    rw [← card_pos,← lt_ord]
    exact (typein_lt_type _ d).trans_eq (type_toType _)
  have a : #(Set (Iio d)) < τ := by
    rw [mk_set]
    exact s.isStrongPrelimit h
  have w : (typeLT (Points τ)).card = τ := by rw [type_toType,card_ord]
  rw [show #(Points τ) = τ from w]
  refine ⟨a,?_⟩
  rw [mk_set]
  exact s.isStrongPrelimit a

def inputs (d : Points τ) : Set (Iio d) ↪ Points τ :=
  Classical.choice (C.codes d).1.le

def tests (d : Points τ) : Set (Set (Iio d)) ↪ Points τ :=
  Classical.choice (C.codes d).2.le

def up (d : Points τ) (z : Set (Iio d)) : Set (Points τ) := Subtype.val '' z

def down (d : Points τ) (y : Set (Points τ)) : Set (Iio d) := Subtype.val ⁻¹' y

theorem round_trip (d : Points τ) (y : Set (Points τ)) :
    up d (down d y) = y ∩ Iio d := by
  ext z
  constructor
  · rintro ⟨i,h,rfl⟩
    exact ⟨h,i.property⟩
  · exact fun h => ⟨⟨z,h.2⟩,h.1,rfl⟩

/-- On an individual seed x we only consult the tests and inputs coded in x.
The universal quantifier on all subsets of a collapsed level is proved below. -/
def vote (x : Set (Points τ)) (d : Points τ) (P : Set (Points ν) → Prop) : Prop :=
  ∃ b : Set (Set (Iio d)), C.tests d b ∈ x ∧ (U.many fun y => down d y ∈ b) ∧
      ∀ z, C.inputs d z ∈ x → (P (C.tr x (up d z)) ↔ z ∈ b)

def rule (x : Set (Points τ)) (d : Points ν) := C.vote x (C.e x d)

/-- Pullback of the two iterated ultrafilters along the intersection map.
The order of the two quantifiers matters. -/
def twice (d : Points τ) (P : Set (Points τ) → Set (Points ν) → Prop) :=
  U.many fun y => U.many fun x => P x (C.tr x (y ∩ Iio d))

theorem vote_iff (d : Points τ) (P : Set (Points τ) → Set (Points ν) → Prop) :
    (U.many fun x => C.vote x d (P x)) ↔ C.twice d P := by
  constructor
  · intro h
    obtain ⟨g,hg⟩ := U.exists_choice h
    obtain ⟨i,_,hi⟩ := C.normal.fixed (f:=fun x => C.tests d (g x))
      (U.mono hg fun _ w => w.1)
    obtain ⟨x,r,q⟩ := U.together hg hi
    refine U.mono r.2.1 fun y hy => ?_
    refine U.mono₃ hg hi (C.v.fine (C.inputs d (down d y))) fun z a b c => ?_
    have e := (C.tests d).injective (b.trans q.symm)
    have hw := (a.2.2 _ c).mpr (show down d y ∈ g z from e.symm ▸ hy)
    rwa [round_trip] at hw
  · intro h
    let b : Set (Set (Iio d)) := {z | U.many fun x => P x (C.tr x (up d z))}
    have a : U.many fun y => down d y ∈ b := by
      refine U.mono h fun y hy => ?_
      change U.many fun x => P x (C.tr x (up d (down d y)))
      rwa [round_trip]
    have c := C.sample (C.inputs d) (fun x z => P x (C.tr x (up d z)) ↔ z ∈ b)
      (fun _ => stable U _)
    exact U.mono₂ c (C.v.fine (C.tests d b)) fun _ e t => ⟨b,t,a,e⟩

theorem rule_iff (d : Points τ) (P : Set (Points τ) → Set (Points ν) → Prop) :
    (U.many fun x => C.rule x (C.p x d) (P x)) ↔ C.twice d P := by
  rw [← C.vote_iff d P]
  exact equiv U (U.mono₂ C.valid (C.v.fine d) fun x h i => by rw [rule,h.right _ i])

def Proper {B : Type u} (p : (B → Prop) → Prop) : Prop :=
  p (fun _ => True) ∧ ¬ p (fun _ => False) ∧
  (∀ f g : B → Prop, p f → (∀ y, f y → g y) → p g) ∧
  (∀ f g : B → Prop, p f → p g → p (fun y => f y ∧ g y)) ∧
  ∀ f : B → Prop, p f ∨ p (fun y => ¬ f y)

theorem proper (d : Points τ) :
    U.many fun x => Proper (C.rule x (C.p x d)) := by
  let p := fun x => C.rule x (C.p x d)
  have t : U.many fun x => p x (fun _ => True) :=
    (C.rule_iff d _).mpr (U.pure fun _ => U.top)
  have n : U.many fun x => ¬ p x (fun _ => False) := by
    apply (U.ultra _).resolve_left
    intro h
    exact U.no (U.const ((C.rule_iff d (fun _ _ => False)).mp h))
  have m : U.many fun x => ∀ f g : Set (Points ν) → Prop, p x f → (∀ y, f y → g y) → p x g := by
    apply every
    intro f
    apply every
    intro g
    apply U.by_contra
    intro w
    have a := (C.rule_iff d f).mp (U.mono w fun _ z => (Classical.not_imp.mp z).1)
    have b := U.mono w fun _ z => (Classical.not_imp.mp (Classical.not_imp.mp z).2).1
    apply U.not_both ((C.rule_iff d g).mpr ?_) (U.mono w fun _ z => (Classical.not_imp.mp (Classical.not_imp.mp z).2).2)
    exact U.mono a fun y hy => U.mono₂ hy b fun x h k => k _ h
  have i : U.many fun x => ∀ f g : Set (Points ν) → Prop,
      p x f → p x g → p x (fun y => f y ∧ g y) := by
    apply every
    intro f
    apply every
    intro g
    apply U.by_contra
    intro w
    have a := (C.rule_iff d f).mp (U.mono w fun _ z => (Classical.not_imp.mp z).1)
    have b := (C.rule_iff d g).mp (U.mono w fun _ z => (Classical.not_imp.mp (Classical.not_imp.mp z).2).1)
    have h := (C.rule_iff d (fun x y => f x y ∧ g x y)).mpr
      (U.mono₂ a b fun _ s t => U.both s t)
    exact U.not_both h (U.mono w fun _ z => (Classical.not_imp.mp (Classical.not_imp.mp z).2).2)
  have r : U.many fun x => ∀ f : Set (Points ν) → Prop, p x f ∨ p x (fun y => ¬ f y) := by
    apply every
    intro f
    rcases U.ultra (fun y => U.many fun x => f x (C.tr x (y ∩ Iio d))) with a|b
    · exact U.mono ((C.rule_iff d f).mpr a) fun _ h => Or.inl h
    · have h := (C.rule_iff d (fun x y => ¬ f x y)).mpr
        (U.mono b fun y hy => (U.ultra _).resolve_left hy)
      exact U.mono h fun _ q => Or.inr q
  exact U.both t (U.both n (U.both m (U.both i r)))

def filterAt (x : Set (Points τ)) (d : Points ν) : Ultra (Set (Points ν)) :=
  if e : Proper (C.rule x d) then
    ⟨C.rule x d,e.1,e.2.1,fun {_ _} => e.2.2.1 _ _,fun {_ _} => e.2.2.2.1 _ _,e.2.2.2.2⟩
  else
    ⟨fun f => f ∅,trivial,id,fun a b => b _ a,fun a b => ⟨a,b⟩,fun _ => Classical.em _⟩

theorem eval (d : Points τ) (P : Set (Points τ) → Set (Points ν) → Prop) :
    (U.many fun x => (C.filterAt x (C.p x d)).many (P x)) ↔ C.twice d P := by
  rw [← C.rule_iff d P]
  exact equiv U (U.mono (C.proper d) fun _ h => by rw [filterAt,dif_pos h])

end Collapse
end ThreeHuge.Descent
