import Std

/-! A finite-character maximality principle in the Lean metatheory.
The proof grows a chain by a possibly non-monotone inflationary operation.
No ordering or enumeration of all semantic tests is assumed. -/
namespace YarnI3.Maximal
noncomputable section
variable {X : Type}

def Sub (a b : X → Prop) := ∀ x, a x → b x
def Union (C : (X → Prop) → Prop) := fun x => ∃ t, C t ∧ t x
def Chain (C : (X → Prop) → Prop) := ∀ a b, C a → C b → Sub a b ∨ Sub b a

theorem Sub.refl (a : X → Prop) : Sub a a := fun _ p => p
theorem Sub.trans {a b c : X → Prop} (p : Sub a b) (q : Sub b c) : Sub a c :=
  fun _ h => q _ (p _ h)

theorem Sub.eq {a b : X → Prop} (p : Sub a b) (q : Sub b a) : a = b :=
  funext fun x => propext ⟨p x,q x⟩

variable (f : (X → Prop) → (X → Prop))

inductive Reach : (X → Prop) → Prop where
  | next {x} (h : Reach x) : Reach (f x)
  | join (C : (X → Prop) → Prop) (h : ∀ x, C x → Reach x) : Reach (Union C)

def Closed (x : X → Prop) := ∀ y, Reach f y → Sub y x → ¬ Sub x y → Sub (f y) x

variable {f} (inc : ∀ y, Sub y (f y))
  {x y : X → Prop}

include inc

theorem split (a : Closed f x) (b : Reach f y) : Sub y x ∨ Sub (f x) y := by
  induction b with
  | @next y b ih =>
    rcases ih with t|t
    · by_cases u : Sub x y
      · have k := t.eq u
        subst y
        exact .inr (Sub.refl _)
      exact .inl (a _ b t u)
    exact .inr (t.trans (inc _))
  | join C h ih =>
    by_cases m : ∃ z, C z ∧ Sub (f x) z
    · obtain ⟨z,g,t⟩ := m
      exact .inr fun i p => ⟨_,g,t _ p⟩
    left
    rintro i ⟨z,g,p⟩
    exact ((ih z g).resolve_right fun t => m ⟨z,g,t⟩) i p

theorem all_closed (b : Reach f x) : Closed f x := by
  induction b with
  | @next x b ih =>
    intro y a _ n
    have t := (split inc ih a).resolve_right n
    by_cases u : Sub x y
    · have eq := t.eq u
      subst y
      exact Sub.refl _
    exact (ih _ a t u).trans (inc x)
  | join C h ih =>
    intro y a _ n
    have m : ∃ z, C z ∧ ¬ Sub z y := by
      apply Classical.byContradiction
      intro bad
      apply n
      rintro i ⟨z,g,p⟩
      have u : Sub z y := Classical.byContradiction fun t => bad ⟨z,g,t⟩
      exact u i p
    obtain ⟨z,g,u⟩ := m
    have t := (split inc (ih z g) a).resolve_right fun b => u ((inc _).trans b)
    exact fun i w => ⟨z,g,ih z g _ a t u i w⟩

theorem chain : Chain (Reach f) :=
  fun _ _ t u => (split inc (all_closed inc u) t).imp_right ((inc _).trans ·)

omit inc in
theorem maximal (P : (X → Prop) → Prop)
    (closed : ∀ C, Chain C → (∀ x, C x → P x) → P (Union C)) :
    ∃ x, P x ∧ ∀ y, Sub x y → P y → Sub y x := by
  classical
  let More (x : X → Prop) := ∃ y, Sub x y ∧ P y ∧ ¬ Sub y x
  let f (x) := if h : More x then Classical.choose h else x
  have inc (x) : Sub x (f x) := by
    unfold f
    split
    · exact (Classical.choose_spec ‹More x›).1
    exact Sub.refl _
  have prior (x) (h : Reach f x) : P x := by
    induction h with
    | @next x _ ih =>
      unfold f
      split
      · exact (Classical.choose_spec ‹More x›).2.1
      exact ih
    | join C h ih =>
      exact closed C (fun a b u v => chain inc _ _ (h _ u) (h _ v)) ih
  let last := Union (Reach f)
  have q : Reach f last := .join _ (fun _ g => g)
  have bound : Sub (f last) last := fun i p => ⟨f last,.next q,p⟩
  refine ⟨last,prior last q,?_⟩
  intro y l p
  apply Classical.byContradiction
  intro n
  have m : More last := ⟨y,l,p,n⟩
  apply (Classical.choose_spec m).2.2
  simpa only [f,dite_eq_left m] using bound

end
end YarnI3.Maximal
