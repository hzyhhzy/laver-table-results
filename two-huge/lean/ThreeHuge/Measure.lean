import ThreeHuge.Bound

noncomputable section
open Cardinal
open scoped Classical
set_option linter.unusedSectionVars false
namespace ThreeHuge
universe u
open Set

/-- A proper ultrafilter, written on predicates to expose exactly which
intersections, constants and diagonal choices are being used. -/
structure Ultra (ι : Type u) where
  many : (ι → Prop) → Prop
  top : many (fun _ => True)
  no : ¬ many (fun _ => False)
  mono : ∀ {p q}, many p → (∀ x, p x → q x) → many q
  both : ∀ {p q}, many p → many q → many (fun x => p x ∧ q x)
  ultra : ∀ p, many p ∨ many (fun x => ¬ p x)

variable {ι α β : Type u}

namespace Ultra
variable (U : Ultra ι) {p q r s : ι → Prop}

theorem pure (h : ∀ i, p i) : U.many p := U.mono U.top fun i _ => h i
theorem exists_mem (hp : U.many p) : ∃ x, p x := by
  by_contra h
  exact U.no (U.mono hp fun i hi => h ⟨i,hi⟩)

theorem together (hp : U.many p) (hq : U.many q) : ∃ i, p i ∧ q i :=
  U.exists_mem (U.both hp hq)

theorem const {P : Prop} (h : U.many fun _ => P) : P := (U.exists_mem h).choose_spec

theorem mono₂ (hp : U.many p) (hq : U.many q) (f : ∀ x, p x → q x → r x) :
    U.many r := U.mono (U.both hp hq) fun i h => f i h.1 h.2

theorem mono₃ (hp : U.many p) (hq : U.many q) (hr : U.many r)
    (f : ∀ x, p x → q x → r x → s x) :
    U.many s := U.mono (U.both (U.both hp hq) hr) fun i h => f i h.1.1 h.1.2 h.2

theorem by_contra (h : U.many (fun i => ¬p i) → False) : U.many p :=
  (U.ultra p).resolve_right h

theorem not_both (hp : U.many p) (hn : U.many (fun i => ¬p i)) : False :=
  U.no (U.mono₂ hp hn fun _ e n => n e)

theorem exists_choice [Nonempty α] {P : ι → α → Prop}
    (h : U.many fun i => ∃ a, P i a) : ∃ f : ι → α, U.many fun i => P i (f i) := by
  refine ⟨fun i => Classical.epsilon (P i),?_⟩
  exact U.mono h fun _ hw => Classical.epsilon_spec hw

theorem eq_const {f : ι → α} {a b : α}
    (ha : U.many fun x => f x = a) (hb : U.many fun x => f x = b) : a = b := by
  obtain ⟨_,hi,hj⟩ := U.together ha hb
  exact hi.symm.trans hj
end Ultra

/-- Fineness and diagonal intersection on a family of selected domains.
Both ordinal positions and coded trees will use this same interface. -/
structure Normal (U : Ultra ι) (A : Set α) (D : ι → Set α) : Prop where
  sub : ∀ x, D x ⊆ A
  fine : ∀ a ∈ A, U.many fun x => a ∈ D x
  diag : ∀ P : ι → α → Prop, (∀ a ∈ A, U.many fun x => P x a) →
    U.many fun x => ∀ a ∈ D x, P x a

namespace Normal
variable {U : Ultra ι} {A : Set α} {B : Set β} {D : ι → Set α} {F : ι → Set β}

theorem fixed (v : Normal U A D) {f : ι → α} (hf : U.many fun x => f x ∈ D x) :
    ∃ a ∈ A, U.many fun x => f x = a := by
  by_contra h
  have ht : ∀ a ∈ A, U.many fun x => f x ≠ a :=
    fun a ha => (U.ultra _).resolve_left (fun e => h ⟨a,ha,e⟩)
  obtain ⟨x,hx,hz⟩ := U.together hf (v.diag (fun x a => f x ≠ a) ht)
  exact hz _ hx rfl

theorem witness (v : Normal U A D) [Nonempty α] {P : ι → α → Prop}
    (h : U.many fun x => ∃ a ∈ D x, P x a) :
    ∃ a ∈ A, U.many fun x => a ∈ D x ∧ P x a := by
  obtain ⟨f,hf⟩ := U.exists_choice h
  obtain ⟨a,ha,he⟩ := v.fixed (f:=f) (U.mono hf (fun _ e => e.1))
  exact ⟨a,ha,U.mono₂ hf he fun _ h' eq => eq ▸ h'⟩

theorem diag₂ (v : Normal U A D) (w : Normal U B F) {P : ι → α → β → Prop}
    (h : ∀ a ∈ A, ∀ b ∈ B, U.many fun x => P x a b) :
    U.many fun x => ∀ a ∈ D x, ∀ b ∈ F x, P x a b :=
  v.diag (fun x a => ∀ b ∈ F x, P x a b) fun a ha =>
    w.diag (fun x b => P x a b) (h a ha)

theorem iff_all (v : Normal U A D) {P : ι → α → Prop} :
    (U.many fun x => ∀ a ∈ D x, P x a) ↔ (∀ a ∈ A, U.many fun x => P x a) :=
  ⟨fun h a ha => U.mono₂ h (v.fine a ha) fun _ hc he => hc a he,v.diag P⟩

theorem restrict (v : Normal U A D) (s : Set α) :
    Normal U (A ∩ s) (fun x => D x ∩ s) := by
  refine ⟨fun x _ h => ⟨v.sub x h.1,h.2⟩,fun a ha =>
    U.mono (v.fine a ha.1) (fun _ he => ⟨he,ha.2⟩),?_⟩
  intro P h
  have e : U.many fun x => ∀ a ∈ D x, a ∈ s → P x a := by
    refine v.diag _ fun a ha => ?_
    by_cases he : a ∈ s
    · exact U.mono (h a ⟨ha,he⟩) fun _ hw _ => hw
    exact U.pure fun _ hf => (he hf).elim
  exact U.mono e fun _ he a ha => he a ha.1 ha.2

/-- Even a function allowed to vary with the selected domain is represented,
simultaneously on the whole selected domain, by one external function. -/
theorem functions (v : Normal U A D) (w : Normal U B F) [Nonempty β]
    (g : ι → α → β) (hg : U.many fun x => ∀ a ∈ D x, g x a ∈ F x) :
    ∃ G : α → β, U.many fun x => ∀ a ∈ D x, g x a = G a := by
  have ex : ∀ a, ∃ b, a ∈ A → U.many fun x => g x a = b := by
    intro a
    by_cases ha : a ∈ A
    · obtain ⟨b,_,h⟩ := w.fixed (f:=fun x => g x a) (v.iff_all.mp hg a ha)
      exact ⟨b,fun _ => h⟩
    exact ⟨Classical.arbitrary β, fun h => (ha h).elim⟩
  choose G hG using ex
  exact ⟨G,v.diag _ hG⟩

end Normal
end ThreeHuge
