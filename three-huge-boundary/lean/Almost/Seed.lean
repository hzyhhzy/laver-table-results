import ThreeHuge.Measure

noncomputable section
open Cardinal Set
open scoped Classical
set_option linter.unusedSectionVars false
namespace ThreeHuge.Almost
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]

/-! A bounded support means that x is only inspected below some ordinal < s.
All statements about the ultrafilter use its projections, never an assumption
of completeness or normality of the entire ultrafilter on the long line. -/

universe v w v'
def Based (s : O) {α : Type v} (f : Set O → α) : Prop :=
  ∃ d, d < s ∧ ∀ x : Set O, f (x ∩ Iio d) = f x

namespace Based
variable {s : O} {α : Type v} {β : Type w} {γ : Type v'}
  {f : Set O → α} {g : Set O → β}

theorem const (p : ⊥ < s) (a : α) : Based s (fun _ => a) :=
  ⟨⊥,p,fun _ => rfl⟩

theorem section_at {d : O} (h : d < s) : Based s (fun x : Set O => x ∩ Iio d) := by
  exact ⟨d,h,fun _ => by simp only [inter_assoc,inter_self]⟩

theorem comp (h : Based s f) (p : α → β) : Based s (fun x => p (f x)) := by
  obtain ⟨d,hd,a⟩ := h
  exact ⟨d,hd,fun x => congrArg p (a x)⟩

theorem widen {d z : O} (h : ∀ x : Set O, f (x ∩ Iio d) = f x)
    (e : d ≤ z) (x : Set O) : f (x ∩ Iio z) = f x := by
  rw [← h (x ∩ Iio z), inter_assoc,inter_eq_self_of_subset_right (Iio_subset_Iio e)]
  exact h x

theorem combine (h : Based s f) (k : Based s g) (p : α → β → γ) :
    Based s (fun x => p (f x) (g x)) := by
  obtain ⟨d,hd,a⟩ := h
  obtain ⟨e,he,b⟩ := k
  exact ⟨max d e,max_lt hd he,fun x =>
    congrArg₂ p (widen a (le_max_left _ _) x) (widen b (le_max_right _ _) x)⟩

theorem family {ι : Type u} (h : Large s) (hi : #ι < width s)
    {p : Set O → ι → α} (hp : ∀ i, Based s (fun x => p x i)) : Based s p := by
  unfold Based at hp
  choose d hd a using hp
  obtain ⟨e,he,m⟩ := h.bound hi d hd
  exact ⟨e,he,fun x => funext (fun i =>
    widen (f:=fun x => p x i) (a i) (m i).le x)⟩
end Based

/-- A single ultrafilter packages a coherent tower of its projections.
The last two fields concern bounded families only. -/
structure Seed (O : Type u) [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O] where
  s : O
  big : Large s
  pos : ⊥ < s
  U : Ultra (Set O)
  fine : ∀ i, i < s → U.many (fun x => i ∈ x)
  count : ∀ P : Set O → ℕ → Prop, Based s P → (∀ n, U.many (fun x => P x n)) →
      U.many (fun x => ∀ n, P x n)
  diag : ∀ d, d < s → ∀ P : Set O → O → Prop, Based s P →
    (∀ i, i < d → U.many (fun x => P x i)) →
      U.many (fun x => ∀ i, i < d → i ∈ x → P x i)

namespace Seed
variable (V : Seed O) {α β : Type u}

abbrev many (V : Seed O) := V.U.many

theorem fixed {f : Set O → O} (hf : Based V.s f) {d : O} (hd : d < V.s)
    (h : V.many (fun x => f x ∈ x ∩ Iio d)) :
    ∃ i, i < d ∧ V.many (fun x => f x = i) := by
  by_contra e
  have q := V.diag d hd (fun x i => f x ≠ i) (hf.comp fun a i => a ≠ i)
    (fun i hi => (V.U.ultra _).resolve_left (fun u => e ⟨i,hi,u⟩))
  obtain ⟨x,hx,hq⟩ := V.U.together h q
  exact hq _ hx.2 hx.1 rfl

def reps (V : Seed O) (α : Type u) := {f : Set O → α // Based V.s f}

def rel (V : Seed O) (α : Type u) : Setoid (V.reps α) where
  r f g := V.many (fun x => f.val x = g.val x)
  iseqv := ⟨fun _ => V.U.pure fun _ => rfl,fun h => V.U.mono h fun _ e => e.symm,
    fun h k => V.U.mono₂ h k fun _ e q => e.trans q⟩

def Obj (V : Seed O) (α : Type u) := Quotient (V.rel α)
abbrev Ord (V : Seed O) := V.Obj O
abbrev Raw (V : Seed O) := V.Obj (Tree O)

def roll (f : Set O → α) (hf : Based V.s f) : V.Obj α :=
  Quotient.mk (V.rel α) ⟨f,hf⟩

def j (a : α) : V.Obj α := V.roll _ (Based.const V.pos a)

instance [Inhabited α] : Inhabited (V.Obj α) := ⟨V.j default⟩

namespace Obj
variable {V} (a : V.Obj α)
def rep : V.reps α := Quotient.out (s:=V.rel α) a
def atx (x : Set O) : α := a.rep.val x
theorem based : Based V.s a.atx := a.rep.property

theorem back : V.roll _ a.based = a := Quotient.out_eq a

variable {a} {b : V.Obj α}
theorem ext (h : V.many (fun x => a.atx x = b.atx x)) : a = b :=
  a.back.symm.trans ((Quotient.sound (s:=V.rel α) (a:=a.rep) (b:=b.rep) h).trans b.back)

theorem eq_iff : a = b ↔ V.many (fun x => a.atx x = b.atx x) :=
  ⟨fun e => e ▸ V.U.pure (fun _ => rfl),ext⟩

theorem ne_iff : a ≠ b ↔ V.many (fun x => a.atx x ≠ b.atx x) :=
  ⟨fun h => (V.U.ultra _).resolve_left (fun e => h (ext e)),
    fun h e => V.U.not_both (eq_iff.mp e) h⟩
end Obj

theorem mk_spec (f : Set O → α) (hf : Based V.s f) :
    V.many (fun x => (V.roll f hf).atx x = f x) :=
  Quotient.exact (s:=V.rel α) (a:=(V.roll f hf).rep) (b:=⟨f,hf⟩) (V.roll f hf).back

theorem j_spec (a : α) : V.many (fun x => (V.j a).atx x = a) :=
  V.mk_spec _ (Based.const V.pos a)

theorem j_inj : Function.Injective (V.j (α:=α)) := by
  intro a b h
  exact V.U.const (V.U.mono₃ (V.j_spec a) (Obj.eq_iff.mp h) (V.j_spec b)
    fun _ u v w => u.symm.trans (v.trans w))

/-- Realizing a witness depends only on the predicate, so it has the same support. -/
theorem witness [Nonempty α] {P : Set O → α → Prop} (hp : Based V.s P)
    (e : V.many fun x => ∃ i, P x i) :
    ∃ a : V.Obj α, V.many fun x => P x (a.atx x) := by
  let f := fun x => Classical.epsilon (P x)
  have h : Based V.s f := hp.comp (fun p => Classical.epsilon p)
  exact ⟨V.roll f h,V.U.mono₂ (V.mk_spec f h) e fun _ h q => h.symm ▸ Classical.epsilon_spec q⟩

theorem all [Nonempty α] {P : Set O → α → Prop} (hp : Based V.s P)
    (h : ∀ a : V.Obj α, V.many fun x => P x (a.atx x)) :
    V.many fun x => ∀ i, P x i := by
  apply V.U.by_contra
  intro hn
  obtain ⟨a,ha⟩ := V.witness (P:=fun x i => ¬ P x i)
    (hp.comp fun p i => ¬ p i) (V.U.mono hn fun _ t => not_forall.mp t)
  exact V.U.not_both (h a) ha

end Seed
end ThreeHuge.Almost
