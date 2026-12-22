import Almost.Order

noncomputable section
open Cardinal Set
open scoped Classical
set_option linter.unusedSectionVars false
namespace ThreeHuge.Almost.Seed
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]

variable {V : Seed O} {α β γ : Type u}

/-- The representatives of a value agree with the displayed term. -/
def Val (a : V.Obj α) (f : Set O → α) : Prop := V.many (fun x => a.atx x = f x)
def Sat (V : Seed O) (p : Prop) (q : Set O → Prop) : Prop := p ↔ V.many q

namespace Val
variable {a b : V.Obj α} {f g : Set O → α}

theorem var (a : V.Obj α) : Val a a.atx := V.U.pure (fun _ => rfl)
theorem const (V : Seed O) (i : α) : Val (V.j i) (fun _ => i) := V.j_spec i

theorem map (u : α → β) (h : Val a f) :
    Val (Obj.map u a) (fun x => u (f x)) :=
  V.U.mono₂ (Obj.map_spec u a) h (fun _ i j => i.trans (congrArg u j))

theorem zip (u : α → β → γ) {b : V.Obj β} {g : Set O → β} (h : Val a f) (k : Val b g) :
    Val (Obj.zip u a b) (fun x => u (f x) (g x)) :=
  V.U.mono₃ (Obj.zip_spec u a b) h k (fun _ i j l => i.trans (congrArg₂ u j l))

theorem app {p : V.Obj (α → β)} {q : Set O → α → β} (h : Val p q) (k : Val a f) :
    Val (p.app a) (fun x => q x (f x)) := zip (fun (u : α → β) y => u y) h k

theorem atom (P : α → Prop) (h : Val a f) :
    Sat V (V.many fun x => P (a.atx x)) (fun x => P (f x)) :=
  ⟨fun z => V.U.mono₂ h z fun _ e p => e ▸ p,
    fun z => V.U.mono₂ h z fun _ e p => e.symm ▸ p⟩

theorem rel (R : α → β → Prop) {b : V.Obj β} {g : Set O → β} (h : Val a f) (k : Val b g) :
    Sat V (V.many fun x => R (a.atx x) (b.atx x)) (fun x => R (f x) (g x)) := by
  constructor
  · exact fun z => V.U.mono₃ h k z fun _ e d p => e ▸ d ▸ p
  · exact fun z => V.U.mono₃ h k z fun _ e d p => e.symm ▸ d.symm ▸ p

theorem eq (h : Val a f) (k : Val b g) : Sat V (a = b) (fun x => f x = g x) :=
  Obj.eq_iff.trans (rel Eq h k)

theorem le [LinearOrder α] (h : Val a f) (k : Val b g) : Sat V (a ≤ b) (fun x => f x ≤ g x) :=
  rel (· ≤ ·) h k
theorem lt [LinearOrder α] (h : Val a f) (k : Val b g) : Sat V (a < b) (fun x => f x < g x) :=
  rel (· < ·) h k
end Val

namespace Sat
variable {p q : Prop} {f g : Set O → Prop}

theorem iff (a : Sat V p f) : p ↔ V.many f := a
theorem use (a : Sat V p f) : p → V.many f := a.iff.mp
theorem read (a : Sat V p f) : V.many f → p := a.iff.mpr

theorem neg (a : Sat V p f) : Sat V (¬p) (fun x => ¬f x) :=
  ⟨fun h => (V.U.ultra _).resolve_left (fun i => h (a.read i)),
   fun u h => V.U.not_both (a.use h) u⟩

theorem and (a : Sat V p f) (b : Sat V q g) : Sat V (p ∧ q) (fun x => f x ∧ g x) :=
  ⟨fun h => V.U.both (a.use h.1) (b.use h.2),
   fun h => ⟨a.read (V.U.mono h (fun _ z => z.1)),b.read (V.U.mono h fun _ z => z.2)⟩⟩

theorem imp (a : Sat V p f) (b : Sat V q g) : Sat V (p → q) (fun x => f x → g x) := by
  constructor
  · intro h
    by_cases u : p
    · exact V.U.mono (b.use (h u)) (fun _ z _ => z)
    · exact V.U.mono (a.neg.use u) (fun _ z l => (z l).elim)
  · exact fun h u => b.read (V.U.mono₂ h (a.use u) fun _ i j => i j)

theorem bi (a : Sat V p f) (b : Sat V q g) : Sat V (p ↔ q) (fun x => f x ↔ g x) := by
  constructor
  · intro e
    exact V.U.mono₂ ((a.imp b).use e.mp) ((b.imp a).use e.mpr) (fun _ u v => ⟨u,v⟩)
  · exact fun h => ⟨(a.imp b).read (V.U.mono h fun _ e => e.mp),
      (b.imp a).read (V.U.mono h fun _ e => e.mpr)⟩

theorem every [Nonempty α] {p : V.Obj α → Prop} {f : Set O → α → Prop}
    (b : Based V.s f) (a : ∀ i, Sat V (p i) (fun x => f x (i.atx x))) :
    Sat V (∀ i, p i) (fun x => ∀ j, f x j) :=
  ⟨fun h => V.all b fun i => (a i).use (h i),
   fun h i => (a i).read (V.U.mono h fun x g => g (i.atx x))⟩

theorem some [Nonempty α] {p : V.Obj α → Prop} {f : Set O → α → Prop}
    (b : Based V.s f) (a : ∀ i, Sat V (p i) (fun x => f x (i.atx x))) :
    Sat V (∃ i, p i) (fun x => ∃ j, f x j) := by
  constructor
  · rintro ⟨i,hi⟩
    exact V.U.mono ((a i).use hi) fun x g => ⟨i.atx x,g⟩
  · intro h
    obtain ⟨i,g⟩ := V.witness b h
    exact ⟨i,(a i).read g⟩
end Sat

/-- A transfer statement can be formed without mentioning representatives
outside a small support. -/
theorem param {r : Set O → α} {p : α → β} (h : Based V.s r) :
    Based V.s (fun x => p (r x)) := h.comp p

end ThreeHuge.Almost.Seed
