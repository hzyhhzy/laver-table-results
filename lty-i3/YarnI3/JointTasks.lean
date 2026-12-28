import YarnI3.FiniteTasks

/-! The auxiliary data in each simultaneous extension belong to just one realization. Initial names are never used as output addresses. -/
namespace YarnI3
open YarnI3.Dyadic F1PA.Machine Scene LTF.HUGE.Finite
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {H : Periods} {P Q S T : Domain H} {W : Scene H} {i j k : W.Ix}
  {n m a q : Nat} {C : Nat → Nat → Nat} {D : W.Route i j} {E : W.Route j k}

abbrev Originals (P : Domain H) := P.family Nat

namespace Task
variable (u : Task P)

def marked : Marked (Names P) := u.B.actual.pull u.both

theorem original {X : Type} (x : Name P → X) (y : Fin u.B.arityOut → X) :
    u.replace x y ∘ Name.initial = x ∘ Name.initial := by
  funext n
  have no : ¬ ∃ k, Name.initial n = u.out k := by
    rintro ⟨k,t⟩
    cases t
  exact dite_eq_right no

variable (B : Marked (Originals P))

def jointList (l : List (Task P)) : Marked (Names P) where
  holds := fun W i n C R x => B.holds W i n C R (x ∘ Name.initial) ∧
    ∀ t ∈ l, t.marked.holds W i n C R x
  tail := by
    intro W i n C R x a m b g r h p
    exact ⟨(B.pull (P.reindex Name.initial)).tail b g r h.1 p,
      fun t k => t.marked.tail b g r (h.2 t k) p⟩
  image := by
    intro W i j n C R x D b g r h p
    exact ⟨(B.pull (P.reindex Name.initial)).image D b g r h.1 p,
      fun t k => t.marked.image D b g r (h.2 t k) p⟩

theorem append_joint (t : Task P) (l : List (Task P))
    (low : ∀ c ∈ l, c.height ≤ t.height)
    (diff : ∀ c ∈ l, c ≠ t) (a : (jointList B l).Large) :
    (jointList B (t::l)).Large := by
  intro n
  obtain ⟨⟨W,i,C,⟨x,y⟩,h,d,b,⟨g,w⟩⟩,R,r,⟨ambient,had⟩,add⟩ :=
    t.B.joint t.inputs (jointList B l) a n
  refine ⟨⟨W,i,C,t.replace x y,h,d,b,t.valid g w⟩,R,r,?_,?_⟩
  · change B.holds W i n C R (t.replace x y ∘ Name.initial)
    rw [t.original x y]
    exact ambient
  intro c k
  rcases List.mem_cons.mp k with rfl|m
  · change c.B.actual.holds W i n C R (c.replace x y ∘ c.args,c.replace x y ∘ c.out)
    have p : c.replace x y ∘ c.args = x ∘ c.args :=
      funext (c.stays x y (v := c) (Nat.le_refl _))
    have q : c.replace x y ∘ c.out = y := funext (c.replaced x y)
    rw [p,q]
    exact add
  have p : t.replace x y ∘ c.args = x ∘ c.args := funext (t.stays x y (low c m))
  have q : t.replace x y ∘ c.out = x ∘ c.out := funext (t.disjoint x y (diff c m))
  change c.B.actual.holds W i n C R (t.replace x y ∘ c.args,t.replace x y ∘ c.out)
  rw [p,q]
  exact had _ m

theorem joint_base (a : B.Large) : (jointList B []).Large := by
  intro n
  obtain ⟨⟨W,i,C,x,h,d,b,g⟩,R,r,ambient⟩ := a n
  let index : Name P → Nat
    | .initial k => k
    | .take .. => 0
  refine ⟨⟨W,i,C,x ∘ index,h,d,b,fun _ => g _⟩,R,r,?_,fun _ m => (List.not_mem_nil m).elim⟩
  exact ambient

theorem all_joint (a : B.Large) (l : List (Task P)) : (jointList B l).Large := by
  classical
  suffices ∀ n, ∀ z : List (Task P), z.length = n → (jointList B z).Large from this _ l rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro z len
    by_cases e : z = []
    · subst z
      exact joint_base B a
    obtain ⟨t,hit,top⟩ := largest z e
    let l' := z.filter (fun u => decide (u ≠ t))
    have sm : l'.length < n := by
      rw [← len]
      apply Nat.lt_of_le_of_ne (List.length_filter_le _ _)
      intro eq
      have g := (List.length_filter_eq_length_iff ..).mp eq t hit
      simp at g
    have low (u) (b : u ∈ l') := top u (List.mem_filter.mp b).1
    have diff (u) (b : u ∈ l') := of_decide_eq_true (List.mem_filter.mp b).2
    have h := append_joint B t l' low diff (ih _ sm _ rfl)
    intro k
    obtain ⟨o,R,r,t₀,t₁⟩ := h k
    refine ⟨o,R,r,t₀,?_⟩
    intro u m
    apply t₁ u
    by_cases v : u = t
    · exact List.mem_cons.mpr (.inl v)
    exact List.mem_cons.mpr (.inr (List.mem_filter.mpr ⟨m,decide_eq_true v⟩))

end Task

end
end YarnI3
