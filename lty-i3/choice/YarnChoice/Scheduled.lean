import YarnChoice.Alignment
import LTF.CHOICE.LiftGeneric

/-! Use Hu's definable generic construction once on the outer order.
Every dense requirement used on a single stage is one pullback row.
All quantifiers here are over the indicated arithmetic model. -/
namespace YarnChoice.Levels
open LTF.CHOICE LTF.CHOICE.Lift LTF.A.Model
variable {M I : Type} [Ops M] {L : Levels I} {A : L.Admissible}

namespace Shifts
theorem arithmetical [IsPA M] {N : Levels M} (U : N.Shifts)
    (z : U.zero = num 0) (n : ∀ i, U.next i = S i)
    (d : ∀ i p, Definable (U.Possible i p)) : U.Induction := by
  intro i p _ a b j
  rw [z] at a
  exact induction_on j (d i p) a fun k t => by rw [← n]; exact b k t

end Shifts

namespace Admissible
variable (D : ∀ i, M → L.C i → Prop) (R : M → A.Node → Prop)

/-- A code for each specified dense requirement, including the principal
ones used to read forced membership. -/
structure Covers : Prop where
  grow : ∀ i, ∃ a, R a = Reaches i
  principal : ∀ i (p : L.C i), ∃ a, R a = A.Pull i (fun q => (L.Q i).le q p)
  ground : ∀ i k, ∃ a, R a = A.Pull i (D i k)

variable {D R} {G : A.Node → Prop}

structure Coherent (A : L.Admissible) (D : ∀ i, M → L.C i → Prop) (G : A.Node → Prop) :
    Prop where
  generic : ∀ i, Generic (L.Q i) (D i) (Slice G i)
  project : ∀ {i j} (a : L.before i j), (L.cut a).project (Slice G j) = Slice G i
  includes : ∀ {i j} (a : L.before i j) (φ : L.C i → L.C j), A.Captures a φ →
    ∀ p, Slice G i p → Slice G j (φ p)

omit [Ops M] in
theorem simultaneous (h : Generic A.forcing R G) (v : Covers D R) : Coherent A D G := by
  have meets {T : A.Node → Prop} (x : ∃ a, R a = T) : Meets G T := by
    obtain ⟨a,rfl⟩ := x
    exact h.meetBelow a
  have c := cofinal_of_meets h.toFilter (fun i => meets (v.grow i))
  have m : Principal G := fun i p => meets (v.principal i p)
  refine ⟨fun i => ⟨slice_filter h.toFilter c i,?_⟩,?_,?_⟩
  · exact fun k _ g d => slice_meets (meets (v.ground i k)) g d
  · intro i j a
    exact funext fun p => propext (slice_project h.toFilter c a p).symm
  exact fun _ _ t _ b => inclusion h.toFilter c m t b

theorem construct [IsPA M] (T : Schedule A.forcing R) (v : Covers D R) (p : A.Node) :
    ∃ G, Coherent A D G ∧ G p ∧ Definable (fun u => G (T.read u)) := by
  obtain ⟨G,h,b,d⟩ := T.through p
  exact ⟨G,simultaneous h v,b,d⟩

/-- One definable outer filter gives every internal generic and all
successive image inclusions, not just a generic for each finite length. -/
theorem compatible [IsPA M] (U : Shifts L) (ind : U.Induction)
    {rows : M → (U.admissible ind).Node → Prop} (T : Schedule (U.admissible ind).forcing rows)
    (v : Covers D rows) (p : (U.admissible ind).Node) :
    ∃ G, G p ∧ Definable (fun u => G (T.read u)) ∧
      (∀ i, Generic (L.Q i) (D i) (Slice G i)) ∧
      (∀ i, (L.cut (U.step i)).project (Slice G (U.next i)) = Slice G i) ∧
      ∀ i x, Slice G i x → Slice G (U.next i) (U.image i x) := by
  obtain ⟨G,h,a,b⟩ := construct T v p
  exact ⟨G,a,b,h.generic,fun i => h.project (U.step i),
    fun i => h.includes _ _ (U.capture ind i)⟩

end Admissible
end YarnChoice.Levels
