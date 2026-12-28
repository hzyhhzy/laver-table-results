import F1PA.TrialProcess
/-! §§5,7. Compression with saturation. A direction remembers its
destination and is not identified by its action on positions. The
parameter tuple may itself contain future tables. -/
namespace F1PA.Reading
open LTF.A.Model
open LTF.A.Model.Sequence
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
variable {M : Type} [Ops M]
variable {a b c d e f g h i j k l n m x y z q t u : M}

/-- Data at one stage. Local rows act first, followed by an arrow whose
target can be a different table. We need the action laws only for
surviving slots. -/
structure Rays (M : Type) [Ops M] where
  Row : Type
  Dir : Type
  Tuple : Type
  Target : Type
  target : Dir → Target
  cap : M
  limit : Target → M
  row : Row → M → M
  go : Dir → M → M
  move : Dir → Tuple → Tuple
  stretch : Tuple → M → Tuple
  localMap : Row → Tuple → Tuple
  pre : Dir → Row → Dir
  fixes : Row → M → Prop
  target_pre : ∀ D Q, target (pre D Q) = target D
  apply_pre : ∀ D Q x, lt x cap → lt (row Q x) cap →
    go (pre D Q) x = go D (row Q x)
  strict_row : ∀ Q x y, lt x y → lt (row Q y) cap → lt (row Q x) (row Q y)
  strict_go : ∀ D x y, lt x y → lt (go D y) (limit (target D)) → lt (go D x) (go D y)

namespace Rays
variable (R : Rays M)

def survives (D : R.Dir) (x : M) := lt (R.go D x) (R.limit (R.target D))

/-- The two slot laws used for a fixed tuple at u. Expressing the
second law on the tuple, rather than on its current entries, covers S. -/
structure Slots (u : M) (p : R.Tuple) : Prop where
  fixed : ∀ Q, R.fixes Q u → lt (R.row Q u) R.cap →
    R.localMap Q p = R.stretch p (R.row Q u)
  composite : ∀ D Q, lt (R.row Q u) R.cap → R.survives D (R.row Q u) →
    R.move (R.pre D Q) p = R.move D (R.localMap Q p)

/-- The edge position is a+1, so the premises see positions 0 through a. -/
structure Edge (H : M) (U V : M → M) : Prop where
  rising : ∀ i j, le i j → le j H → le (V i) (V j)
  top : lt (V H) R.cap
  apart : lt (U H) (V (num 0))
  front : ∀ i, le i H → le (U i) (U H)
  lift : ∀ a, lt a H → ∃ Q, R.fixes Q (U (num 0)) ∧
    (∀ i, le i a → R.row Q (U i) = V i) ∧ le (R.row Q (V a)) (V (S a))

variable [IsPA M] {R} {H : M} {U V : M → M} {D : R.Dir}
theorem survives_le (r : R.survives D y) (p : le x y) : R.survives D x := by
  rcases p with l|rfl
  · exact lt_trans (R.strict_go _ _ _ l r) r
  exact r

theorem Edge.inside (e : R.Edge H U V) (h : le i H) : lt (V i) R.cap :=
  lt_of_le_of_lt (e.rising _ _ h (le_refl _)) e.top

theorem Edge.before (e : R.Edge H U V) (h : le i H) : lt (U i) (V (num 0)) :=
  lt_of_le_of_lt (e.front _ h) e.apart

theorem Edge.compress {p : R.Tuple} (e : R.Edge H U V) (s : R.Slots (U (num 0)) p)
    (r : lt a H) (room : R.survives D (V (S a))) :
    ∃ E, R.target E = R.target D ∧
      (∀ i, le i a → R.go E (U i) = R.go D (V i)) ∧
      (∀ z, lt z (V (num 0)) → R.survives E z) ∧
      R.move E p = R.move D (R.stretch p (V (num 0))) := by
  obtain ⟨Q,f,g,h⟩ := e.lift _ r
  have up := succ_le_of_lt r
  have u := e.inside up
  have b := e.inside (zero_le H)
  have at0 := g _ (zero_le a)
  have m : lt (R.row Q (U (num 0))) R.cap := by rw [at0]; exact b
  have safe : R.survives D (R.row Q (U (num 0))) := by
    rw [at0]
    exact survives_le room (e.rising _ _ (zero_le _) up)
  refine ⟨R.pre D Q,R.target_pre ..,?_,?_,?_⟩
  · intro i t
    have hi := le_trans t (le_of_lt r)
    have v : lt (R.row Q (U i)) R.cap := by rw [g i t]; exact e.inside hi
    rw [R.apply_pre D Q _ (lt_trans (e.before hi) b) v,g i t]
  · intro z hz
    have w := R.strict_row Q _ _ (lt_of_lt_of_le hz (e.rising _ _ (zero_le a) (le_of_lt r)))
      (lt_of_le_of_lt h u)
    have v := lt_of_lt_of_le w h
    unfold survives
    rw [R.target_pre,R.apply_pre _ _ _ (lt_trans hz b) (lt_trans v u)]
    exact survives_le room (le_of_lt v)
  rw [s.composite _ _ m safe,s.fixed _ f m,at0]

end Rays

end
end F1PA.Reading

