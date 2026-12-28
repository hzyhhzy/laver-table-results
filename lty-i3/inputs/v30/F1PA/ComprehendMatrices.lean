import F1PA.ComprehendInclusion
namespace F1PA.Labels
open F1PA.Reading
open LTF.A.Model
open Board
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500
variable {X Y Z M I J : Type} {n : Nat}
namespace Cut

variable {A : Space X} {E : Block A Z} {Γ : Slots I X} {u v x y z a b c d : X}
variable [Ops M] {K : Chain A M}

variable [IsPA M] {i : M} {mode : Kind}

/-- Only a binary translation on the old segment is required. The
translation must totalize labels outside W in the same way as D.
The tuple sort, shift on tuples and the auxiliary predicate may all
depend on the single certified code. There is no ambient truth symbol. -/
def Translates (K : Chain A M) (i : M) (V : Interpretation M Y)
    (D : Collapse (A.board (K.y i)) V.mem) (mode : Kind) : Prop :=
  ∀ q h, F1PA.ZF.Row mode 0 [q,h] →
    ∃ (Z : Type) (E : Block A Z), Laws K E ∧
      ∀ s, V.good s → ∃ p, E.good (K.y i) p ∧ E.rel (K.y i) p =
        D.pull (fun x y => V.holds q (put (put s (num 0) x) (num 1) y))

variable {V : Interpretation M Y} {D : Collapse (A.board (K.y i)) V.mem}

theorem Translates.matrices (H : Translates K i V D mode)
    (hi : lt i K.last) (hj : lt (S i) K.last) :
    Collapse.Matrices V D (A.board (K.y (S i))) (Chain.inc hi) mode := by
  constructor
  · intro q h m s e
    obtain ⟨Z,E,L,g⟩ := H q h m
    obtain ⟨p,_,t⟩ := g s e
    obtain ⟨u,_,hu⟩ := D.onto (s (num 1))
    have w := L.table (Y:=Unit) hi (.atom (.var 0) (.lit ())) (K.y i) (fun _ => u.val) p
    have eq : (fun x (_ : Seg A (K.y i)) => E.rel (K.y i) p x u) =
        D.pull (fun x _ => V.holds q (put s (num 0) x)) := by
      rw [t]
      funext x y
      unfold Collapse.pull
      have neq : num 1 ≠ (num 0 : M) := by
        intro b
        have v : lt (num 0 : M) (num 1) := zero_lt_one
        rw [b] at v
        exact lt_irrefl _ v
      have eqv : put (put s (num 0) (D.toSet x)) (num 1) (D.toSet u) =
          put s (num 0) (D.toSet x) := by
        calc
          _ = put (put s (num 0) (D.toSet x)) (num 1)
                (put s (num 0) (D.toSet x) (num 1)) := by rw [hu,away _ _ neq]
          _ = _ := same _ _
      exact congrArg (V.holds q) eqv
    rw [← eq]
    exact w
  intro q h m s e
  obtain ⟨Z,E,L,g⟩ := H q h m
  obtain ⟨p,a,t⟩ := g s e
  rw [← t]
  exact ⟨_,L.elem hi p a,L.square hj p⟩

theorem Translates.theory (H : Translates K i V D mode) (L : Laws K A.bare)
    (hi : lt i K.last) (hj : lt (S i) K.last) : V.ZFData mode :=
  Collapse.theory D (L.inclusion hi hj) (H.matrices hi hj)

end Cut
end
end F1PA.Labels
