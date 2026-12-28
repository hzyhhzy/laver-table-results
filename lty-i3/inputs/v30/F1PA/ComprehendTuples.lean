import F1PA.ComprehendBase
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

open LTF.B.FromTape.Source
variable [IsPA M] {i : M} {mode : Kind}
variable {N : Enum (A.board (K.y i)) M} {D : Digits N} {H : (A.board (K.y i)).Rich}
variable {U : Agenda M} {T : Trials M} {F : U.Feasible T} {G : Agenda.Signs F}


/-- Raw label names, before the W test and the set quotient. -/
def tuple (N : Enum (A.board c) M) (a j : M) : X :=
  (N.atName (Store.read a j)).val

theorem tuple_write (a j x : M) :
    tuple N (Store.write a j x) = put (tuple N a) j (N.atName x).val := by
  funext k
  by_cases h : k = j
  · subst k
    rw [here]
    simp only [tuple,Store.top]
  rw [away _ _ h]
  simp only [tuple,Store.keep _ _ _ _ h]

theorem raw_rep (g : G.Atoms (D.names H)) (b : M) :
    (Digits.collapse g).toSet (N.atName b) = g.diagram.rep b := by
  by_cases e : (A.board (K.y i)).W (N.atName b)
  · have v : D.decode b = N.atName b := by rw [Digits.decode,D.fixed e]
    rw [← v]
    exact Digits.rep g b
  change g.diagram.rep (D.code (N.atName b)) = _
  rw [Digits.code,dite_eq_right e]
  apply (g.diagram.rep_eq _ _).mpr
  change (A.board (K.y i)).Sim (D.decode (D.index (num 0))) (D.decode b)
  have z : D.safe b = D.index (num 0) := by simp [Digits.safe,e]
  rw [D.digit H,Digits.decode,z]
  exact H.refl _

/-- Assignment sorts are allowed to depend on the individual matrix.
No quantification over all external maps M → X is assumed. -/
structure Family (A : Space X) (M : Type) [Ops M] where
  eval : M → X → (M → X) → Prop
  allowed : M → (M → X) → Prop
  moves : ∀ q s, allowed q s → allowed q (A.h ∘ s)

def Family.block (R : Family A M) (q : M) : Block A {s // R.allowed q s} where
  good c s := ∀ j, A.below (s.val j) c
  move s := ⟨A.h ∘ s.val,R.moves q _ s.property⟩
  test c s x y := R.eval q c (put (put s.val (num 0) x) (num 1) y)

def Family.named (R : Family A M) (N : Enum (A.board c) M) (p a : M) :=
  R.eval p c (tuple N a)

/-- Compositional conditions on the *raw labels* of the first cut.
Atom values use Digits.decode, hence totalize labels outside W at zero.
The definability field is in the outer model and concerns names. -/
structure Rules (R : Family A M) (N : Enum (A.board c) M) (D : Digits N) : Prop where
  definable : Definable₂ (R.named N)
  eq : ∀ j l a, R.named N (equal j l) a ↔
    (A.board c).Sim (D.decode (Store.read a j)) (D.decode (Store.read a l))
  mem : ∀ j l a, R.named N (member j l) a ↔
    (A.board c).Member (D.decode (Store.read a j)) (D.decode (Store.read a l))
  blank : ∀ p, Blank p → ∀ a, ¬ R.named N p a
  neg : ∀ p a, R.named N (negS p) a ↔ ¬ R.named N p a
  imp : ∀ p q a, R.named N (impS p q) a ↔ (R.named N p a → R.named N q a)
  all : ∀ j p a, R.named N (allS j p) a ↔
    ∀ x : Seg A c, R.eval p c (put (tuple N a) j x.val)
end Cut
end
end F1PA.Labels
