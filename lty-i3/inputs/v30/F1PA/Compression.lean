import F1PA.Window
/-! The geometric alternative in §§7 and 13. A counterexample at the
new head is moved to a prefix of the original chain. The two surviving
parts need not be realized in the same target table. -/
namespace F1PA.Reading
open LTF.A.Model
open LTF.A.Model.Sequence
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
variable {M : Type} [Ops M]
variable {a b c d e f g h i j k l n m x y z q t u : M}

namespace Rays

variable (R : Rays M)
def prefixAt (a : M) (f : M → M) (i : M) : M :=
  open Classical in if le i a then f i else num 0

theorem prefix_eq {f g : M → M} (h : ∀ i, le i a → f i = g i) :
    prefixAt a f = prefixAt a g := by
  funext i
  unfold prefixAt
  split
  · exact h i (by assumption)
  rfl

/-- `bad` means that a tuple of witnesses satisfies all premises,
including the qualifications. Only the premises' prefix is passed to it. -/
def forbids (bad : R.Target → (M → M) → R.Tuple → M → Prop)
    (a : M) (V : M → M) (v : R.Tuple) :=
  ∀ D, R.survives D (V (S a)) →
    ¬∃ z, bad (R.target D) (prefixAt a (R.go D ∘ V)) (R.move D v) z

variable {R} [IsPA M] {H : M} {U V : M → M} {p : R.Tuple}

theorem counter {bad : R.Target → (M → M) → R.Tuple → M → Prop}
    (e : R.Edge H U V) (s : R.Slots (U (num 0)) p) (r : lt a H)
    (fail : ¬R.forbids bad a V (R.stretch p (V (num 0)))) :
    ∃ E, (∀ z, lt z (V (num 0)) → R.survives E z) ∧
      ∃ z, bad (R.target E) (prefixAt a (R.go E ∘ U)) (R.move E p) z := by
  obtain ⟨D,f⟩ := Classical.not_forall.mp fail
  obtain ⟨room,ex⟩ := Classical.not_imp.mp f
  obtain ⟨E,t,k,w,v⟩ := e.compress s r room
  have l : prefixAt a (R.go E ∘ U) = prefixAt a (R.go D ∘ V) := prefix_eq k
  refine ⟨E,w,?_⟩
  rw [t,l,v]
  exact Classical.byContradiction ex

end Rays

namespace Agenda
variable (A : Agenda M) (T : Trials M)
open Rays

/-- Cut after n+1 edges. U is the old first column, V the new first
column. top is the last coordinate of column n in the retained prefix.
There is no hypothesis that a counterexample preserves the top of V. -/
structure Cut (q c b n : M) where
  rays : Rays M
  U : M → M
  V : M → M
  H : M
  a : M
  top : M
  params : rays.Tuple
  bad : rays.Target → (M → M) → rays.Tuple → M → Prop
  edge : rays.Edge H U V
  slot : rays.Slots (U (num 0)) params
  rank : lt a H
  gap : lt top (V (num 0))
  tail : M
  tailLarge : T.large tail n
  tailKeeps : T.meets tail c
  affirmative : M
  low : lt affirmative b
  yes : A.offer q affirmative
  command : rays.forbids bad a V (rays.stretch params (V (num 0))) →
    T.meets tail affirmative
  /-- Truncation and action on the old facts plus naming a qualified
  witness at the transported first column. -/
  name : ∀ E, rays.survives E top → ∀ z,
    bad (rays.target E) (prefixAt a (rays.go E ∘ U)) (rays.move E params) z →
    ∃ d, lt d b ∧ A.offer q d ∧ ∃ w, T.large w n ∧ T.meets w c ∧ T.meets w d

variable {A T} [IsPA M]

theorem Cut.resolve (C : A.Cut T q c b n) :
    ∃ d, lt d b ∧ A.offer q d ∧ ∃ w, T.large w n ∧ T.meets w c ∧ T.meets w d := by
  by_cases h : C.rays.forbids C.bad C.a C.V (C.rays.stretch C.params (C.V (num 0)))
  · exact ⟨_,C.low,C.yes,_,C.tailLarge,C.tailKeeps,C.command h⟩
  obtain ⟨E,u,z,w⟩ := Rays.counter C.edge C.slot C.rank h
  exact C.name E (u _ C.gap) _ w

/-- Both the cost and the requested size may be nonstandard. The term
2n+1 leaves n complete edges on either side of the cut. -/
theorem decide_at (o : T.viable c) {cost : M}
    (cut : ∀ n w, T.large w (add (S (add n n)) cost) → T.meets w c →
      Nonempty (A.Cut T q c b n)) :
    A.Finite T q c := by
  apply A.advance T (b:=b) o
  intro n
  refine ⟨add (S (add n n)) cost,fun w l k => ?_⟩
  obtain ⟨C⟩ := cut n w l k
  exact C.resolve

/-- The simple requests (term, pair, record) may consume a fixed number
of initial edges. Only their effect on one trial is needed. -/
def Ordinary (A : Agenda M) (T : Trials M) (q c : M) :=
  ∃ d cost, A.offer q d ∧ ∀ n w, T.large w (add n cost) → T.meets w c →
    ∃ v, T.large v n ∧ T.meets v c ∧ T.meets v d

def Split (A : Agenda M) (T : Trials M) (q c : M) :=
  ∃ b cost, ∀ n w, T.large w (add (S (add n n)) cost) → T.meets w c →
      Nonempty (A.Cut T q c b n)

def Moves (A : Agenda M) (T : Trials M) :=
  ∀ q c, A.active q c → A.Ordinary T q c ∨ A.Split T q c

theorem Moves.feasible (H : A.Moves T) : A.Feasible T := by
  intro q c o r
  rcases H q c r with ⟨_,_,g,h⟩ | ⟨_,_,s⟩
  · exact A.single T o g fun n => ⟨_,h n⟩
  exact decide_at o s

end Agenda

end
end F1PA.Reading

