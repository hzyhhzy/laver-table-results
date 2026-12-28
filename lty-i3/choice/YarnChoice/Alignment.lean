import YarnChoice.Filters

/-! Induct on existence of a finite aligned extension. Intermediate
choices are not assembled into an infinite sequence by that induction.
The order of nodes handles simultaneous genericity separately. -/
namespace YarnChoice.Levels
open LTF.CHOICE.Lift
variable {I : Type} {L : Levels I}

structure Index (L : Levels I) where
  zero : I
  next : I → I
  inj : ∀ i j, next i = next j → i = j
  first : ∀ i, L.before i zero → i = zero
  step : ∀ i, L.before i (next i)
  cases : ∀ i, i = zero ∨ ∃ j, i = next j
  split : ∀ i j, L.before i (next j) → L.before i j ∨ i = next j

structure Shifts (L : Levels I) extends Index L where
  image : ∀ i, L.C i → L.C (next i)
  pad : ∀ (p : L.C zero), ∃ q, (L.cut (step zero)).down q = p
  start : ∀ q, Aligned (L.cut (step zero)) (image zero) q
  advance : ∀ i (p : L.C (next i)), Aligned (L.cut (step i)) (image i) p →
    ∃ q, (L.cut (step (next i))).down q = p ∧
      Aligned (L.cut (step (next i))) (image (next i)) q

namespace Shifts
variable (S : Shifts L) {i j k : I}

def Good (i : I) (p : L.C i) :=
  ∀ k (a : L.before (S.next k) i),
    Aligned (L.cut (S.step k)) (S.image k) ((L.cut a).down p)

theorem closed {p q : L.C i} (l : (L.Q i).le q p) (g : S.Good i p) : S.Good i q := by
  intro k a t x b d
  exact g k a _ _ ((L.Q _).trans b ((L.cut a).mono l)) d

theorem last {p : L.C (S.next i)} (g : S.Good _ p) :
    Aligned (L.cut (S.step i)) (S.image i) p := by
  have h := g i (L.reflexive _)
  rwa [L.same] at h

theorem append {p : L.C i} {q : L.C (S.next i)} (g : S.Good i p)
    (e : (L.cut (S.step i)).down q = p)
    (a : Aligned (L.cut (S.step i)) (S.image i) q) : S.Good _ q := by
  intro k b
  rcases S.split _ _ b with h|same
  · have d := g k h
    rw [← e,L.cascade] at d
    exact d
  have : k = i := S.inj k i same
  subst k
  rw [L.same]
  exact a

theorem more {p : L.C i} (g : S.Good i p) :
    ∃ q, (L.cut (S.step i)).down q = p ∧ S.Good _ q := by
  rcases S.cases i with rfl|⟨j,rfl⟩
  · obtain ⟨q,e⟩ := S.pad p
    exact ⟨q,e,S.append g e (S.start q)⟩
  obtain ⟨q,e,h⟩ := S.advance _ p (S.last g)
  exact ⟨q,e,S.append g e h⟩

def Possible (i : I) (p : L.C i) (j : I) :=
  ∀ a : L.before i j, ∃ q, (L.cut a).down q = p ∧ S.Good j q

theorem possible_first {p : L.C i} (g : S.Good _ p) : S.Possible i p S.zero := by
  intro a
  have eq := S.first _ a
  subst i
  exact ⟨p,L.same _,g⟩

theorem possible_next {p : L.C i} (g : S.Good _ p) (h : S.Possible i p j) :
    S.Possible i p (S.next j) := by
  intro a
  rcases S.split _ _ a with t|rfl
  · obtain ⟨q,e,m⟩ := h t
    obtain ⟨u,d,k⟩ := S.more m
    exact ⟨u,by rw [← L.cascade t (S.step j),d,e],k⟩
  exact ⟨p,L.same _,g⟩

/-- The only induction obligation for arbitrary, possibly nonstandard,
indices is the formula saying a fixed condition has a good extension. -/
def Induction := ∀ i (p : L.C i), S.Good i p →
  S.Possible i p S.zero → (∀ j, S.Possible i p j → S.Possible i p (S.next j)) →
    ∀ j, S.Possible i p j

def admissible (ind : S.Induction) : L.Admissible where
  good := S.Good
  closed := S.closed
  raise := fun {i j} a {p} h =>
    ind i p h (S.possible_first h) (fun _ => S.possible_next h) j a

theorem capture (ind : S.Induction) (i : I) :
    (S.admissible ind).Captures (S.step i) (S.image i) :=
  fun t a => t.valid i a

theorem natural {N : Levels Nat} (S : Shifts N)
    (z : S.zero = 0) (u : ∀ i, S.next i = i+1) : S.Induction := by
  intro i p _ base step j
  induction j with
  | zero => rwa [z] at base
  | succ n ih => rw [← u]; exact step n ih

end Shifts
end YarnChoice.Levels
