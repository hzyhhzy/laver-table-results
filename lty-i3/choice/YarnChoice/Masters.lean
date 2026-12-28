import YarnChoice.Stages

/-! The adjacent master clauses are exactly the conclusions supplied
by the two finite propagation lemmas, with the prefix equality retained. -/
namespace YarnChoice.Stages
open LTF.CHOICE.Lift LTF.CHOICE
noncomputable section
variable {U : Stages}

structure Masters (U : Stages) where
  move : ∀ i, U.C i → U.C (i+1)
  pad : ∀ p, ∃ q, (U.link 0).down q = p
  start : ∀ q, Aligned (U.link 0) (move 0) q
  extend : ∀ i p, Aligned (U.link i) (move i) p →
    ∃ q, (U.link (i+1)).down q = p ∧ Aligned (U.link (i+1)) (move (i+1)) q

namespace Masters
variable (M : Masters U)

def shifts : U.levels.Shifts where
  zero := 0
  next := Nat.succ
  inj := fun _ _ => Nat.succ.inj
  first := fun _ => Nat.eq_zero_of_le_zero
  step := Nat.le_succ
  cases := fun i => by cases i with
    | zero => exact .inl rfl
    | succ i => exact .inr ⟨i,rfl⟩
  split := fun i j l => by
    change i ≤ j+1 at l
    change i ≤ j ∨ i = j+1
    omega
  image := M.move
  pad := by
    intro p
    obtain ⟨q,e⟩ := M.pad p
    exact ⟨q,(U.one_step 0 q).trans e⟩
  start := fun q => (U.aligned 0 _ q).mpr (M.start q)
  advance := by
    intro i p h
    obtain ⟨q,e,g⟩ := M.extend i p ((U.aligned i _ _).mp h)
    exact ⟨q,(U.one_step (i+1) q).trans e,(U.aligned _ _ _).mpr g⟩

def valid : U.levels.Admissible := M.shifts.admissible
  (Levels.Shifts.natural M.shifts rfl (fun _ => rfl))

def root (p : U.C 0) : M.valid.Node where
  level := 0
  last := p
  valid := by
    intro i b
    exact (Nat.not_succ_le_zero i b).elim

theorem captures (i : Nat) :
    M.valid.Captures (i := i) (j := i+1) (Nat.le_succ _) (M.move i) :=
  M.shifts.capture _ i

abbrev At (G : M.valid.Node → Prop) (i : Nat) (p : U.C i) :=
  Levels.Admissible.Slice G i p

/-- Conditional on an outer filter meeting the indicated families.
There is no assumption that any completed lift already exists. -/
theorem family {J : Type} {D : ∀ i, J → U.C i → Prop}
    {R : J → M.valid.Node → Prop} {G : M.valid.Node → Prop}
    (h : Generic M.valid.forcing R G) (a : Levels.Admissible.Covers (L := U.levels) D R) :
    (∀ i, Generic (U.Q i) (D i) (M.At G i)) ∧
    (∀ i, (U.link i).project (M.At G (i+1)) = M.At G i) ∧
    ∀ i x, M.At G i x → M.At G (i+1) (M.move i x) := by
  have p := Levels.Admissible.simultaneous h a
  refine ⟨p.generic,?_,fun i => p.includes _ _ (M.captures i)⟩
  intro i
  funext x
  apply propext
  have e := congrFun (p.project (i := i) (j := i+1) (Nat.le_succ i)) x
  apply Iff.trans _ (iff_of_eq e)
  change (∃ q, M.At G (i+1) q ∧ (U.Q i).le ((U.link i).down q) x) ↔
    (∃ q, M.At G (i+1) q ∧ (U.Q i).le
      ((U.levels.cut (i := i) (j := i+1) (Nat.le_succ i)).down q) x)
  exact exists_congr fun q => and_congr_right fun _ => by rw [U.one_step]

end Masters
end
end YarnChoice.Stages
