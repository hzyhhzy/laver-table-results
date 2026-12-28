import YarnI3.Conditions

/-! Open conditions of Section 16. One proof may vary across trials.
We may require an arbitrarily large initial digit as well, since the
ordinal comparison supplies systems at every prescribed starting time. -/
namespace YarnI3
open YarnI3.Dyadic Scene LTF.HUGE.Finite
noncomputable section
set_option maxHeartbeats 1600000
variable {H : Periods}

abbrev Domain (H : Periods) := (W : Scene H) → Params W

namespace Domain
def prod (P Q : Domain H) : Domain H := fun W => (P W).prod (Q W)
def nil (H : Periods) : Domain H := fun W => Params.nil W
def number (H : Periods) : Domain H := fun W => Params.number W
def family (P : Domain H) (I : Type) : Domain H := fun W => (P W).family I
abbrev Map (P Q : Domain H) := ∀ W, (P W).Map (Q W)
def first (P Q : Domain H) : Map (P.prod Q) P := fun W => (P W).first (Q W)
def second (P Q : Domain H) : Map (P.prod Q) Q := fun W => (P W).second (Q W)
end Domain

structure Request (P : Domain H) where
  rank : Nat
  test : ∀ W, Test (P W) rank

structure Constraint (P : Domain H) where
  rank : Nat
  side : ∀ W, Condition (P W) rank

variable {P Q : Domain H}

namespace Request
variable (T : Request P)

def side : Constraint P := ⟨T.rank,fun W => .ofTest (T.test W)⟩
def pull (f : Domain.Map Q P) : Request Q :=
  ⟨T.rank,fun W => (T.test W).pull (f W)⟩
def both (B : Request P) : Request P :=
  ⟨max T.rank B.rank,fun W => (T.test W).both (B.test W)⟩
def reject : Request P := ⟨T.rank+1,fun W => (T.test W).reject⟩
def forbid (B : Request (P.prod Q)) : Request P :=
  ⟨B.rank+1,fun W => .forbid (B.test W)⟩
def truth (P : Domain H) : Request P := ⟨0,fun W => .truth (P W)⟩

end Request

namespace Constraint
variable (A : Constraint P)

def both (B : Constraint P) : Constraint P :=
  ⟨max A.rank B.rank,fun W => (A.side W).both (B.side W)⟩
def add (T : Request P) := A.both T.side
def pull (f : Domain.Map Q P) : Constraint Q :=
  ⟨A.rank,fun W => (A.side W).pull (f W)⟩

def At (n : Nat) :=
  ∃ (W : Scene H) (i : W.Ix) (C : Nat → Nat → Nat) (x : (P W).α),
    n ≤ W.h ∧ A.rank ≤ W.h ∧ n ≤ W.d i ∧ Block W i n C ∧
      (P W).ok i (C 0 0) x ∧ (A.side W).holds i n C x

def Large := ∀ n, A.At n

theorem lower {n m : Nat} (h : A.At n) (l : m ≤ n) : A.At m := by
  obtain ⟨W,i,C,x,u,r,d,b,g,t⟩ := h
  exact ⟨W,i,C,x,Nat.le_trans l u,r,Nat.le_trans l d,b.truncate l,g,
    (A.side W).initial g b r t l⟩

theorem arbitrarily (h : ∀ m, ∃ n, m ≤ n ∧ A.At n) : A.Large := by
  intro m
  obtain ⟨n,l,t⟩ := h m
  exact A.lower t l

/-- Witnessing a request uses a fresh tuple. -/
def witness (P : Domain H) (Q : Domain H) (A : Constraint P) (B : Request (P.prod Q)) :=
  (A.pull (P.first Q)).add B

/-- Failure of openness has a single finite witness. Compressing a later
counterexample into the first m edges contradicts that failure. -/
theorem decide (B : Request (P.prod Q)) (h : A.Large) :
    (witness P Q A B).Large ∨ (A.add (Request.forbid B)).Large := by
  apply Classical.or_iff_not_imp_left.mpr
  intro no
  have bad : ∃ m, ¬ (witness P Q A B).At m :=
    Classical.byContradiction fun t => no fun m => Classical.byContradiction fun e => t ⟨m,e⟩
  obtain ⟨m,bad⟩ := bad
  intro n
  let N := m+1+n+(B.rank+1)
  obtain ⟨W,i,C,x,z,r,d,b,g,t⟩ := h N
  have l : m < N := by unfold N; omega
  have high : B.rank < W.h := by unfold N at z; omega
  have tail : (m+1)+n ≤ N := by unfold N; omega
  have e := b.2 0 (m+1) (Nat.zero_lt_succ _) l
  let V := fun k => C (m+1+k)
  let x' := (P W).stretch i (C 0 0) (C (m+1) 0) x
  have gs : (P W).ok i (V 0 0) x' := (P W).valid g (Block.slot b l)
  have ts : (A.side W).holds i n V x' := (A.side W).tail r b g t tail
  refine ⟨W,i,V,x',by unfold N at z; omega,show max A.rank (B.rank+1) ≤ W.h by omega,
    by unfold N at d; omega,Block.interval b tail,gs,ts,?_⟩
  apply Test.compress (B.test W) e high g
  intro j E low y ok hy
  apply bad
  have pg := (P W).valid g (Slot.arrive (low _ (Nat.lt_of_le_of_lt
    (Scene.below e.left (Nat.zero_le _)) e.gap)))
  refine ⟨W,j,fun k => E.go ∘ C k,(_,y),by omega,
    show max A.rank B.rank ≤ W.h by omega,Nat.le_trans (by omega) E.depth,
    Block.earlier b l E low,⟨pg,ok⟩,?_,hy⟩
  exact (A.side W).earlier g b r t l E low

theorem select (B : Request P) (h : A.Large) :
    (A.add B).Large ∨ (A.add B.reject).Large := by
  let T := B.pull (P.first (Domain.nil H))
  rcases A.decide T h with yes|no
  · left
    intro n
    obtain ⟨W,i,C,x,l,r,d,b,g,t⟩ := yes n
    exact ⟨W,i,C,x.1,l,r,d,b,g.1,t⟩
  right
  intro n
  obtain ⟨W,i,C,x,l,r,d,b,g,t,k⟩ := no n
  exact ⟨W,i,C,x,l,r,d,b,g,t,fun D V s => k D V s () trivial⟩

end Constraint
end
end YarnI3
