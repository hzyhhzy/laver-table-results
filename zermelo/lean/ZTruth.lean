import ZArith

/-! One-sorted semantics for labels, and truth on the named structure. -/
set_option autoImplicit false
namespace Zerm

structure Board where
  D : Type
  rel : Rel → D → D → Prop
  edge : D → D → Prop

namespace Board
variable (B : Board)

def holds : Syn → (Nat → B.D) → Prop
  | .rel r i j,v => B.rel r (v i) (v j)
  | .edge i j,v => B.edge (v i) (v j)
  | .flip a,v => ¬ holds a v
  | .both a b,v => holds a v ∧ holds b v
  | .some a,v => ∃ x, holds a (push x v)

theorem ren (a : Syn) (v u : Nat → B.D) (ρ : Nat → Nat) (e : ∀ i, v (ρ i) = u i) :
    B.holds (a.rename ρ) v ↔ B.holds a u := by
  induction a generalizing v u ρ with
  | rel | edge => simp only [Syn.rename,holds,e]
  | flip _ ih => exact not_congr (ih _ _ _ e)
  | both _ _ l r => exact and_congr (l _ _ _ e) (r _ _ _ e)
  | some _ ih =>
    simp only [Syn.rename,holds]
    refine exists_congr fun x => ih _ _ _ ?_
    rintro (_|i)
    · rfl
    · exact e i

theorem cover (A : Board) (f : B.D → A.D) (on : ∀ x, ∃ y, f y = x)
    (atom : ∀ r i j, B.rel r i j ↔ A.rel r (f i) (f j))
    (link : ∀ i j, B.edge i j ↔ A.edge (f i) (f j))
    (a : Syn) (v : Nat → B.D) (u : Nat → A.D) (e : ∀ i, f (v i) = u i) :
    B.holds a v ↔ A.holds a u := by
  induction a generalizing v u with
  | rel r i j => rw [holds,holds,atom,e,e]
  | edge i j => rw [holds,holds,link,e,e]
  | flip _ ih => exact not_congr (ih _ _ e)
  | both _ _ l r => exact and_congr (l _ _ e) (r _ _ e)
  | some a ih =>
    have p (x) : B.holds a (push x v) ↔ A.holds a (push (f x) u) :=
      ih _ _ (by rintro (_|i); rfl; exact e i)
    constructor
    · rintro ⟨x,k⟩;exact ⟨_,(p x).mp k⟩
    · rintro ⟨x,k⟩;obtain ⟨y,rfl⟩ := on x;exact ⟨y,(p y).mpr k⟩
end Board

namespace Road
variable (R : Road)

def raw : Board where
  D := Nat
  rel r i j := R.Win (.rel r i j)
  edge i j := R.Win (.edge i j)

theorem truth (a : Syn) : R.Win a ↔ R.raw.holds a id := by
  cases a with
  | rel | edge => rfl
  | flip a => exact (R.flip a).trans (not_congr (truth a))
  | both a b => exact (R.both _ _).trans (and_congr (truth a) (truth b))
  | some a =>
    rw [R.some]
    change _ ↔ ∃ i : Nat, R.raw.holds a (push i id)
    exact exists_congr fun i => (truth (a.rename (plug i))).trans
      (R.raw.ren a _ _ _ (fun _ => rfl))
termination_by a.depth
decreasing_by all_goals simp only [Syn.depth,Syn.depth_rename];omega

theorem above (i j : Nat) : ∃ k, R.Win (.rel .earlier i k) ∧ R.Win (.rel .earlier j k) := by
  obtain ⟨m,v⟩ := R.meets (.above i j)
  obtain ⟨k,p,q⟩ := (show Room.AboveBoth i j _ from v)
  exact ⟨k,⟨m,p⟩,⟨m,q⟩⟩

theorem fill (i : Nat) (h : ¬R.Win (.rel .base i i)) (a : Syn) :
    ∃ j, R.Win (.rel .line j i) ∧ ∀ k, R.Win (.rel .earlier k j) →
      (R.Win (.edge j k) ↔ R.Win (a.rename (plug k))) := by
  obtain ⟨m,d⟩ := R.meets (.fill i a)
  obtain ⟨j,u,good⟩ := (show Room.Filled i a _ from d).resolve_left (fun b => h ⟨m,b⟩)
  refine ⟨j,⟨m,u⟩,?_⟩
  intro k low
  have f : Ev fun t => m ≤ t ∧ (R.stage t).Says (.rel .earlier k j) :=
    (show Ev (fun t => m ≤ t) from ⟨m,fun _ c => c⟩).both (R.later low)
  constructor
  · intro v;apply Classical.byContradiction;intro w
    apply (f.both ((R.later v).both (R.later ((R.flip _).mpr w)))).elim
    exact fun _ p => (good _ (R.goes p.1.1) _ p.1.2).1 p.2
  · intro v;apply Classical.byContradiction;intro w
    apply (f.both ((R.later ((R.flip _).mpr w)).both (R.later v))).elim
    exact fun _ p => (good _ (R.goes p.1.1) _ p.1.2).2 p.2

theorem edgeEarlier (i j : Nat) (d : R.Win (.edge i j)) :
    R.Win (.rel .earlier j i) := by
  apply (R.rel ..).mpr
  apply (R.later d).lift
  intro n v
  have e : Read ((R.stage n).label i) true ((R.stage n).label j) (R.stage n).now :=
    v.2 _ _ _ (R.stage n).recorded.1
  apply Classical.byContradiction
  intro q
  cases (outRead q).mp e

theorem noBaseAbove {i j : Nat} (u : R.Win (.rel .earlier i j)) :
    ¬R.Win (.rel .base j j) := by
  intro v
  apply (((R.rel ..).mp u).both ((R.rel ..).mp v)).elim
  intro n h
  have a : Under (cell ((R.stage n).label i)) (cell ((R.stage n).label j)) := h.1
  have d : cell ((R.stage n).label j) = [] := h.2
  rw [d] at a
  exact Nat.not_lt_zero _ a.1

theorem bottomSub {i j : Nat} (u : R.Win (.rel .base i i)) (v : R.Win (.rel .base j j))
    (e : R.Win (.rel .eqN i j)) (k : Nat)
    (p : R.Win (.edge k i)) (q : R.Win (Syn.edge k j).flip) : False := by
  apply ((((R.later u).both (R.later v)).both (R.later e)).both
    ((R.later p).both (R.later q))).elim
  intro n t
  let S := R.stage n
  apply noDual S.sat (S.v k) (S.v i)
  intro w a b h
  have f : (S.v i).f w a = (S.v j).f w a := by
    exact (point_of_empty _ (t.1.1.1.2 w a b h)).trans
      ((congrArg (point w) (t.1.2.2 w a b h)).trans (point_of_empty _ (t.1.1.2.2 w a b h)).symm)
  refine ⟨S.ok k w a b h,(S.ok i w a b h).2,t.2.1.2 w a b h,?_⟩
  rw [f]
  exact t.2.2.2 w a b h
end Road
end Zerm
