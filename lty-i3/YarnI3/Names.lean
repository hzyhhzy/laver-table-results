import YarnI3.Recipes

/-! Names are finite trees. A demand may request a whole tuple of
outputs. The output addresses of distinct requests are disjoint, and
each input has strictly smaller height than every output. -/
namespace YarnI3
open YarnI3.Dyadic Scene
noncomputable section
set_option maxHeartbeats 1600000
variable {H : Periods} {P : Domain H}

/-- A numerical upper bound for any given finite tuple. -/
def heightBound : {n : Nat} → (Fin n → Nat) → Nat
  | 0,_ => 0
  | _+1,f => max (f 0) (heightBound (fun j => f j.succ))

theorem height_le {n} (x : Fin n → Nat) (i : Fin n) : x i ≤ heightBound x := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [heightBound]
    cases i using Fin.cases with
    | zero => exact Nat.le_max_left ..
    | succ j => exact Nat.le_trans (ih (fun k => x k.succ) j) (Nat.le_max_right ..)

inductive Name (P : Domain H) where
  | initial (k : Nat)
  | take (B : Recipe P) (a : Fin B.arity → Name P) (j : Fin B.arityOut)

namespace Name

def height : Name P → Nat
  | .initial _ => 0
  | .take _ a _ => heightBound (fun j => (a j).height) + 1

end Name

structure Task (P : Domain H) where
  B : Recipe P
  args : Fin B.arity → Name P

abbrev Names (P : Domain H) := P.family (Name P)

namespace Task
variable (u : Task P)

def out (j : Fin u.B.arityOut) := Name.take u.B u.args j
def height := heightBound (fun j => (u.args j).height) + 1

theorem input_lt (i) : (u.args i).height < u.height :=
  Nat.lt_succ_of_le (height_le (fun j => (u.args j).height) i)

theorem output_height (i) : (u.out i).height = u.height := by rw [out,Name.height]; rfl

theorem out_inj {i j} (e : u.out i = u.out j) : i = j := by
  unfold out at e
  cases e
  rfl

theorem unique {u v : Task P} {i j} (e : u.out i = v.out j) : u = v := by
  cases u
  cases v
  simp only [out] at e
  cases e
  rfl

def inputs : Domain.Map (Names P) (P.Vec u.B.arity) := P.reindex u.args

def both : Domain.Map (Names P) ((P.Vec u.B.arity).prod (P.Vec u.B.arityOut)) :=
  fun _ => ⟨fun x => (x ∘ u.args,x ∘ u.out),fun g => ⟨fun _ => g _,fun _ => g _⟩,
    fun _ _ => rfl⟩

def condition := u.B.result.pull u.both

variable {X : Type} (x : Name P → X) (y : Fin u.B.arityOut → X)

open Classical in
def replace (a : Name P) : X :=
  if h : ∃ k, a = u.out k then y (Classical.choose h) else x a

theorem replaced (i) : u.replace x y (u.out i) = y i := by
  have e : ∃ k, u.out i = u.out k := ⟨i,rfl⟩
  rw [replace,dite_eq_left e,← u.out_inj (Classical.choose_spec e)]

theorem stays {v : Task P} (l : v.height ≤ u.height) (i) :
    u.replace x y (v.args i) = x (v.args i) := by
  have no : ¬ ∃ k, v.args i = u.out k := by
    rintro ⟨k,h⟩
    have g := v.input_lt i
    rw [h,u.output_height] at g
    exact Nat.not_lt_of_ge l g
  rw [replace,dite_eq_right no]

theorem disjoint {v : Task P} (l : v ≠ u) (i) :
    u.replace x y (v.out i) = x (v.out i) := by
  have no : ¬ ∃ k, v.out i = u.out k := fun ⟨_,e⟩ => l (unique e)
  rw [replace,dite_eq_right no]

theorem valid {W : Scene H} {i : W.Ix} {s : Nat} {x : (Names P W).α}
    {y : (P.Vec u.B.arityOut W).α} (a : (Names P W).ok i s x)
    (b : (P.Vec u.B.arityOut W).ok i s y) : (Names P W).ok i s (u.replace x y) := by
  intro k
  unfold replace
  split
  · exact b _
  exact a _

end Task
end
end YarnI3
