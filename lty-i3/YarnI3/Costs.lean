import YarnI3.Clauses

/-! Uniformity in the stage, its table height and every admissible
choice of parameters. A contradiction can use a fresh crossing at any
later stage. The digit lower bound is retained throughout compression. -/
namespace YarnI3.Label
open YarnI3.Dyadic F1PA.Machine LTF.HUGE.Finite Scene
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 8000
variable {H : Periods} {W : Scene H} {i j k : W.Ix} {u v w : Nat}
  {x x' y y' z z' : Label W} {U V : Col} {b : Bool}
  {D : W.Route i j} {E : W.Route j k} {L : W.Local i}

variable {P : Domain H}

namespace Clause
variable (F : Clause P)

def counter (b : Bool) := F.route.both (((F.B b).pull (pick P 0)).both
  ((F.KB b).pull (pick P 6)))

theorem excludes (b : Bool) (q : Profile (inputs P)) :
    ¬ q.sees (F.counter b) := by
  intro h
  obtain ⟨g,y⟩ := (q.conj _ _).mp h
  obtain ⟨a,z⟩ := (q.conj _ _).mp y
  exact ((q.project (pick P 6)).reject (F.B b)).mp z (F.last g b a)

def Bounded (n : Nat) :=
  ∀ b, (F.counter b).rank ≤ n ∧ ∀ m, n ≤ m → ∀ o : Instance (inputs P) m, ¬ o.Sees (F.counter b)

theorem bounded : ∃ n, F.Bounded n := by
  have q (b : Bool) := (F.counter b).side.cost fun u t => F.excludes b u ((u.has_iff _).mp t)
  obtain ⟨m,l⟩ := q true
  obtain ⟨n,r⟩ := q false
  refine ⟨m+n+(F.counter true).rank+(F.counter false).rank,?_⟩
  intro b
  cases b
  · exact ⟨by omega,fun j h => r j (by omega)⟩
  · exact ⟨by omega,fun j h => l j (by omega)⟩

def cost := Classical.choose F.bounded
theorem bound : F.Bounded F.cost := Classical.choose_spec F.bounded

theorem discharge {n : Nat} {C : Nat → Col} {p : (P W).α} {X : Road W}
    (m : F.cost ≤ n) (high : n ≤ W.h) (wide : n ≤ W.d i) (t : Block W i n C)
    (h : (P W).ok i (C 0 0) p) (a : (F.active.test W).holds i (C 0) p)
    (f : walks i (C 0) X)
    (g : ((F.B b).test W).holds i (C 0) (p,X 0))
    (r : ((F.KB b).test W).holds i (C 0) (p,X 6)) : False :=
  (F.bound b).2 n m ⟨W,i,C,(p,X),high,wide,t,h,fun k => (f.1 k).ok⟩
    ⟨Nat.le_trans (F.bound b).1 (Nat.le_trans m high),⟨a,f⟩,g,r⟩

theorem close {n : Nat} {C : Nat → Col} {p : (P W).α} {X : Road W} {e : Duo W}
    (m : F.cost ≤ n) (high : n ≤ W.h) (wide : n ≤ W.d i) (t : Block W i n C)
    (h : (P W).ok i (C 0 0) p) (a : (F.active.test W).holds i (C 0) p)
    (f : From i (C 0) e X) (j : (Pair H W).ok i (C 0 0) e)
    (g : ((F.B b).test W).holds i (C 0) (p,e))
    (r : ((F.KB b).test W).holds i (C 0) (p,X 6)) : False := by
  have s := (F.bound b).1
  change max F.route.rank (max (F.B b).rank (F.KB b).rank) ≤ F.cost at s
  exact F.discharge m high wide t h a f.2
    (F.grow h j (f.2.1 0).ok f.1 (lower (t.1 0 (Nat.zero_le _)).column (by omega)) g) r

end Clause

end
end YarnI3.Label
