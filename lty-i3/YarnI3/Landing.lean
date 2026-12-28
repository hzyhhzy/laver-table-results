import YarnI3.PlotReading

/-! A joint condition on the two precomputed tables. It retains every edge from the last early column to the remaining tail. -/
namespace YarnI3
open YarnI3.Dyadic F1PA.Machine Scene LTF.HUGE.Finite Label
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {H : Periods} {P Q S T : Domain H} {W : Scene H} {i j k : W.Ix}
  {n m a q : Nat} {C : Nat → Nat → Nat} {D : W.Route i j} {E : W.Route j k}

namespace ArrayRows
variable {G : Matrix H} {b : Bool} {U V : Col}

structure Landing (G : Matrix H) (j : W.Ix) (n : Nat) (C : Nat → Col) (R : Roster j)
    (T : Bool → Table W) where
  i : W.Ix
  A : Plot G i
  path : W.Route i j
  rows : R = (book i).push path
  slot : Slot path (A.U 0) (C 0 0)
  links : ∀ a, a ≤ n → Ray.Edge (W.cap j) W.h (path.go ∘ early G i (cost G)) (C a)
  records : ∀ b, T b = A.seen path (C 0 0) b
  good : ∀ b, Table.available j (C 0) (T b)

namespace Landing
variable {R : Roster j} {T : Bool → Table W} (p : Landing G j n C R T)

theorem row (q) : R.now q = (book p.i).row p.path q := by
  exact (congrArg (fun x => Roster.now x q) p.rows).trans (Roster.now_push ..)

theorem room : Room p.path (G.extra+6) := p.A.space p.slot.low

theorem read (l : q ≤ W.d j) (b : Bool) :
    G.F.Witness (R.now q) (C 0) () (src G p.path b) (dst G p.path b q) ((T b).get q) := by
  rw [p.records,p.row]
  exact p.A.read p.slot (p.links 0 (Nat.zero_le _)) l b

def tail (g : Block W j n C) (l : a+m ≤ n) :
    Landing G j m (fun z => C (a+z)) R
      (fun b => Table.go (Route.refl j) (C 0 0) (C a 0) (T b)) := by
  have s := Block.slot g (show a ≤ n by omega)
  refine ⟨p.i,p.A,p.path,p.rows,p.slot.via s.inc s.room,fun z t => p.links _ (by omega),?_,?_⟩
  · intro b
    rw [p.records,p.A.seen_move p.slot s,Route.id_last,Nat.add_zero]
  intro b
  have h : Table.valid j (C 0 0) (T b) := by rw [p.records b]; exact p.A.seen_ok p.slot b
  change Table.available j (C a) _
  rcases Nat.eq_zero_or_pos a with rfl|u
  · have e : Table.go (Route.refl j) (C 0 0) (C 0 0) (T b) = T b :=
      (Table.space H W).stay h s.source
    rw [e]
    intro m; exact p.good b
  exact ((Table.admissibleRequest H).test W).pass (g.2 0 a u (by omega)) p.A.six h (p.good b)

def image (E : W.Route j k) (g : Block W j n C) (l : E.go (C n W.h) < W.cap k) :
    Landing G k n (fun z => E.go ∘ C z) (R.push E)
      (fun b => Table.go E (C 0 0) (E.go (C 0 0)) (T b)) := by
  have s := Block.entry g l
  refine ⟨p.i,p.A,p.path.thenDo E,(congrArg (fun x => Roster.push x E) p.rows).trans (Roster.chain ..),p.slot.comp s,?_,?_,?_⟩
  · intro a h
    exact replace_edge (carry_edge E (p.links a h) (E.take l (g.below h (Nat.le_refl _))))
      (fun _ _ => (p.path.chain E _).symm) (fun _ _ => rfl)
  · intro b
    rw [p.records,p.A.seen_move p.slot s]
    rfl
  intro b
  have h : Table.valid j (C 0 0) (T b) := by rw [p.records b]; exact p.A.seen_ok p.slot b
  intro m
  exact Table.transfer h ((Step.arrive (g.1 0 (Nat.zero_le _)).column
    (E.take l (g.below (Nat.zero_le _) (Nat.le_refl _)))).short p.A.six) (p.good b)

end Landing

def demand (G : Matrix H) : Marked ((Table.space H).family Bool) where
  holds := fun _ i n C R x => Nonempty (Landing G i n C R x)
  tail := fun g _ _ h l => h.elim fun p => ⟨p.tail g l⟩
  image := fun D g _ _ h l => h.elim fun p => ⟨p.image D g l⟩

end ArrayRows

end
end YarnI3
