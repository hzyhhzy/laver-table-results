import YarnI3.Sources

/-! Future entries indexed by all numbers of the target stage. Insertion fixes the whole table, including newly available entries. -/
namespace YarnI3.Label
open YarnI3.Dyadic F1PA.Machine LTF.HUGE.Finite Scene
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 10000
variable {H : Periods} {W : Scene H} {i j k : W.Ix} {u v w : Nat} {P : Domain H}
  {F : Clause P} {x x' y y' z : Label W} {U V T : Col} {b : Bool}
  {D : W.Route i j} {E : W.Route j k} {L M Q : W.Local i}

structure Fields (i : W.Ix) (u : Nat) where
  room : u < W.cap i
  entry : ∀ {j} (D : W.Route i j) {v}, Slot D u v → ∀ n, n ≤ W.d j → Label W
  valid : ∀ {j} {D : W.Route i j} {v} (s : Slot D u v) {n} (l : n ≤ W.d j),
    ok j v (entry D s n l)
  carry : ∀ {j k} {D : W.Route i j} {E : W.Route j k} {v w} (s : Slot D u v) (t : Slot E v w)
    {n} (l : n ≤ W.d j), move E v w (entry D s n l) =
      entry (D.thenDo E) (s.comp t) n (Nat.le_trans l E.depth)
  insert : ∀ {j k} {D : W.Route i j} {E : W.Route j k} {A : W.Local j} {v w r}
    (s : Slot D u v) (t : Slot A v w) (_f : A.Fixes v) (q : Slot E w r)
    {n} (l : n ≤ W.d k),
    entry ((D.thenDo A).thenDo E) ((s.comp t).comp q) n l =
      entry (D.thenDo E) (s.comp (q.back t.inc)) n l

namespace Fields
variable {n : Nat} (a : Fields i u)

theorem congruent {D D' : W.Route i j} (e : D = D') {s : Slot D u v} {t : Slot D' u v}
    {l : n ≤ W.d j} : a.entry D s n l = a.entry D' t n l := by subst D'; rfl

theorem ext {a b : Fields i u} (h : ∀ {j} (D : W.Route i j) {v} (s : Slot D u v)
    (n : Nat) (l : n ≤ W.d j), a.entry D s n l = b.entry D s n l) : a = b := by
  have e : @a.entry = @b.entry := by
    funext j D v s n l
    exact h D s n l
  cases a
  cases b
  simp only at e
  subst_vars
  rfl

def shift (s : Slot D u v) : Fields j v where
  room := s.room
  entry E _ t n l := a.entry (D.thenDo E) (s.comp t) n l
  valid t _ l := a.valid (s.comp t) l
  carry t q _ l := (a.carry (s.comp t) q l).trans (a.congruent (Route.assoc _ _ _))
  insert := by
    intro m k E B A w r z t g f q n l
    refine Eq.trans ?_ (Eq.trans (a.insert (s.comp t) g f q l) ?_)
    · exact a.congruent (by simp only [Route.assoc])
    exact a.congruent (Route.assoc _ _ _)

@[simp] theorem id (s : Slot (Route.refl i) u u) : a.shift s = a :=
  ext fun _ _ _ _ _ => a.congruent (Route.id_first _)

theorem chain (s : Slot D u v) (t : Slot E v w) :
    (a.shift s).shift t = a.shift (s.comp t) :=
  ext fun _ _ _ _ _ => a.congruent (Route.assoc _ _ _).symm

theorem fixed (s : Slot L u v) (f : L.Fixes u) :
    a.shift s = a.shift (Slot.extend s.inc s.room) := by
  apply ext
  intro j D w t n l
  exact (a.congruent (congrArg (fun A => A.thenDo D) (Route.id_first L).symm)).trans
    (a.insert (Slot.refl a.room) s f t l)

def now (n : Nat) (l : n ≤ W.d i) := a.entry (Route.refl i) (Slot.refl a.room) n l

theorem now_ok (l : n ≤ W.d i) : ok i u (a.now n l) := a.valid _ _

theorem read_shift (s : Slot D u v) (l : n ≤ W.d j) :
    (a.shift s).now n l = a.entry D s n l := a.congruent (Route.id_last _)

theorem read_old (s : Slot D u v) (l : n ≤ W.d i) :
    (a.shift s).now n (Nat.le_trans l D.depth) = move D u v (a.now n l) := by
  unfold now
  rw [a.carry (Slot.refl a.room) s l]
  exact a.congruent ((Route.id_last _).trans (Route.id_first _).symm)

end Fields

end
end YarnI3.Label
