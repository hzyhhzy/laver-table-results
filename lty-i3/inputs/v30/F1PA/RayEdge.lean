import F1PA.RayPrefix
/-! Internal-height columns and the position-dependent witnesses (1).
The row at index i is the witness for position i+1. -/
namespace F1PA.Machine.Ray
open LTF.A.Model hiding slot
open LTF.A.Model.Sequence
open F1PA.Internal (dt_tag2 dt_tag4)
open F1PA.Reading (dt_tag3)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000
variable {M : Type} [Ops M] {a b c d e f g h i j k l m o p q s t u v w x y z : M} {n : Nat}

variable [IsPA M]
variable {U V W X Y : M → M}

structure Column (z h : M) (U : M → M) : Prop where
  room : lt (U h) z
  ordered : ∀ i j, lt i j → le j h → lt (U i) (U j)

omit [IsPA M] in
theorem Column.mono (p : Column z h U) (l : le i j) (m : le j h) : le (U i) (U j) := by
  rcases l with l|l
  · exact le_of_lt (p.ordered _ _ l m)
  subst i; exact le_refl _

omit [IsPA M] in
theorem Column.high (p : Column z h U) (l : le i h) : le (U i) (U h) :=
  p.mono l (le_refl _)

theorem Column.inRange (p : Column z h U) (l : le i h) : lt (U i) z :=
  lt_of_le_of_lt (p.high l) p.room

theorem Column.image (p : Column z h U) (r : Valid (size z) a)
    (e : ∀ i, le i h → act z a (U i) = V i) (l : lt (V h) z) : Column z h V := by
  refine ⟨l,?_⟩
  intro i j ij jh
  have m := monotone r (p.high jh) (le_of_lt p.room)
  rw [e h (le_refl _)] at m
  rw [← e i (le_trans (le_of_lt ij) jh),← e j jh]
  exact strict r (p.ordered _ _ ij jh) (le_of_lt (p.inRange jh)) (lt_of_le_of_lt m l)

structure Edge (z h : M) (U V : M → M) : Prop where
  left : Column z h U
  right : Column z h V
  gap : lt (U h) (V (num 0))
  witness : ∀ i, lt i h → ∃ a, Valid (size z) a ∧ le (U (num 0)) (height a) ∧
    (∀ j, le j i → act z a (U j) = V j) ∧ le (act z a (V i)) (V (S i))

theorem Edge.carry (p : Edge z h U V) (r : Valid (size z) a)
    (f : ∀ i, le i h → act z a (U i) = X i)
    (g : ∀ i, le i h → act z a (V i) = Y i)
    (l : lt (Y h) z) : Edge z h X Y := by
  have y := p.right.image r g l
  have m : lt (X h) (Y (num 0)) := by
    rw [← f _ (le_refl _),← g _ (zero_le h)]
    apply strict r p.gap (le_of_lt (p.right.inRange (zero_le h)))
    rw [g _ (zero_le h)]; exact y.inRange (zero_le h)
  refine ⟨p.left.image r f (lt_trans m (y.inRange (zero_le h))),y,m,?_⟩
  intro i ih
  obtain ⟨b,v,u,k,e⟩ := p.witness i ih
  refine ⟨_,legal r v,?_,?_,?_⟩
  · rw [crit_app r v,← f _ (zero_le h)]; exact monotone r u (bound v)
  · intro j ji
    have jh := le_trans ji (le_of_lt ih)
    rw [← f _ jh,transport r v (le_of_lt (p.left.inRange jh)),k _ ji,g _ jh]
  rw [← g _ (le_of_lt ih),transport r v (le_of_lt (p.right.inRange (le_of_lt ih))),
    ← g _ (succ_le_of_lt ih)]
  exact monotone r e (le_of_lt (p.right.inRange (succ_le_of_lt ih)))

theorem Edge.trans (p : Edge z h U V) (q : Edge z h V W) : Edge z h U W := by
  have m := lt_of_lt_of_le p.gap (q.left.high (zero_le h))
  refine ⟨p.left,q.right,lt_trans m q.gap,?_⟩
  intro i ih
  obtain ⟨a,v,u,k,e⟩ := p.witness i ih
  obtain ⟨b,w,t,j,r⟩ := q.witness i ih
  refine ⟨_,legal w v,?_,?_,?_⟩
  · rw [crit_app w v]; exact le_trans u (expansive w (bound v))
  · intro x xi
    have xh := le_trans xi (le_of_lt ih)
    have fx := fixed w (lt_of_lt_of_le (lt_of_le_of_lt (p.left.high xh) p.gap) t)
    have g := transport w v (le_of_lt (p.left.inRange xh))
    rwa [fx,k _ xi,j _ xi] at g
  have bnd := le_of_lt (p.right.inRange (le_of_lt ih))
  have n := le_trans e (le_trans (q.left.high (succ_le_of_lt ih))
    (le_trans (le_of_lt q.gap) (q.right.mono (zero_le i) (le_of_lt ih))))
  have l := le_trans (monotone w n (le_of_lt (q.right.inRange (le_of_lt ih)))) r
  have s := transport w v bnd
  rw [j _ (le_refl _)] at s
  rw [s]; exact l

end
end F1PA.Machine.Ray

