import F1PA.RaySupply
/-! A positive cell has a distinguished coordinate at 0, followed
by the arguments at 1 through r+1. The paper uses r=5. -/
namespace F1PA.Machine.Ray
open LTF.A.Model
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6800
variable {M : Type} [Ops M] [IsPA M]
variable {a b i j k h m n t u v r z : M} {U V W X Y : M → M}

structure Cell (z r base now : M) (X : M → M) : Prop where
  coordinates : Column z (S r) X
  above : lt base (X (num 0))
  below : lt (X (S r)) now

structure Qualified (z h r : M) (X U : M → M) : Prop where
  room : lt r h
  col : Column z h U
  cell : Cell z r (num 0) (U (num 0)) X
  action : ∃ a, Valid (size z) a ∧ le (X (S (num 0))) (height a) ∧
    (∀ j, le j r → act z a (X (S j)) = U j) ∧ le (act z a (U r)) (U (S r))

namespace Qualified
theorem later (p : Qualified z h r X U) (q : Edge z h U V) :
    Qualified z h r X V := by
  have l := p.room
  have g := lt_of_le_of_lt (q.left.high (zero_le h)) q.gap
  obtain ⟨a,v,u,k,e⟩ := p.action
  obtain ⟨b,w,t,j,s⟩ := q.witness r l
  refine ⟨l,q.right,⟨p.cell.coordinates,p.cell.above,lt_trans p.cell.below g⟩,
    _,legal w v,?_,?_,?_⟩
  · rw [crit_app w v]; exact le_trans u (expansive w (bound v))
  · intro x xr
    have d := p.cell.coordinates.high (lt_succ.mp (succ_lt_succ (lt_succ.mpr xr)))
    have fx := fixed w (lt_of_le_of_lt d (lt_of_lt_of_le p.cell.below t))
    have y := transport w v (le_trans d (le_of_lt p.cell.coordinates.room))
    rwa [fx,k _ xr,j _ xr] at y
  have d := le_trans e (le_trans (q.left.high (succ_le_of_lt l))
    (le_trans (le_of_lt q.gap) (q.right.mono (zero_le r) (le_of_lt l))))
  have y := transport w v (le_of_lt (p.col.inRange (le_of_lt l)))
  rw [j _ (le_refl _)] at y
  rw [y]
  exact le_trans (monotone w d (le_of_lt (q.right.inRange (le_of_lt l)))) s
end Qualified
end
end F1PA.Machine.Ray
