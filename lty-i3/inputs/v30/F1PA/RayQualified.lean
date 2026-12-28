import F1PA.RayEarly
/-! The cells use the first seven coordinates when r=5. -/
namespace F1PA.Machine.Ray
open LTF.A.Model
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6800
variable {M : Type} [Ops M] [IsPA M]
variable {a b i j k h m n t u v r z : M} {U W X Y : M → M}

variable (H : sat (Internal.empty (M:=M)) Tot)

theorem positive_cell (e : lt r h) (m : lt (V H h (S j) h) z) :
    Cell z r (critical H h) (V H h (S j) (num 0)) (V H h j) := by
  have p := consecutive H m
  exact ⟨p.left.lower (succ_le_of_lt e),critical_lt H (idx_high ..),
    lt_of_le_of_lt (p.left.high (succ_le_of_lt e)) p.gap⟩

theorem qualified (r : Nat) (e : lt (num r) h) (m : lt (V H h (S j) h) z) :
    Qualified z h (num r) (V H h j) (V H h (S j)) := by
  have g := lt_of_le_of_lt (Vle H h h (zero_le (S j))) m
  have p := base H g
  have y := colV H m
  have d := succ_le_of_lt (lt_of_le_of_lt (zero_le _) e)
  have q := positive_cell H e m
  obtain ⟨a,v,t,f,k⟩ := initial_action H r e g
  obtain ⟨b,w,u,l⟩ := pushing H m
  refine ⟨e,y,⟨q.coordinates,lt_of_le_of_lt (zero_le _) q.above,q.below⟩,
    _,legal w v,?_,?_,?_⟩
  · rw [crit_app w v,← u _ d]
    exact monotone w t (bound v)
  · intro i m
    have h' := succ_le_of_lt (lt_of_le_of_lt m e)
    rw [← u _ h',transport w v (le_of_lt (p.left.inRange h')),f _ m,
      l _ (le_trans m (le_of_lt e))]
  rw [← l _ (le_of_lt e),transport w v (le_of_lt (p.right.inRange (le_of_lt e))),
    ← l _ (succ_le_of_lt e)]
  exact monotone w (le_of_lt k) (le_of_lt (p.right.inRange (succ_le_of_lt e)))

theorem earlier_cell (r : Nat) (e : lt (num r) h) (l : lt j k) (m : lt (V H h k h) z) :
    Qualified z h (num r) (V H h j) (V H h k) := by
  have t := succ_le_of_lt l
  have p := qualified H r e (lt_of_le_of_lt (Vle H h h t) m)
  rcases t with d|d
  · exact p.later (any_edge H d m)
  subst k
  exact p

theorem ordered_cells (e : lt r h) (l : lt j k) (m : lt (V H h k h) z) :
    lt (V H h j (S r)) (V H h k (num 0)) :=
  lt_of_le_of_lt ((any_edge H l m).left.high (succ_le_of_lt e)) (any_edge H l m).gap
end
end F1PA.Machine.Ray
