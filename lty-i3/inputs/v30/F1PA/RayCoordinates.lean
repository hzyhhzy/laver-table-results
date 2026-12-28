import F1PA.RayResidues
/-! Coordinate form of (2b). At the boundary the target is represented
using the original start m and its remaining length v. Thus the result
applies to every coordinate of a cell, not just its first cut. -/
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

theorem idx_before (l : lt j k) (r : le x h) :
    lt (idx h j x) (start h (delta h h) k) := by
  have n := idx_time h (num 0) (succ_le_of_lt l)
  rw [← idx_gap,idx_first] at n
  exact lt_of_le_of_lt (idx_mono h j r) (lt_of_lt_of_le (lt_succ_self _) n)

theorem idx_after (h x : M) (l : le i j) :
    le (start h (delta h h) i) (idx h j x) := by
  rw [← idx_first]
  exact le_trans (idx_time _ _ l) (idx_mono _ _ (zero_le _))

theorem idx_align (f : add (start h (delta h h) k) u = add (start h (delta h h) m) v)
    (x : M) : add (idx h k x) u = add (idx h m x) v := by
  unfold start at f
  rw [add_assoc,add_assoc] at f
  unfold idx
  rw [add_assoc,add_assoc,add_left_cancel f]

variable (H : sat (Internal.empty (M:=M)) Tot)

theorem Q_column (p : Valid (size z) a) (k u x : M) (l : le i j)
    (r : le (V H h (S j) x) z) :
    let f := fun y => act z a (act z (tailRow z h (delta h h) k u) y)
    act z (Q z a h (delta h h) i k u) (f (V H h j x)) = f (V H h (S j) x) := by
  unfold V at r ⊢
  rw [idx_next] at r ⊢
  exact Q_high H p k u (idx_after h x l) r

theorem Q_advance (p : Valid (size z) a) (u : M) (l : le i j) (e : lt j k)
    (r : le x h) (n : lt (V H h (S j) x) z) :
    act z (Q z a h (delta h h) i k u) (act z a (V H h j x)) =
      act z a (act z (tailRow z h (delta h h) k u) (V H h (S j) x)) := by
  have g := Q_column H p k u x l (le_of_lt n)
  have m := lt_of_le_of_lt (Vle H h x (le_of_lt (lt_succ_self j))) n
  dsimp only [V,tailRow] at g
  rw [fixed_block H (idx_before e r) m] at g
  exact g

theorem Q_cell (p : Valid (size z) a) (u : M) (l : le i j) (e : lt (S j) k)
    (r : le x h) (n : lt (V H h (S j) x) z) :
    act z (Q z a h (delta h h) i k u) (act z a (V H h j x)) =
      act z a (V H h (S j) x) := by
  rw [Q_advance H p u l (lt_trans (lt_succ_self j) e) r n]
  unfold V tailRow
  rw [fixed_block H (idx_before e r) n]

theorem Q_last_cell (p : Valid (size z) a) (l : le i j)
    (f : add (start h (delta h h) (S j)) u = add (start h (delta h h) m) v)
    (r : le x h) (n : lt (critical H (add (idx h m x) v)) z) :
    act z (Q z a h (delta h h) i (S j) u) (act z a (V H h j x)) =
      act z a (act z (tailRow z h (delta h h) m v) (V H h m x)) := by
  have w := n
  rw [← idx_align f x] at w
  have b := lt_of_le_of_lt (critical_mono H (le_add_right (idx h (S j) x) u)) w
  rw [Q_advance H p u l (lt_succ_self j) r b]
  unfold V tailRow
  rw [acts_block H (idx_after h x (le_refl (S j))) (le_of_lt w),
      acts_block H (idx_after h x (le_refl m)) (le_of_lt n),idx_align f x]

theorem Q_first_cut (p : Valid (size z) a) (u : M) (l : lt i k)
    (n : lt (V H h i (num 0)) z) :
    height (Q z a h (delta h h) i k u) = act z a (V H h i (num 0)) := by
  have e := idx_before l (zero_le h)
  unfold V at n ⊢
  rw [idx_first] at e n ⊢
  exact Q_cut H p u (delta_pos _ _) e n

theorem P_first_cut (p : Valid (size z) a) (u : M)
    (n : le (V H h m (num 0)) z) :
    height (Q z a h (delta h h) m m u) =
      act z a (act z (tailRow z h (delta h h) m u) (V H h m (num 0))) := by
  unfold V at n ⊢
  rw [idx_first] at n ⊢
  unfold Q
  rw [crit_app p (legal (vt _ _ _ _ _) (vG _ _ _ _)),crit_app (vt _ _ _ _ _) (vG _ _ _ _),
    G_cut H (delta_pos _ _) n]

end
end F1PA.Machine.Ray

