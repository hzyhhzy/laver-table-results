import F1PA.RayCut
/-! Synchronization in §6.2. A tail k is specified by its remaining
length u, so that t = start h d k + u. This avoids subtraction and
keeps the model's arithmetic visible. -/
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

def tailRow (z h d k u : M) := block z (start h d k) u
def Q (z a h d i k u : M) :=
  star (size z) a (star (size z) (tailRow z h d k u) (G z h d i))

theorem vG (z h d i : M) : Valid (size z) (G z h d i) := vb _ _ _
theorem vt (z h d k u : M) : Valid (size z) (tailRow z h d k u) := vb _ _ _
theorem vQ (p : Valid (size z) a) (h d i k u : M) :
    Valid (size z) (Q z a h d i k u) := legal p (legal (vt _ _ _ _ _) (vG _ _ _ _))

theorem Q_shift (p : Valid (size z) a) (h d i k u : M) :
    star (size z) (Q z a h d (num 0) k u) (Q z a h d i k u) = Q z a h d (S i) k u := by
  unfold Q
  rw [← ld (last z) p (legal (vt _ _ _ _ _) (vG _ _ _ _)) (legal (vt _ _ _ _ _) (vG _ _ _ _)),
    ← ld (last z) (vt _ _ _ _ _) (vG _ _ _ _) (vG _ _ _ _),shift_G z h d (zero_le i)]

theorem Q_pull (p : Valid (size z) a) (h d i k u : M) :
    Q z a h d i k (add d u) =
      star (size z) (Q z a h d k (S k) u) (Q z a h d i (S k) u) := by
  unfold Q tailRow
  rw [start_next,split,comp_act (last z) (vb _ _ _) (vb _ _ _) (vG _ _ _ _)]
  change star (size z) a (star (size z) (block z _ u) (star (size z) (G z h d k) (G z h d i))) = _
  rw [ld (last z) (vb _ _ _) (vG _ _ _ _) (vG _ _ _ _),
    ld (last z) p (legal (vb _ _ _) (vG _ _ _ _)) (legal (vb _ _ _) (vG _ _ _ _))]

theorem Q_square (p : Valid (size z) a) (h d i k u : M) :
    comp (size z) (Q z a h d i k (add d u)) (Q z a h d k (S k) u) =
      comp (size z) (Q z a h d k (S k) u) (Q z a h d i (S k) u) := by
  rw [Q_pull p,swap (last z) (vQ p _ _ _ _ _) (vQ p _ _ _ _ _)]

theorem Q_update (p : Valid (size z) a) (r : Valid (size z) b) (h d i k u w : M) :
    let path := block z (add (start h d k) u) w
    Q z (comp (size z) b (star (size z) path a)) h d i k (add u w) =
      star (size z) (comp (size z) b path) (Q z a h d i k u) := by
  dsimp only [Q,tailRow]
  rw [split,comp_act (last z) (vb _ _ _) (vb _ _ _) (vG _ _ _ _),
    comp_act (last z) r (legal (vb _ _ _) p) (legal (vb _ _ _) (legal (vb _ _ _) (vG _ _ _ _))),
    comp_act (last z) r (vb _ _ _) (legal p (legal (vb _ _ _) (vG _ _ _ _))),
    ld (last z) (vb _ _ _) p (legal (vb _ _ _) (vG _ _ _ _))]

variable (H : sat (Internal.empty (M:=M)) Tot)

theorem Q_high (p : Valid (size z) a) (k u : M) (l : le (start h d i) j)
    (m : le (critical H (add j d)) z) :
    let f := fun x => act z a (act z (tailRow z h d k u) x)
    act z (Q z a h d i k u) (f (critical H j)) = f (critical H (add j d)) := by
  have n := le_trans (critical_mono H (le_add_right j d)) m
  dsimp only [Q]
  rw [transport p (legal (vt _ _ _ _ _) (vG _ _ _ _)) (act_bound (vt _ _ _ _ _) n),
    transport (vt _ _ _ _ _) (vG _ _ _ _) n,acts_G H l m]

theorem Q_cut (p : Valid (size z) a) (u : M) (hd : lt (num 0) d)
    (l : lt (start h d i) (start h d k)) (m : lt (critical H (start h d i)) z) :
    height (Q z a h d i k u) = act z a (critical H (start h d i)) := by
  unfold Q
  rw [crit_app p (legal (vt _ _ _ _ _) (vG _ _ _ _)),crit_app (vt _ _ _ _ _) (vG _ _ _ _),
    G_cut H hd (le_of_lt m)]
  unfold tailRow; rw [fixed_block H l m]

theorem Q_low (p : Valid (size z) a) (u : M) (l : le (start h d i) j)
    (q : lt (add j d) (start h d k)) (m : lt (critical H (add j d)) z) :
    act z (Q z a h d i k u) (act z a (critical H j)) = act z a (critical H (add j d)) := by
  have e := Q_high H p k u l (le_of_lt m)
  dsimp only [tailRow] at e
  have n := lt_of_le_of_lt (le_add_right j d) q
  have r := lt_of_le_of_lt (critical_mono H (le_add_right j d)) m
  rwa [fixed_block H n r,fixed_block H q m] at e

theorem Q_boundary (p : Valid (size z) a) (u : M) (hd : lt (num 0) d)
    (l : le (start h d i) (start h d k))
    (m : le (critical H (add (start h d (S k)) u)) z) :
    act z (Q z a h d i (S k) u) (act z a (critical H (start h d k))) =
      act z a (critical H (add (start h d (S k)) u)) := by
  have n := le_trans (critical_mono H (le_add_right (start h d (S k)) u)) m
  have n' := n
  rw [start_next] at n'
  have e := Q_high H p (S k) u l n'
  have b : lt (start h d k) (start h d (S k)) := by
    rw [start_next]; exact lt_add_of_pos_right _ hd
  dsimp only [tailRow] at e
  rwa [fixed_block H b (lt_of_lt_of_le (critical_lt H b) n),← start_next,
    acts_block H (le_refl _) m] at e

end
end F1PA.Machine.Ray

