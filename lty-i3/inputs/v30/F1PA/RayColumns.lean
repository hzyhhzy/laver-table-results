import F1PA.RayEdge
/-! Internally long chains of columns with witnesses (1). Here V j
denotes B_(j+1), leaving the unshifted base B separate. -/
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

def idx (h j i : M) := add (dest h i) (mul j (delta h h))

theorem idx_first (h j : M) : idx h j (num 0) = start h (delta h h) j := by
  unfold idx dest start; rw [zero_add,delta_zero]

theorem idx_last (h j : M) : idx h j h = add h (mul (S j) (delta h h)) := by
  unfold idx dest; rw [succ_mul,add_assoc,add_comm (delta h h)]

theorem idx_zero (h i : M) : idx h (num 0) i = dest h i := by
  unfold idx; rw [zero_mul,add_zero]

theorem idx_next (h j i : M) : idx h (S j) i = add (idx h j i) (delta h h) := by
  unfold idx; rw [succ_mul,add_assoc]

theorem idx_high (h j i : M) : lt h (idx h j i) := by
  have m := dest_mono h (zero_le i)
  unfold dest at m
  rw [delta_zero,zero_add] at m
  exact lt_of_lt_of_le (lt_succ_self h) (le_trans m (le_add_right _ _))

theorem idx_mono (h j : M) (l : le i k) : le (idx h j i) (idx h j k) :=
  add_le_add_right (dest_mono h l) _

theorem idx_time (h i : M) (l : le j k) : le (idx h j i) (idx h k i) :=
  add_le_add_left (mul_le_mul_right l _) _

theorem idx_gap (h j : M) : S (idx h j h) = idx h (S j) (num 0) := by
  rw [idx_last,idx_first]; unfold start; rw [succ_add]

variable (H : sat (Internal.empty (M:=M)) Tot)

def V (h j i : M) := critical H (idx h j i)

theorem colV (m : lt (V H h j h) z) : Column z h (V H h j) :=
  ⟨m,fun _ _ l _ => critical_lt H (add_lt_add_right (dest_lt h l) _)⟩

theorem V0 (h i : M) : V H h (num 0) i = critical H (dest h i) := by
  unfold V; rw [idx_zero]

theorem Vle (h i : M) (l : le j k) : le (V H h j i) (V H h k i) :=
  critical_mono H (idx_time h i l)

theorem base (m : lt (V H h (num 0) h) z) :
    Edge z h (critical H) (V H h (num 0)) := by
  have q := colV H m
  have g := critical_lt H (idx_high h (num 0) (num 0))
  refine ⟨⟨lt_trans g (q.inRange (zero_le h)),fun _ _ e _ => critical_lt H e⟩,q,g,?_⟩
  intro i l
  obtain ⟨w,v,p,r⟩ := covering H z h i
  refine ⟨w,v,by rw [critical_zero]; exact zero_le _,?_,?_⟩
  · intro j e
    have n := q.inRange (le_trans e (le_of_lt l))
    rw [V0] at n ⊢
    exact p _ e n
  have n := q.inRange (succ_le_of_lt l)
  rw [V0,dest_next] at n
  rw [V0,V0,dest_next,r _ (le_of_lt (dest_pos h i)) n]
  exact le_refl _

theorem pushing (m : lt (V H h (S j) h) z) :
    ∃ a, Valid (size z) a ∧
      (∀ i, le i h → act z a (critical H i) = V H h j i) ∧
      (∀ i, le i h → act z a (V H h (num 0) i) = V H h (S j) i) := by
  have q := colV H m
  have p := colV H (lt_of_le_of_lt (Vle H h h (le_of_lt (lt_succ_self j))) m)
  have u := base H (lt_of_le_of_lt (Vle H h h (zero_le (S j))) m)
  obtain ⟨w,v,f,g⟩ := covering H z h h
  let t := mul j (delta h h)
  let r := block z h t
  have a : Valid (size z) r := vb _ _ _
  refine ⟨_,cvalid a v,?_,?_⟩
  · intro i l
    have n := u.right.inRange l
    rw [V0] at n
    rw [act_comp a v (le_of_lt (u.left.inRange l)),f _ l n]
    have k := idx_high h (num 0) i
    rw [idx_zero] at k
    exact acts_block H (le_of_lt k) (le_of_lt (p.inRange l))
  intro i l
  have n := q.inRange l
  unfold V at n ⊢
  rw [idx_zero,act_comp a v (by rw [← V0]; exact le_of_lt (u.right.inRange l))]
  have e : idx h (S j) i = add (add (dest h i) (delta h h)) t := by
    rw [idx_next]; unfold idx t; rw [add_assoc,add_assoc,add_comm (delta h h)]
  rw [e] at n ⊢
  have k := idx_high h (num 0) i
  rw [idx_zero] at k
  have l' := le_trans (le_of_lt k) (le_add_right (dest h i) (delta h h))
  have s := lt_of_le_of_lt (critical_mono H (le_add_right _ t)) n
  rw [g _ (le_of_lt k) s]
  exact acts_block H l' (le_of_lt n)

theorem consecutive (m : lt (V H h (S j) h) z) :
    Edge z h (V H h j) (V H h (S j)) := by
  obtain ⟨a,v,p,q⟩ := pushing H m
  have u := base H (lt_of_le_of_lt (Vle H h h (zero_le (S j))) m)
  exact u.carry v p q m

theorem chain (h n : M) :
    ∃ z, Edge z h (critical H) (V H h (num 0)) ∧
      (∀ j, lt j n → Edge z h (V H h j) (V H h (S j))) ∧
      (∀ j, le j n → Column z h (V H h j)) := by
  have g := fun j (l : le j n) => lt_succ.mpr (Vle H h h l)
  exact ⟨S (V H h n h),base H (g _ (zero_le _)),fun _ l => consecutive H (g _
    (succ_le_of_lt l)),fun _ l => colV H (g _ l)⟩

end
end F1PA.Machine.Ray


