import F1PA.RayLevels

/-! Order properties of the actions. Beneath an unsaturated image,
strict growth comes from growth of the first period of positive columns. -/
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

theorem above (p : Look (size z) a b c) : le (height b) (height c) := by
  let P := fun z : M => ∀ a b c, Look (size z) a b c → le (height b) (height c)
  have dp : Definable P := by
    unfold Definable P
    apply dp_all; apply dp_all; apply dp_all
    apply dp_imp (dp_look (dt_size (dt_var 3)) (dt_var 2) (dt_var 1) (dt_var 0))
    exact (var 1).height.le (var 0).height
  suffices P z from this _ _ _ p
  apply induction_on z dp
  · intro a b c g; exact le_trans (bound g.right) (zero_le _)
  intro k ih a b c g
  rcases bound g.right with h|h
  · obtain ⟨_,u⟩ := red_half g.left
    obtain ⟨_,v⟩ := red_half g.right
    obtain ⟨_,w,j⟩ := project g u v
    rw [red_eq v (lt_succ.mp h)]
    exact le_trans (ih _ _ _ j) (red_le w)
  have l := (sat_iff g.right).mp h
  subst b
  rw [g.unique (last _ _ g.left)]; exact le_refl _

theorem expansive (v : Valid (size z) a) (l : le x z) : le x (act z a x) := by
  have h := above (lookup v (vpow l))
  rwa [height_size] at h

theorem increasing (v : Valid (size z) a) (b : M) (l : lt b (size z))
    (p : lt (num 0) b) (h : lt (star (size z) a b) (size z)) :
    lt (star (size z) a b) (star (size z) a (S b)) := by
  have w : Valid (size z) b := ⟨p,le_of_lt l⟩
  rw [stepR (last z) v w l]
  exact grow (legal v w) (legal v (Valid.one v.pos)) h

theorem first_growth (q : Look (size z) a (size j) y) (h : lt y (size z))
    (p : Look (size z) a b c) (l : lt b (size j)) : lt c y := by
  let P := fun x => lt b x → lt (star (size z) a b) (star (size z) a x)
  have dp : Definable P := dp_imp (dp_lt (dt_const _) (dt_var 0))
    ((con _).lt (Graph.star _ (con _) (var 0)))
  have ny : ∀ x, Valid (size j) x → lt (star (size z) a x) (size z) := by
    intro x u
    have w := lookup q.left (show Valid (size z) x from ⟨u.1,le_trans u.2 q.right.2⟩)
    exact w.bounds.2.resolve_right fun e => no_early_return q h u.2 (by rwa [e] at w)
  rw [p.unique (lookup p.left p.right),q.unique (lookup q.left q.right)]
  suffices P (size j) from this l
  apply up dp _ _ (Valid.top (two_pow_pos _))
  · intro f; exact (not_lt_of_le (one_le p.right.1) f).elim
  intro x u e ih f
  have k := increasing q.left x (lt_of_lt_of_le e q.right.2) u.1 (ny x u)
  rcases lt_succ.mp f with m|m
  · exact lt_trans (ih m) k
  subst x; exact k

theorem from_half (r : Red (size z) a (size z)) (l : lt a (size (S z))) :
    a = size z := by
  rcases r.2 with e|e
  · exact e
  rw [e,show size (S z) = add (size z) (size z) from two_pow_succ _] at l
  exact (lt_irrefl _ l).elim

theorem order (ij : lt i j) (p : Look (size z) a (size i) c)
    (q : Look (size z) a (size j) y) (h : lt y (size z)) : lt (height c) (height y) := by
  let P := fun z => ∀ a c y, Look (size z) a (size i) c → Look (size z) a (size j) y →
    lt y (size z) → lt (height c) (height y)
  have dp : Definable P := by
    unfold Definable P
    apply dp_all; apply dp_all; apply dp_all
    apply dp_imp (dp_look (dt_size (dt_var 3)) (dt_var 2) (dt_const _) (dt_var 1))
    apply dp_imp (dp_look (dt_size (dt_var 3)) (dt_var 2) (dt_const _) (dt_var 0))
    apply dp_imp (dp_lt (dt_var 0) (dt_size (dt_var 3)))
    exact (var 1).height.lt (var 0).height
  suffices P z from this _ _ _ p q h
  apply induction_on z dp
  · intro a c y _ q h; exact (not_lt_zero _ ((small q.bounds).mpr h)).elim
  intro k ih a c y p q h
  have u := above q
  rw [height_size] at u
  have jk := lt_succ.mp (lt_of_le_of_lt u ((small q.bounds).mpr h))
  obtain ⟨_,r⟩ := red_half q.left
  obtain ⟨_,t,qn⟩ := project q r (red_small (vpow jk))
  obtain ⟨_,w,pn⟩ := project p r (red_small (vpow (le_trans (le_of_lt ij) jk)))
  rcases qn.bounds.2 with l|l
  · have e := ih _ _ _ pn qn l
    rw [red_low w (lt_of_lt_of_le e (bound qn.bounds))]
    exact lt_of_lt_of_le e (red_le t)
  rw [l] at t
  have eq := from_half t h
  have ce := first_growth q h p (pow_lt_pow_two ij)
  rw [eq] at ce ⊢
  rw [height_size]
  exact (small ⟨p.bounds.1,le_of_lt ce⟩).mpr ce

theorem strict (v : Valid (size z) a) (ij : lt i j) (l : le j z)
    (h : lt (act z a j) z) : lt (act z a i) (act z a j) := by
  have w := lookup v (vpow l)
  exact order ij (lookup v (vpow (le_trans (le_of_lt ij) l))) w ((small w.bounds).mp h)

theorem monotone (v : Valid (size z) a) (ij : le i j) (l : le j z) :
    le (act z a i) (act z a j) := by
  rcases ij with p|p
  · rcases act_bound v l with q|q
    · exact le_of_lt (strict v p l q)
    rw [q]; exact act_bound v (le_trans (le_of_lt p) l)
  subst i; exact le_refl _

end
end F1PA.Machine.Ray

