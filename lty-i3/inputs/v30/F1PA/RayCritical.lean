import F1PA.RayOrder
/-! The critical point is exactly the first moved level, with the top
level denoting the identity.  This is proved inside the model. -/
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

theorem fixed_below (p : Look (size z) a b c) (h : lt (height b) (height a)) :
    height c = height b := by
  let P := fun z : M => ∀ a b c, Look (size z) a b c →
    lt (height b) (height a) → height c = height b
  have dp : Definable P := by
    unfold Definable P
    apply dp_all; apply dp_all; apply dp_all
    apply dp_imp (dp_look (dt_size (dt_var 3)) (dt_var 2) (dt_var 1) (dt_var 0))
    apply dp_imp ((var 1).height.lt (var 2).height)
    exact (var 0).height.eq (var 1).height
  suffices P z from this _ _ _ p h
  apply induction_on z dp
  · intro a b c g e; exact (not_lt_zero _ (lt_of_lt_of_le e (bound g.left))).elim
  intro k ih a b c g e
  rcases bound g.left with m|m
  · obtain ⟨_,r⟩ := red_half g.left
    obtain ⟨_,s⟩ := red_half g.right
    obtain ⟨_,t,u⟩ := project g r s
    have f := red_eq s (lt_succ.mp (lt_trans e m))
    rw [red_eq r (lt_succ.mp m),f] at e
    have j := ih _ _ _ u e
    rw [red_low t (by rw [j]; exact lt_of_lt_of_le e (bound r.1)),j,f]
  have l := (sat_iff g.left).mp m
  subst a; rw [g.unique (look_top g.right)]

theorem move_self (p : Look (size z) a a c) (h : lt (height a) z) :
    lt (height a) (height c) := by
  let P := fun z : M => ∀ a c, Look (size z) a a c → lt (height a) z →
    lt (height a) (height c)
  have dp : Definable P := by
    unfold Definable P
    apply dp_all; apply dp_all
    apply dp_imp (dp_look (dt_size (dt_var 2)) (dt_var 1) (dt_var 1) (dt_var 0))
    apply dp_imp ((var 1).height.lt (var 2))
    exact (var 1).height.lt (var 0).height
  suffices P z from this _ _ p h
  apply induction_on z dp
  · intro a c _ h; exact (not_lt_zero _ h).elim
  intro k ih a c g e
  obtain ⟨_,r⟩ := red_half g.left
  obtain ⟨_,t,u⟩ := project g r r
  have f := red_eq r (lt_succ.mp e)
  rcases bound r.1 with m|m
  · rw [f]; exact lt_of_lt_of_le (ih _ _ u m) (red_le t)
  have l := (sat_iff r.1).mp m
  rw [l] at r u
  have aeq := from_half r ((small g.left).mp e)
  have grow := g.grow ((small g.left).mp e)
  rw [u.unique (look_top u.right)] at t
  rcases g.bounds.2 with n|n
  · rw [aeq,from_half t n] at grow; exact (lt_irrefl _ grow).elim
  rw [n,height_size]; exact e

theorem fixed (v : Valid (size z) a) (h : lt x (height a)) : act z a x = x := by
  have e := fixed_below (lookup v (vpow (le_trans (le_of_lt h) (bound v))))
    (by rw [height_size]; exact h)
  rwa [height_size] at e

theorem move (v : Valid (size z) a) (h : lt (height a) z) :
    lt (height a) (act z a (height a)) := by
  rw [← crit_app v v]; exact move_self (lookup v v) h

theorem moves_above (v : Valid (size z) a) (l : le (height a) x) (h : lt x z) :
    lt x (act z a x) := by
  let P := fun y => le (height a) y → lt y z → lt y (height (star (size z) a (size y)))
  have dp : Definable P := by
    unfold Definable P
    apply dp_imp (dp_le (dt_const _) (dt_var 0))
    apply dp_imp (dp_lt (dt_var 0) (dt_const _))
    have f : Graph (fun e : Env M 1 => size (e 0)) := by
      constructor; intro k σ u t; exact dp_eq (dt_size (dt_var (σ 0))) t
    exact (var 0).lt (Graph.star _ (con _) f).height
  suffices P x from this l h
  apply induction_on x dp
  · intro g j
    have e := le_antisymm g (zero_le _)
    rw [← e] at j ⊢
    exact move v j
  intro y ih g j
  change lt _ (act z a (S y))
  rcases g with m|m
  · have n := succ_le_of_lt (ih (lt_succ.mp m) (lt_trans (lt_succ_self _) j))
    rcases act_bound v (le_of_lt j) with u|u
    · exact lt_of_le_of_lt n (strict v (lt_succ_self _) (le_of_lt j) u)
    rw [u]; exact j
  rw [← m] at j ⊢
  exact move v j

theorem fixed_iff (v : Valid (size z) a) (h : lt x z) :
    act z a x = x ↔ lt x (height a) :=
  ⟨fun e => Classical.byContradiction fun k => lt_irrefl _
    (show lt x x by have f := moves_above v (le_of_not_lt k) h; rwa [e] at f),fixed v⟩

end
end F1PA.Machine.Ray

