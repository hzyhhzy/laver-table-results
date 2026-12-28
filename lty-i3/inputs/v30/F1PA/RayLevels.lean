import F1PA.RayHeight

/-! Equal input valuations yield equal output valuations.  Divisibility
by the least return handles the top level, projection the lower levels. -/
namespace F1PA.Machine.Ray
open LTF.A.Model hiding slot
open LTF.A.Model.Sequence
open F1PA.Internal (dt_tag2 dt_tag4)
open F1PA.Reading (dt_tag3)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000
variable {M : Type} [Ops M] {a b c d e f g h i j k l m o p q s t u v w x y z : M} {n : Nat}


theorem dp_look {A B C D : Env M n → M}
    (d : DT D) (a : DT A) (b : DT B) (c : DT C) :
    DP (fun e => Look (D e) (A e) (B e) (C e)) :=
  app₁ prov_def (dt_tag4 0 d a b c)

theorem dt_size {A : Env M n → M} (a : DT A) : DT (fun e => size (A e)) :=
  dt_pow (dt_const _) a

variable [IsPA M]

theorem returns (p : Look d a t d) (l : le (mul t x) d) : Cell d a (mul t x) d := by
  let P := fun x => le (mul t x) d → Cell d a (mul t x) d
  have dp : Definable P :=
    dp_imp (dp_le (dt_mul (dt_const _) (dt_var 0)) (dt_const _))
      (app₂ (cell_def d a) (dt_mul (dt_const _) (dt_var 0)) (dt_const _))
  suffices P x from this l
  apply induction_on x dp
  · intro _; rw [mul_zero]; exact Cell.zero _ _
  intro y ih h
  rw [mul_succ,add_comm] at h ⊢
  rcases p.left.2 with m|m
  · exact repeat_cell m p (ih (le_trans (le_add_left _ _) h)) h
  subst a
  have e := p.unique (look_top p.right)
  subst t
  rw [le_antisymm h (le_add_right _ _)]
  exact .inr (look_top (Valid.top p.left.1))

theorem saturated (p : Period (size z) a (size i)) (u : Look (size z) a b c) :
    c = size z ↔ le i (height b) := by
  rw [← divides u.right.1]
  constructor
  · rintro rfl; obtain ⟨x,h⟩ := p.divides u; exact ⟨x,h.symm⟩
  rintro ⟨x,rfl⟩
  exact u.unique ((returns p.1 u.right.2).positive u.right.1)

theorem same (p : Look (size z) a b x) (q : Look (size z) a c y)
    (e : height b = height c) : height x = height y := by
  let P := fun z : M => ∀ a b c x y, Look (size z) a b x → Look (size z) a c y →
    height b = height c → height x = height y
  have dp : Definable P := by
    unfold Definable P
    apply dp_all; apply dp_all; apply dp_all; apply dp_all; apply dp_all
    apply dp_imp (dp_look (dt_size (dt_var 5)) (dt_var 4) (dt_var 3) (dt_var 1))
    apply dp_imp (dp_look (dt_size (dt_var 5)) (dt_var 4) (dt_var 2) (dt_var 0))
    exact dp_imp ((var 3).height.eq (var 2).height) ((var 1).height.eq (var 0).height)
  suffices P z from this _ _ _ _ _ p q e
  apply induction_on z dp
  · intro a b c x y l r _
    exact le_antisymm (le_trans (bound l.bounds) (zero_le _))
      (le_trans (bound r.bounds) (zero_le _))
  intro k ih a b c x y l r f
  obtain ⟨i,_,m⟩ := period l.left
  by_cases u : le i (height b)
  · rw [(saturated m l).mpr u,(saturated m r).mpr (f ▸ u)]
  have n := (small l.bounds).mpr (l.bounds.2.resolve_right (fun e => u ((saturated m l).mp e)))
  have o := (small r.bounds).mpr (r.bounds.2.resolve_right (fun e => u
    (by rw [f]; exact (saturated m r).mp e)))
  obtain ⟨_,s⟩ := red_half l.left
  obtain ⟨_,t⟩ := red_half l.right
  obtain ⟨_,w⟩ := red_half r.right
  obtain ⟨_,g,l'⟩ := project l s t
  obtain ⟨_,h,r'⟩ := project r s w
  rw [red_eq g (lt_succ.mp n),red_eq h (lt_succ.mp o)]
  exact ih _ _ _ _ _ l' r' (red_ext t w f)

def act (z a x : M) := height (star (size z) a (size x))

theorem act_bound (v : Valid (size z) a) (l : le x z) : le (act z a x) z :=
  bound (legal v (vpow l))

theorem act_sat (v : Valid (size z) a) : act z a z = z := by
  unfold act; rw [to_top (last z) v,height_size]

theorem crit_app (v : Valid (size z) a) (w : Valid (size z) b) :
    height (star (size z) a b) = act z a (height b) :=
  same (lookup v w) (lookup v (vpow (bound w))) (height_size _).symm

theorem act_comp (v : Valid (size z) a) (w : Valid (size z) b) (l : le x z) :
    act z (comp (size z) a b) x = act z a (act z b x) := by
  unfold act
  rw [comp_act (last z) v w (vpow l)]
  exact crit_app v (legal w (vpow l))

theorem transport (v : Valid (size z) a) (w : Valid (size z) b) (l : le x z) :
    act z (star (size z) a b) (act z a x) = act z a (act z b x) := by
  rw [← act_comp (legal v w) v l,swap (last z) v w,act_comp v w l]

end
end F1PA.Machine.Ray

