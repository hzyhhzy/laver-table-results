import F1PA.RayProduct
/-! Internal descending induction on both left factors and ascending induction
on the right argument.  The size can be nonstandard. -/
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

theorem ld (L : Last d) (va : Valid d a) (vb : Valid d b) (vc : Valid d c) :
    star d a (star d b c) = star d (star d a b) (star d a c) := by
  let P := fun a => ∀ b, Valid d b → ∀ c, Valid d c → Dist d a b c
  have dp : Definable P := by
    unfold Definable P
    apply dp_all; apply dp_imp (dp_valid (dt_const _) (dt_var 0))
    apply dp_all; apply dp_imp (dp_valid (dt_const _) (dt_var 0))
    exact dp_dist d (var 2) (var 1) (var 0)
  suffices P a from this b vb c vc
  apply down dp _ va
  intro a u ih
  rcases u.2 with ha|ha
  · let Q := fun b => ∀ c, Valid d c → Dist d a b c
    have dq : Definable Q := by
      unfold Definable Q
      apply dp_all; apply dp_imp (dp_valid (dt_const _) (dt_var 0))
      exact dp_dist d (con a) (var 1) (var 0)
    intro b v
    apply down dq _ v
    intro b v jh
    rcases v.2 with hb|hb
    · intro c w
      have dr : Definable (Dist d a b) := dp_dist d (con a) (con b) (var 0)
      apply up dr (recurrence L u v) _ w
      intro c w hc rh
      have l : Dist d a (star d b c) (star d b (num 1)) :=
        jh _ (legal v w) (grow v w hb) _ (legal v (Valid.one v.pos))
      have r : Dist d (star d a b) (star d a c) (star d a (num 1)) :=
        ih _ (legal u v) (grow u v ha) _ (legal u w) _ (legal u (Valid.one u.pos))
      unfold Dist at l r rh ⊢
      rw [stepR L v w hc,l,rh,recurrence L u v,stepR L u w hc,r]
    subst b
    intro c w; unfold Dist; rw [top w,to_top L u,top (legal u w)]
  subst a
  intro b v c w; unfold Dist; rw [top (legal v w),top v,top w]

end
end F1PA.Machine.Ray

