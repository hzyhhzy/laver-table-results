import F1PA.RayColumns
/-! The representative-independence step of §5.1. The source
height may exceed the target height. In that case no two distinct
positive target representatives differ by a source modulus. -/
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

theorem reaches (w : Valuation i b t) (l : le z t) : act z (K z i) b = z := by
  by_cases m : le b z
  · have q := K_query i m
    have e := q.bound.2.resolve_left (fun r => not_lt_of_le l ((w.hits q).mp r))
    exact (sat_iff q.bound).mpr e
  have k : ¬(Valid (size z) (K z i) ∧ Valid (size z) (size b)) := by
    intro e
    exact m (le_of_not_lt fun r => not_lt_of_le e.2.2 (pow_lt_pow_two r))
  unfold act; rw [star,dite_eq_right k,height_size]

theorem left_top (v : Valid (size z) a) (w : Valid (size z) b) (h : act z b t = z) :
    act z (comp (size z) a b) t = z := by
  by_cases l : le t z
  · rw [act_comp v w l,h,act_sat v]
  have k : ¬(Valid (size z) (comp (size z) a b) ∧ Valid (size z) (size t)) := by
    intro e
    exact l (le_of_not_lt fun r => not_lt_of_le e.2.2 (pow_lt_pow_two r))
  unfold act; rw [star,dite_eq_right k,height_size]

theorem invariant (v : Valid (size z) a) (h : act z a t = z)
    (w : Valid (size z) b) (r : Valid (size z) c) (eq : c = add (mul (size t) x) b) :
    star (size z) a c = star (size z) a b := by
  subst c
  rcases zero_le x with p|p
  · have k := lt_of_lt_of_le (lt_add_of_pos_right _ w.1) r.2
    have l := le_of_not_lt (fun e : lt z t => not_lt_of_le
      (le_trans (le_mul_of_pos_right (size t) p) (le_of_lt k)) (pow_lt_pow_two e))
    have y := lookup v (vpow l)
    have m := (sat_iff y.bounds).mp h
    rw [m] at y
    have b' := (returns y (le_of_lt k)).positive (mul_pos (two_pow_pos _) p)
    rcases v.2 with s|s
    · exact (lookup v r).unique ((repeat_cell s b' (.inr (lookup v w)) r.2).positive r.1)
    subst a
    have no := b'.unique (look_top b'.right)
    exact (lt_irrefl _ (show lt (size z) (size z) by rwa [← no] at k)).elim
  subst x; rw [mul_zero,zero_add]

theorem representative (v : Valid (size z) a) (h : act z a t = z)
    (w : Valid (size z) b) (r : Valid (size z) c)
    (eq : c = add (mul (size t) x) b) :
    star (size z) a c = star (size z) a b ∧
    comp (size z) a c = comp (size z) a b := by
  have k := invariant v h w r eq
  refine ⟨k,?_⟩
  rw [← swap (last z) v r,← swap (last z) v w,k]

theorem one_step (w : Valuation i b (S z)) (v : Valid (size z) a)
    (u : Valid (size z) c) (r : Valid (size z) d)
    (eq : d = add (mul (size b) x) c) :
    let e := comp (size z) a (K z i)
    act z e b = z ∧ star (size z) e c = star (size z) e d ∧
      comp (size z) e c = comp (size z) e d := by
  have k := left_top v (vk z i) (reaches w (le_of_lt (lt_succ_self _)))
  have m := representative (cvalid v (vk z i)) k u r eq
  exact ⟨k,m.1.symm,m.2.symm⟩

end
end F1PA.Machine.Ray

