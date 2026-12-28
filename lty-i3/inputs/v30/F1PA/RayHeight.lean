import F1PA.RayBlock
import F1PA.Period

/-! The truncated binary valuation of the positive representative is
its ordinary binary valuation, including v(2^z)=z. -/
namespace F1PA.Machine.Ray
open LTF.A.Model hiding slot
open LTF.A.Model.Sequence
open F1PA.Internal (dt_tag2 dt_tag4)
open F1PA.Reading (dt_tag3)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000
variable {M : Type} [Ops M] {a b c d e f g h i j k l m o p q s t u v w x y z : M} {n : Nat}

open F1PA.Reading (dp_change)
open Classical
variable [IsPA M]

def height (a : M) := if h : lt (num 0) a then Classical.choose (factors h) else num 0

theorem odd (p : lt (num 0) a) : ∃ x, a = pair (height a) x := by
  rw [height,dite_eq_left p]
  exact Classical.choose_spec (factors p)

theorem level (p : lt (num 0) a) :
    Multiple (height a) a ∧ ¬ Multiple (S (height a)) a := by
  obtain ⟨b,h⟩ := odd p
  exact (show Multiple (height a) a ∧ ¬ Multiple (S (height a)) a by
    have k := pair_exact (height a) b
    rwa [← h] at k)

theorem height_pair (i x : M) : height (pair i x) = i := by
  obtain ⟨_,p⟩ := odd (show lt (num 0) (pair i x) from mul_pos (two_pow_pos i) (zero_lt_succ _))
  exact (pair_inj p).1.symm

theorem height_size (z : M) : height (size z) = z := by
  rw [← pair_power,height_pair]

theorem Graph.height {F : Env M n → M} (f : Graph F) :
    Graph (fun e => Ray.height (F e)) := by
  apply Graph.op (R:=fun x _ => Ray.height x) f f
  intro k x y t u _ v
  let R := fun x t : M => x = num 0 ∧ t = num 0 ∨ ∃ b, x = pair t b
  have r : Definable₂ R := by
    unfold Definable₂ R
    apply dp_or (dp_and (dp_eq (dt_var 0) (dt_const _)) (dp_eq (dt_var 1) (dt_const _)))
    apply dp_ex
    exact dp_eq (dt_var 1) (dt_pair (dt_var 2) (dt_var 0))
  apply dp_change (app₂ r u v)
  intro e; unfold R
  have h0 : Ray.height (num 0 : M) = num 0 := by
    rw [Ray.height,dite_eq_right (lt_irrefl _)]
  constructor
  · rintro (⟨l,m⟩|⟨b,h⟩)
    · rw [l,m,h0]
    rw [h,height_pair]
  intro eq
  rw [← eq]
  rcases zero_le (x e) with l|l
  · exact .inr (odd l)
  exact .inl ⟨l.symm,by rw [← l,h0]⟩

theorem divides (p : lt (num 0) a) : Multiple t a ↔ le t (height a) := by
  constructor
  · intro h; exact le_of_not_lt fun l => (level p).2 (h.down (succ_le_of_lt l))
  exact (level p).1.down

theorem bound (v : Valid (size z) a) : le (height a) z := by
  rcases v.2 with l|l
  · obtain ⟨x,k,h,g⟩ := binary v.1 l
    rw [exact_unique (level v.1).1 (level v.1).2 h g]
    exact le_of_lt k
  subst a; rw [height_size]; exact le_refl _

theorem sat_iff (v : Valid (size z) a) : height a = z ↔ a = size z := by
  constructor
  · intro e; exact (at_top v).mp ((divides v.1).mpr (.inr e.symm))
  rintro rfl; exact height_size _

theorem small (v : Valid (size z) a) : lt (height a) z ↔ lt a (size z) := by
  constructor
  · intro h; exact v.2.resolve_right (fun e => lt_irrefl _ ((sat_iff v).mpr e ▸ h))
  intro h
  exact (bound v).resolve_right (fun e => lt_irrefl _ ((sat_iff v).mp e ▸ h))

theorem red_lt (r : Red (size z) a b) : lt (num 0) a := by
  rcases r.2 with e|e
  · rw [e]; exact r.1.1
  rw [e]; exact lt_trans (two_pow_pos _) (lt_add_of_pos_right _ r.1.1)

theorem transfer (r : Red (size z) a b) (l : le t z) :
    le t (height a) ↔ le t (height b) :=
  (divides (red_lt r)).symm.trans ((r.divides l).trans (divides r.1.1))

theorem red_le (r : Red (size z) a b) : le (height b) (height a) :=
  (transfer r (bound r.1)).mpr (le_refl _)

theorem red_eq (r : Red (size z) a b) (l : le (height a) z) : height a = height b :=
  le_antisymm ((transfer r l).mp (le_refl _)) (red_le r)

theorem red_low (r : Red (size z) a b) (l : lt (height b) z) : height a = height b :=
  red_eq r (le_of_not_lt fun h =>
    not_lt_of_le ((transfer r (le_refl _)).mp (le_of_lt h)) l)

theorem red_ext (p : Red (size z) a b) (q : Red (size z) c d) (h : height a = height c) :
    height b = height d := by
  apply le_antisymm
  · apply (transfer q (bound p.1)).mp; rw [← h]; exact red_le p
  apply (transfer p (bound q.1)).mp; rw [h]; exact red_le q

theorem red_half (v : Valid (size (S z)) a) : ∃ b, Red (size z) a b := by
  apply reduce
  rwa [show add (size z) (size z) = size (S z) from (two_pow_succ _).symm]

theorem project (v : Look (size (S z)) a b c) (u : Red (size z) a x)
    (w : Red (size z) b y) : ∃ t, Red (size z) c t ∧ Look (size z) x y t := by
  rw [show size (S z) = add (size z) (size z) from two_pow_succ _] at v
  exact projection (two_pow_pos z) (last z) v _ _ u w

end
end F1PA.Machine.Ray

