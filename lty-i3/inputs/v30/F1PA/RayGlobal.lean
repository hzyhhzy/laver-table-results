import F1PA.RayDeveloped
/-! Extend row actions to all positions by the existing saturation
convention. A later table may be either taller or shorter. -/
namespace F1PA.Machine.Ray
open LTF.A.Model
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6800
variable {M : Type} [Ops M] [IsPA M]
variable {a b i j k h m n t u v r z : M} {U V W X Y : M → M}
variable {x y d c e w : M}

theorem full_cap (v : Valid (size z) a) (x : M) : le (act z a x) z := by
  by_cases m : lt z x
  · rw [act_above v m]; exact le_refl _
  exact act_bound v (le_of_not_lt m)

theorem full_mono (v : Valid (size z) a) (e : le x y) : le (act z a x) (act z a y) := by
  by_cases m : lt z y
  · rw [act_above v m]; exact full_cap v _
  exact monotone v e (le_of_not_lt m)

theorem full_strict (v : Valid (size z) a) (l : lt x y) (n : lt (act z a y) z) :
    lt (act z a x) (act z a y) := strict v l (le_of_lt (below_of_act v n)) n

theorem full_comp (v : Valid (size z) a) (q : Valid (size z) b) (x : M) :
    act z (comp (size z) a b) x = act z a (act z b x) := by
  by_cases m : lt z x
  · rw [act_above (cvalid v q) m,act_above q m,act_sat v]
  exact act_comp v q (le_of_not_lt m)

theorem full_transport (v : Valid (size z) a) (q : Valid (size z) b) (x : M) :
    act z (star (size z) a b) (act z a x) = act z a (act z b x) := by
  rw [← full_comp (legal v q) v,swap (last z) v q,full_comp v q]

theorem upper_fixed (v : Valid (size z) a) (q : Valid (size z) b) (p : le x (height b)) :
    le (act z a x) (height (star (size z) a b)) := by
  rw [crit_app v q]; exact full_mono v p

def recode (z : M) (v : Valid (size b) a) :=
  Classical.choose (Residue.exists_of_pos (two_pow_pos z) v.1)
theorem recode_spec (z : M) (v : Valid (size b) a) :
    Residue (size z) a (recode z v) :=
  Classical.choose_spec (Residue.exists_of_pos (two_pow_pos z) v.1)

theorem recode_critical (v : Valid (size b) a) (e : le x (height a)) (l : le x z) :
    le x (height (recode z v)) := (res_height (recode_spec z v) l).mp e

theorem recode_act (v : Valid (size b) a) (p : lt x b) (g : lt (act b a x) b)
    (f : Valid (size z) y) :
    act z y (act z (recode z v) x) = act z y (act b a x) := by
  have r := recode_spec z v
  by_cases l : le b z
  · have u : Valid (size z) a := ⟨v.1,le_trans v.2 (pow_le_pow_two l)⟩
    rw [r.unique (Residue.start u)]
    exact congrArg (act z y) (show act z a x = act b a x from
      res_height_eq (res_act l u (Residue.start v) (le_of_lt p)) g)
  have k := le_of_not_lt (fun e => l (le_of_lt e))
  by_cases m : lt z x
  · rw [act_above r.1 m,act_above f (lt_of_lt_of_le m (expansive v (le_of_lt p))),act_sat f]
  have s := res_act k v r (le_of_not_lt m)
  rcases full_cap r.1 x with t|t
  · exact congrArg (act z y) (show act z (recode z v) x = act b a x from (res_height_eq s t).symm)
  have u : le z (act b a x) := (res_height s (le_refl _)).mpr (.inr t.symm)
  rw [t,act_sat f]
  exact le_antisymm (by have j := full_mono f u; rwa [act_sat f] at j) (full_cap f _)
end
end F1PA.Machine.Ray
