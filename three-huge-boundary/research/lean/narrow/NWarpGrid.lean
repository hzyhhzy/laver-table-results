import NWarp

set_option autoImplicit false
set_option maxHeartbeats 5300000
namespace Q5Bounds.Q5.Lower.Third
open FiniteTable Two Two.Small Q5Bounds.FiniteTable.LowProducts
variable {F : BinaryFamily} {m : Nat}
local notation "f" => act F m
local notation "σ" => signature m
set_option quotPrecheck false
local infixl:70 " ⋆ " => (F m).mul
local infixl:65 " ⊚ " => (F m).comp

def middle (F : BinaryFamily) (m : Nat) := triple F m (act F m 14 8)

theorem price (hm : PeriodAtLeast32 (F m)) (live : reduced F m < m) :
    f 9 3 < f 1 4 ∧ f 1 4 ≤ triple F m 3 ∧
    triple F m 3 < triple F m 4 ∧ triple F m 4 < middle F m ∧
    middle F m < reduced F m := by
  have l := liftRows hm
  have h := concrete hm
  have d := higherData F m hm
  have u := upperWindowData F m hm
  have lo : f 9 3 < f 1 4 := u.nu_eight.trans d.eight_lt_upper
  have c : f 6 1 = 3 := act_from_low F m 6 1 504 3 l.large (v6_2 (F 9)) (by decide) (by decide)
  have y (x : Nat) : f 7 (f 6 x) = f 6 (f 1 x) := Two.Small.step F m 6 x l.large (by decide)
  have mid : triple F m 3 = f 6 (f 1 4) := by
    unfold triple
    rw [←l.j2,←l.j1,←y,←y,←y,c]
  have p := next15 hm
  have fit : f 14 (f 15 6) < m :=
    ((le_act F m 7 _ (act_le ..)).trans
     ((le_act F m 7 _ (act_le ..)).trans (le_act F m 7 _ (act_le ..)))).trans_lt live
  have six : 8 < f 15 6 := p.2.2.1.symm.trans_lt (act_strict_below_cap F m 15 _ _ (by decide)
    ((le_act F m 14 _ (act_le ..)).trans_lt fit))
  have i : f 14 8 < f 14 (f 15 6) := act_strict_below_cap F m 14 _ _ six fit
  have a := triLT i live
  have b := triLT (show 4 < f 14 8 by
    have := le_act F m 14 8 (by have := l.large; omega)
    omega) (a.trans live)
  exact ⟨lo,(le_act F m 6 _ (act_le ..)).trans_eq mid.symm,triLT (by decide) (b.trans (a.trans live)),b,a⟩

theorem warpedBudget (hm : PeriodAtLeast32 (F m)) (live : reduced F m < m)
    (gap : f 11 4 < f 7 3) :
    ∃ M, f M 0 = triple F m 4 ∧ f M 1 = triple F m (f 14 4) ∧
      f M 2 < middle F m := by
  obtain ⟨V,v0,v1,v2⟩ := warp7 hm gap
  obtain ⟨_,_,_,_,a⟩ := price hm live
  have l := liftRows hm
  have h := concrete hm
  have up := a.trans live
  have t : triple F m 3 < m := by
    refine (triLE F m (show 3 ≤ f 14 8 from ?_)).trans_lt up
    exact Nat.le_trans (by decide : 3 ≤ 8) (le_act F m 14 8 (by have := l.large;omega))
  let W := 7 ⊚ (7 ⊚ 7)
  let C := 7 ⊚ (7 ⊚ V)
  let Q := W ⋆ (14 ⊚ 1)
  have wt (x : Nat) : f W x = triple F m x := by
    unfold W triple;rw [act_composition,act_composition]
  have c0 : f C 0 = f W 0 := by unfold C W; simp only [act_composition,v0]
  have c1 : f C 1 = f W 2 := by unfold C W; simp only [act_composition,v1]
  have c2 : f C 2 < f W 3 := by
    unfold C W
    simp only [act_composition]
    unfold triple at t
    exact act_strict_below_cap F m 7 _ _ (act_strict_below_cap F m 7 _ _ v2
      ((le_act F m 7 _ (act_le ..)).trans_lt t)) t
  have edge (x : Nat) : f Q (f W x) = triple F m (f 14 (f 1 x)) := by
    unfold Q;rw [act_application,wt,act_composition]
  have eq := edge 3
  rw [act_from_low F m 1 3 256 8 l.large (v1_8 (F 9)) (by decide) (by decide)] at eq
  refine ⟨Q ⊚ C,?_,?_,?_⟩
  · rw [act_composition,c0,edge,l.j0,h.t1]
  · rw [act_composition,c1,edge,l.j2]
  · rw [act_composition]
    exact (act_strict_below_cap F m Q _ _ c2 (eq.trans_lt up)).trans_eq eq

#print axioms price
#print axioms warpedBudget

end Q5Bounds.Q5.Lower.Third
