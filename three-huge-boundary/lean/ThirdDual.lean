import ThirdEntrance

/-! Exact simultaneous agreement on an interleaved pair of three-step
orbits. No untruncated embedding actions are used. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Q5Bounds.Q5.Lower.Third
open FiniteTable Two Two.Small
variable {F : BinaryFamily} {m : Nat}
local notation "f" => act F m
local notation "σ" => signature m
set_option quotPrecheck false
local infixl:70 " ⋆ " => (F m).mul
local infixl:65 " ⊚ " => (F m).comp

theorem dual3 (hm : PeriodAtLeast32 (F m)) (H b : Nat)
    (zero : f H 0 = 0) (room : f H (pivot F m) < m) (gap : b < f H 2)
    (compress : ∀ x, x < f H 1 → f (H ⋆ 1) x < b) :
    let P := H ⋆ 1
    let Y := H ⋆ 7
    let U := H ⋆ 14
    let G := Y ⋆ (Y ⋆ (Y ⋆ U))
    let L := (14 ⋆ 14) - 1
    let Z := Y ⊚ (Y ⊚ (Y ⊚ (H ⋆ L)))
    let r := f Y (f Y (f Y (f H 1)))
    σ G = r ∧ f G r = f Z 0 ∧ f Y r = f Z 0 ∧ f Z (f H 2) = f H (pivot F m) ∧
    ∀ x, x < f H 1 →
      f (G ⋆ Y) (f Z x) = f G (f Z x) ∧
      f (G ⋆ G) (f Z x) = f G (f Z x) ∧
      f G (f Z x) = f Z (f P x) ∧ f G (f Z x) < f Z b ∧
      (∃ a, f G a = f Z x ∧ f Y a = f Z x) := by
  intro P Y U G L Z r
  have h := concrete hm
  let M := H ⋆ L
  have l0 : f L 0 = 4 := (predecessor h).1
  have l1 : f L 1 = f 13 2 := (predecessor h).2.1
  have l2 : f L 2 = f 7 2 := (predecessor h).2.2
  have m17 := h.m17
  have large := h.large
  have mμ := h.μ17
  have μm := h.μν.trans h.mν
  have μν : f 7 2 ≤ pivot F m :=
    (le_act F m 7 (f 7 2) μm.le).trans ((le_act F m 7 _ (act_le ..)).trans
      (le_act F m 7 _ (act_le ..)))
  have cap (i : Nat) (hi : i ≤ pivot F m) := Nat.lt_of_le_of_lt (act_mono F m H hi) room
  have y1 := act_from_low F m 7 1 496 4 m17 (LowProducts.v7_2 (F 9)) (by decide) (by decide)
  have zz (x : Nat) : f Z x = f Y (f Y (f Y (f M x))) := by
    unfold Z M
    simp only [act_composition]
  have z2 : f Z (f H 2) = f H (pivot F m) := by
    rw [zz]
    unfold M Y pivot triple
    rw [act_application,l2,act_application,act_application,act_application]
  have live : f Z (f H 2) < m := by omega
  have gr (x : Nat) : f G (f Y (f Y (f Y x))) = f Y (f Y (f Y (f U x))) := by
    unfold G
    rw [act_application,act_application,act_application]
  have m0 : f M 0 = f H 4 := by
    have a := act_application F m H L 0
    rw [zero,l0] at a
    exact a
  have z0 := zz 0
  rw [m0] at z0
  have yt : f Y (f H 1) = f H 4 := by unfold Y; rw [act_application,y1]
  have ut : f U (f H 1) = f H 4 := by unfold U; rw [act_application,h.t1]
  refine ⟨?_,?_,?_,z2,?_⟩
  · unfold G U r
    rw [signature_mul,signature_mul,signature_mul,signature_mul,h.ts]
  · unfold r
    rw [gr,ut,z0]
  · unfold r
    rw [yt,z0]
  intro x hx
  have a : f M x = f U (f P x) := by
    have j := low (a:=L) (b:=14 ⊚ 1) (by omega) l0
      (by rw [act_composition,h.j0,h.t1]) h.e4 (cap 5 (by omega)) hx
    rw [(F m).mul_comp,act_composition] at j
    exact j
  have b' : f M x = f Y (f P x) := by
    have j := low (a:=L) (b:=7 ⊚ 1) (by omega) l0
      (by rw [act_composition,h.j0,y1]) h.e4 (cap 5 (by omega)) hx
    rw [(F m).mul_comp,act_composition] at j
    exact j
  have c : f U (f M x) = f M (f P x) := by
    have j := low (i:=f 13 2) (a:=14 ⊚ L) (b:=L ⊚ 1) (by omega)
      (by rw [act_composition,l0,h.t4]) (by rw [act_composition,h.j0,l1])
      h.e16 (cap (f 13 2 + 1) (by omega)) hx
    rw [(F m).mul_comp,(F m).mul_comp,act_composition,act_composition] at j
    exact j
  let d := f Y (f Y (f Y (f P x)))
  have gd : f G d = f Z x := by
    unfold d
    rw [gr,←a,zz x]
  have yd : f Y d = f Z x := by
    unfold d
    rw [←b',zz x]
  have lt : f P x < b := compress x hx
  have gz : f G (f Z x) = f Z (f P x) := by
    rw [zz x,gr,c,zz _]
  refine ⟨?_,?_,gz,?_,d,gd,yd⟩
  · have t := act_application F m G Y d
    rwa [gd,yd] at t
  · have t := act_application F m G G d
    rwa [gd] at t
  · rw [gz]
    exact act_strict_below_cap F m Z _ _ lt
      (Nat.lt_trans (act_strict_below_cap F m Z _ _ gap live) live)

/-- If 0 < b < Y 0 and Y^4 b is live, then the two orbits
    through their third points interleave below that common cap. -/
theorem interleave {Y b : Nat} (pos : 0 < b) (lo : b < f Y 0)
    (live : f Y (f Y (f Y (f Y b))) < m) :
    f Y 0 < f Y b ∧ f Y b < f Y (f Y 0) ∧
    f Y (f Y 0) < f Y (f Y b) ∧ f Y (f Y b) < f Y (f Y (f Y 0)) ∧
    f Y (f Y (f Y 0)) < f Y (f Y (f Y b)) ∧
    f Y (f Y (f Y b)) < f Y (f Y (f Y (f Y b))) := by
  have inc {x y : Nat} (xy : x < y) (u : f Y y < m) := act_strict_below_cap F m Y x y xy u
  have down {x : Nat} (hu : f Y x < m) (hx : x ≤ m) := Nat.lt_of_le_of_lt (le_act F m Y x hx) hu
  have b3 := down live (act_le ..)
  have b2 := down b3 (act_le ..)
  have b1 := down b2 (act_le ..)
  have a := inc pos b1
  have c := inc a b2
  have e := inc c b3
  have d := inc lo (c.trans b2)
  have g := inc d (e.trans b3)
  exact ⟨a,d,c,g,e,inc (g.trans e) live⟩
#print axioms dual3
#print axioms interleave
end Q5Bounds.Q5.Lower.Third
