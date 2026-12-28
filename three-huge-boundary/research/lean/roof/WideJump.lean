import JumpStock
import WideLine
set_option autoImplicit false
set_option maxHeartbeats 4800000
noncomputable section
namespace Q5Bounds.FiniteTable.JWindow
open LowProducts A17
variable {F : BinaryFamily} {m a b i k z : Nat}
local notation "f" => act F m
local notation "j" => act F m 1
local notation "K" => j 4
local notation "σ" => signature m
set_option quotPrecheck false
local infixl:70 " ⋆ " => (F m).mul

open Q5Bounds.Q5.Lower Q5Bounds.Q5.Lower.Hierarchy
open Reserve
namespace WideReserve
variable {N D G t : Nat} {x : Nat → Nat}


local infixl:65 " ⊚ " => (F m).comp
local notation "Y" => (7 ⋆ (8 ⋆ 3))

theorem grow (hm : PeriodAtLeast32 (F m)) (sig : 2 ≤ σ G)
    (live : f G (theta F m 7) < m) (g : GridSeed F m N x)
    (hx : x N ≤ f G (theta F m 6)) (h : 2 < t) (room : t+1 ≤ N) :
    ∃ v y, x t < v ∧ GridSeed F m v y ∧ y v < f G (theta F m 7) := by
  obtain ⟨u,z,line,size,hz⟩ := g.lowLine h room
  have lim := hz.trans ((g.mono room le_rfl).trans hx)
  obtain ⟨E,e0,e1,e6⟩ := lineTransport hm
  have fix (i : Nat) (lo : i < 2) := fixes_below_signature F m G i (lo.trans_le sig)
  let U := G ⋆ E
  have u0 : f U 0 = f G 2 := application_at F m G E (fix 0 (by decide)) e0
  have u1 : f U 1 = f G (theta F m 6) := application_at F m G E (fix 1 (by decide)) e1
  have u6 : f U (f G (theta F m 6)) < f G (theta F m 7) := by
    unfold U
    rw [act_application]
    exact act_strict_below_cap F m G _ _ e6 live
  have le := (act_mono F m U lim).trans_lt u6
  have up := line.map U (le.trans live)
  rw [u0,u1] at up
  have a := higherData F m hm
  have lo : f G (f 7 2) < f G (theta F m 6) := act_strict_below_cap F m G _ _
    (a.mu_lt_five.trans a.five_lt_six) ((act_mono F m G a.six_lt_seven.le).trans_lt live)
  obtain ⟨y,gy,hy⟩ := Wide.gridOfLine hm G sig up lo
  exact ⟨u,y,size,gy,hy.trans le⟩

theorem prim (hm : PeriodAtLeast32 (F m)) (sig : 2 ≤ signature m G)
    (live : f G (theta F m 7) < m) (hD : D ≤ f G (fastEpsilon 16346)) :
    ∃ v y, 4*D+142 ≤ v ∧ GridSeed F m v y ∧ y v < f G (theta F m 7) := by
  obtain ⟨x,g,hx,_⟩ := before_six hm
  have h := higherData F m hm
  have h6 : x 65535 < theta F m 7 := hx.trans h.six_lt_seven
  have fix (i : Nat) (lo : i < 2) := fixes_below_signature F m G i (lo.trans_le sig)
  have gg := g.image G (fix 0 (by decide)) (fix 1 (by decide))
    ((act_mono F m G h6.le).trans_lt live)
  have limit : fastEpsilon 16346 < x 65517 :=
    diagon (g.trim (by decide : 65517 ≤ 65535)) (by decide)
  have price := extra gg (i:=65517) (by decide) (by decide)
    (hD.trans (act_mono F m G (Nat.le_of_lt limit)))
  obtain ⟨v,y,sz,gy,hy⟩ := grow hm sig live gg (act_mono F m G hx.le)
    (t:=65528) (by decide) (by decide)
  exact ⟨v,y,price.trans sz.le,gy,hy⟩

theorem pump (hm : PeriodAtLeast32 (F m)) (sig : 2 ≤ signature m G)
    (live : f G (theta F m 7) < m)
    (bound : 4*D+142 ≤ N) (seed : GridSeed F m N x) (cap : x N ≤ f G (theta F m 6)) :
    ∃ v y, 4*fastEpsilon D+142 ≤ v ∧ GridSeed F m v y ∧ y v < f G (theta F m 7) := by
  let i := 4*D+130
  have slice : i ≤ N := by unfold i; omega
  have height : fastEpsilon D < x i := diagon (seed.trim slice) le_rfl
  have extraHeight := extra seed (i:=i) (by unfold i;omega) (by unfold i;omega) height.le
  obtain ⟨v,y,sz,gy,hy⟩ := grow hm sig live seed cap (t:=i+11) (by omega) (by unfold i; omega)
  exact ⟨v,y,extraHeight.trans sz.le,gy,hy⟩

theorem stock (m17 : 17 ≤ m) (hm : PeriodAtLeast32 (F m)) (sig : 2 ≤ signature m G)
    (live : f G K < m) (hD : D ≤ f G (fastEpsilon 16346)) :
    ∃ v y, 4*fastEpsilon D+142 ≤ v ∧ GridSeed F m v y ∧ y v < f G K := by
  obtain ⟨sy,lo,hi⟩ := shiftWindow m17 hm
  have a7 : f (G ⊚ Y) (theta F m 7) < f G K := by
    rw [act_composition]
    exact act_strict_below_cap F m G _ _ hi live
  have a6 : f G (theta F m 7) ≤ f (G ⊚ Y) (theta F m 6) := by
    rw [act_composition]
    exact act_mono F m G lo
  have h := higherData F m hm
  have gt : f G (theta F m 7) < m :=
    (act_mono F m G (h.seven_lt_eight.trans h.eight_lt_upper).le).trans_lt live
  obtain ⟨n,x,b,g,c⟩ := prim hm sig gt hD
  obtain ⟨v,y,sv,gy,hy⟩ := pump hm (Wide.jointly sig ((by decide : 2 ≤ 3).trans sy.ge)) (a7.trans live) b g (c.le.trans a6)
  exact ⟨v,y,sv,gy,hy.trans a7⟩
#print axioms stock
end WideReserve
end Q5Bounds.FiniteTable.JWindow
