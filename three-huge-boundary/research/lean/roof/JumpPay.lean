import JumpStock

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

noncomputable section
def Plenty (F : BinaryFamily) (m w : Nat) : Prop :=
  ∀ {n s : Nat}, n ≤ 4*Hierarchy.fastEpsilon w+138 → 2 ≤ s → s < n → DiagramU F m n s

theorem payBig {G M R D w : Nat}
    (hm : PeriodAtLeast32 (F m)) (hm17 : 17 ≤ m) (rich : w ≤ f G 5)
    (gsig : σ G = 5) (jump : f G 5 = D) (hit : f 1 5 ≤ D)
    (m0 : f M 0 = D) (cross : f G D ≤ f M 1)
    (r0 : f R 0 = 1) (r1 : f R 1 = 2) (r2 : f M 2 < f R 2)
    (rcap : f R (f G (f 1 4)) < m) : Plenty F m w := by
  have l := liftRows hm
  have u := act_from_low F m 1 3 256 8 l.large (v1_8 (F 9)) (by decide) (by decide)
  have m02 := act_mono F m M (show 0 ≤ 2 by decide)
  have dc : D < m := m0.symm.trans_le m02 |>.trans_lt (r2.trans_le (act_le ..))
  have ge := (u.symm.trans_le (act_mono F m 1 (show 3 ≤ 5 by decide))).trans hit
  obtain ⟨Y,sy,y0,y1,y2,y3,y5⟩ := adjustFive hm hit dc
  intro n s hn lo hi
  have GK := (le_act F m R _ (act_le ..)).trans_lt rcap
  obtain ⟨v,x,hv,seed,cap⟩ := JWindow.Reserve.stock hm17 hm (by omega : 3 ≤ σ G) GK
    (rich.trans (act_mono F m G (by decide : 5 ≤ 65517)))
  have fit : n+4 ≤ v := by omega
  have g := seed.trim fit
  have hu := (seed.mono fit le_rfl).trans cap.le
  exact gridFlexible (M:=M) (k:=1) (C:=1) (R:=R) (p:=0) (b:=1) (q:=2) (w:=3) (v:=4) (r:=5)
    l.j0 lo hi sy (by decide) (by decide) (by decide) (by decide) (by decide) (by omega : 5 < D)
    y0 y1 y2 ((by decide : 5 ≤ 8).trans_eq y3.symm)
    gsig jump y5 (by omega) (by decide) m0 cross r0 r1 r2 l.j0 l.j1
    (l.j2.trans_lt (by omega)) g ((act_mono F m R hu).trans_lt rcap)

theorem projectBig {G M R D w c : Nat} (cm : c ≤ m) (hm : PeriodAtLeast32 (F m)) (hm17 : 17 ≤ m) (rich : w ≤ f G 5)
    (gsig : σ G = 5) (jump : f G 5 = D) (hit : f 1 5 ≤ D)
    (m0 : f M 0 = D) (cross : f G D ≤ f M 1)
    (r0 : f R 0 = 1) (r1 : f R 1 = 2) (r2 : f M 2 < f R 2)
    (rcap : f R (f G (f 1 4)) < c) : Plenty F c w := by
  have l := liftRows hm
  have t := (le_act F m R _ (act_le ..)).trans_lt rcap
  have l4 : f 1 4 < c := (le_act F m G _ (act_le ..)).trans_lt t
  have a : 3 ≤ f G (f 1 4) := ((by decide : 3 ≤ 4).trans (le_act F m 1 4 (by omega))).trans
    (le_act F m G _ (act_le ..))
  have live (x : Nat) (k : x ≤ 2) : f R x < c :=
    (act_mono F m R (k.trans (le_trans (by decide : 2 ≤ 3) a))).trans_lt rcap
  have ml (x : Nat) (k : x ≤ 2) : f M x < c :=
    (act_mono F m M k).trans_lt (r2.trans (live 2 le_rfl))
  have dc := m0.symm.trans_lt (ml 0 (by decide))
  have j4 := (act_mono F m 1 (by decide : 4 ≤ 5)).trans_lt (hit.trans_lt dc)
  have sc := (le_act F m 1 5 (by have := l.large; omega)).trans_lt (hit.trans_lt dc)
  have hc17 : 17 ≤ c := by
    have ha := JWindow.ge17 (F:=F) hm17
    have dat := higherData F m hm
    have t4 := dat.mu_lt_five.trans (dat.five_lt_six.trans (dat.six_lt_seven.trans
      (dat.seven_lt_eight.trans dat.eight_lt_upper)))
    exact ha.trans (t4.le.trans l4.le)
  apply payBig (G:=G) (M:=M) (R:=R) (D:=D) (aliveShort cm j4) hc17
  · rw [readShort cm (jump.trans_lt dc)]; exact rich
  · exact (sigShort cm (gsig.trans_lt sc)).trans gsig
  · exact (readShort cm (jump.trans_lt dc)).trans jump
  · rw [readShort cm (hit.trans_lt dc)]; exact hit
  · exact (readShort cm (ml 0 (by decide))).trans m0
  · rw [readShort cm (cross.trans_lt (ml 1 (by decide))),readShort cm (ml 1 (by decide))]
    exact cross
  · exact (readShort cm (live 0 (by decide))).trans r0
  · exact (readShort cm (live 1 (by decide))).trans r1
  · rw [readShort cm (ml 2 le_rfl),readShort cm (live 2 le_rfl)];exact r2
  · rw [readShort cm l4,readShort cm t,readShort cm rcap];exact rcap


end
end Q5Bounds.Q5.Lower.Third
