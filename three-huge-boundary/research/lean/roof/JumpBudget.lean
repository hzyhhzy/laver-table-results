import JumpBill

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
def BigSupply (F : BinaryFamily) (m w : Nat) : Prop :=
  ∀ {n s : Nat}, n ≤ bill (JWindow.Reserve.allowanceAt w) → 2 ≤ s → s < n → DiagramU F m n s

theorem payBill {G M R D w : Nat}
    (hm : PeriodAtLeast32 (F m)) (hm17 : 17 ≤ m) (rich : w ≤ f G 5) (budget : allowance ≤ w)
    (gsig : σ G = 5) (jump : f G 5 = D) (hit : f 1 5 ≤ D)
    (m0 : f M 0 = D) (cross : f G D ≤ f M 1)
    (r0 : f R 0 = 1) (r1 : f R 1 = 2) (r2 : f M 2 < f R 2)
    (rcap : f R (f G (f 1 4)) < m) : BigSupply F m w := by
  have l := liftRows hm
  have u := act_from_low F m 1 3 256 8 l.large (v1_8 (F 9)) (by decide) (by decide)
  have m02 := act_mono F m M (show 0 ≤ 2 by decide)
  have dc : D < m := m0.symm.trans_le m02 |>.trans_lt (r2.trans_le (act_le ..))
  have ge := (u.symm.trans_le (act_mono F m 1 (show 3 ≤ 5 by decide))).trans hit
  obtain ⟨Y,sy,y0,y1,y2,y3,y5⟩ := adjustFive hm hit dc
  intro n s hn lo hi
  have GK := (le_act F m R _ (act_le ..)).trans_lt rcap
  obtain ⟨v,x,hv,seed,cap⟩ := JWindow.Reserve.billStock hm17 hm (by omega : 3 ≤ σ G) GK rich budget
  have fit : n+4 ≤ v := by omega
  have g := seed.trim fit
  have hu := (seed.mono fit le_rfl).trans cap.le
  exact gridFlexible (M:=M) (k:=1) (C:=1) (R:=R) (p:=0) (b:=1) (q:=2) (w:=3) (v:=4) (r:=5)
    l.j0 lo hi sy (by decide) (by decide) (by decide) (by decide) (by decide) (by omega : 5 < D)
    y0 y1 y2 ((by decide : 5 ≤ 8).trans_eq y3.symm)
    gsig jump y5 (by omega) (by decide) m0 cross r0 r1 r2 l.j0 l.j1
    (l.j2.trans_lt (by omega)) g ((act_mono F m R hu).trans_lt rcap)

theorem projectBill {G M R D w c : Nat} (cm : c ≤ m) (hm : PeriodAtLeast32 (F m)) (hm17 : 17 ≤ m) (rich : w ≤ f G 5) (budget : allowance ≤ w)
    (gsig : σ G = 5) (jump : f G 5 = D) (hit : f 1 5 ≤ D)
    (m0 : f M 0 = D) (cross : f G D ≤ f M 1)
    (r0 : f R 0 = 1) (r1 : f R 1 = 2) (r2 : f M 2 < f R 2)
    (rcap : f R (f G (f 1 4)) < c) : BigSupply F c w := by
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
  apply payBill (G:=G) (M:=M) (R:=R) (D:=D) (aliveShort cm j4) hc17
  · rw [readShort cm (jump.trans_lt dc)]; exact rich
  · exact budget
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


set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace Q5Bounds.FiniteTable.JWindow
open LowProducts A17
variable {F : BinaryFamily} {m a b i k : Nat}
local notation "f" => act F m
local notation "j" => act F m 1
set_option quotPrecheck false
local infixl:70 " ⋆ " => (F m).mul

open Q5.Lower Q5.Lower.Two Q5.Lower.Two.Small Q5.Lower.Third
local infixl:65 " ⊚ " => (F m).comp
open Q5Bounds.Q5.Lower.Hierarchy
namespace Reserve
local notation "S" => ((3:Nat) ⋆ 2)
local notation "P" => (S ⋆ 3)
local notation "C" => (P ⋆ 1)
local notation "K" => (j 4)
local notation "A" => (f 7 2)
local notation "X" => (8 ⋆ 8)
local notation "D" => (f C A)
local notation "B" => ((C ⊚ 7) ⋆ (2^A-1))
local notation "M" => ((C ⊚ 7) ⊚ 11)
local notation "G" => ((C ⊚ X) ⋆ 8)
local notation "Y" => (7 ⋆ (8 ⋆ 3))
local notation "Z" => (Y ⋆ 9)
local notation "R" => (B ⋆ Z)


theorem billCut (live : j 8 < m) :
    ∃ d, d < j 8 + 1 ∧ fastEpsilon (fastEpsilon (j 7 + 1)) < d ∧ BigSupply F d (j 7 + 1) := by
  have t : K < m := (act_mono F m 1 (by decide : 4 ≤ 8)).trans_lt live
  have paid : PeriodAtLeast32 (F m) := aliveShort le_rfl t
  have hm : 17 ≤ m := by
    by_contra e
    have h : (F 17).mul 1 (2^4) = 0 :=
      (A17.correct (F 17) A17.verified 1 (by decide) (by decide) 16).trans (by decide +kernel)
    have k := (F 17).projection (F m) (Nat.pow_dvd_pow 2 (by omega : m ≤ 17)) 1 (2^4)
    rw [h,Nat.zero_mod] at k
    exact (periodAtLeast32_iff F m).mp paid k.symm
  have hit := hitFivePure hm live
  obtain ⟨sg,jump,m0,cross,_⟩ := fiveMoves paid hm
  obtain ⟨r0,r1,r2,cap,low⟩ := bigReserve hm paid live
  have budget : allowance ≤ j 7 + 1 :=
    (initial paid).1.trans ((act_mono F m 1 (by decide : 4 ≤ 7)).trans (Nat.le_succ _))
  have bound := (le_act F m R _ (act_le ..)).trans cap
  obtain ⟨v,y,sv,gy,hy⟩ := stock hm paid (show 3 ≤ signature m G by omega)
    (bound.trans_lt (low.trans live)) ((highWindow hm paid live).1.trans
      (act_mono F m G (by decide : 5 ≤ 65517)))
  have upper := (diagon gy (by omega : 4*fastEpsilon (j 7 + 1)+130 ≤ v)).trans hy
  exact ⟨f C (f 7 (A+1)) + 1, Nat.succ_lt_succ low, (upper.trans_le bound).trans (Nat.lt_succ_self _),
    projectBill (c:=f C (f 7 (A+1))+1) (low.trans live) paid hm (highWindow hm paid live).1 budget sg jump hit m0 cross.le
      r0 r1 r2 (Nat.lt_succ_of_le cap)⟩


end Reserve
end Q5Bounds.FiniteTable.JWindow

namespace Q5Bounds.ThirdBarrier
open Q5 Q5.Lower Q5.Lower.Third FiniteTable
open Q5.Lower.Hierarchy

theorem billCross {i : Nat} (h : 2^9 ≤ period i 1) :
    ∃ a b d, FirstAt 1 (2^8) a ∧ FirstAt 1 (2^9) b ∧ d < b ∧ fastEpsilon (fastEpsilon a) < d ∧ BigSupply tables d a := by
  have live : act tables i 1 8 < i :=
    Nat.lt_of_not_le fun a => (nonzero_iff_cross 1 8 i).mpr h
      ((le_act_iff tables i 1 8 i le_rfl).mp a)
  have l7 := (act_mono tables i 1 (by decide : 7 ≤ 8)).trans_lt live
  obtain ⟨d,e,r⟩ := JWindow.Reserve.billCut live
  exact ⟨_,_,d,cross_action l7,cross_action live,e,r⟩
#print axioms JWindow.Reserve.costBelow
#print axioms billCross
end Q5Bounds.ThirdBarrier
