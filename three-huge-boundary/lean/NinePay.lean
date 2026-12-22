import NWindow
import FiveBridge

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

theorem readShort {a i c : Nat} (cm : c ≤ m) (h : f a i < c) :
    act F c a i = f a i := by
  have a' := (le_act_iff F c a i (f a i) h.le).2
    ((le_act_iff F m a i (f a i) (h.le.trans cm)).1 le_rfl)
  have neg : ¬ f a i + 1 ≤ act F c a i := fun k =>
    Nat.not_succ_le_self _ ((le_act_iff F m a i (f a i+1) (h.trans_le cm)).2
      ((le_act_iff F c a i (f a i+1) h).1 k))
  omega

theorem aliveShort {c : Nat} (cm : c ≤ m) (h : f 1 4 < c) :
    PeriodAtLeast32 (F c) := by
  apply (periodAtLeast32_iff F c).2
  intro e
  apply Nat.not_le_of_lt h
  exact (le_act_iff F m 1 4 c cm).2 e


theorem sigShort {a c : Nat} (cm : c ≤ m) (h : σ a < c) :
    signature c a = σ a := by
  have u := (le_signature c a (σ a) h.le).2
    ((le_signature m a (σ a) (h.le.trans cm)).1 le_rfl)
  have n : ¬ σ a + 1 ≤ signature c a := fun k =>
    Nat.not_succ_le_self _ ((le_signature m a (σ a+1) (h.trans_le cm)).2
      ((le_signature c a (σ a+1) h).1 k))
  omega

/-- Set the fifth value equal to D, keeping the first four values. -/
theorem adjustFive {D : Nat} (h : PeriodAtLeast32 (F m)) (hi : f 1 5 ≤ D)
    (fit : D < m) :
    ∃ Y, σ Y = 0 ∧ f Y 0 = 1 ∧ f Y 1 = 2 ∧ f Y 2 = 4 ∧ f Y 3 = 8 ∧ f Y 5 = D := by
  have l := liftRows h
  have a := act_from_low F m 1 3 256 8 l.large (v1_8 (F 9)) (by decide) (by decide)
  have js : σ 1 = 0 := signature_from_nine m 1 0 l.large (by decide) (by decide)
  rcases Nat.eq_or_lt_of_le hi with e|lt
  · exact ⟨1,js,l.j0,l.j1,l.j2,a,e⟩
  have w := a.symm.trans_lt (act_strict_below_cap F m 1 3 5 (by decide) (lt.trans fit))
  let g := 2^D - 2^(f 1 5)
  have sg : σ g = f 1 5 := (LaverWA0.MoveExactCutoffAction.exactHit F lt fit.le).1
  have hit : f g (f 1 5) = D := (LaverWA0.MoveExactCutoffAction.exactHit F lt fit.le).2
  have fix {x} (h : x ≤ 8) : f g x = x := fixes_below_signature F m g x (by omega)
  refine ⟨g ⋆ 1,by rw [signature_mul,js,fix (by decide)],?_,?_,?_,?_,?_⟩
  · exact (application_at F m g 1 (fix (by decide : 0 ≤ 8)) l.j0).trans (fix (by decide))
  · exact (application_at F m g 1 (fix (by decide : 1 ≤ 8)) l.j1).trans (fix (by decide))
  · exact (application_at F m g 1 (fix (by decide : 2 ≤ 8)) l.j2).trans (fix (by decide))
  · exact (application_at F m g 1 (fix (by decide : 3 ≤ 8)) a).trans (fix (by decide))
  · exact (application_at F m g 1 (fix (by decide : 5 ≤ 8)) rfl).trans hit

theorem payShort {G M R D : Nat}
    (hm : PeriodAtLeast32 (F m))
    (gsig : σ G = 5) (jump : f G 5 = D) (hit : f 1 5 ≤ D)
    (m0 : f M 0 = D) (cross : f G D ≤ f M 1)
    (r0 : f R 0 = 1) (r1 : f R 1 = 2) (r2 : f M 2 < f R 2)
    (rcap : f R (f 9 3) < m) : Narrow F m := by
  have l := liftRows hm
  have u := act_from_low F m 1 3 256 8 l.large (v1_8 (F 9)) (by decide) (by decide)
  have m02 := act_mono F m M (show 0 ≤ 2 by decide)
  have dc : D < m := m0.symm.trans_le m02 |>.trans_lt (r2.trans_le (act_le ..))
  have ge := (u.symm.trans_le (act_mono F m 1 (show 3 ≤ 5 by decide))).trans hit
  obtain ⟨Y,sy,y0,y1,y2,y3,y5⟩ := adjustFive hm hit dc
  intro n s hn lo hi
  obtain ⟨u,g,hu⟩ := getSeed hm hn
  exact gridFlexible (M:=M) (k:=1) (C:=1) (R:=R) (p:=0) (b:=1) (q:=2) (w:=3) (v:=4) (r:=5)
    l.j0 lo hi sy (by decide) (by decide) (by decide) (by decide) (by decide) (by omega : 5 < D)
    y0 y1 y2 ((by decide : 5 ≤ 8).trans_eq y3.symm)
    gsig jump y5 (by omega) (by decide) m0 cross r0 r1 r2 l.j0 l.j1
    (l.j2.trans_lt (by omega)) g ((act_mono F m R hu).trans_lt rcap)

theorem projectShort {G M R D c : Nat} (cm : c ≤ m) (hm : PeriodAtLeast32 (F m))
    (gsig : σ G = 5) (jump : f G 5 = D) (hit : f 1 5 ≤ D)
    (m0 : f M 0 = D) (cross : f G D ≤ f M 1)
    (r0 : f R 0 = 1) (r1 : f R 1 = 2) (r2 : f M 2 < f R 2)
    (rcap : f R (f 9 3) < c) : Narrow F c := by
  have l := liftRows hm
  have a := (le_act F m 9 3 (by have := l.large; omega))
  have t := (le_act F m R _ (act_le ..)).trans_lt rcap
  have live (x : Nat) (k : x ≤ 2) : f R x < c :=
    (act_mono F m R (k.trans (le_trans (by decide : 2 ≤ 3) a))).trans_lt rcap
  have ml (x : Nat) (k : x ≤ 2) : f M x < c :=
    (act_mono F m M k).trans_lt (r2.trans (live 2 le_rfl))
  have dc := m0.symm.trans_lt (ml 0 (by decide))
  have j4 := (act_mono F m 1 (by decide : 4 ≤ 5)).trans_lt (hit.trans_lt dc)
  have sc := (le_act F m 1 5 (by have := l.large; omega)).trans_lt (hit.trans_lt dc)
  apply payShort (G:=G) (M:=M) (R:=R) (D:=D) (aliveShort cm j4)
  · exact (sigShort cm (gsig.trans_lt sc)).trans gsig
  · exact (readShort cm (jump.trans_lt dc)).trans jump
  · rw [readShort cm (hit.trans_lt dc)]; exact hit
  · exact (readShort cm (ml 0 (by decide))).trans m0
  · rw [readShort cm (cross.trans_lt (ml 1 (by decide))),readShort cm (ml 1 (by decide))]
    exact cross
  · exact (readShort cm (live 0 (by decide))).trans r0
  · exact (readShort cm (live 1 (by decide))).trans r1
  · rw [readShort cm (ml 2 le_rfl),readShort cm (live 2 le_rfl)];exact r2
  · rw [readShort cm t,readShort cm rcap];exact rcap

#print axioms projectShort
end Q5Bounds.Q5.Lower.Third
