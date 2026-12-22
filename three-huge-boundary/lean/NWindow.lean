import NSeed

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

/-- One common target rather than a full chain of specified preimages.
    An inequality between the final two outputs is sufficient. -/
def Narrow (F : BinaryFamily) (m : Nat) : Prop :=
  ∀ {n s : Nat}, n ≤ gridLimit → 2 ≤ s → s < n → DiagramU F m n s

theorem raiseWindow {Y D r : Nat} (rY : r < f Y r) (le : f Y r ≤ D) (fit : D < m)
    (crit : σ Y ≤ r) :
    ∃ J, σ J = σ Y ∧ f J r = D ∧
          ∀ x, x < r → f Y x ≤ r → f J x = f Y x := by
  rcases Nat.eq_or_lt_of_le le with e | lt
  · exact ⟨Y,rfl,e,fun _ _ _ => rfl⟩
  let a := 2 ^ D - 2 ^ (f Y r)
  have sa : σ a = f Y r := (LaverWA0.MoveExactCutoffAction.exactHit F lt fit.le).1
  have hit : f a (f Y r) = D := (LaverWA0.MoveExactCutoffAction.exactHit F lt fit.le).2
  have fix {x} (h : x ≤ r) : f a x = x :=
    fixes_below_signature F m a _ (by omega)
  refine ⟨a ⋆ Y,by rw [signature_mul,fix crit],?_,?_⟩
  · exact (application_at F m a Y (fix le_rfl) rfl).trans hit
  · intro x xr fx
    exact (application_at F m a Y (fix xr.le) rfl).trans (fix fx)

theorem payWindow {Y G M R p b q w v r D : Nat}
    (hm : PeriodAtLeast32 (F m))
    (ysig : σ Y = p) (pb : p < b) (bq : b < q) (qw : q < w)
    (wv : w < v) (vr : v < r)
    (e0 : f Y p = b) (eb : f Y b = q) (eq : f Y q = v) (ew : f Y w = r)
    (gsig : σ G = r) (jump : f G r = D) (hit : f Y r ≤ D)
    (m0 : f M 0 = D) (cross : f G D ≤ f M 1)
    (r0 : f R 0 = 1) (r1 : f R 1 = 2) (r2 : f M 2 < f R 2)
    (rcap : f R (f 9 3) < m) : Narrow F m := by
  have l := liftRows hm
  have paid := r2.trans_le (act_le F m R 2)
  have dc : D < m := by rw [←m0]; exact (act_mono F m M (Nat.zero_le 2)).trans_lt paid
  have ry : r < f Y r := by
    have z := act_strict_below_cap F m Y w r (wv.trans vr) (hit.trans_lt dc)
    rwa [ew] at z
  have rd := ry.trans_le hit
  obtain ⟨J,jsig,correct,fix⟩ := raiseWindow ry hit dc (by omega)
  have n9 := l.large
  have large : 4 < f R 2 := by
    have qd := ry.trans_le hit
    have dd := act_mono F m M (Nat.zero_le 2)
    omega
  intro n s hn lo hi
  obtain ⟨u,g,hu⟩ := getSeed hm hn
  exact gridFlexible (M:=M) (k:=1) (C:=1) l.j0 lo hi (jsig.trans ysig) pb bq qw wv vr rd
    ((fix p (by omega) (by omega)).trans e0)
    ((fix b (by omega) (by omega)).trans eb)
    ((fix q (by omega) (by omega)).trans eq)
    ((fix w (by omega) (by omega)).trans ew).ge
    gsig jump correct (by omega) (by decide) m0 cross r0 r1 r2 l.j0 l.j1
    (l.j2.trans_lt large) g ((act_mono F m R hu).trans_lt rcap)

/-- A convenient way of obtaining sufficient grid space. -/
theorem gridBridge {B ν : Nat} (hm : PeriodAtLeast32 (F m))
    (sb : σ B = 3) (big : ν < f B 3) (wide : f 9 3 ≤ f B 3)
    (live : f B 8 < m) :
    ∃ R, f R 0 = 1 ∧ f R 1 = 2 ∧ ν < f R 2 ∧ f R (f 9 3) < m := by
  let l := liftRows hm
  have a := act_from_low F m 1 3 256 8 l.large (v1_8 (F 9)) (by decide) (by decide)
  have fix (i : Nat) (h : i < 3) : f B i = i := fixes_below_signature F m B i (by omega)
  refine ⟨B ⋆ 1,?_,?_,?_,?_⟩
  · exact (application_at F m B 1 (fix 0 (by decide)) l.j0).trans (fix 1 (by decide))
  · exact (application_at F m B 1 (fix 1 (by decide)) l.j1).trans (fix 2 (by decide))
  · rw [application_at F m B 1 (fix 2 (by decide)) l.j2]
    exact big.trans_le (act_mono F m B (by decide))
  · have h := act_application F m B 1 3
    rw [a] at h
    exact (act_mono F m (B ⋆ 1) wide).trans_lt (h.trans_lt live)

#print axioms payWindow
#print axioms gridBridge

end Q5Bounds.Q5.Lower.Third
