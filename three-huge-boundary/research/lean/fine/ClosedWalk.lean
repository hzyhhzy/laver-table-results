import ComposedCuts
import Frozen

set_option maxHeartbeats 3200000
set_option autoImplicit false
namespace Q5Bounds.FiniteTable.JWindow
open LowProducts
variable {F : BinaryFamily} {n m a c i : Nat}
theorem walkLift (E : Walk F n c) (le : n ≤ m) :
    ∃ C, Walk F m C ∧ C % 2^n = c := by
  induction E with
  | nil => exact ⟨0,.nil,Nat.zero_mod _⟩
  | @step i b c l h _ ih =>
    obtain ⟨C,v,p⟩ := ih
    refine ⟨_,.step (b:=b) l h v,?_⟩
    have d := Nat.pow_dvd_pow 2 le
    rw [(F m).comp_projection (F n) d, ← (F n).comp_mod_left,
      ←(F n).comp_mod_right, (F m).projection (F n) d, p]

theorem walkSig (le : n ≤ m) (p : a % 2^n = c) (l : signature n c < n) :
    signature m a = signature n c := by
  have e : signature n a = signature n c :=
    signature_mod_eq (p.trans (Nat.mod_eq_of_lt (p ▸ Nat.mod_lt a (Nat.two_pow_pos n))).symm)
  exact (signature_lift le (e.trans_lt l)).trans e

theorem walkRead (le : n ≤ m) (p : a % 2^n = c) (l : act F n c i < n) :
    act F m a i = act F n c i := by
  have e : (F m).mul a (2^i) % 2^n = (F n).mul c (2^i) := by
    rw [(F m).projection (F n) (Nat.pow_dvd_pow 2 le),←(F n).mul_mod_left,p]
  exact walkSig le e l

def OpenWalk (F : BinaryFamily) (n : Nat) : Prop :=
  ∃ c g x d r, Walk F n c ∧ Walk F n g ∧
    act F n c 2 < x ∧ x < act F n c 4 ∧
    act F n ((F n).mul c 1) x = r ∧ act F n c 4 < r ∧
    act F n ((F n).mul c 1) r ≤ d ∧
    d < n ∧ signature n g = r ∧ act F n g d < n

end Q5Bounds.FiniteTable.JWindow

namespace Q5Bounds.ThirdBarrier
open FiniteTable JWindow
universe w
theorem closedBefore17 (h : ThreeHuge.H4.{w}) :
    ∃ q, FirstAt 1 (2^16) q ∧ ∀ n, n ≤ q → ¬ OpenWalk tables n := by
  apply h.suffices
  intro O i₀ l₀ k₀ d₀ x₀ R
  let w : ThreeHuge.Tree.State O := ⟨x₀,R.valid⟩
  obtain ⟨m,p⟩ := (ThreeHuge.Tree.algebra O).orderAt w
  let T : ThreeHuge.Tree.Chart O := ⟨w,m,p,R⟩
  refine ⟨_,cross_action T.belowH,?_⟩
  intro n ub step
  have le := ub.trans T.belowH
  obtain ⟨c,g,x,d,r,cl,gl,a,b,t,u,v,e,s,ok⟩ := step
  obtain ⟨C,c',cp⟩ := walkLift cl le
  obtain ⟨G,g',gp⟩ := walkLift gl le
  have y : (tables m).mul C 1 % 2^n = (tables n).mul c 1 := by
    rw [(tables m).projection (tables n) (Nat.pow_dvd_pow 2 le),←(tables n).mul_mod_left,cp]
  have rh : r < n := by
    by_contra! f
    exact e.not_ge ((le_act tables n _ n le_rfl).trans
      ((act_mono tables n ((tables n).mul c 1) f).trans v))
  have ex := T.noWalk c' g' (y:=(tables m).mul C 1) rfl
    ((walkRead le cp (a.trans (b.trans (u.trans rh)))).trans_lt a)
    (b.trans_eq (walkRead le cp (u.trans rh)).symm)
    ((walkRead le y (t.trans_lt rh)).trans t)
    ((walkRead le cp (u.trans rh)).trans_lt u)
    ((walkRead le y (v.trans_lt e)).le.trans v)
    (Nat.le_of_lt_succ (e.trans_le ub))
    ((walkSig le gp (s.trans_lt rh)).trans s)
  have tg := (walkRead le gp ok).trans_lt ok
  exact ex.not_ge (Nat.le_of_lt_succ (tg.trans_le ub))
#print axioms closedBefore17
end Q5Bounds.ThirdBarrier
