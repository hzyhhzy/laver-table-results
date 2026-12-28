import YarnI3.Flags
import YarnI3.DecodeSet

/-! The complete certificate stream has a single graph in every model, including level zero. -/
namespace YarnI3
open YarnI3.Dyadic F1PA.Machine Scene LTF.HUGE.Finite Label
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {H : Periods} {P Q T : Domain H} {W : Scene H} {i j k : W.Ix}
  {n m a q : Nat} {C : Nat → Nat → Nat} {D : W.Route i j} {E : W.Route j k}

namespace ArrayRows
variable {G : Matrix H} {b : Bool} {U V : Col}

open Concrete SortOf
variable {u : Coordinated (names H)}

namespace Model
variable (M : Model H)

open LTF.A.Model (S le lt pair mul)

open F1PA.Sets
open scoped F1PA.Sets.World

def coded (W : Scene H) (k : Nat) := ∃ i, k = LTF.A.Model.pair i (W.sys.cert i)

theorem read_pair (i w : M.arith.X) : M.u.yes (fun r =>
    M.digit (LTF.A.Model.pair i w) r = LTF.A.Model.pair (M.digit i r) (M.digit w r)) := by
  let t := M.arith.numeral 2
  exact (t.pow (M.arith.refl i)).mul ((t.mul (M.arith.refl w)).add (M.arith.numeral 1))

theorem coded_iff (i w : M.arith.X) :
    M.accepted coded (LTF.A.Model.pair i w) ↔ M.arith.stream i w := by
  change _ ↔ M.u.yes (fun r => M.digit w r = r.W.sys.cert (M.digit i r))
  apply M.u.local_congr
  apply M.u.mono (M.read_pair i w)
  intro r e
  rw [e]
  constructor
  · rintro ⟨k,p⟩
    obtain ⟨a,b⟩ := LTF.A.Model.pair_inj p
    rw [a]
    exact b
  intro a
  exact ⟨M.digit i r,congrArg _ a⟩

theorem records (n : Nat) :
    Inner.Represented (M.world n) (M.copy n).records := by
  obtain ⟨b,g⟩ := M.flags coded n
  apply Inner.of_codes _ _ b
  intro i w
  have h (x : (M.world n).NatIn) : ∃ y, M.toNat n y = x := ⟨_,M.right _ x⟩
  obtain ⟨x,rfl⟩ := h i
  obtain ⟨y,rfl⟩ := h w
  rw [← M.toNat_pair]
  change M.R n (M.bar n (LTF.A.Model.pair x y)) b ↔
    M.arith.stream (M.fromNat n (M.toNat n x)) (M.fromNat n (M.toNat n y))
  rw [M.left,M.left,g,M.coded_iff]

theorem actual_map (n : Nat) (ok : M.arith.u.Verified) :
    ∃ q, ∃ f : M.arith.X → M.arith.X, ∃ F : M.N n,
      LTF.HUGE.Rows.TheoremAt LTF.HUGE.Rows.plain (Universal.denyCode q) ∧
      Maps (M.R n) F (M.world n).w (M.world n).w ∧
      (∀ i, At (M.R n) F (M.bar n i) (M.bar n (f i))) ∧
      ∀ i, Universal.Confirm q (f i) (f (S i)) := by
  obtain ⟨q,f,h,e,t⟩ := M.arith.stream_read ok
  obtain ⟨F,m,g⟩ := (M.copy n).function (M.records n) e
  exact ⟨q,f,F,h,m,g,t⟩

end Model

end ArrayRows

end
end YarnI3
