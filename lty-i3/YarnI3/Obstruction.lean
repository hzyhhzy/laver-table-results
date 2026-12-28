import YarnI3.CertificateSet
import YarnI3.GoodTransport

/-! At every height we now have a genuine internal graph with the full packet condition read on the model's own omega. It persists to any model carrying the same graph and arithmetic. -/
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
open Universal
variable (n : Nat)

def iso : ArithIso M.arith.X (M.world n).NatIn where
  f := M.toNat n
  g := M.fromNat n
  left := M.left n
  right := M.right n
  number := M.toNat_num n
  plus := M.toNat_plus n
  times := M.toNat_times n
  power := M.toNat_pow n
  order := M.toNat_lt n

theorem valid_records (ok : M.arith.u.Verified) : Good (M.copy n).records :=
  (M.iso n).good (M.arith.stream_good ok)

theorem obstructs (ok : M.arith.u.Verified) (r : Reader (M.world n)) (ac : ChoiceIn (M.R n)) (large : I3 (M.R n)) :
    False :=
  Universal.impossible _ r ac large (M.records n) (M.valid_records n ok)

structure Extension {X : Type} (A : World X) where
  Y : Type
  W : World Y
  Ar : ArithIso A.NatIn W.NatIn
  reals : ∀ R, Inner.Represented A R → Inner.Represented W (Ar.pull R)
  reader : Reader W
  choice : ChoiceIn W.rel
  large : I3 W.rel

theorem obstruction (ok : M.arith.u.Verified) (e : Extension (M.world n)) : False :=
  Universal.impossible _ e.reader e.choice e.large
    (e.reals _ (M.records n)) (e.Ar.good (M.valid_records n ok))

theorem target_of_extensions (wf : WellFounded (yarn H).lt)
    (models : ∀ F : Model H, ∃ n, Nonempty (Extension (F.world n))) : Target := by
  apply Universal.target_of_not_rich wf
  intro bad
  obtain ⟨F,ok⟩ := obtain_model wf bad
  obtain ⟨i,⟨e⟩⟩ := models F
  exact F.obstruction i ok e

theorem strict_of_extensions (wf : WellFounded (yarn H).lt) (r : Sound)
    (models : ∀ F : Model H, ∃ n, Nonempty (Extension (F.world n))) :
    PTO r < LTY H wf := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨F,ok⟩ := obtain_model wf (Universal.rich_of_not_lt wf r bad)
  obtain ⟨i,⟨e⟩⟩ := models F
  exact F.obstruction i ok e

end Model

end ArrayRows

end
end YarnI3
