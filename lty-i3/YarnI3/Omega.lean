import YarnI3.AllNumbers
import YarnI3.PullBack

/-! The internal natural numbers have exactly the selected order type, at every level including the first one. -/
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
open LTF.A.Model (lt_succ_self)

def world (n : Nat) : World (M.N n) :=
  let e := omega_exists (M.pilot.pure n) (M.bar n (LTF.A.Model.num 0))
  ⟨M.R n,e.choose,M.pilot.pure n,e.choose_spec⟩

theorem nat (n : Nat) (x : M.arith.X) : (M.world n).rel (M.bar n x) (M.world n).w :=
  ((M.world n).W _).mpr (fun _ h => M.contained n h x)

theorem up_mem (n : Nat) (x y : M.N n) :
    M.R n x y ↔ M.R (n+1) (M.liftTo n x) (M.liftTo n y) :=
  (M.pilot.row n).inc_mem _ (M.pilot.step_inc n) x y

theorem all_numbers (n : Nat) : ∃ b, ∀ t, M.R n t b ↔ ∃ i, M.bar n i = t := by
  obtain ⟨b,h⟩ := M.all_numbers_above n
  have s (z : M.N (n+1)) (p : M.R (n+1) z b) :
      M.R (n+1) z (M.liftTo n (M.world n).w) := by
    obtain ⟨i,rfl⟩ := (h z).mp p
    rw [← M.bar_up]
    exact (M.up_mem n _ _).mp (M.nat n _)
  obtain ⟨a,e⟩ := (M.pilot.row n).pullback (M.pilot.row (n+1)) (M.pilot.step_inc n)
    (x := (M.world n).w) (y := b) s
  change M.liftTo n a = b at e
  refine ⟨a,fun z => ?_⟩
  rw [M.up_mem,e,h]
  apply exists_congr
  intro i
  rw [← M.bar_up]
  exact ⟨fun t => (M.pilot.row n).inc_inj _ (M.pilot.step_inc n) t,congrArg _⟩

theorem omega_exact (n : Nat) (t : M.N n) :
    (M.world n).rel t (M.world n).w ↔ ∃ i, M.bar n i = t := by
  obtain ⟨a,h⟩ := M.all_numbers n
  have ind : Ind (M.R n) a := by
    refine ⟨⟨_,(h _).mpr ⟨_,rfl⟩,M.bar_empty n⟩,?_⟩
    intro z k
    obtain ⟨i,rfl⟩ := (h _).mp k
    exact ⟨_,(h _).mpr ⟨_,rfl⟩,M.bar_succ n i⟩
  refine ⟨fun g => (h _).mp (((M.world n).W _).mp g a ind),?_⟩
  rintro ⟨i,rfl⟩
  exact M.nat n i

def toNat (n : Nat) (x : M.arith.X) : (M.world n).NatIn := ⟨M.bar n x,M.nat n x⟩
def fromNat (n : Nat) (x : (M.world n).NatIn) := ((M.omega_exact n x.val).mp x.property).choose

theorem right (n : Nat) (x : (M.world n).NatIn) : M.toNat n (M.fromNat n x) = x :=
  Subtype.ext ((M.omega_exact n x.val).mp x.property).choose_spec

theorem left (n : Nat) (x : M.arith.X) : M.fromNat n (M.toNat n x) = x :=
  M.bar_inj (congrArg Subtype.val (M.right n (M.toNat n x)))

theorem toNat_lt (n : Nat) (x y : M.arith.X) : lt (M.toNat n x) (M.toNat n y) ↔ lt x y :=
  M.bar_lt_iff n x y

end Model

end ArrayRows

end
end YarnI3
