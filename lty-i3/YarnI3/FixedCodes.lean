import YarnI3.TablesInside

/-! Every internal set of formulas agrees under inclusion and under each proper row. Its members lie below the first point moved by that row. -/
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
variable (f : NumArg (names H)) (l : n+1 < M.extra+6)

def Protected (f : NumArg (names H)) (l : n+1 < M.extra+6) :=
  ∃ a : M.N n, Frame (M.R n) a ∧ ∀ z, M.R n z a → M.J f l z = M.liftTo n z

theorem protected_row {x y : M.arith.X} (h : lt x y) (l : n+1 < M.extra+6) :
    M.Protected (M.code x y) l :=
  ⟨M.belowSet n x,M.low_frame _ _,fun _ t => M.J_still l h t⟩

theorem J_number {i : M.N n} (h : NatSet (M.R n) i) :
    M.J f l i = M.liftTo n i := by
  obtain ⟨x,rfl⟩ := (M.omega_exact n i).mp (((M.world n).W i).mpr h)
  exact (M.bar_moves f l x).trans (M.bar_up n x).symm

theorem J_subnumber {i x : M.N n} (h : NatSet (M.R n) i) (k : M.R n x i) :
    M.J f l x = M.liftTo n x :=
  M.J_number f l (((M.world n).W x).mp ((nice (M.pilot.pure n) (M.world n).W h).2.1 x k))

theorem J_lang {i L : M.N n} (h : NatSet (M.R n) i) (k : Lang (M.R n) i L) :
    M.J f l L = M.liftTo n L := by
  have a : Lang (M.R (n+1)) (M.J f l i) (M.J f l L) := ((M.mover f l).lang _ _).mp k
  rw [M.J_number f l h] at a
  have b := ((M.includeOne n).lang _ _).mp k
  exact F1PA.Sets.ext (M.pilot.pure _) fun x => ⟨a.2 _ b.1 x,b.2 _ a.1 x⟩

variable {f l}
theorem Protected.formula (p : M.Protected f l) {i L x : M.N n}
    (h : NatSet (M.R n) i) (k : Lang (M.R n) i L) (a : M.R n x L) :
    M.J f l x = M.liftTo n x := by
  obtain ⟨t,g,b⟩ := p
  exact b x (k.2 _ (g.closed_self (g.trans _ (g.nat_mem h))) _ a)

theorem old_nat {i : M.N (n+1)} (h : NatSet (M.R (n+1)) i) :
    ∃ z, NatSet (M.R n) z ∧ M.liftTo n z = i := by
  obtain ⟨x,rfl⟩ := M.from_old ((M.whole_frame n).nat_mem h)
  exact ⟨_,((M.includeOne n).natural _).mpr h,rfl⟩

theorem old_assignment {i v : M.N n} {a : M.N (n+1)}
    (h : Maps (M.R (n+1)) a (M.liftTo n i) (M.liftTo n v)) :
    ∃ b, Maps (M.R n) b i v ∧ M.liftTo n b = a := by
  obtain ⟨x,rfl⟩ := M.from_old ((M.whole_frame n).maps_mem (M.is_old i) (M.is_old v) h)
  exact ⟨_,((M.includeOne n).maps _ _ _).mpr h,rfl⟩

end Model

end ArrayRows

end
end YarnI3
