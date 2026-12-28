import YarnI3.Pairing

/-! Named images exist for every auxiliary sort. Pairing preserves all tests in both directions, including tests with quantified parameters. -/
namespace YarnI3
open YarnI3.Dyadic F1PA.Machine Scene LTF.HUGE.Finite
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {H : Periods} {P Q S T : Domain H} {W : Scene H} {i j k : W.Ix}
  {n m a q : Nat} {C : Nat → Nat → Nat} {D : W.Route i j} {E : W.Route j k}

variable {U V Z : Nat → Nat} {R : Roster i} {L : W.Local i}


namespace Coordinated
variable (u : Coordinated P) (e : Argument P (Domain.number H))
  (x y : Argument P Q)

def paired := u.yes (fun a => (Q a.W).Matches (a.row (e.value a.toSample)) (a.U 0)
  (a.C 1 0) (x.value a.toSample) (y.value a.toSample))

theorem pair_exists {g : Domain.Map P Q} (h : Domain.Map.Onto g) :
    ∃ y : Name P, u.paired e x ((Argument.single y).via g) := by
  obtain ⟨y,k⟩ := u.produce (e.pair x) (Marked.Spend.dense (Pairing.spend Q)) h
  refine ⟨y,u.mono (u.and (u.long 1) k) ?_⟩
  rintro a ⟨l,c⟩
  rw [Argument.pair_value] at c
  exact c l

namespace paired
variable {u e x y} (p : u.paired e x y)
include p

theorem via (f : Domain.Map Q S) : u.paired e (x.via f) (y.via f) := by
  apply u.mono (u.and (u.long 1) p)
  rintro a ⟨l,h⟩
  have s := a.ready.at_slot a.o.block (e.ok _) l
  have t := Block.slot a.o.block l
  have j := congrArg (f a.W).fn h
  unfold Params.stretch at j
  rw [(f a.W).commute (x.ok _) s,(f a.W).commute (y.ok _) t] at j
  exact j

theorem pair {z w : Argument P T} (q : u.paired e z w) :
    u.paired e (x.pair z) (y.pair w) := by
  apply u.mono (u.and p q)
  intro a h
  rw [Argument.pair_value,Argument.pair_value]
  exact Prod.ext h.1 h.2

theorem forward (t : Request Q) (a : u.rapid.check x t) : u.rapid.check y t := by
  apply Classical.byContradiction
  intro b
  have h := (u.rapid.check_reject y t).mpr b
  have k : u.yes (fun r => (t.test r.W).holds r.i r.U (x.value r.toSample)) := a
  have w : u.yes (fun r => (t.reject.test r.W).holds r.i r.U (y.value r.toSample)) := h
  obtain ⟨r,l,m,z,j,g⟩ := u.get (u.and (u.long 1) (u.and (u.high (t.rank+1))
    (u.and p (u.and k w))))
  have f := r.o.block.2 0 1 (by decide) l
  have s : Step (r.row (e.value r.toSample)) t.rank r.U (r.C 1) :=
    ⟨lower f.left (Nat.le_of_lt m),lower f.right (Nat.le_of_lt m),
      fun n i => r.ready.sync r.o.block (e.ok _) l n (by omega),
      Nat.le_of_eq (r.ready.sync r.o.block (e.ok _) l _ (by omega))⟩
  have v := (t.test r.W).transfer (x.ok _) s j
  rw [show _ = _ from z] at v
  exact (t.test r.W).conflict (lower f.right m) ((Q r.W).valid (y.ok _) (edge_slot f))
    v ((t.reject.test r.W).pass f m (y.ok _) g)

theorem test (t : Request Q) : u.rapid.check x t ↔ u.rapid.check y t := by
  refine ⟨p.forward t,fun h => Classical.byContradiction fun b => ?_⟩
  exact (u.rapid.check_reject y t).mp (p.forward _ ((u.rapid.check_reject x t).mpr b)) h

end paired
end Coordinated

end
end YarnI3
