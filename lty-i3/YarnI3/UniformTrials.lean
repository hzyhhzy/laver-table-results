import YarnI3.UniformOracle
import YarnI3.Chains

/-! Failure of the strict bound gives arbitrarily large systems with a
fixed certificate language. The checked presentation can vary with the
system. No attempt is made to choose a single order cofinal in the PTO. -/
namespace YarnI3.Universal
open YarnI3.Dyadic
open F1PA F1PA.Machine
open LTF.HUGE.Finite
noncomputable section
set_option maxHeartbeats 1400000

structure SystemFor (P : LTF.B.Fm) (H : Periods) (h s b : Nat) where
  p : BoundProofFor P
  A : Trial H p.D h s b
  ready : ∀ i, i < A.L → ∀ j, j ≤ A.depth i →
    need p j (A.f j) (A.f (j+1)) ≤ A.depth (i+1)

variable {H : Periods} {h s b n k : Nat}

abbrev System := SystemFor head

theorem system_iff : Nonempty (System H h s b) ↔
    ∃ p : BoundProof, (budget H h).Terminal p.D.lt (need p) s b := by
  constructor
  · rintro ⟨⟨p,A,r⟩⟩
    refine ⟨p,Tower.Budget.terminal_iff.mpr ⟨A.f,A.L,A.u,?_,A.stop⟩⟩
    refine ⟨A.run.first,A.run.init,A.run.live,A.run.good,?_,A.run.move⟩
    exact fun i l => ⟨(A.run.tick i l).1,(A.run.tick i l).2.1,r i l⟩
  rintro ⟨p,a⟩
  obtain ⟨f,L,u,g,t⟩ := Tower.Budget.terminal_iff.mp a
  refine ⟨⟨p,⟨f,L,u,?_,t⟩,fun i l => (g.tick i l).2.2⟩⟩
  refine ⟨g.first,g.init,g.live,g.good,?_,g.move⟩
  exact fun i l => ⟨(g.tick i l).1,(g.tick i l).2.1,fun j m =>
    Nat.le_trans (need_large p _ _ _) ((g.tick i l).2.2 j m)⟩

namespace SystemFor
variable {P : LTF.B.Fm} (U : SystemFor P H h s b) {i j k l w v : Nat}

def cert (j : Nat) := need U.p j (U.A.f j) (U.A.f (j+1))
def G (i j w : Nat) := j ≤ U.A.depth i ∧ w ≤ U.A.depth i ∧ w = U.cert j

theorem persist (l : i ≤ k) (r : k ≤ U.A.L) (p : U.G i j w) : U.G k j w :=
  let z := U.A.run.depth_mono l r
  ⟨Nat.le_trans p.1 z,Nat.le_trans p.2.1 z,p.2.2⟩

theorem single (p : U.G i j w) (q : U.G k j v) : w = v := p.2.2.trans q.2.2.symm

theorem correct (a : i < U.A.L) (p : U.G i j w) : Matches P w := by
  rw [p.2.2]
  exact need_ok U.p _ _ _ (U.A.run.good i a j p.1)

theorem common (p : U.G i j w) (q : U.G k l v) : Same w v := by
  rw [p.2.2,q.2.2]
  exact ⟨_,_,_,_,_,⟨_,rfl⟩,⟨_,rfl⟩⟩

theorem linked (p : U.G i j w) (q : U.G k (j+1) v) : Link w v := by
  rw [p.2.2,q.2.2]
  exact need_link U.p _ _ _ _

theorem available (a : Total) (hh : 2 ≤ h) (clock : time h 0 ≤ s) (l : i < U.A.L)
    {V : Nat → Nat} (u : Usable H h (U.A.u.stage i) (U.A.u.cap i) V) :
    i+1 < U.A.L ∧ ∀ j, j ≤ U.A.depth i → ∃ w, U.G (i+1) j w ∧ Matches P w := by
  have m := (U.A.usable_next a hh clock l u).1
  refine ⟨m,?_⟩
  intro j r
  have g : U.G (i+1) j (U.cert j) :=
    ⟨Nat.le_trans r (Nat.le_of_lt (U.A.run.tick i l).2.1),U.ready i l j r,rfl⟩
  exact ⟨_,g,U.correct m g⟩

end SystemFor

def Supply (H : Periods) := ∀ h k n, 2 ≤ h →
  Nonempty (System H h (time h k) (c H (time h k + width h n)))

theorem supply_of_not_lt (wf : WellFounded (yarn H).lt) (S : Sound)
    (bad : ¬ PTO S < LTY H wf) (h s b : Nat) : Nonempty (System H h s b) := by
  apply system_iff.mpr
  exact Classical.byContradiction fun no => bad (WO.type_lt.mpr (WO.sup_lt_iff.mpr
    ⟨(yarn H).pt s b,fun p => (budget H h).bound_of_exclusion wf (orders S p) (need (certified p))
      s b (fun a => no ⟨certified p,a⟩)⟩))

/-- The initial table and digits may grow independently of the proof. -/
theorem plenty (wf : WellFounded (yarn H).lt) (S : Sound)
    (bad : ¬ PTO S < LTY H wf) (h k n : Nat) (l : 2 ≤ h) :
    ∃ U : System H h (time h k) (c H (time h k + width h n)),
      n+1 < U.A.L ∧ Fan H (U.A.atStage 0) h n (powerColumn H h k) := by
  obtain ⟨U⟩ := supply_of_not_lt wf S bad h (time h k) (c H (time h k + width h n))
  have a := total_of_wf H wf
  refine ⟨U,U.A.long a l rfl (Nat.le_refl _),powers a U.A.run.first ?_⟩
  change c H (U.A.u.stage 0 + width h n) ≤ U.A.u.cap 0
  rw [U.A.run.first,U.A.run.init]
  exact Nat.le_refl _

theorem strict_of_no_supply (wf : WellFounded (yarn H).lt) (S : Sound)
    (no : ¬ Supply H) : PTO S < LTY H wf :=
  Classical.byContradiction fun bad => no (fun _ _ _ _ => supply_of_not_lt wf S bad _ _ _)

theorem sound_of_no_supply (wf : WellFounded (yarn H).lt)
    (linear : ∀ p : Checked, Linear p.D.lt) (no : ¬ Supply H) : Sound := by
  intro p
  refine ⟨linear p,Classical.byContradiction ?_⟩
  intro ill
  apply no
  intro h k n _
  apply system_iff.mpr
  exact ⟨certified p,Classical.byContradiction fun e => ill ((budget H h).wf_of_exclusion wf e)⟩

theorem target_of_no_supply (wf : WellFounded (yarn H).lt)
    (linear : ∀ p : Checked, Linear p.D.lt) (no : ¬ Supply H) : Target :=
  let S := sound_of_no_supply wf linear no
  ⟨H,wf,S,strict_of_no_supply wf S no⟩

end
end YarnI3.Universal
