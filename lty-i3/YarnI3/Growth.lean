import YarnI3.Realizations

/-! The failure of strict comparison allows an arbitrary external
growth requirement on adjacent digits. A finite conjunction can be
handled by taking the pointwise maximum. -/
namespace YarnI3
open YarnI3.Dyadic Scene LTF.HUGE.Finite
noncomputable section
set_option maxHeartbeats 1800000
variable {H : Periods}

namespace Universal

def SystemFor.Fast {P : LTF.B.Fm} {h s b} (U : SystemFor P H h s b) (f : Nat → Nat) :=
  ∀ i, i < U.A.L → ∀ j, j ≤ U.A.depth i → f j ≤ U.A.depth (i+1)

def Rich (H : Periods) := ∀ (f : Nat → Nat) (h k n : Nat), 2 ≤ h →
  ∃ U : System H h (time h k) (c H (time h k + width h n)), U.Fast f

theorem Rich.batches (s : Rich H) : Abundant (H:=H) Batch.Verified := by
  intro f h k n p
  obtain ⟨U,t⟩ := s f h k n p
  exact ⟨U.batch,t,U,rfl⟩

theorem Rich.supply (s : Rich H) : Supply H := by
  intro h k n l
  obtain ⟨U,_⟩ := s id h k n l
  exact ⟨U⟩

def charge {P : LTF.B.Fm} (p : BoundProofFor P) (f : Nat → Nat) (i : Nat) (x y : p.D.Elem) :=
  max (need p i x y) (f i)

theorem fast_for (P : LTF.B.Fm) (f : Nat → Nat) (h s b : Nat) :
    (∃ U : SystemFor P H h s b, U.Fast f) ↔
    ∃ p : BoundProofFor P, (budget H h).Terminal p.D.lt (charge p f) s b := by
  constructor
  · rintro ⟨U,hf⟩
    refine ⟨U.p,Tower.Budget.terminal_iff.mpr ⟨U.A.f,U.A.L,U.A.u,?_,U.A.stop⟩⟩
    refine ⟨U.A.run.first,U.A.run.init,U.A.run.live,U.A.run.good,?_,U.A.run.move⟩
    exact fun i l => ⟨(U.A.run.tick i l).1,(U.A.run.tick i l).2.1,fun j m =>
      Nat.max_le.mpr ⟨U.ready i l j m,hf i l j m⟩⟩
  rintro ⟨p,a⟩
  obtain ⟨g,L,u,w,t⟩ := Tower.Budget.terminal_iff.mp a
  have atMost := fun i l j m => Nat.max_le.mp ((w.tick i l).2.2 j m)
  refine ⟨⟨p,⟨g,L,u,?_,t⟩,fun i l j m => (atMost i l j m).1⟩,
    fun i l j m => (atMost i l j m).2⟩
  refine ⟨w.first,w.init,w.live,w.good,?_,w.move⟩
  exact fun i l => ⟨(w.tick i l).1,(w.tick i l).2.1,fun j m =>
    Nat.le_trans (need_large p _ _ _) (atMost i l j m).1⟩

theorem fast_iff (f : Nat → Nat) (h s b : Nat) :
    (∃ U : System H h s b, U.Fast f) ↔
    ∃ p : BoundProof, (budget H h).Terminal p.D.lt (charge p f) s b :=
  fast_for head f h s b

theorem rich_of_not_lt (wf : WellFounded (yarn H).lt) (S : Sound)
    (bad : ¬ PTO S < LTY H wf) : Rich H := by
  intro f h k n _
  apply (fast_iff ..).mpr
  apply Classical.byContradiction
  intro no
  apply bad
  apply WO.type_lt.mpr
  apply WO.sup_lt_iff.mpr
  let s := time h k
  let b := c H (time h k + width h n)
  exact ⟨(yarn H).pt s b,fun p => (budget H h).bound_of_exclusion wf (orders S p)
    (charge (certified p) f) s b (fun a => no ⟨certified p,a⟩)⟩

theorem well_of_not_rich (wf : WellFounded (yarn H).lt)
    (no : ¬ Rich H) (p : BoundProof) : WellFounded p.D.lt := by
  apply Classical.byContradiction
  intro ill
  apply no
  intro f h k n _
  apply (fast_iff ..).mpr
  exact ⟨p,Classical.byContradiction fun e => ill ((budget H h).wf_of_exclusion wf e)⟩

/-- A one-point loop is enough to force consistency. The resulting
model need not be standard or contain any externally given real. -/
theorem model_of_not_rich (wf : WellFounded (yarn H).lt) (no : ¬ Rich H) :
    ∃ (X : Type) (A : F1PA.Sets.World X), ChoiceIn A.rel ∧ I3 A.rel := by
  apply Classical.byContradiction
  intro bad
  let D : Presentation := ⟨.zero,.zero⟩
  have valid : LTF.HUGE.Rows.TheoremAt LTF.HUGE.Rows.plain (denyCode (edge D).code) := by
    rw [← deny_code]
    apply LTF.HUGE.Standard.completeness
    intro X r U s
    change LTF.B.Fm.Holds r s head → _
    intro a
    obtain ⟨ac,i3,w,_⟩ := head_true.mp a
    exact (bad ⟨X,⟨r,s 2,U,w⟩,ac,i3⟩).elim
  have well : WellFounded D.lt := well_of_not_rich wf no ⟨D,valid⟩
  exact no_infinite well (fun _ => ⟨0,rfl⟩) (fun _ => rfl)

theorem sound_of_not_rich (wf : WellFounded (yarn H).lt) (no : ¬ Rich H) : Sound := by
  obtain ⟨X,A,ac,i3⟩ := model_of_not_rich wf no
  intro p
  exact ⟨Presentation.linear_standard A p.D (check_in_pure p.valid A.U ac i3).1,
    well_of_not_rich wf no (certified p)⟩

theorem target_of_not_rich (wf : WellFounded (yarn H).lt) (no : ¬ Rich H) : Target := by
  have S := sound_of_not_rich wf no
  exact ⟨H,wf,S,Classical.byContradiction fun bad => no (rich_of_not_lt wf S bad)⟩

end Universal

namespace Constraint
variable {P : Domain H}

/-- A condition on the ambient system, with no restriction on the names. -/
def flag (P : Domain H) (F : Scene H → Prop) : Constraint P :=
  ⟨0,fun W => ⟨fun _ _ _ _ => F W,fun _ _ _ h _ => h,fun _ _ _ _ h _ => h⟩⟩

def growth (f : Nat → Nat) (W : Scene H) := W.sys.Fast f

theorem large_growth (f : Nat → Nat) (p : P.Populated) (wf : WellFounded (yarn H).lt)
    (s : Universal.Rich H) : (flag P (fun W => growth f W ∧ W.sys.Verified)).Large := by
  intro n
  let h := n+2
  have high : 2 ≤ h := by unfold h; omega
  have clock : time h 0 ≤ time h n := by
    rw [time,time]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.zero_le _))) _
  obtain ⟨U,fast⟩ := s f h n n high
  have a := total_of_wf H wf
  let W : Scene H := ⟨h,time h n,_,U.batch,a,high,clock⟩
  have l := U.A.long a high rfl (Nat.le_refl _)
  let i : W.Ix := ⟨0,Nat.lt_trans (Nat.zero_lt_succ _) l⟩
  let C := powerColumn H h n
  have b : Block W i n C := by
    apply powers a U.A.run.first
    change c H (U.A.u.stage 0 + width h n) ≤ U.A.u.cap 0
    rw [U.A.run.init,U.A.run.first]
    exact Nat.le_refl _
  obtain ⟨x,g⟩ := p W i (C 0 0) (inside (b.1 0 (Nat.zero_le _)).column (Nat.zero_le _))
  have e : W.d i = n := by
    change digit h (U.A.u.stage 0) = n
    rw [U.A.run.first,digit_at]
  exact ⟨W,i,C,x,Nat.le_add_right n 2,Nat.zero_le _,Nat.le_of_eq e.symm,b,g,fast,U,rfl⟩

end Constraint
end
end YarnI3
