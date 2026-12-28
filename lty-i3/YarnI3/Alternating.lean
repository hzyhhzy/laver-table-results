import YarnI3.StartingCell
import YarnI3.Output

/-! Select every second column. The omitted first pair supplies a cell whose lower support is fixed while the cell itself moves strictly upward. -/
namespace YarnI3
open YarnI3.Dyadic F1PA.Machine Scene LTF.HUGE.Finite
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {H : Periods} {P Q S T : Domain H} {W : Scene H} {i j k : W.Ix}
  {n m a q : Nat} {C : Nat → Nat → Nat} {D : W.Route i j} {E : W.Route j k}

namespace Cell

theorem alternating (i : W.Ix) (k n : Nat) (l : 6 ≤ W.h)
    (b : Block W i (2*n+2) (powerColumn H W.h k)) :
    ∃ (C : Nat → Nat → Nat) (x : Cell) (R : Roster i),
      Block W i n C ∧ ok W (C 0 0) x ∧ R.Ready n C ∧ (starting H).holds W i n C R x := by
  let V := powerColumn H W.h k
  let C := fun m => V (2*m+2)
  let L := Route.jump i (time W.h k) (stride W.h + stride W.h)
  have t : Block W i n C := by
    constructor
    · intro a g
      exact b.1 _ (by omega)
    intro a d g p
    exact b.2 _ _ (by omega) (by omega)
  have r : (Roster.uniform L).Ready n C := by
    apply Roster.uniform_ready
    intro a g m p
    have e : 2*(a+1)+2 = 2*a+2+2 := by omega
    have k' := inside (t.1 (a+1) g).column p
    unfold C at k' ⊢
    rw [e] at k' ⊢
    exact Route.jump_two i k _ m k'
  have e := b.2 0 1 (by decide) (by omega)
  have d := b.2 1 2 (by decide) (by omega)
  have h : V 0 0 = c H (time W.h k) := by simp [V,power_first]
  have live : c H (time W.h k) < W.cap i := by
    rw [← h]
    exact inside e.left (Nat.zero_le _)
  refine ⟨C,next (V 0) (V 1),Roster.uniform L,t,
    next_ok (b.1 0 (Nat.zero_le _)) e d (by omega),r,l,next_free d l,?_⟩
  rw [Roster.uniform_now]
  constructor
  · change L.Fixes (V 0 0)
    rw [h]
    exact Route.jump_low _ _ _ live
  change V 1 (min 5 5) < L.go (V 0 0)
  have eq : L.go (V 0 0) = V 2 0 :=
    Route.jump_two i k 0 0 (inside d.right (Nat.zero_le _))
  rw [eq]
  exact Nat.lt_of_le_of_lt (Scene.below d.left (by omega)) d.gap

theorem first_run (wf : WellFounded (yarn H).lt) (rich : Universal.Rich H) (f : Nat → Nat)
    (n : Nat) : ∃ (o : Instance (space H) n) (R : Roster o.i), R.Ready n o.C ∧
        (starting H).holds o.W o.i n o.C R o.x ∧ o.W.sys.Fast f := by
  let h := n+6
  have high : 2 ≤ h := by unfold h; omega
  have clock : time h 0 ≤ time h n := by
    rw [time,time]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.zero_le _))) _
  obtain ⟨U,fast⟩ := rich f h n (2*n+2) high
  have a := total_of_wf H wf
  let W : Scene H := ⟨h,time h n,_,U.batch,a,high,clock⟩
  have l := U.A.long a high rfl (Nat.le_refl _)
  let i : W.Ix := ⟨0,Nat.lt_trans (Nat.zero_lt_succ _) l⟩
  have b : Block W i (2*n+2) (powerColumn H h n) := by
    apply powers a U.A.run.first
    change c H (U.A.u.stage 0 + width h (2*n+2)) ≤ U.A.u.cap 0
    rw [U.A.run.init,U.A.run.first]
    exact Nat.le_refl _
  obtain ⟨C,x,R,t,p,r,g⟩ := alternating i n n (Nat.le_add_left 6 n) b
  have e : W.d i = n := by
    change digit h (U.A.u.stage 0) = n
    rw [U.A.run.first,digit_at]
  exact ⟨⟨W,i,C,x,Nat.le_add_right _ _,Nat.le_of_eq e.symm,t,p⟩,R,r,g,fast⟩

end Cell

end
end YarnI3
