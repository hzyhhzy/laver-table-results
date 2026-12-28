import YarnI3.Seeds

/-! The kernel of the action on a stored prefix. A row fixing its
endpoint changes no visible field except possibly the synchronizer.
The action of that synchronizer on admissible inputs still agrees. -/
namespace YarnI3.Label
open YarnI3.Dyadic F1PA.Machine LTF.HUGE.Finite Scene
noncomputable section
set_option maxHeartbeats 3100000
set_option maxRecDepth 10000
variable {H : Periods} {W : Scene H} {i j k : W.Ix} {u v w : Nat} {P : Domain H}
  {F : Clause P} {x x' y y' z : Label W} {U V T : Col} {b : Bool}
  {D : W.Route i j} {E : W.Route j k} {L M Q : W.Local i}

namespace Seed
variable (a : Seed F i)

theorem pre {n} (h : n ≤ a.r) : n < W.cap i := Nat.lt_of_le_of_lt h a.live

theorem from_base (f : a.Fits u) : Slot (Route.refl i) (a.O 0) u :=
  Slot.extend (Nat.le_of_lt (Nat.lt_trans (a.before 0) f.1)) f.2

theorem fits_domain (f : a.Fits u) : Cell.ok W u a.d := by
  have p := Cell.valid a.gd (a.from_base f)
  rwa [Cell.stay a.gd (a.from_base f).source] at p

theorem prod_live (g : D.go a.r < W.cap j) (h : E.go (a.lift D g).r < W.cap k) :
    (D.thenDo E).go a.r < W.cap k := by rwa [a.lift_r,← Route.chain] at h

theorem diamond (f : L.go a.r < W.cap i) (g : D.go a.r < W.cap j)
    (h : D.go (a.lift L f).r < W.cap j) :
    (D.raise L).go (a.lift D g).r < W.cap j := by
  rwa [a.lift_r,D.raise_go,← a.lift_r f]

theorem swap (f : L.go a.r < W.cap i) (g : D.go a.r < W.cap j)
    (h : D.go (a.lift L f).r < W.cap j)
    (t : (D.raise L).go (a.lift D g).r < W.cap j) :
    (a.lift L f).lift D h = (a.lift D g).lift (D.raise L) t := by
  rw [a.lift_comp f h (a.prod_live f h),a.lift_comp g t (a.prod_live g t)]
  exact (fun {M N : W.Route i j} (p : M = N) {k l} =>
    show a.lift M k = a.lift N l from by subst N; rfl) (D.exchange L)

theorem fixing (e : L.go a.r = a.r) : L.Fixes a.r := L.fixed_self (Nat.le_of_eq e) a.live

theorem holds (e : L.go a.r = a.r) {n} (l : n ≤ a.r) : L.go n = n := by
  rcases Nat.eq_or_lt_of_le l with rfl|p
  · exact e
  exact a.fixing e _ p

theorem same_O (g : L.go a.r < W.cap i) (e : L.go a.r = a.r) :
    (a.lift L g).O = a.O := funext fun n => a.fixing e _ (a.before n)

theorem same_next (g : L.go a.r < W.cap i) (e : L.go a.r = a.r) :
    (a.lift L g).next = a.next := by
  rw [a.lift_next]
  exact funext fun n => a.holds e (a.bound n)

theorem same_p (g : L.go a.r < W.cap i) (e : L.go a.r = a.r) :
    (a.lift L g).p = a.p := by
  change (P W).move L _ _ _ = _
  rw [(P W).fixed a.param (a.baseSlot g)
    (fun m t => a.fixing e m (Nat.lt_trans t (a.before 0))),a.fixing e _ (a.before 0)]
  exact (P W).stay a.param (a.baseSlot g).source

theorem same_c (g : L.go a.r < W.cap i) (e : L.go a.r = a.r) :
    (a.lift L g).c = a.c :=
  Cell.fixed a.gc fun n p => a.fixing e n (Nat.lt_trans p (a.before 0))

theorem same_d (g : L.go a.r < W.cap i) (e : L.go a.r = a.r) :
    (a.lift L g).d = a.d :=
  Cell.fixed a.gd fun n p => a.fixing e n (Nat.lt_trans p (a.before 0))

theorem same_apply (e : L.go a.r = a.r) (h : ok i (a.O 0) x) :
    move (L.raise a.R) (a.O 0) (a.next 0) x = move a.R (a.O 0) (a.next 0) x := by
  have o := a.fixing e _ (a.before 0)
  have p := a.holds e (a.bound 0)
  have s : Slot L (a.O 0) (a.O 0) := ⟨Nat.le_of_eq o,a.edgeSlot.source⟩
  have t : Slot L (a.next 0) (a.next 0) := ⟨Nat.le_of_eq p,a.edgeSlot.room⟩
  have w : Slot (L.raise a.R) (a.O 0) (a.next 0) := by
    refine ⟨?_,a.edgeSlot.room⟩
    exact Nat.le_of_eq ((congrArg (L.raise a.R).go o.symm).trans ((L.raise_go a.R _).trans p))
  have k := h.comp a.edgeSlot t
  rwa [self,L.exchange,← h.comp s w,self,eq_comm] at k

theorem lift_holds (g : D.go a.r < W.cap j) (e : L.go a.r = a.r) :
    (D.raise L).go (a.lift D g).r = (a.lift D g).r := by
  rw [a.lift_r,D.raise_go,e]

end Seed

end
end YarnI3.Label
