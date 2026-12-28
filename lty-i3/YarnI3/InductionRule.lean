import YarnI3.NumericInduction
import YarnI3.Stream

/-! Interpret induction with a finite tuple of arbitrary parameters.
To refute the successor clause we request two new digit coordinates. -/
namespace YarnI3
open YarnI3.Dyadic Scene
open LTF.A.Model (ext num S)
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 8600
variable {H : Periods} {P : Domain H} {n : Nat}

abbrev Numeric (P : Domain H) (n : Nat) := (P.Vec n).prod (Domain.number H)

namespace Digits
variable (D : Digits P)

def put : Domain.Map (P.Vec (n+1)) (Numeric P n) := fun W => {
  fn := fun x => (fun j => x j.succ,(D.get W).fn (x 0))
  valid := fun h => ⟨fun j => h j.succ,(D.get W).valid (h 0)⟩
  commute := fun h s => Prod.ext rfl (D.stable (h 0) s) }

def pick (i : Fin 2) : Domain.Map ((P.Vec n).prod (P.Vec 2)) (Numeric P n) :=
  fun W => {
    fn := fun x => (x.1,(D.get W).fn (x.2 i))
    valid := fun h => ⟨h.1,(D.get W).valid (h.2 i)⟩
    commute := fun h s => Prod.ext rfl (D.stable (h.2 i) s) }

def succ : Request ((P.Vec n).prod (P.Vec 2)) :=
  ⟨0,fun W => {
    holds := fun _ _ x => (D.get W).fn (x.2 1) = Nat.succ ((D.get W).fn (x.2 0))
    transfer := fun h s k =>
      (D.stable (h.2 1) s.slot).trans (k.trans (congrArg Nat.succ (D.stable (h.2 0) s.slot).symm)) }⟩

def violation (T : Request (Numeric P n)) :=
  D.succ.both ((T.pull (D.pick 0)).both (T.reject.pull (D.pick 1)))

theorem rule (T : Request (Numeric P n)) (W : Scene H) (i : W.Ix) (U : Nat → Nat)
    (x : (P.Vec n W).α)
    (h : ((Request.forbid (D.violation T)).test W).holds i U x) :
    (T.test W).secure.holds i U x := by
  intro j Q V t m b h₁ h₂
  obtain ⟨y,hy,ey⟩ := D.onto W j (V 0) m t.slot.room (Nat.le_trans (Nat.le_succ _) b)
  obtain ⟨z,hz,ez⟩ := D.onto W j (V 0) _ t.slot.room b
  let v : Fin 2 → (P W).α := fun k => if k.val = 0 then y else z
  have g (k) : (P W).ok j (V 0) (v k) := by
    unfold v
    split <;> assumption
  have r : (D.violation T).rank + 1 = T.rank+2 := by
    change max 0 (max T.rank (T.rank+1)) + 1 = _
    omega
  apply h Q V (r.symm ▸ t) v g
  refine ⟨ez.trans (congrArg Nat.succ ey.symm),?_,?_⟩
  · exact (show (T.test W).holds j V ((P.Vec n W).move Q (U 0) (V 0) x,(D.get W).fn y)
      from by rw [ey]; exact h₁)
  exact (show (T.test W).reject.holds j V ((P.Vec n W).move Q (U 0) (V 0) x,(D.get W).fn z)
    from by rw [ez]; exact h₂)

end Digits

namespace Arithmetic
variable (A : Arithmetic P) (T : Request (Numeric P n)) (v : Fin n → Name P)

def test (i : A.X) :=
  A.u.yes fun a => (T.test a.W).holds a.i a.U (a.values v,A.atN i a)

theorem test_at {i : A.X} {f} (h : A.Real i f) :
    A.test T v i ↔ A.u.yes (fun a => (T.test a.W).holds a.i a.U (a.values v,f a)) :=
  A.u.local_congr (A.u.mono h fun a g => by rw [g])

theorem test_reject (i : A.X) :
    A.test T.reject v i ↔ ¬ A.test T v i := by
  have h := A.u.reject_iff (ext (A.rep i) v) (T.pull A.D.put)
  refine Iff.trans ?_ h
  apply A.u.congr
  intro a
  let w := ext (A.rep i) v
  let x := a.values w
  let f := A.D.put (n := n) a.W
  have g : (P.Vec (n+1) a.W).ok a.i (a.U 0) x := fun _ => a.valid _
  change (T.test a.W).reject.holds a.i a.U (f.fn x) ↔
    ((T.test a.W).pull f).reject.holds a.i a.U x
  constructor
  · intro p j Q V t y
    change (T.test a.W).holds j V (f.fn
      ((P.Vec (n+1) a.W).move Q (a.U 0) (V 0) x)) at y
    rw [f.commute g t.slot] at y
    exact p Q V t y
  intro p j Q V t y
  apply p Q V t
  change (T.test a.W).holds j V (f.fn ((P.Vec (n+1) a.W).move Q (a.U 0) (V 0) x))
  rwa [f.commute g t.slot]

theorem secure (step : ∀ i, A.test T v i → A.test T v (S i)) :
    A.u.yes (fun a => (T.test a.W).secure.holds a.i a.U (a.values v)) := by
  have f : A.u.sees (Request.forbid (A.D.violation T)) v := by
    apply (A.u.forbid_iff _ _).mpr
    rintro ⟨w,h⟩
    have z : A.u.yes (fun a => A.D.read a (w 1) = Nat.succ (A.D.read a (w 0)) ∧
        (T.test a.W).holds a.i a.U (a.values v,A.D.read a (w 0)) ∧
        (T.test a.W).reject.holds a.i a.U (a.values v,A.D.read a (w 1))) := h
    obtain ⟨nx,k⟩ := A.u.iff_and.mp z
    obtain ⟨b,c⟩ := A.u.iff_and.mp k
    have p := (A.test_at T v (A.point_real (w 0))).mpr b
    have q := (A.test_at T.reject v (A.point_real (w 1))).mpr c
    have eq : A.point (w 1) = S (A.point (w 0)) :=
      ((A.point_real _).along nx).unique ((A.point_real _).add (A.numeral 1))
    rw [eq,A.test_reject] at q
    exact q (step _ p)
  exact A.u.mono f fun a h => A.D.rule T a.W a.i a.U _ h

theorem induction (base : A.test T v (num 0)) (step : ∀ i, A.test T v i → A.test T v (S i))
    (z : A.X) : A.test T v z := by
  apply Classical.byContradiction
  intro no
  have zero := (A.test_at T v (A.numeral 0)).mp base
  have last := (A.test_reject T v z).mpr no
  obtain ⟨a,l,b,f,t⟩ := A.u.get (A.u.and (A.u.high (T.rank+3))
    (A.u.and zero (A.u.and (A.secure T v step) last)))
  exact (T.test a.W).induction l (a.o.block.1 0 (Nat.zero_le _)) (A.D.limit a (A.rep z))
    (x := a.values v) (fun _ => a.valid _) b f t

end Arithmetic
end
end YarnI3
