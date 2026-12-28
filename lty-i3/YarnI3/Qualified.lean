import YarnI3.Retrieve

/-! Records pass all candidate filters. The two exclusions are proved
separately: only the positive conflict needs a successor column. -/
namespace YarnI3.Label
open YarnI3.Dyadic F1PA.Machine LTF.HUGE.Finite Scene
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 10000
variable {H : Periods} {W : Scene H} {i j k : W.Ix} {u v w : Nat} {P : Domain H}
  {F : Clause P} {x x' y y' z : Label W} {U V T : Col} {b : Bool}
  {D : W.Route i j} {E : W.Route j k} {L M Q : W.Local i}

theorem low_pair (p : Ready i U (x,y)) (s : Step D 1 U V) :
    ((lows H).test W).holds j V (push D (U 0) (V 0) (x,y)) :=
  ⟨(p.send s).2.2.1,(p.send s).2.2.2⟩

theorem force_first (g : ok i (U 0) z) (p : Ready i U (x,y))
    (h : value z true U x y) (k : value z false U x y) : Stored i true U z := by
  intro j D V s t
  have a : Step D 4 U V := s
  have l := a.short (by decide : 1 ≤ 4)
  have r := a.short (by decide : 2 ≤ 4)
  exact Test.clash (P := space H W) (Q := Pair H W) ((conflictAt H).test W) (lower a.right (by decide : 3 ≤ 4))
    (x := move D (U 0) (V 0) z) (g.extend a.slot) t
    (y := push D (U 0) (V 0) (x,y)) (p.send l).ok
    ⟨low_pair p l,send g p.1 p.2.1 r h,send g p.1 p.2.1 r k⟩

theorem force_not_second (g : ok i (U 0) z) (p : Ready i U (x,y))
    (h : reject i U z true x y) (k : reject i U z false x y) :
    ((store H false).reject.test W).holds i U z := by
  intro j D V s t
  have a : Step D 5 U V := s
  have l := a.short (by decide : 1 ≤ 5)
  have r := a.short (by decide : 3 ≤ 5)
  have c : (Triple H W).ok i (U 0) (z,x,y) := ⟨g,p.ok⟩
  exact Test.clash (P := space H W) (Q := Pair H W) ((refusals H).test W) (lower a.right (by decide : 4 ≤ 5))
    (x := move D (U 0) (V 0) z) (g.extend a.slot) t
    (y := push D (U 0) (V 0) (x,y)) (p.send l).ok
    ⟨low_pair p l,((reading H true).reject.test W).transfer c r h,
      ((reading H false).reject.test W).transfer c r k⟩

namespace Seed
variable (a : Seed F i)

theorem coherent_storage (F : Clause P) (W : Scene H) : (storage F W).Coherent := by
  intro i a U f y z g k t l fullX fullY fullZ
  have p : Ready i U (y,z) := ⟨g,k,fullY.1,fullZ.1⟩
  change full i U (a.record f) at fullX
  have e : Cell.free i U a.c := by rw [← a.record_cell f]; exact fullX.2
  constructor
  · intro h r
    have x := fullX.1.2
    rw [a.record_bit] at x
    exact a.no_rejection (b := false) f (lower t.column l) e x
      (force_not_second (a.trial_ok f) p ((a.reject_iff f).mp h) ((a.reject_iff f).mp r))
  rintro ⟨V,_,edge⟩ h r
  have yes : Stored i true U (a.trial f) := force_first (a.trial_ok f) p
    ((a.trial_at f).mpr ((a.record_reply f).mp h))
    ((a.trial_at f).mpr ((a.record_reply f).mp r))
  have k₁ : 1 ≤ W.h := by omega
  have saved := a.store_on (b := true) e edge (by omega) ⟨f,yes⟩
  have s := Slot.extend (Nat.le_of_lt (Nat.lt_of_le_of_lt
    (Scene.below edge.left (Nat.zero_le _)) edge.gap)) (inside edge.right (Nat.zero_le _))
  have g' : a.Fits (V 0) := ⟨Nat.lt_of_lt_of_le f.1 s.inc,s.room⟩
  obtain ⟨L,fix,d⟩ := Step.along (r := 0) edge k₁ (lower edge.left k₁)
    (fun _ _ => rfl) (Nat.lt_of_le_of_lt (Scene.below edge.left k₁) edge.gap)
  have no := fullX.1.1 _ _ d
  rw [(a.record_form f).local_eq d.slot fix,a.record_ext f g' s.inc,a.record_bit] at no
  exact no saved

theorem record_ok (f : a.Fits u) : ok i u (a.record f) :=
  (storage F W).build (coherent_storage F W) a f

end Seed

end
end YarnI3.Label
