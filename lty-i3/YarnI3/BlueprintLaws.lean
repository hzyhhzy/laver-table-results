import YarnI3.Blueprint

/-! Construction by observable laws. Slot coherence and the fixed-slot
law are inherited from the prescribed family. -/
namespace YarnI3.Label
open YarnI3.Dyadic F1PA.Machine LTF.HUGE.Finite Scene
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 8000
variable {H : Periods} {W : Scene H} {i j k : W.Ix} {u v w : Nat}
  {x x' y y' z z' : Label W} {U V : Col} {b : Bool}
  {D : W.Route i j} {E : W.Route j k} {L : W.Local i}

namespace Blueprint
variable (B : Blueprint W)

theorem form (a : B.Src i u)
    (num : (B.showAt a).cell = .bottom → (B.showAt a).num ≤ W.d i)
    (base : (B.showAt a).cell = .bottom → ∀ b, (B.showAt a).bit b ↔ b = false)
    (place : ∀ {j v} {D : W.Route i j} (s : Slot D u v),
      (B.showAt (B.hop s a)).cell = (B.showAt a).cell.map D)
    (count : ∀ {j v} {D : W.Route i j} (s : Slot D u v),
      (B.showAt a).cell = .bottom → (B.showAt (B.hop s a)).num = (B.showAt a).num)
    (bits : ∀ {j v b} {D : W.Route i j} (s : Slot D u v), (B.showAt a).bit b →
      (B.showAt (B.hop s a)).bit b)
    (res : ∀ {L : W.Local i} {v} (s : Slot L u v), L.Fixes (B.showAt a).cell.cut →
      ∀ {U : Col}, Ray.Column (W.cap i) 2 U → U 0 = v →
      ∀ {b y z}, value (B.build (B.hop s a)) b U y z →
        value (B.build (B.hop (Slot.extend s.inc s.room) a)) b U y z) :
    Form i u (B.build a) := by
  refine ⟨B.room a,by rw [B.cell]; exact B.valid a,by rw [B.height,B.cell],?_,?_,
    ?_,?_,?_,?_,?_,?_⟩
  · rwa [B.cell,B.num]
  · rwa [B.cell,B.bit]
  · intro j D v s
    rw [B.action s,B.cell,B.cell]
    exact place s
  · intro j D v s
    rw [B.action s,B.cell,B.num,B.num]
    exact count s
  · intro j k D E v w s t
    rw [B.action s,B.action t,B.action (s.comp t),B.compose]
  · intro L v s f
    rw [B.action s,B.action (Slot.extend s.inc s.room)]
    exact B.fixed s f a
  · intro j D v b s
    rw [B.action s,B.bit,B.bit]
    exact bits s
  intro L v s
  rw [B.action s,B.action (Slot.extend s.inc s.room),B.cell]
  exact res s

theorem realize
    (law : ∀ {i u} (a : B.Src i u), (∀ {j v} {D : W.Route i j} (s : Slot D u v),
      Later i j u v → ok j v (B.build (B.hop s a))) → Rules ok i u (B.build a))
    {i u} (a : B.Src i u) : ok i u (B.build a) := by
  apply qualify
  apply law a
  intro j v D s t
  exact realize law (B.hop s a)
termination_by W.grade i u (B.showAt a).cell
decreasing_by exact s.decrease t (B.valid _)

end Blueprint

end
end YarnI3.Label
