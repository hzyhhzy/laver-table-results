import YarnI3.LocalOrder

/-! Realization of a family of observations with prescribed images. A
local action may alter hidden source data, provided the observable fields
agree. This is useful when the synchronizing row itself can change. -/
namespace YarnI3.Label
open YarnI3.Dyadic F1PA.Machine LTF.HUGE.Finite Scene
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 8000
variable {H : Periods} {W : Scene H} {i j k : W.Ix} {u v w : Nat}
  {x x' y y' z z' : Label W} {U V : Col} {b : Bool}
  {D : W.Route i j} {E : W.Route j k} {L : W.Local i}

structure Data (W : Scene H) where
  cell : Cell
  num : Nat
  bit : Bool → Prop
  read : Bool → Col → Label W → Label W → Prop

structure Blueprint (W : Scene H) where
  Src : W.Ix → Nat → Type
  showAt : ∀ {i u}, Src i u → Data W
  room : ∀ {i u}, Src i u → u < W.cap i
  valid : ∀ {i u} (a : Src i u), Cell.ok W u (showAt a).cell
  hop : ∀ {i j u v} {D : W.Route i j}, Slot D u v → Src i u → Src j v
  id : ∀ {i u} (a : Src i u), hop (Slot.refl (room a)) a = a
  compose : ∀ {i j k u v w} {D : W.Route i j} {E : W.Route j k}
    (s : Slot D u v) (t : Slot E v w) (a : Src i u),
    hop t (hop s a) = hop (s.comp t) a
  fix : ∀ {i u v} {L : W.Local i} (s : Slot L u v), L.Fixes u →
    ∀ a, showAt (hop s a) = showAt (hop (Slot.extend s.inc s.room) a)

namespace Blueprint
variable (B : Blueprint W)

def build {i : W.Ix} {u : Nat} (a : B.Src i u) : Label W :=
  pack i u (B.showAt a).cell (B.showAt a).num (B.showAt a).bit (B.showAt a).read
    (fun _ _ s _t => build (B.hop s a))
termination_by W.grade i u (B.showAt a).cell
decreasing_by exact s.decrease (by assumption) (B.valid _)

@[simp] theorem height (a : B.Src i u) :
    (B.build a).height = W.grade i u (B.showAt a).cell := by
  rw [build,pack_height]

@[simp] theorem cell (a : B.Src i u) : (B.build a).cell = (B.showAt a).cell := by
  rw [build,pack_cell]

@[simp] theorem num (a : B.Src i u) : (B.build a).num = (B.showAt a).num := by
  rw [build,pack_num]

@[simp] theorem bit (a : B.Src i u) : (B.build a).bit = (B.showAt a).bit := by
  rw [build,pack_bit]

theorem read (a : B.Src i u) (p : ok i u y) (q : ok i u z)
    (r : range (B.build a) y z) :
    (B.build a).value b U y z ↔ (B.showAt a).read b U y z := by
  simp only [value,r,↓reduceIte]
  rw [range,B.cell] at r
  rw [build]
  apply pack_read
  · rw [p.form.size]
    exact grade_lower (B.valid a) r.1
  rw [q.form.size]
  exact grade_lower (B.valid a) r.2

def Agree (a a' : B.Src i u) :=
  B.showAt a = B.showAt a' ∧
  ∀ {j v} {D : W.Route i j} (s : Slot D u v), B.showAt (B.hop s a) = B.showAt (B.hop s a')

theorem Agree.after {B : Blueprint W} {a a' : B.Src i u} (q : B.Agree a a') (s : Slot D u v) :
    B.Agree (B.hop s a) (B.hop s a') := by
  refine ⟨q.2 s,?_⟩
  intro k w E t
  rw [B.compose s t,B.compose s t]
  exact q.2 _

theorem equal {i u} {a a' : B.Src i u} (e : B.Agree a a') : B.build a = B.build a' := by
  rw [build,build,e.1]
  apply congrArg (fun p : Plan i u => pack i u (B.showAt a').cell
    (B.showAt a').num (B.showAt a').bit (B.showAt a').read p)
  funext j D v s t
  exact equal (e.after s)
termination_by W.grade i u (B.showAt a).cell
decreasing_by exact s.decrease t (B.valid _)

theorem congr_hop (a : B.Src i u) {D' : W.Route i j}
    {s : Slot D u v} {t : Slot D' u v} (e : D = D') : B.hop s a = B.hop t a := by
  subst D'
  rfl

theorem fixed (s : Slot L u v) (f : L.Fixes u) (a : B.Src i u) :
    B.build (B.hop s a) = B.build (B.hop (Slot.extend s.inc s.room) a) := by
  apply B.equal
  refine ⟨B.fix s f a,?_⟩
  intro j w D t
  have r := Slot.arrive (D.take t.low s.inc)
  have q : Slot (D.raise L) (D.go u) w := by
    refine ⟨?_,t.room⟩
    rw [D.raise_go]
    exact Nat.le_trans (D.mono s.reach) t.reach
  have h := B.fix q (D.transport_fix L f (Nat.le_of_lt s.source)) (B.hop r a)
  rw [B.compose,B.compose] at h ⊢
  exact (congrArg B.showAt (B.congr_hop _ (s := s.comp t) (t := r.comp q) (D.exchange L))).trans
    (h.trans (congrArg B.showAt (B.congr_hop _ (by simp))))

theorem action (s : Slot D u v) (a : B.Src i u) :
    move D u v (B.build a) = B.build (B.hop s a) := by
  by_cases d : Later i j u v
  · rw [build]
    apply pack_move s d
    rw [B.height]
    exact s.decrease d (B.valid _)
  have e : i = j := Classical.byContradiction fun t => d (.inl t)
  have l : u = v := Classical.byContradiction fun t => d (.inr t)
  subst j v
  rw [self,B.fixed s (D.fixed_self s.reach s.room)]
  exact congrArg _ (B.id a).symm

end Blueprint

end
end YarnI3.Label
