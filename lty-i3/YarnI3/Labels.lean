import YarnI3.Candidates

/-! The candidate filters satisfy their unbounded specification. Strictly lower inputs and all strictly later slots already belong to earlier layers. -/
namespace YarnI3.Label
open YarnI3.Dyadic F1PA.Machine LTF.HUGE.Finite Scene
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 8000
variable {H : Periods} {W : Scene H} {i j k : W.Ix} {u v w : Nat}
  {x x' y y' z z' : Label W} {U V : Col} {b : Bool}
  {D : W.Route i j} {E : W.Route j k} {L : W.Local i}

namespace ok

theorem form (g : ok i u x) : Form i u x := (spec.mp g).toForm
theorem spot (g : ok i u x) : Cell.ok W u x.cell := g.form.cell
theorem room (g : ok i u x) : u < W.cap i := g.form.room
theorem place (g : ok i u x) (s : Slot D u v) : (move D u v x).cell = x.cell.map D :=
  g.form.place s
theorem comp (g : ok i u x) (s : Slot D u v) (t : Slot E v w) :
    move E v w (move D u v x) = move (D.thenDo E) u w x := g.form.comp s t
theorem extend (g : ok i u x) (s : Slot D u v) : ok j v (move D u v x) := by
  by_cases d : Later i j u v
  · exact ((spec.mp g).advance s d).choose_spec
  have e : i = j := Classical.byContradiction fun t => d (.inl t)
  have l : u = v := Classical.byContradiction fun t => d (.inr t)
  subst j v
  rwa [self]
theorem smaller (g : ok i u y) (h : ok i u x) (q : y.cell.below x.cell) : earlier x i u y :=
  ⟨by rw [g.form.size,h.form.size]; exact grade_lower h.spot q,g⟩
theorem rules (g : ok i u x) : Rules ok i u x := by
  have f := spec.mp g
  refine ⟨g.form,fun s _ => g.extend s,fun gy gz q =>
    f.send (gy.smaller g q.1) (gz.smaller g q.2) q,?_,
    fun gy gz q => f.coherent (gy.smaller g q.1) (gz.smaller g q.2) q⟩
  intro y y' z z' gy gy' gz gz' r p q
  exact f.increase (gy.smaller g r.1) (gy'.smaller g (p.same ▸ r.1))
    (gz.smaller g r.2) (gz'.smaller g (q.same ▸ r.2)) r p q
end ok

theorem qualify (g : Rules ok i u x) : ok i u x := by
  apply spec.mpr
  refine ⟨g.toForm,?_,fun a b => g.send a.choose_spec b.choose_spec,
    fun a b c d => g.increase a.choose_spec b.choose_spec c.choose_spec d.choose_spec,
    fun a b => g.coherent a.choose_spec b.choose_spec⟩
  intro j D v s t
  have h := g.advance s t
  exact ⟨by rw [h.form.size,g.size]; exact s.decrease t h.spot,h⟩

def space (H : Periods) : Domain H := fun _ => {
  α := Label _
  ok := ok
  move := move
  valid := fun g s => g.extend s
  stay := fun _ _ => self _ _ _
  compose := fun g s t => g.comp s t
  fixed := fun g s h => g.form.local_eq s h }

def locate (H : Periods) : Domain.Map (space H) (Cell.space H) := fun _ =>
  ⟨cell,fun g => g.spot,fun g s => g.place s⟩

theorem range_iff (a : ok i u x) (p : ok i u y) (q : ok i u z) (s : Slot D u v) :
    range (move D u v x) (move D u v y) (move D u v z) ↔ range x y z := by
  rw [range,range,a.place s,p.place s,q.place s,Cell.below_iff p.spot a.spot s,
    Cell.below_iff q.spot a.spot s]

namespace Pre
theorem refl (x : Label W) : Pre i u x x := ⟨rfl,fun _ => rfl,by intros; assumption⟩

theorem trans (p : Pre i u x y) (q : Pre i u y z) : Pre i u x z :=
  ⟨p.same.trans q.same,fun h => (p.digits h).trans (q.digits (p.same.symm.trans h)),
    by intro j D v s U h e b l m f; exact q.view D s h e (p.view D s h e f)⟩

theorem extend (p : Pre i u x y) (a : ok i u x) (b : ok i u y) (s : Slot D u v) :
    Pre j v (move D u v x) (move D u v y) := by
  refine ⟨by rw [a.place s,b.place s,p.same],?_,?_⟩
  · intro e
    rw [a.place s] at e
    have z : x.cell = .bottom := by
      cases h : x.cell <;> rw [h] at e
      contradiction
    rw [a.form.count s z,b.form.count s (p.same.symm.trans z),p.digits z]
  intro k E w t U r h d l m z
  rw [a.comp s t] at z
  rw [b.comp s t]
  exact p.view _ (s.comp t) r h z

theorem current (p : Pre i u x y) (r : Ray.Column (W.cap i) 2 U) (h : U 0 = u)
    {l m} (f : value x b U l m) : value y b U l m := by
  have t := @p.view i (Route.refl i) u
    (Slot.refl (h ▸ inside r (Nat.zero_le _))) U r h b l m
  rw [self,self] at t
  exact t f

end Pre

end
end YarnI3.Label
