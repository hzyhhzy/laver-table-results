import YarnI3.TableFields

/-! The domain of record tables. Evaluation commutes with every legal slot at an old number. -/
namespace YarnI3.Label
open YarnI3.Dyadic F1PA.Machine LTF.HUGE.Finite Scene
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 10000
variable {H : Periods} {W : Scene H} {i j k : W.Ix} {u v w : Nat} {P : Domain H}
  {F : Clause P} {x x' y y' z : Label W} {U V T : Col} {b : Bool}
  {D : W.Route i j} {E : W.Route j k} {L M Q : W.Local i}

structure Table (W : Scene H) where
  stage : W.Ix
  time : Nat
  fields : Fields stage time

namespace Table

def pack (a : Fields i u) : Table W := ⟨i,u,a⟩
def valid (i : W.Ix) (u : Nat) (t : Table W) := ∃ a : Fields i u, t = pack a

def go (D : W.Route i j) (u v : Nat) (t : Table W) : Table W := by
  classical
  exact if h : t.stage = i ∧ t.time = u ∧ Slot D u v then
    pack ((show Fields i u from h.1 ▸ h.2.1 ▸ t.fields).shift h.2.2)
  else t

theorem go_pack (a : Fields i u) (s : Slot D u v) :
    go D u v (pack a) = pack (a.shift s) := by
  unfold go
  rw [dite_eq_left (show (pack a).stage = i ∧ (pack a).time = u ∧ Slot D u v from ⟨rfl,rfl,s⟩)]
  rfl

def space (H : Periods) : Domain H := fun W => {
  α := Table W
  ok := valid
  move := go
  valid := by
    rintro i j D u v t ⟨a,rfl⟩ s
    exact ⟨_,go_pack a s⟩
  stay := by
    rintro i u t ⟨a,rfl⟩ l
    rw [go_pack a (Slot.refl l),a.id]
  compose := by
    rintro i j k D E u v w t ⟨a,rfl⟩ s q
    rw [go_pack a s,go_pack _ q,go_pack a (s.comp q),a.chain s q]
  fixed := by
    rintro i D u v t ⟨a,rfl⟩ s f
    rw [go_pack a s,go_pack a (Slot.extend s.inc s.room),a.fixed s f] }

def get (a : Table W) (n : Nat) : Label W :=
  a.fields.now (min n (W.d a.stage)) (Nat.min_le_right ..)

theorem get_pack (a : Fields i u) {n : Nat} (l : n ≤ W.d i) :
    (pack a).get n = a.now n l := by
  change a.now (min n (W.d i)) _ = _
  have e (m : Nat) (k : m ≤ W.d i) (h : m = n) : a.now m k = a.now n l := by
    subst m
    rfl
  exact e _ _ (Nat.min_eq_left l)

abbrev Indexed (H : Periods) := (space H).prod (Domain.number H)

def evaluate (H : Periods) : Domain.Map (Indexed H) (Label.space H) := fun W => {
  fn := fun x => get x.1 x.2
  valid := by
    rintro i u ⟨t,n⟩ ⟨⟨a,rfl⟩,l⟩
    change ok i u (get (pack a) n)
    rw [get_pack a l]
    exact a.now_ok l
  commute := by
    rintro i j D u v ⟨t,n⟩ ⟨⟨a,rfl⟩,l⟩ s
    change get (go D u v (pack a)) n = move D u v (get (pack a) n)
    rw [go_pack a s,get_pack a l,get_pack _ (Nat.le_trans l D.depth)]
    exact a.read_old s l }

def zero (l : u < W.cap i) : Fields i u where
  room := l
  entry D v s n _ := beta ⟨0,s.room,Nat.zero_le _⟩
  valid := fun _ _ _ => base_ok _
  carry s t _ _ := base_move _ t
  insert := by intros; rfl

theorem populated (H : Periods) : (space H).Populated :=
  fun _ _ _ l => ⟨pack (zero l),zero l,rfl⟩

end Table

end
end YarnI3.Label
