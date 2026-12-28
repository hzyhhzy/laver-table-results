import YarnI3.Agree

/-! Uniform lengths for the two storage checks and for the comparison
against the opposite formula sign. The same bound works at later stages. -/
namespace YarnI3.Label
open YarnI3.Dyadic F1PA.Machine LTF.HUGE.Finite Scene
noncomputable section
set_option maxHeartbeats 3100000
set_option maxRecDepth 10000
variable {H : Periods} {W : Scene H} {i j k : W.Ix} {u v w : Nat} {P : Domain H}
  {F : Clause P} {x x' y y' z : Label W} {U V T : Col} {b : Bool}
  {D : W.Route i j} {E : W.Route j k} {L M Q : W.Local i}

def conflict (H : Periods) (b : Bool) : Request (Triple H) :=
  if b then conflictAt H else refusals H

namespace Clause
variable (F : Clause P)

def mistaken (b : Bool) :=
  (F.tested b).both ((reading H (!b)).pull (view₂ P))

def wrong (_F : Clause P) (b : Bool) : Request (Review P) := (conflict H b).pull (view₂ P)

theorem neither (q : Profile (Review P)) (e : q.has F.settings) (b : Bool) :
    ¬ q.sees (F.wrong b) := by
  have c := F.opposite q e true
  let p := q.project (view₂ P)
  cases b
  · intro h
    have r : p.sees (refusals H) := h
    have s := ((p.conj _ _).mp r).2
    obtain ⟨l,g⟩ := (p.conj _ _).mp s
    exact (p.reject _).mp g (c.mpr ((p.reject _).mp l))
  intro h
  have r : p.sees (conflictAt H) := h
  have s := ((p.conj _ _).mp r).2
  obtain ⟨l,g⟩ := (p.conj _ _).mp s
  exact c.mp g l

theorem no_mistake (q : Profile (Review P)) (e : q.has F.settings) (b : Bool) :
    ¬ q.sees (F.mistaken b) :=
  fun h => F.comparison q e b ((q.conj _ _).mp h).1 ((q.conj _ _).mp h).2

def bars (n : Nat) (T : Request (Review P)) :=
  (F.settings.add T).rank ≤ n ∧ ∀ m, n ≤ m → ∀ o : Instance (Review P) m,
    ¬ o.Has (F.settings.add T)

theorem bar (T : Request (Review P)) (p : ∀ q : Profile (Review P), q.has F.settings → ¬ q.sees T) :
    ∃ n, F.bars n T := by
  obtain ⟨m,l⟩ := (F.settings.add T).cost fun q t =>
    p q ((q.both _ _).mp t).1 ((q.has_iff _).mp ((q.both _ _).mp t).2)
  exact ⟨max m (F.settings.add T).rank,Nat.le_max_right ..,
    fun n h => l n (Nat.le_trans (Nat.le_max_left ..) h)⟩

theorem bars_more {n m : Nat} {T : Request (Review P)} (p : F.bars m T)
    (l : m ≤ n) : F.bars n T :=
  ⟨Nat.le_trans p.1 l,fun _ h => p.2 _ (Nat.le_trans l h)⟩

def Limit (n : Nat) :=
  F.width < n ∧ F.active.rank ≤ n ∧ ∀ b, F.bars n (F.wrong b) ∧ F.bars n (F.mistaken b)

theorem finite : ∃ n, F.Limit n := by
  obtain ⟨a,p⟩ := F.bar (F.wrong false) (fun q e => F.neither q e false)
  obtain ⟨b,r⟩ := F.bar (F.wrong true) (fun q e => F.neither q e true)
  obtain ⟨c,s⟩ := F.bar (F.mistaken false) (fun q e => F.no_mistake q e false)
  obtain ⟨d,t⟩ := F.bar (F.mistaken true) (fun q e => F.no_mistake q e true)
  refine ⟨a+b+c+d+F.width+F.active.rank+1,by omega,by omega,?_⟩
  intro x
  cases x
  · exact ⟨F.bars_more p (by omega),F.bars_more s (by omega)⟩
  exact ⟨F.bars_more r (by omega),F.bars_more t (by omega)⟩

def length := Classical.choose F.finite
theorem limit : F.Limit F.length := Classical.choose_spec F.finite
theorem tall : F.width < F.length := F.limit.1
theorem ranks : F.active.rank ≤ F.length := F.limit.2.1

theorem eliminate {n : Nat} {S : Request (Review P)} (p : F.bars F.length S)
    (l : F.length ≤ n) (o : Instance (Review P) n) (g : o.Has F.frame.every)
    (h : (F.sideInputs.test o.W).holds o.i (o.C 0) o.x)
    (k : (S.test o.W).holds o.i (o.C 0) o.x) : False :=
  p.2 n l o ⟨Nat.le_trans p.1 (Nat.le_trans l o.high),⟨g.2,h⟩,k⟩

end Clause

end
end YarnI3.Label
