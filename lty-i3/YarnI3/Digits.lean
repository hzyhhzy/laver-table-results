import YarnI3.Commands

/-! Numerical slots can be one coordinate of a larger space of
parameters. Quantification over a digit is implemented with a fresh
name. All finite parameter operations are covariant on valid slots. -/
namespace YarnI3
open YarnI3.Dyadic Scene
noncomputable section
set_option maxHeartbeats 2500000
variable {H : Periods} {P : Domain H} {n : Nat}

/-- A numerical projection, surjective at each admissible slot. -/
structure Digits (P : Domain H) where
  get : Domain.Map P (Domain.number H)
  onto : ∀ (W : Scene H) (i : W.Ix) (z y : Nat), z < W.cap i → y ≤ W.d i →
    ∃ x, (P W).ok i z x ∧ (get W).fn x = y

namespace Digits
variable (D : Digits P) (u : Selection P)

def standard (H : Periods) : Digits (Domain.number H) where
  get := fun _ => ⟨id,fun h => h,fun _ _ => rfl⟩
  onto := fun _ _ _ y _ h => ⟨y,h,rfl⟩

abbrev read (a : Sample P) (x : Name P) : Nat := (D.get a.W).fn (a.read x)
abbrev tuple (a : Sample P) (v : Fin n → Name P) : Fin n → Nat := D.read a ∘ v

theorem limit (a : Sample P) (x : Name P) : D.read a x ≤ a.W.d a.i :=
  (D.get a.W).valid (a.valid x)

theorem stable {W : Scene H} {i j : W.Ix} {Q : W.Route i j} {k l : Nat}
    {x : (P W).α} (h : (P W).ok i k x) (s : Slot Q k l) :
    (D.get W).fn ((P W).move Q k l x) = (D.get W).fn x :=
  (D.get W).commute h s

def graph (f : Scene H → (Fin n → Nat) → Nat) :
    Request ((P.Vec n).prod (P.Vec 1)) :=
  ⟨0,fun W => {
    holds := fun _ _ x => (D.get W).fn (x.2 0) = f W ((D.get W).fn ∘ x.1)
    transfer := by
      intro i j Q U V x g s t
      have p : ((D.get W).fn ∘ ((P.Vec n W).move Q (U 0) (V 0) x.1)) =
          (D.get W).fn ∘ x.1 := funext fun b => D.stable (g.1 b) s.slot
      change (D.get W).fn ((P W).move Q (U 0) (V 0) (x.2 0)) =
        f W ((D.get W).fn ∘ ((P.Vec n W).move Q (U 0) (V 0) x.1))
      exact (D.stable (g.2 0) s.slot).trans (t.trans (congrArg (f W) p.symm)) }⟩

theorem advance (a : Sample P) :
    ∃ (j : a.W.Ix) (Q : a.W.Route a.i j),
      j.val = a.i.val + 1 ∧ Step Q 1 a.U (Q.go ∘ a.U) := by
  have used := a.o.block.1 0 (Nat.zero_le _)
  obtain ⟨l,b⟩ := a.W.sys.A.usable_next a.W.total a.W.high a.W.clock a.i.isLt used
  let j : a.W.Ix := ⟨_,l⟩
  let Q := Route.pure (W := a.W) (i := a.i) (j := j) (Nat.le_succ _)
  refine ⟨j,Q,rfl,Step.arrive (lower used.column (Nat.le_trans (by decide : 1 ≤ 2) a.W.high)) ?_⟩
  unfold Route.go Q Route.pure
  rw [Dir.go_pure a.W.total]
  exact Nat.lt_of_le_of_lt (Nat.min_le_right ..) b

theorem total (f : Scene H → (Fin n → Nat) → Nat) (v : Fin n → Name P)
    (bound : u.yes (fun a => f a.W (D.tuple a v) ≤ a.W.sys.A.depth (a.i.val+1))) :
    ∃ y, u.yes (fun a => D.read a y = f a.W (D.tuple a v)) := by
  let B := D.graph f
  rcases u.answer B v with ⟨y,w⟩|no
  · exact ⟨y 0,w⟩
  obtain ⟨a,h,k⟩ := u.get (u.and no bound)
  obtain ⟨j,Q,e,t⟩ := advance a
  have low : f a.W (D.tuple a v) ≤ a.W.d j := by
    change _ ≤ a.W.sys.A.depth j.val
    rwa [e]
  obtain ⟨x,g,b⟩ := D.onto a.W j (Q.go (a.U 0)) _ t.slot.room low
  exfalso
  apply h Q _ t (fun _ => x) (fun _ => g)
  have p : (D.get a.W).fn ∘ ((P.Vec n a.W).move Q (a.U 0) (Q.go (a.U 0)) (a.values v)) =
      D.tuple a v := funext fun z => D.stable (a.valid (v z)) t.slot
  exact b.trans (congrArg (f a.W) p.symm)

end Digits
end
end YarnI3
