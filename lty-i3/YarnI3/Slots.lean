import YarnI3.Scenes

/-! Parameter slots for Section 10. A value can be passed to a later
table and then extended. At its own stage every row fixing the part
below the source acts just as extension, at every admissible target. -/
namespace YarnI3.Scene
open YarnI3.Dyadic
noncomputable section
variable {H : Periods} {W : Scene H} {i j k : W.Ix} {u v w : Nat}

structure Slot (D : W.Route i j) (u v : Nat) : Prop where
  reach : D.go u ≤ v
  room : v < W.cap j

namespace Slot
variable {D : W.Route i j} {E : W.Route j k}

theorem low (s : Slot D u v) : D.go u < W.cap j := Nat.lt_of_le_of_lt s.reach s.room

theorem source (s : Slot D u v) : u < W.cap i := D.source s.low

theorem arrive (g : D.go u < W.cap j) : Slot D u (D.go u) := ⟨Nat.le_refl _,g⟩

theorem extend (l : u ≤ v) (p : v < W.cap i) : Slot (Route.refl i) u v := by
  refine ⟨?_,p⟩
  rwa [Route.same _ (Nat.lt_of_le_of_lt l p)]

theorem refl (p : u < W.cap i) : Slot (Route.refl i) u u := extend (Nat.le_refl _) p

theorem comp (s : Slot D u v) (t : Slot E v w) : Slot (D.thenDo E) u w := by
  refine ⟨?_,t.room⟩
  rw [Route.chain]
  exact Nat.le_trans (E.mono s.reach) t.reach

end Slot

structure Params (W : Scene H) where
  α : Type
  ok : W.Ix → Nat → α → Prop
  move : {i j : W.Ix} → W.Route i j → Nat → Nat → α → α
  valid : ∀ {i j} {D : W.Route i j} {u v x}, ok i u x → Slot D u v →
    ok j v (move D u v x)
  stay : ∀ {i u x}, ok i u x → u < W.cap i → move (Route.refl i) u u x = x
  compose : ∀ {i j k} {D : W.Route i j} {E : W.Route j k} {u v w x},
    ok i u x → Slot D u v → Slot E v w →
    move E v w (move D u v x) = move (D.thenDo E) u w x
  fixed : ∀ {i} {D : W.Route i i} {u v x}, ok i u x → Slot D u v → D.Fixes u →
    move D u v x = move (Route.refl i) u v x

namespace Params
variable (P Q : Params W)

def stretch (i : W.Ix) (u v : Nat) (x : P.α) := P.move (Route.refl i) u v x

def nil (W : Scene H) : Params W where
  α := Unit
  ok := fun _ _ _ => True
  move := fun _ _ _ x => x
  valid := by intros; trivial
  stay := by intros; rfl
  compose := by intros; rfl
  fixed := by intros; rfl

def number (W : Scene H) : Params W where
  α := Nat
  ok := fun i _ x => x ≤ W.d i
  move := fun _ _ _ x => x
  valid := by
    intro i j D _ _ x a _
    exact Nat.le_trans a D.depth
  stay := by intros; rfl
  compose := by intros; rfl
  fixed := by intros; rfl

def prod : Params W where
  α := P.α × Q.α
  ok := fun i u x => P.ok i u x.1 ∧ Q.ok i u x.2
  move := fun D u v x => (P.move D u v x.1,Q.move D u v x.2)
  valid := fun a s => ⟨P.valid a.1 s,Q.valid a.2 s⟩
  stay := fun a l => Prod.ext (P.stay a.1 l) (Q.stay a.2 l)
  compose := fun a s t => Prod.ext (P.compose a.1 s t) (Q.compose a.2 s t)
  fixed := fun a s f => Prod.ext (P.fixed a.1 s f) (Q.fixed a.2 s f)

def family (I : Type) : Params W where
  α := I → P.α
  ok := fun i u x => ∀ n, P.ok i u (x n)
  move := fun D u v x n => P.move D u v (x n)
  valid := fun a s n => P.valid (a n) s
  stay := fun a l => funext fun n => P.stay (a n) l
  compose := fun a s t => funext fun n => P.compose (a n) s t
  fixed := fun a s f => funext fun n => P.fixed (a n) s f

/-- Pullback along a map of parameters. The equality only needs to
hold on admissible slots, where the map will be used. -/
structure Map where
  fn : P.α → Q.α
  valid : ∀ {i u x}, P.ok i u x → Q.ok i u (fn x)
  commute : ∀ {i j} {D : W.Route i j} {u v x}, P.ok i u x → Slot D u v →
    fn (P.move D u v x) = Q.move D u v (fn x)

def first : Map (P.prod Q) P := ⟨Prod.fst,fun a => a.1,fun _ _ => rfl⟩
def second : Map (P.prod Q) Q := ⟨Prod.snd,fun a => a.2,fun _ _ => rfl⟩
def reindex {I J : Type} (f : J → I) : Map (P.family I) (P.family J) :=
  ⟨fun x => x ∘ f,fun a n => a (f n),fun _ _ => rfl⟩

end Params
end
end YarnI3.Scene
