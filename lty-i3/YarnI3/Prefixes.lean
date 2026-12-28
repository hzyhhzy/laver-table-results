import YarnI3.Slots

/-! A transfer matches the entries strictly before the rank and permits
raising the last entry. This includes rank zero, which extends the slots. -/
namespace YarnI3.Scene
open YarnI3.Dyadic F1PA.Machine LTF.HUGE.Finite
noncomputable section
variable {H : Periods} {W : Scene H} {i j k : W.Ix}
  {U V Z : Nat → Nat} {r m n : Nat} {D : W.Route i j} {E : W.Route j k}

structure Step (D : W.Route i j) (r : Nat) (U V : Nat → Nat) : Prop where
  left : Ray.Column (W.cap i) r U
  right : Ray.Column (W.cap j) r V
  early : ∀ m, m < r → D.go (U m) = V m
  last : D.go (U r) ≤ V r

namespace Step

theorem bound (s : Step D r U V) (l : m ≤ r) : D.go (U m) ≤ V m := by
  rcases Nat.eq_or_lt_of_le l with rfl|g
  · exact s.last
  exact Nat.le_of_eq (s.early _ g)

theorem slot (s : Step D r U V) : Slot D (U 0) (V 0) :=
  ⟨s.bound (Nat.zero_le _),inside s.right (Nat.zero_le _)⟩

theorem short (s : Step D r U V) (l : m ≤ r) : Step D m U V :=
  ⟨lower s.left l,lower s.right l,fun _ q => s.early _ (Nat.lt_of_lt_of_le q l),s.bound l⟩

theorem comp (a : Step D r U V) (b : Step E r V Z) : Step (D.thenDo E) r U Z := by
  refine ⟨a.left,b.right,?_,?_⟩
  · intro x l
    rw [Route.chain,a.early _ l,b.early _ l]
  rw [Route.chain]
  exact Nat.le_trans (E.mono a.last) b.last

theorem arrive (a : Ray.Column (W.cap i) r U) (p : D.go (U r) < W.cap j) :
    Step D r U (D.go ∘ U) := ⟨a,D.image a p,fun _ _ => rfl,Nat.le_refl _⟩

theorem ident (a : Ray.Column (W.cap i) r U) : Step (Route.refl i) r U U :=
  ⟨a,a,fun _ l => Route.same _ (inside a (Nat.le_of_lt l)),
   Nat.le_of_eq (Route.same _ a.room)⟩

/-- Pull back the first r+1 coordinates and every smaller point
simultaneously, including points from intervening columns. -/
theorem pull (e : Ray.Edge (W.cap i) n U V) (l : r < n)
    (p : D.go (V (r+1)) < W.cap j) :
    ∃ Q : W.Route i i, Q.Fixes (U 0) ∧
      (∀ m, m ≤ r → Q.go (U m) = V m) ∧
      (∀ x, x < V 0 → (Q.thenDo D).go x < W.cap j) ∧
      Step (Q.thenDo D) r U (D.go ∘ V) := by
  obtain ⟨Q,f,atU,h⟩ := witness e l
  have t := D.take p (ascending e.right (Nat.le_succ _) l)
  refine ⟨Q,f,atU,?_,lower e.left (Nat.le_of_lt l),
    D.image (lower e.right (Nat.le_of_lt l)) t,?_,?_⟩
  · intro x g
    rw [Route.chain]
    exact D.take p (Nat.le_trans (Q.mono
      (Nat.le_trans (Nat.le_of_lt g) (ascending e.right (Nat.zero_le _) (Nat.le_of_lt l)))) h)
  · intro m g
    rw [Route.chain,atU _ (Nat.le_of_lt g)]
    rfl
  rw [Route.chain,atU _ (Nat.le_refl _)]
  exact Nat.le_refl _

/-- Transfers along an edge with a raised last coordinate. -/
theorem along (e : Ray.Edge (W.cap i) n U V) (l : r+1 ≤ n)
    (z : Ray.Column (W.cap i) (r+1) Z)
    (front : ∀ m, m ≤ r → Z m = U m) (gap : Z (r+1) < V 0) :
    ∃ Q : W.Route i i, Q.Fixes (Z 0) ∧ Step Q (r+1) Z V := by
  obtain ⟨Q,f,h,k⟩ := witness e l
  refine ⟨Q,by rwa [front _ (Nat.zero_le _)],z,lower e.right l,?_,?_⟩
  · intro m a
    rw [front m (Nat.le_of_lt_succ a),h m (Nat.le_of_lt_succ a)]
  exact Nat.le_trans (Q.mono (Nat.le_trans (Nat.le_of_lt gap)
    (ascending e.right (Nat.zero_le _) (Nat.le_of_lt l)))) k

end Step
end
end YarnI3.Scene
