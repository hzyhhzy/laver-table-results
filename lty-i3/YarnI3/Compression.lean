import YarnI3.Tests

/-! Compression for arbitrary tuple bindings. The head at which a
counterexample was found can be much later than the original source.
The entire block strictly below that head survives in the new system. -/
namespace YarnI3.Scene
open YarnI3.Dyadic F1PA.Machine LTF.HUGE.Finite
noncomputable section
set_option maxHeartbeats 1600000
variable {H : Periods} {W : Scene H} {i j : W.Ix} {r m n : Nat}
  {U V Z : Nat → Nat} {P Q : Params W} {x : P.α}

namespace Test

/-- Section 10.2. Failure at V after stretching x produces a failure
already at an image of U, with every point below V₀ still available. -/
theorem compress (B : Test (P.prod Q) r) (e : Ray.Edge (W.cap i) n U V)
    (l : r < n) (a : P.ok i (U 0) x)
    (no : ∀ {j} (E : W.Route i j), (∀ z, z < V 0 → E.go z < W.cap j) →
      ∀ y, Q.ok j (E.go (U 0)) y →
        ¬ B.holds j (E.go ∘ U) (P.move E (U 0) (E.go (U 0)) x,y)) :
    (forbid B).holds i V (P.stretch i (U 0) (V 0) x) := by
  intro j D Z s y b t
  have live : D.go (V (r+1)) < W.cap j := Nat.lt_of_le_of_lt s.last s.right.room
  obtain ⟨F,f,h,low,m⟩ := Step.pull e l live
  let E := F.thenDo D
  have eq (k : Nat) (p : k ≤ r) : Z k = (E.go ∘ U) k := by
    rw [Function.comp_apply,show E = F.thenDo D from rfl,Route.chain,h _ p,s.early k (Nat.lt_succ_of_le p)]
  have z₀ : Z 0 = E.go (U 0) := eq _ (Nat.zero_le _)
  have fs : Slot F (U 0) (V 0) :=
    ⟨Nat.le_of_eq (h _ (Nat.zero_le _)),inside e.right (Nat.zero_le _)⟩
  have ps := P.valid a fs
  have a' : (P.prod Q).ok j (Z 0)
      (P.move D (V 0) (Z 0) (P.stretch i (U 0) (V 0) x),y) := by
    refine ⟨?_,b⟩
    unfold Params.stretch
    rw [← P.fixed a fs f]
    exact P.valid ps s.slot
  have v : Ray.Column (W.cap j) r (E.go ∘ U) :=
    E.image (lower e.left (Nat.le_of_lt l)) (low _ (Nat.lt_of_le_of_lt
      (below e.left (Nat.le_of_lt l)) e.gap))
  have bad := B.proper (lower s.right (Nat.le_succ _)) v eq a' t
  unfold Params.stretch at bad
  rw [← P.fixed a fs f,P.compose a fs s.slot,z₀] at bad
  exact no E low y (z₀ ▸ b) bad

/-- Special case without a binding. -/
theorem compress_reject (B : Test P r) (e : Ray.Edge (W.cap i) n U V)
    (l : r < n) (a : P.ok i (U 0) x)
    (no : ∀ {j} (E : W.Route i j), (∀ z, z < V 0 → E.go z < W.cap j) →
      ¬ B.holds j (E.go ∘ U) (P.move E (U 0) (E.go (U 0)) x)) :
    B.reject.holds i V (P.stretch i (U 0) (V 0) x) := by
  intro j D Z s t
  exact compress (B.pull (P.first (Params.nil W))) e l a
    (fun E low _ _ => no E low) D Z s () trivial t

end Test

/-- A subinterval of a chain keeps all the edges between its columns. -/
abbrev Block (W : Scene H) (i : W.Ix) (n : Nat) (C : Nat → Nat → Nat) :=
  Fan H (W.stage i) W.h n C

namespace Block
variable {C : Nat → Nat → Nat}

theorem interval (b : Block W i n C) {a : Nat} (p : a+m ≤ n) :
    Block W i m (fun k => C (a+k)) := by
  refine ⟨fun k l => b.1 _ (by omega),?_⟩
  intro k q l g
  exact b.2 _ _ (by omega) (by omega)

theorem earlier (b : Block W i n C) (p : m < n)
    (E : W.Route i j) (low : ∀ z, z < C (m+1) 0 → E.go z < W.cap j) :
    Block W j m (fun a => E.go ∘ C a) := by
  have e := b.2 m (m+1) (Nat.lt_succ_self _) p
  exact (b.truncate (Nat.le_of_lt p)).map W.total (W.index_large _) E.arrow (low _ e.gap)

end Block
end
end YarnI3.Scene
