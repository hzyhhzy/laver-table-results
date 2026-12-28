import YarnI3.Marked

/-! Dense requests may also use side conditions on the entire tail.
A decision is the first important example. Density is uniform in the
ambient context, so several old parameter tuples may overlap freely. -/
namespace YarnI3
open YarnI3.Dyadic Scene LTF.HUGE.Finite
noncomputable section
set_option maxHeartbeats 1800000
variable {H : Periods} {P Q R : Domain H}

namespace Scene.Test

def either {W : Scene H} {P : Params W} {r n : Nat} (T : Test P r) (B : Test P n) :
    Test P (max r n) where
  holds := fun i U x => T.holds i U x ∨ B.holds i U x
  transfer := fun g s h => h.imp (T.transfer g (s.short (Nat.le_max_left ..)))
    (B.transfer g (s.short (Nat.le_max_right ..)))

end Scene.Test

namespace Request

def either (T B : Request P) : Request P :=
  ⟨max T.rank B.rank,fun W => (T.test W).either (B.test W)⟩

/-- The new tuple either witnesses B, or no witness can be admitted. -/
def answer (B : Request (P.prod Q)) : Request (P.prod Q) :=
  B.either ((forbid B).pull (P.first Q))

end Request

def Dense (B : Constraint (P.prod Q)) :=
  ∀ {R : Domain H} (f : Domain.Map R P) (A : Constraint R), A.Large →
    ((A.pull (R.first Q)).both (B.pull (Domain.sideBy f Q))).Large

theorem answer_dense (q : Q.Populated) (B : Request (P.prod Q)) :
    Dense (Request.answer B).side := by
  intro R f A h
  let T := B.pull (Domain.sideBy f Q)
  rcases A.decide T h with yes|no
  · apply Constraint.arbitrarily
    intro m
    let n := max m (B.rank+1)
    obtain ⟨W,i,C,x,u,r,d,b,g,t,k⟩ := yes n
    change max A.rank B.rank ≤ W.h at r
    exact ⟨n,Nat.le_max_left ..,W,i,C,x,u,
      show max A.rank (max B.rank (B.rank+1)) ≤ W.h by unfold n at u; omega,
      d,b,g,t,.inl k⟩
  intro n
  obtain ⟨W,i,C,x,u,r,d,b,g,t,k⟩ := no n
  obtain ⟨y,a⟩ := q W i (C 0 0) (inside (b.1 0 (Nat.zero_le _)).column (Nat.zero_le _))
  change max A.rank (B.rank+1) ≤ W.h at r
  refine ⟨W,i,C,(x,y),u,show max A.rank (max B.rank (B.rank+1)) ≤ W.h by omega,
    d,b,⟨g,a⟩,t,.inr ?_⟩
  intro j D V s z l v
  have m := k D V s z l
  change ¬ (B.test W).holds j V
    ((f W).fn ((R W).move D (C 0 0) (V 0) x),z) at m
  rw [(f W).commute g s.slot] at m
  exact m v

theorem Dense.plain {B : Constraint (P.prod Q)} (b : Dense B) :
    Marked.Dense (Marked.plain B) := by
  intro R f A h n
  obtain ⟨W,i,C,x,s,l,d,t,g,⟨v,r,a⟩,c⟩ := b f A.erase (A.large_iff.mp h) n
  change max A.erase.rank B.rank ≤ W.h at l
  exact ⟨⟨W,i,C,x,s,d,t,g⟩,v,r,a,Nat.le_trans (Nat.le_max_right ..) l,c⟩

theorem dense_truth (q : Q.Populated) : Dense (Constraint.truth (P.prod Q)) := by
  intro R f A h n
  obtain ⟨W,i,C,x,s,l,d,t,g,a⟩ := h n
  obtain ⟨y,w⟩ := q W i (C 0 0) (inside (t.1 0 (Nat.zero_le _)).column (Nat.zero_le _))
  exact ⟨W,i,C,(x,y),s,Nat.max_le.mpr ⟨l,Nat.zero_le _⟩,d,t,⟨g,w⟩,a,trivial⟩

/-- A demand with finitely many inputs and outputs. The ordinary result
is visible without a synchronizer. The marked version also describes
what must hold when all demands share one family of rows. -/
structure Recipe (P : Domain H) where
  arity : Nat
  arityOut : Nat
  result : Constraint ((P.Vec arity).prod (P.Vec arityOut))
  dense : Dense result
  actual : Marked ((P.Vec arity).prod (P.Vec arityOut))
  joint : Marked.Dense actual
  weaken : ∀ {W i n C R x}, actual.holds W i n C R x → (Marked.plain result).holds W i n C R x

def Recipe.answer (p : P.Populated) {n m} (B : Request ((P.Vec n).prod (P.Vec m))) :
    Recipe P :=
  let d : Dense (Request.answer B).side := answer_dense p.family B
  ⟨n,m,(Request.answer B).side,d,Marked.plain _,Dense.plain d,fun h => h⟩

def Recipe.mark (p : P.Populated) {n m} (B : Marked ((P.Vec n).prod (P.Vec m)))
    (b : Marked.Dense B) : Recipe P :=
  ⟨n,m,_,dense_truth p.family,B,b,fun _ => ⟨Nat.zero_le _,trivial⟩⟩

end
end YarnI3
