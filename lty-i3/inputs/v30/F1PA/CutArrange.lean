import F1PA.CutSequence
namespace F1PA.Labels
open F1PA.Sets F1PA.Reading Board LTF.A.Model
noncomputable section
set_option maxHeartbeats 3700000
set_option maxRecDepth 6400
variable {X Z M : Type} [Ops M] [IsPA M]
namespace Cut
open Arena
variable {j : M}

namespace Source
variable (B : Source M .seg)
/-- j is L−1. Four steps reach K⁺, seven reach the working model. -/
def placed (j : M) := B.i = S (S (S (S (S (S (S j)))))) ∧
    B.A.below B.cells.zero (B.K.y j)

theorem window (p : B.placed j) : Nonempty (B.strip j) := by
  have h := B.hi
  have v := B.last
  rw [p.1] at h v
  have h₁ := lt_trans (lt_succ_self _) h
  have h₂ := lt_trans (lt_succ_self _) h₁
  have h₃ := lt_trans (lt_succ_self _) h₂
  exact B.band h₃ (B.previous h₂ (B.previous h₁ (B.previous h v).1).1) ⟨_,p.2⟩

def choose (p : B.placed j) : B.strip j := Classical.choice (B.window p)

end Source
end Cut
end
end F1PA.Labels
