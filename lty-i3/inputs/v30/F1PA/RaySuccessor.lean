import F1PA.RayDigits
/-! Both conclusions of Lemma 5.2 with a single table change
schedule shared by all columns and digits. -/
namespace F1PA.Machine.Ray
open LTF.A.Model
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6800
variable {M : Type} [Ops M] [IsPA M]
variable {a b i j k h m n t u v r z : M} {U V W X Y : M → M}

def Carry (c : M → M) (t b x d : M) (f : M → M) :=
  (∀ i, le i d → le (c (add t i)) (act (f i) (block (f i) t i) x) ∧
    lt (act (f i) (block (f i) t i) x) (f i)) ∧
  (∀ i, lt i d → Valuation (add t i) (f i) (S (f (S i))) ∧
    act (f (S i)) (K (f (S i)) (add t i)) (act (f i) (block (f i) t i) x) =
      act (f (S i)) (block (f (S i)) t (S i)) x) ∧ f (num 0) = b

def Room (c : M → M) (t b h k : M) (U : M → M) (f : M → M) :=
  (∀ n, le n k → ∃ a, Short c b h n U a) ∧
  ∃ d, lt t (add t d) ∧ AtDigit (S h) (add t d) (S k) ∧ Carry c t b (U (num 1)) d f

variable (H : sat (Internal.empty (M:=M)) Tot)
theorem carry {x d : M} (p : le (critical H t) x) (q : lt (add x d) b) :
    Carry (critical H) t b x d (limitAt H t b) := by
  refine ⟨?_,fun _ l => commute H p q l,walk_zero ..⟩
  intro i l
  have e := pass H p q l
  rw [block_value H (le_of_lt e.2)]
  exact e

theorem successor (s : AtDigit (S h) t k) (p : Edge b (S h) (critical H) U)
    (g : le (critical H t) (U (num 0))) (y : le (num 1) h) :
    Room (critical H) t b h k U (limitAt H t b) := by
  refine ⟨fun _ l => s.existsShort p g l,_,lt_add_of_pos_right _ (delta_pos ..),s.bump,?_⟩
  exact carry H (le_trans g (p.right.mono (zero_le _)
    (le_trans y (le_of_lt (lt_succ_self _))))) (s.clearance p g y)
end
end F1PA.Machine.Ray
