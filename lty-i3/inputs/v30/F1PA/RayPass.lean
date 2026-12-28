import F1PA.RayGain
/-! All intermediate stages of an internal displacement survive, with
the required remaining margin. -/
namespace F1PA.Machine.Ray
open LTF.A.Model
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6800
variable {M : Type} [Ops M] [IsPA M]
variable {a b i j k h m n t u v r z : M} {U W X Y : M → M}

variable (H : sat (Internal.empty (M:=M)) Tot)

variable {x y d : M}

def push (t x d : M) := walk (value H) (value_def H) t x d
def limitAt (t b d : M) := walk (next H) (next_def H) t b d

theorem Graph.push {N : Nat} {A : Env M N → M} (t x : M) (f : Graph A) :
    Graph (fun e => Ray.push H t x (A e)) := by
  apply Graph.op (R:=fun a _ => Ray.push H t x a) f f
  exact fun _ _ _ _ u _ => app₂ (R:=fun i y => Ray.push H t x i = y) (walk_def (value H) (value_def H) t x) u

theorem Graph.limitAt {N : Nat} {A : Env M N → M} (t b : M) (f : Graph A) :
    Graph (fun e => Ray.limitAt H t b (A e)) := by
  apply Graph.op (R:=fun a _ => Ray.limitAt H t b a) f f
  exact fun _ _ _ _ u _ => app₂ (R:=fun i y => Ray.limitAt H t b i = y) (walk_def (next H) (next_def H) t b) u

theorem survive (p : le (critical H t) x) (q : lt (add x (add i d)) b) :
    le (critical H (add t i)) (push H t x i) ∧
      lt (add (push H t x i) d) (limitAt H t b i) := by
  let P := fun j => ∀ r, lt (add x (add j r)) b →
    le (critical H (add t j)) (push H t x j) ∧
      lt (add (push H t x j) r) (limitAt H t b j)
  have dp : Definable P := by
    unfold Definable P
    apply dp_all
    apply dp_imp (((con x).add ((var 1).add (var 0))).lt (con b))
    apply dp_and ((Graph.critical H ((con t).add (var 1))).le (Graph.push H t x (var 1)))
    exact ((Graph.push H t x (var 1)).add (var 0)).lt (Graph.limitAt H t b (var 1))
  suffices P i from this _ q
  apply induction_on i dp
  · intro r g
    rw [zero_add] at g
    unfold push limitAt
    rw [walk_zero,walk_zero,add_zero]; exact ⟨p,g⟩
  intro j ih r g
  rw [succ_add,← add_succ] at g
  obtain ⟨a,w⟩ := ih _ g
  unfold push limitAt
  rw [walk_succ,walk_succ,add_succ]
  exact change H a w

theorem pass (p : le (critical H t) x) (q : lt (add x d) b) (l : le i d) :
    le (critical H (add t i)) (push H t x i) ∧ lt (push H t x i) (limitAt H t b i) := by
  obtain ⟨r,rfl⟩ := add_repr l
  have u := survive H p q
  exact ⟨u.1,lt_of_le_of_lt (le_add_right ..) u.2⟩
end
end F1PA.Machine.Ray
