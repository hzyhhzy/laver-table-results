import F1PA.RayPass
/-! Identification of untruncated transport with the concrete row
in the target table. Truncation at any earlier stage is harmless once
the whole path has room. -/
namespace F1PA.Machine.Ray
open LTF.A.Model
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6800
variable {M : Type} [Ops M] [IsPA M]
variable {a b i j k h m n t u v r z : M} {U W X Y : M → M}

variable (H : sat (Internal.empty (M:=M)) Tot)

variable {x y d : M}
theorem block_value (l : le (push H t x d) z) :
    act z (block z t d) x = push H t x d := by
  let P := fun i => le (push H t x i) z →
    le x (push H t x i) ∧ act z (block z t i) x = push H t x i
  have dp : Definable P := by
    unfold Definable P
    let f := Graph.push (N:=1) H t x (var 0)
    exact dp_imp (f.le (con z)) (dp_and ((con x).le f)
      ((Graph.act z (Graph.block z t (var 0)) (con x)).eq f))
  suffices P d from (this l).2
  apply induction_on d dp
  · intro s
    unfold push at s ⊢
    rw [walk_zero] at s ⊢
    refine ⟨le_refl _,?_⟩
    unfold act
    rw [b0,top (vpow s),height_size]
  intro i ih e
  have r : push H t x (S i) = value H (add t i) (push H t x i) := walk_succ .. 
  rw [r] at e ⊢
  have u := value_above H (add t i) (push H t x i)
  have g := ih (le_trans u e)
  have v := le_trans g.1 u
  refine ⟨v,?_⟩
  rw [bS,act_comp (vk ..) (vb ..) (le_trans v e),g.2]
  rcases e with e|e
  · exact stabilized (value_spec H _ _) e
  subst z
  exact reaches (value_spec H _ _) (le_refl _)

theorem commute (p : le (critical H t) x) (q : lt (add x d) b) (l : lt i d) :
    let z := limitAt H t b (S i)
    let y := limitAt H t b i
    Valuation (add t i) y (S z) ∧
    act z (K z (add t i)) (act y (block y t i) x) = act z (block z t (S i)) x := by
  have a := pass H p q (le_of_lt l)
  have e := pass H p q (succ_le_of_lt l)
  have h : limitAt H t b (S i) = next H (add t i) (limitAt H t b i) := walk_succ ..
  constructor
  · have v := value_spec H (add t i) (limitAt H t b i)
    rw [next_value H _ (lt_of_le_of_lt (zero_le _) a.2),← h] at v
    exact v
  rw [block_value H (le_of_lt a.2),block_value H (le_of_lt e.2)]
  have r : push H t x (S i) = value H (add t i) (push H t x i) := walk_succ ..
  rw [r]
  exact stabilized (value_spec H _ _) (r ▸ e.2)
end
end F1PA.Machine.Ray
