import F1PA.RayShort
/-! A nonsaturated action cannot decrease a distance, even if that
distance is a nonstandard element of the ambient PA model. -/
namespace F1PA.Machine.Ray
open LTF.A.Model
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6800
variable {M : Type} [Ops M] [IsPA M]
variable {a b i j k h m n t u v r z : M} {U V W X Y : M → M}

variable {x d : M}
theorem distance (v : Valid (size z) a) (l : le (add x d) z)
    (t : lt (act z a (add x d)) z) :
    le (add (act z a x) d) (act z a (add x d)) := by
  let P := fun i => le (add x i) z → lt (act z a (add x i)) z →
    le (add (act z a x) i) (act z a (add x i))
  have dp : Definable P := by
    unfold Definable P
    let f := Graph.act (n:=1) z (con a) ((con x).add (var 0))
    exact dp_imp (((con x).add (var 0)).le (con z)) (dp_imp (f.lt (con z))
      (((con (act z a x)).add (var 0)).le f))
  suffices P d from this l t
  apply induction_on d dp
  · intro _ _; rw [add_zero,add_zero]; exact le_refl _
  intro i ih u w
  rw [add_succ] at u w
  rw [add_succ,add_succ]
  have m := strict v (lt_succ_self _) u w
  exact succ_le_of_lt (lt_of_le_of_lt (ih (le_trans (le_of_lt (lt_succ_self _)) u)
    (lt_trans m w)) m)

theorem edge_margin {H : sat (Internal.empty (M:=M)) Tot}
    (p : Edge z (S h) (critical H) U) (y : le (num 1) h) :
    le (add (U (num 1)) (U (num 0))) (U (S h)) := by
  obtain ⟨a,v,_,f,k⟩ := p.witness h (lt_succ_self _)
  have e := f _ (zero_le h)
  rw [critical_zero H] at e
  have l := p.right.inRange (le_of_lt (lt_succ_self _))
  have g : le (add (num 0) (U h)) z := by rw [zero_add]; exact le_of_lt l
  have w : lt (act z a (add (num 0) (U h))) z := by
    rw [zero_add]; exact lt_of_le_of_lt k p.right.room
  have r := distance v g w
  rw [zero_add,e,add_comm] at r
  exact le_trans (add_le_add_right (p.right.mono y (le_of_lt (lt_succ_self _))) _)
    (le_trans r k)
end
end F1PA.Machine.Ray
