import F1PA.RayReheight
/-! The last clause of §5.3 at different source and target heights.
The target action is read only after recovering the local factor. -/
namespace F1PA.Machine.Ray
open LTF.A.Model
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6800
variable {M : Type} [Ops M] [IsPA M]
variable {a b i j k h m n t u v r z : M} {U V W X Y : M → M}
variable {x y d c e w : M}

theorem below_of_act (v : Valid (size z) a) (g : lt (act z a x) z) : lt x z := by
  rcases lt_trichotomy x z with h|h|h
  · exact h
  · rw [h,act_sat v] at g
    exact (lt_irrefl _ g).elim
  rw [act_above v h] at g
  exact (lt_irrefl _ g).elim

variable (H : sat (Internal.empty (M:=M)) Tot)
theorem Pair.across {D : Pair z} (l : lt h t)
    (p : D.path = block z t d) (q : le (S (critical H h)) (height D.localRow))
    (g : Edge b h (critical H) U) (n : le (critical H t) (U (num 0)))
    (v : le (critical H (add t d)) z) (m : lt (act z D.total (U h)) z) :
    Edge z h (critical H) (fun x => act z D.total (U x)) ∧
      le (critical H (add t d)) (act z D.total (U (num 0))) :=
  Pair.stage_carry H l p q (g.reheight (below_of_act D.vt m)) n v m

theorem limit_split (t b i d : M) :
    limitAt H t b (add i d) = limitAt H (add t i) (limitAt H t b i) d := by
  let P := fun d => limitAt H t b (add i d) = limitAt H (add t i) (limitAt H t b i) d
  have dp : Definable P := (Graph.limitAt H t b ((con i).add (var 0))).eq
    (Graph.limitAt H _ _ (var 0))
  apply induction_on d dp
  · unfold P limitAt; rw [add_zero,walk_zero (next H) _ (add t i)]
  intro j ih
  unfold P limitAt at ih ⊢
  rw [add_succ,walk_succ,walk_succ,ih,add_assoc]

theorem thru (t b i d : M) :
    act (limitAt H t b (add i d)) (block (limitAt H t b (add i d)) (add t i) d)
      (limitAt H t b i) = limitAt H t b (add i d) := by
  rw [limit_split H]
  exact block_top H (bound_limit H _ _ _)

theorem Pair.associative {D E F : Pair w} (l : le (limitAt H t b (add i d)) w)
    (m : le (limitAt H t b i) w) (p : F.path = block w (add t i) d) :
    thenAt l (thenAt l F E) D = thenAt l F (thenAt m E D) := by
  apply thenAt_assoc
  unfold Absorbs
  rw [(F.projects _).stage l p]
  exact thru H _ _ _ _
end
end F1PA.Machine.Ray
