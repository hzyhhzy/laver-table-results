import F1PA.RayCoordinates
/-! Every earlier translated column connects to every later one, and
every such column has an edge from the base. The gap may be nonstandard. -/
namespace F1PA.Machine.Ray
open LTF.A.Model hiding slot
open LTF.A.Model.Sequence
open F1PA.Internal (dt_tag2 dt_tag4)
open F1PA.Reading (dt_tag3)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000
variable {M : Type} [Ops M] {a b c d e f g h i j k l m o p q s t u v w x y z : M} {n : Nat}

variable [IsPA M]
variable (H : sat (Internal.empty (M:=M)) Tot)

theorem Graph.V {A B : Env M n → M} (h : M) (j : Graph A) (i : Graph B) :
    Graph (fun e => Ray.V H h (A e) (B e)) :=
  Graph.critical H ((i.add (Graph.delta h i)).add (j.mul (con _)))

def Reach (z h j k : M) := lt j k → lt (V H h k h) z →
  ∀ i, lt i h → ∃ a, Valid (size z) a ∧ le (V H h j (num 0)) (height a) ∧
    (∀ y, le y i → act z a (V H h j y) = V H h k y) ∧
    le (act z a (V H h k i)) (V H h k (S i))

theorem reach_def (z h j : M) : Definable (Reach H z h j) := by
  unfold Definable Reach
  apply dp_imp (dp_lt (dt_const _) (dt_var 0))
  apply dp_imp ((Graph.V H h (var 0) (con h)).lt (con z))
  apply dp_all
  apply dp_imp (dp_lt (dt_var 0) (dt_const _))
  apply dp_ex
  apply dp_and (dp_valid (dt_const _) (dt_var 0))
  apply dp_and ((con _).le (var 0).height)
  apply dp_and
  · apply dp_all
    apply dp_imp (dp_le (dt_var 0) (dt_var 2))
    exact (Graph.act z (var 1) (Graph.V H h (con j) (var 0))).eq (Graph.V H h (var 3) (var 0))
  exact (Graph.act z (var 0) (Graph.V H h (var 2) (var 1))).le
    (Graph.V H h (var 2) (var 1).succ)

theorem edge_of_reach (r : Reach H z h j k) (l : lt j k) (m : lt (V H h k h) z) :
    Edge z h (V H h j) (V H h k) := by
  have u := idx_before l (le_refl h)
  rw [← idx_first] at u
  exact ⟨colV H (lt_of_le_of_lt (Vle H h h (le_of_lt l)) m),colV H m,
    critical_lt H u,r l m⟩

theorem any_edge (l : lt j k) (m : lt (V H h k h) z) :
    Edge z h (V H h j) (V H h k) := by
  apply edge_of_reach H _ l m
  apply induction_on k (reach_def H z h j)
  · intro e; exact (not_lt_zero _ e).elim
  intro x ih e u
  have g := consecutive H u
  rcases lt_succ.mp e with q|q
  · exact ((edge_of_reach H ih q g.left.room).trans g).witness
  subst x; exact g.witness

theorem available (m : lt (V H h j h) z) :
    Edge z h (critical H) (V H h j) := by
  rcases zero_le j with p|p
  · have g := any_edge H p m
    exact (base H g.left.room).trans g
  subst j; exact base H m

theorem arbitrarily_long (h n : M) :
    ∃ z, (∀ i, le i n → Edge z h (critical H) (V H h i)) ∧
      (∀ i j, lt i j → le j n → Edge z h (V H h i) (V H h j)) := by
  have g := fun j (l : le j n) => lt_succ.mpr (Vle H h h l)
  exact ⟨S (V H h n h),fun _ l => available H (g _ l),fun _ _ e l => any_edge H e (g _ l)⟩

end
end F1PA.Machine.Ray

