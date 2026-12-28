import F1PA.RaySync
/-! The triangular action used to produce the base edge of §4.
For its i-th factor a consecutive reverse block can replace a
repeated power, since only the action on critical points is needed.
The witnesses are proved to exist by induction on the model index. -/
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

omit [IsPA M] in
theorem Graph.mul {A B : Env M n → M} (f : Graph A) (g : Graph B) :
    Graph (fun e => LTF.A.Model.mul (A e) (B e)) :=
  Graph.op (R:=LTF.A.Model.mul) f g (fun _ _ _ _ x y => dp_eq (dt_mul x y))

omit [IsPA M] in
theorem Graph.size {A : Env M n → M} (f : Graph A) :
    Graph (fun e => F1PA.Machine.size (A e)) :=
  Graph.op (R:=fun x _ => F1PA.Machine.size x) f f (fun _ _ _ _ x _ => dp_eq (dt_size x))

theorem Graph.act {A B : Env M n → M} (z : M) (f : Graph A) (g : Graph B) :
    Graph (fun e => Ray.act z (A e) (B e)) :=
  (Graph.star (F1PA.Machine.size z) f g.size).height

def delta (h i : M) := S (mul h (size i))
def dest (h i : M) := add i (delta h i)

omit [IsPA M] in
theorem Graph.delta {A : Env M n → M} (h : M) (f : Graph A) :
    Graph (fun e => Ray.delta h (A e)) := ((con h).mul f.size).succ

theorem delta_zero (h : M) : delta h (num 0) = S h := by
  unfold delta size; rw [pow_zero,mul_one]

theorem delta_next (h i : M) :
    delta h (S i) = add (mul h (size i)) (delta h i) := by
  unfold delta size; rw [two_pow_succ,mul_add,add_succ]

theorem dest_next (h i : M) : dest h (S i) = add (dest h i) (delta h i) := by
  unfold dest
  rw [delta_next,← add_assoc,succ_add]
  congr 1
  exact (add_succ _ _).symm

theorem delta_pos (h i : M) : lt (num 0) (delta h i) := zero_lt_succ _

theorem dest_pos (h i : M) : lt i (dest h i) :=
  lt_add_of_pos_right _ (delta_pos _ _)

theorem dest_mono (h : M) (l : le i j) : le (dest h i) (dest h j) := by
  have m := mul_le_mul_left (pow_le_pow_two l) h
  have q : le (delta h i) (delta h j) := add_le_add_right m (num 1)
  exact le_trans (add_le_add_right l _) (add_le_add_left q _)

theorem dest_lt (h : M) (l : lt i j) : lt (dest h i) (dest h j) := by
  have m := dest_mono h (succ_le_of_lt l)
  rw [dest_next] at m
  exact lt_of_lt_of_le (lt_add_of_pos_right _ (delta_pos _ _)) m

variable (H : sat (Internal.empty (M:=M)) Tot)

def Covering (z h i : M) := ∃ w, Valid (size z) w ∧
  (∀ j, le j i → lt (critical H (dest h j)) z →
    act z w (critical H j) = critical H (dest h j)) ∧
  (∀ j, le i j → lt (critical H (add j (delta h i))) z →
    act z w (critical H j) = critical H (add j (delta h i)))

theorem covering_def (z h : M) : Definable (Covering H z h) := by
  unfold Definable Covering
  apply dp_ex; apply dp_and (dp_valid (dt_const _) (dt_var 0))
  apply dp_and
  · apply dp_all
    apply dp_imp (dp_le (dt_var 0) (dt_var 2))
    apply dp_imp ((Graph.critical H ((var 0).add (Graph.delta h (var 0)))).lt (con z))
    exact (Graph.act z (var 1) (Graph.critical H (var 0))).eq
      (Graph.critical H ((var 0).add (Graph.delta h (var 0))))
  apply dp_all
  apply dp_imp (dp_le (dt_var 2) (dt_var 0))
  apply dp_imp ((Graph.critical H ((var 0).add (Graph.delta h (var 2)))).lt (con z))
  exact (Graph.act z (var 1) (Graph.critical H (var 0))).eq
    (Graph.critical H ((var 0).add (Graph.delta h (var 2))))

theorem covering (z h i : M) : Covering H z h i := by
  apply induction_on i (covering_def H z h)
  · refine ⟨_,vb z (num 0) (delta h (num 0)),?_,?_⟩
    · intro j e m
      have k := le_antisymm e (zero_le j)
      subst j; exact acts_block H (le_refl _) (le_of_lt m)
    intro j e m; exact acts_block H e (le_of_lt m)
  rintro i ⟨w,v,f,g⟩
  let t := mul h (size i)
  let b := block z (S i) t
  have r : Valid (size z) b := vb _ _ _
  have high : ∀ j, le (S i) j → lt (critical H (add j (delta h (S i)))) z →
      act z (comp (size z) w b) (critical H j) = critical H (add j (delta h (S i))) := by
    intro j e m
    rw [delta_next,← add_assoc] at m ⊢
    have p := lt_of_le_of_lt (critical_mono H (le_add_right (add j t) (delta h i))) m
    have q := le_trans (critical_mono H (le_add_right j t)) (le_of_lt p)
    rw [act_comp v r q]
    unfold b; rw [acts_block H e (le_of_lt p)]
    exact g _ (le_trans (le_of_lt (lt_succ_self _)) (le_trans e (le_add_right _ _))) m
  refine ⟨_,cvalid v r,?_,high⟩
  intro j l m
  rcases l with e|e
  · have q := lt_trans (critical_lt H (dest_pos h j)) m
    rw [act_comp v r (le_of_lt q)]
    unfold b; rw [fixed_block H e q]
    exact f _ (lt_succ.mp e) m
  subst j
  exact high _ (le_refl _) m

end
end F1PA.Machine.Ray

