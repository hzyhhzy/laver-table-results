import F1PA.RayTable
import F1PA.HistoryTape

/-! Reverse products of consecutive powers. Definable PA recursion uses
a history in the given model, so the width need not be standard. -/
namespace F1PA.Machine.Ray
open LTF.A.Model hiding slot
open LTF.A.Model.Sequence
open F1PA.Internal (dt_tag2 dt_tag4)
open F1PA.Reading (dt_tag3)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000
variable {M : Type} [Ops M] {a b c d e f g h i j k l m o p q s t u v w x y z : M} {n : Nat}

open F1PA.Reading (Update dp_change)
variable [IsPA M]

def engine (z a : M) : Update M where
  start := size z
  next p y := ∃ i x, p = pair i x ∧ comp (size z) (K z (add a i)) x = y
  code := by
    unfold Definable₂
    apply dp_ex; apply dp_ex
    exact dp_and (dp_eq (dt_var 2) (dt_pair (dt_var 1) (dt_var 0)))
      ((Graph.comp _ (Graph.K z ((con a).add (var 1))) (var 0)).eq (var 3))

abbrev Hist (z a : M) := (engine z a).Stage

theorem pred (h : Hist z a (S i) y) :
    ∃ x, Hist z a i x ∧ comp (size z) (K z (add a i)) x = y := by
  obtain ⟨b,u,j,x,p,w⟩ := (engine z a).pred h
  obtain ⟨rfl,rfl⟩ := pair_inj p
  exact ⟨_,u,w⟩

theorem block_total (z a i : M) : ∃ x, Hist z a i x ∧ Valid (size z) x := by
  let P := fun i => ∃ x, Hist z a i x ∧ Valid (size z) x
  have dp : Definable P := by
    unfold Definable P
    apply dp_ex
    exact dp_and (app₂ (engine z a).defined (dt_var 1) (dt_var 0))
      (dp_valid (dt_const _) (dt_var 0))
  apply induction_on i dp
  · exact ⟨_,(engine z a).initial,Valid.top (two_pow_pos _)⟩
  rintro i ⟨x,t,u⟩
  exact ⟨_,(engine z a).advance t ⟨i,x,rfl,rfl⟩,cvalid (vk z (add a i)) u⟩

theorem block_unique (p : Hist z a i x) (q : Hist z a i y) : x = y := by
  let P := fun i => ∀ x y, Hist z a i x → Hist z a i y → x = y
  have dp : Definable P := by
    unfold Definable P
    apply dp_all; apply dp_all
    apply dp_imp (app₂ (engine z a).defined (dt_var 2) (dt_var 1))
    apply dp_imp (app₂ (engine z a).defined (dt_var 2) (dt_var 0))
    exact dp_eq (dt_var 1) (dt_var 0)
  suffices P i from this _ _ p q
  apply induction_on i dp
  · intro x y t u; exact ((engine z a).zero t).trans ((engine z a).zero u).symm
  intro j ih x y t u
  obtain ⟨b,h,rfl⟩ := pred t
  obtain ⟨c,k,rfl⟩ := pred u
  rw [ih _ _ h k]

def block (z a i : M) := Classical.choose (block_total z a i)

theorem hist (z a i : M) : Hist z a i (block z a i) :=
  (Classical.choose_spec (block_total z a i)).1

theorem vb (z a i : M) : Valid (size z) (block z a i) :=
  (Classical.choose_spec (block_total z a i)).2

theorem b0 (z a : M) : block z a (num 0) = size z :=
  (engine z a).zero (hist z a _)

theorem bS (z a i : M) : block z a (S i) =
    comp (size z) (K z (add a i)) (block z a i) :=
  block_unique (hist z a _) ((engine z a).advance (hist z a i) ⟨i,_,rfl,rfl⟩)

theorem Graph.block {F : Env M n → M} (z a : M) (f : Graph F) :
    Graph (fun e => Ray.block z a (F e)) := by
  apply Graph.op (R:=fun x _ => Ray.block z a x) f f
  intro k x y v u _ w
  apply dp_change (P:=fun e => Hist z a (x e) (v e))
    (app₂ (engine z a).defined u w)
  intro e
  exact ⟨fun h => block_unique (hist z a _) h,fun h => h ▸ hist z a _⟩

theorem block_K (z : M) (h : le a b) (t : M) :
    star (size z) (block z a t) (K z b) = K z (add b t) := by
  let P := fun t => star (size z) (block z a t) (K z b) = K z (add b t)
  have dp : Definable P :=
    (Graph.star _ (Graph.block z a (var 0)) (con _)).eq
      (Graph.K z ((con b).add (var 0)))
  apply induction_on t dp
  · unfold P; rw [b0,top (vk z b),add_zero]
  intro i ih
  unfold P at ih ⊢
  rw [bS,comp_act (last z) (vk z _) (vb z _ _) (vk z _),ih,shift_K z
    (add_le_add_right h i),add_succ]

theorem block_shift (z : M) (h : le a b) (s t : M) :
    star (size z) (block z a s) (block z b t) = block z (add b s) t := by
  let P := fun t => star (size z) (block z a s) (block z b t) = block z (add b s) t
  have dp : Definable P :=
    (Graph.star _ (con _) (Graph.block z b (var 0))).eq (Graph.block z _ (var 0))
  apply induction_on t dp
  · unfold P; rw [b0,b0,to_top (last z) (vb z a s)]
  intro i ih
  unfold P at ih ⊢
  rw [bS,bS,map (last z) (vb z _ _) (vk z _) (vb z _ _),
    block_K z (le_trans h (le_add_right b i)),ih,
    add_assoc b i s,add_comm i s,← add_assoc]

theorem split (z a s t : M) :
    block z a (add s t) = comp (size z) (block z (add a s) t) (block z a s) := by
  let P := fun t => block z a (add s t) = comp (size z) (block z (add a s) t) (block z a s)
  have dp : Definable P :=
    (Graph.block z a ((con s).add (var 0))).eq
      (Graph.comp _ (Graph.block z _ (var 0)) (con _))
  apply induction_on t dp
  · unfold P; rw [b0,unitL (vb z a s),add_zero]
  intro i ih
  unfold P at ih ⊢
  rw [add_succ,bS,ih,bS,assoc (last z) (vk z _) (vb z _ _) (vb z _ _),add_assoc]

def start (h d i : M) := add (S h) (mul i d)
def G (z h d i : M) := block z (start h d i) d

theorem start_next (h d i : M) : start h d (S i) = add (start h d i) d := by
  unfold start; rw [succ_mul,add_assoc]

theorem shift_G (z h d : M) (ij : le i j) :
    star (size z) (G z h d i) (G z h d j) = G z h d (S j) := by
  unfold G; rw [start_next]
  exact block_shift z (add_le_add_left (mul_le_mul_right ij d) _) _ _

theorem split_S (z h d k t u v : M) (p : add (start h d k) u = t)
    (q : add (start h d (S k)) v = t) :
    block z (start h d k) u =
      comp (size z) (block z (start h d (S k)) v) (G z h d k) := by
  rw [start_next] at q ⊢
  rw [add_assoc] at q
  have e := add_left_cancel (p.trans q.symm)
  subst u
  exact split z _ _ _

end
end F1PA.Machine.Ray

