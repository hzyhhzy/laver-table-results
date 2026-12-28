import F1PA.LabelMembership
/-! Fixed external formulas in the interpretation that verifies the
outer proof tape. This lemma will be used for the seven fixed axioms
only. The two schemes are handled at arbitrary internal codes. -/
namespace F1PA.Reading
open LTF.A.Model
open LTF.A.Model.Sequence
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
variable {M : Type} [Ops M]
variable {a b c d e f g h i j k l n m x y z q t u : M}

open LTF.HUGE.Standard.Template (View ix)
open LTF.B (Fm)
open LTF.B.FromTape.Source
open LaverReflection (T Z N)
namespace Interpretation
variable [IsPA M] {X : Type} (V : Interpretation M X) {s : M → X}

theorem eval_term {n : Nat} (v : Fin n → Nat) (t : Laver.Arith.Term n) :
    val (fun j => num (v j)) t = (num (StdN.val v t) : M) := by
  induction t with
  | var | num => rfl
  | add _ _ ih ik => rw [val,ih,ik,StdN.val,num_add]
  | mul _ _ ih ik => rw [val,ih,ik,StdN.val,num_mul]
  | pow _ _ ih ik => rw [val,ih,ik,StdN.val,num_pow]

theorem val_closed (t : T) : closedCode (M:=M) t = num (ix t) := by
  have e : (Fin.elim0 : Fin 0 → M) = (fun j => num (StdN.empty j)) :=
    funext fun j => Fin.elim0 j
  rw [closedCode,e]
  exact eval_term _ _

theorem pack1 (k x : Nat) :
    (num (LTF.B.node k [x]) : M) = LTF.H.pack k [num x] := by
  change num (LTF.A.Code.cons k (LTF.A.Code.cons x 0)) = _
  rw [num_pair,num_pair]; rfl
theorem pack2 (k x y : Nat) :
    (num (LTF.B.node k [x,y]) : M) = LTF.H.pack k [num x,num y] := by
  change num (LTF.A.Code.cons k (LTF.A.Code.cons x (LTF.A.Code.cons y 0))) = _
  rw [num_pair,num_pair,num_pair]; rfl

def standard (s : M → X) (i : Nat) := s (num i)
theorem standard_write (s : M → X) (i : Nat) (x : X) :
    standard (put s (num i) x) = Fm.setAt (standard s) i x := by
  funext j
  simp only [standard,put,Fm.setAt,num_inj]

theorem fm (v : V.good s) (p : Fm) :
    V.holds (num p.code) s ↔ Fm.Holds V.mem (standard s) p := by
  induction p generalizing s with
  | eq i j => rw [Fm.code,pack2]; exact V.eqn v _ _
  | mem i j => rw [Fm.code,pack2]; exact V.elt v _ _
  | neg a d =>
    rw [Fm.code,pack1]
    exact (V.neg v _).trans (not_congr (d v))
  | imp a b d e =>
    rw [Fm.code,pack2]
    exact (V.imp v _ _).trans (imp_congr (d v) (e v))
  | all i a d =>
    rw [Fm.code,pack2]
    change V.holds (allS _ _) s ↔ _
    rw [V.all v,Fm.Holds]
    apply forall_congr'
    intro y
    rw [d (V.update v _ _),standard_write]

theorem view {p : Z} {i : T} {P : Prop} (v : V.good s)
    (d : View V.mem i (standard s) p P) :
    V.holds (closedCode (p i)) s ↔ P := by
  obtain ⟨a,t,u⟩ := d
  rw [val_closed,← t,V.fm v]
  exact u

end Interpretation

end
end F1PA.Reading

