import F1PA.TransportRows
/-! Only fixed set-theoretic formulas occur in the operation laws.
Their arguments may be arbitrary number names, not only standard
numerals. The results are compared on common finite realizations. -/
namespace F1PA.Reading.Transport
open LTF.A.Model F1PA.Reading.Matrix
open LTF.A.Model.Sequence (Prov tag)
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 6300
variable {M : Type} [Ops M] [IsPA M]
variable {a b c d e f g h i j k l m n p q r s t u v w x y z : M}
variable {D : Diagram M} {A : Agenda M} {T : Trials M} {H : A.Feasible T}


namespace Chart
variable (C : Chart D)

include C
theorem eqn (a i j : M) : D.test (ZCode.eq i j) a ↔ D.same.r (Store.read a i) (Store.read a j) := by
  rw [← C.entry]
  exact D.eqn a i j

theorem mem (a i j : M) : D.test (ZCode.mem i j) a ↔ D.edge (Store.read a i) (Store.read a j) := by
  rw [← C.entry]
  exact D.member a i j

omit [IsPA M] C in
theorem not_ (a p : M) : D.test (ZCode.neg p) a ↔ ¬ D.test p a := D.neg a p

omit [IsPA M] C in
theorem imp (a p q : M) : D.test (ZCode.imp p q) a ↔ (D.test p a → D.test q a) :=
  D.imp a p q

omit [IsPA M] C in
theorem conj (a p q : M) : D.test (ZCode.conj p q) a ↔ D.test p a ∧ D.test q a := by
  rw [ZCode.conj,not_,imp,not_]
  exact Classical.not_imp_iff_and_not.trans (and_congr_right fun _ => Classical.not_not)

theorem all (a i p : M) :
    D.test (ZCode.all i p) a ↔ ∀ x, D.test p (Store.write a i x) := by
  rw [← C.write]
  exact D.all a i p

theorem ex (a i p : M) :
    D.test (ZCode.ex i p) a ↔ ∃ x, D.test p (Store.write a i x) := by
  rw [ZCode.ex,not_,C.all]
  simp only [not_]
  exact ⟨fun e => Classical.byContradiction fun k => e fun x u => k ⟨x,u⟩,
    fun ⟨x,u⟩ v => v x u⟩

omit C
open LaverReflection (addZ mulZ powZ)
def Binary (H : A.Feasible T) (op : M → M → M) (code : LaverReflection.T → LaverReflection.T → LaverReflection.T → LaverReflection.T → LaverReflection.T) :=
  ∀ x y, C.numName x → C.numName y → ∃ v, C.numName v ∧
    Persists H (fun w => C.val w v = op (C.val w x) (C.val w y)) ∧
    ∀ b z, D.same.r (Store.read b (S z)) x → D.same.r (Store.read b (S (S z))) y →
      (D.test (ZCode.op code z) b ↔ D.same.r (Store.read b z) v)

structure Arithmetic (H : A.Feasible T) : Prop where
  guard : ∀ a h, D.test (ZCode.guardNat h) a ↔ C.numName (Store.read a h)
  zero : ∃ v, C.numName v ∧ Persists H (fun w => C.val w v = num 0) ∧
    ∀ b z, D.test (ZCode.empty z) b ↔ D.same.r (Store.read b z) v
  step : ∀ x, C.numName x → ∃ v, C.numName v ∧
    Persists H (fun w => C.val w v = S (C.val w x)) ∧
    ∀ b z, D.same.r (Store.read b (S z)) x →
      (D.test (ZCode.succ z) b ↔ D.same.r (Store.read b z) v)
  plus : C.Binary H add addZ
  times : C.Binary H mul mulZ
  power : C.Binary H pow powZ
  same : ∀ x y, C.numName x → C.numName y →
    Persists H (fun w => C.val w x = C.val w y ↔ D.same.r x y)
  less : ∀ x y, C.numName x → C.numName y →
    Persists H (fun w => lt (C.val w x) (C.val w y) ↔ D.edge x y)

end Chart

end
end F1PA.Reading.Transport

