import YarnI3.CountableHull
import YarnI3.SegReduction
import F1PA.OmegaPA

/-! The map induced by an elementary set map preserves and reflects every standard arithmetic formula on internal numbers. No surjectivity on omega is assumed. -/
namespace YarnI3
open F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.B LTF.B.Fm
open LaverReflection (N T Z)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 9800
variable {X Y U : Type} {r : X → X → Prop} {s : Y → Y → Prop} {t : U → U → Prop}

namespace DescentModel
open scoped F1PA.Sets.World
open LTF.A.Model (num S sat)
open Universal PlainTest ArrayRows.Model
attribute [local instance] World.pa
variable {A : World X} {B : World Y} (J : SemanticMap A.rel B.rel)

def liftN (i : A.NatIn) : B.NatIn :=
  ⟨J.fn i.val,(B.W _).mpr ((J.natural _).mp (A.nat i))⟩

theorem empty (x : X) : F1PA.Sets.Empty A.rel x ↔ F1PA.Sets.Empty B.rel (J.fn x) := by
  apply J.by_template (φ:=LaverReflection.emptyZ (N 0)) (i:=N 1) (a:=fun _ => x)
  · exact view_Empty ⟨by decide,rfl⟩
  exact view_Empty ⟨by decide,rfl⟩

theorem number_zero : liftN J (num 0) = num 0 :=
  Subtype.ext (((empty J _).mp A.zero_ok).unique B.U B.zero_ok)

theorem succ (i : A.NatIn) : liftN J (S i) = S (liftN J i) :=
  Subtype.ext (((J.successor ..).mp (A.presentation.next i)).unique B.U
    (B.presentation.next (liftN J i)))

theorem number (k : Nat) : liftN J (num k) = num k := by
  induction k with
  | zero => exact number_zero J
  | succ k ih => rw [A.presentation.numeral,B.presentation.numeral,succ,ih]

include J in
theorem segment : SegOne A ↔ SegOne B := by
  have t : HasSeg A.rel (num 1 : A.NatIn).val ↔
      HasSeg B.rel (J.fn (num 1 : A.NatIn).val) := by
    apply J.by_template (φ:=F1PA.extra .seg (N 0)) (i:=N 1)
      (a:=fun _ => (num 1 : A.NatIn).val)
    · exact view_HasSeg ⟨by decide,rfl⟩
    exact view_HasSeg ⟨by decide,rfl⟩
  have e : J.fn (num 1 : A.NatIn).val = (num 1 : B.NatIn).val :=
    congrArg Subtype.val (number J 1)
  rw [e] at t
  exact t

theorem arith {n : Nat} (φ : Laver.Arith.Form n) (a : Fin n → A.NatIn) :
    sat a φ ↔ sat (fun j => liftN J (a j)) φ := by
  let u : Nat → X := fun i => if h : i < n then (a ⟨i,h⟩).val else A.w
  let d := fun j : Fin n => N j.val
  have h (j : Fin n) : u j.val = (a j).val := dite_eq_left j.isLt
  apply J.by_template (φ:=F1PA.Sets.Presentation.evalF d φ) (a:=u) (i:=N n)
  · exact A.presentation.formula φ (fun j => ⟨j.isLt,h j⟩)
  exact B.presentation.formula φ (fun j => ⟨j.isLt,congrArg J.fn (h j)⟩)

theorem check (p : A.NatIn) : Match p ↔ Match (liftN J p) := by
  let a := LTF.A.Model.ext p Fin.elim0
  exact (good_iff a).symm.trans ((arith J (good 1) a).trans (good_iff _))

theorem same (p q : A.NatIn) : Same p q ↔ Same (liftN J p) (liftN J q) := by
  let a := LTF.A.Model.ext q (LTF.A.Model.ext p Fin.elim0)
  exact (common_iff a).symm.trans ((arith J (common 2) a).trans (common_iff _))

theorem link (p q : A.NatIn) : Link p q ↔ Link (liftN J p) (liftN J q) := by
  let a := LTF.A.Model.ext q (LTF.A.Model.ext p Fin.elim0)
  exact (consecutive_iff a).symm.trans ((arith J (consecutive 2) a).trans (consecutive_iff _))

end DescentModel

end
end YarnI3
