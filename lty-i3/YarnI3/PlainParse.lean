import YarnI3.SegmentTheory
import YarnI3.ReadFormula
import F1PA.FixedAxioms

/-! Ordinary semantics for the numerical pure ZF proof predicate. Malformed leaves get a default formula, so the connective equations apply on all numbers, exactly as required by v30. -/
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

namespace Plain
open F1PA.Reading
open LTF.HUGE.Standard (Valid TrueIn Proved)
open LTF.HUGE.Rows (TheoremAt plain)
open LTF.B.FromTape.Source (equal member negS impS allS)
open LTF.A.Model (num)
open scoped LTF.HUGE.Finite F1PA.Sets.World
attribute [local instance] World.pa

def parse (n : Nat) : Fm :=
  match _h : unNode n with
  | some (0,[i,j]) => .eq i j
  | some (1,[i,j]) => .mem i j
  | some (2,[p]) => .neg (parse p)
  | some (3,[p,q]) => .imp (parse p) (parse q)
  | some (4,[i,p]) => .all i (parse p)
  | _ => .neg (.eq 0 0)
termination_by n
decreasing_by
  all_goals rw [← node_of_unNode _h]; apply child_lt_node; simp

theorem parse_equal (i j : Nat) : Plain.parse (equal i j) = .eq i j := by
  change Plain.parse (node 0 [i,j]) = _
  rw [Plain.parse,unNode_node]
  rfl

theorem parse_member (i j : Nat) : Plain.parse (member i j) = .mem i j := by
  change Plain.parse (node 1 [i,j]) = _
  rw [Plain.parse,unNode_node]
  rfl

theorem parse_neg (p : Nat) : Plain.parse (negS p) = .neg (Plain.parse p) := by
  change Plain.parse (node 2 [p]) = _
  rw [Plain.parse,unNode_node]
  rfl

theorem parse_imp (p q : Nat) :
    Plain.parse (impS p q) = .imp (Plain.parse p) (Plain.parse q) := by
  change Plain.parse (node 3 [p,q]) = _
  rw [Plain.parse,unNode_node]
  rfl

theorem parse_all (i p : Nat) : Plain.parse (allS i p) = .all i (Plain.parse p) := by
  change Plain.parse (node 4 [i,p]) = _
  rw [Plain.parse,unNode_node]
  rfl

theorem parse_code' (p : Fm) : Plain.parse p.code = p := by
  induction p with
  | eq i j => exact parse_equal i j
  | mem i j => exact parse_member i j
  | neg a h => exact (parse_neg a.code).trans (congrArg Fm.neg h)
  | imp a b h k => exact (parse_imp a.code b.code).trans (congrArg₂ Fm.imp h k)
  | all i a h => exact (parse_all i a.code).trans (congrArg (Fm.all i) h)

theorem assignment (s : Nat → X) (i : Nat) (x : X) : put s i x = setAt s i x :=
  Universal.restrict_put s i x

def natural (A : World X) : Interpretation Nat X where
  mem := A.rel
  name := fun i => (num i : A.NatIn).val
  good := fun _ => True
  update := fun _ _ _ => trivial
  holds := fun n s => Holds A.rel s (Plain.parse n)
  eqn := fun _ i j => by rw [parse_equal]; rfl
  elt := fun _ i j => by rw [parse_member]; rfl
  neg := fun _ p => by rw [parse_neg]; rfl
  imp := fun _ p q => by rw [parse_imp]; rfl
  all := by intro s g i p; rw [parse_all,Holds]; exact forall_congr' fun x => by rw [assignment]
  zero := A.presentation.zero
  succ := fun m => A.presentation.numeral m ▸ A.presentation.next (num m)

end Plain

end
end YarnI3
