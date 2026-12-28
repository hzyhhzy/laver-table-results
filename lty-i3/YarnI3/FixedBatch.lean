import YarnI3.FixedMatch

/-! A fixed presentation can drive arbitrarily fast table systems unless it embeds into a proper initial segment. -/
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

namespace Fixed
open LTF.A.Model (Ops IsPA num S le lt add pair bit mark sat val val_lift sat_ex sat_and)
open Laver.Arith (Term Form)
open scoped F1PA.Sets.World LTF.HUGE.Finite
attribute [local instance] World.pa
variable {M : Type} [Ops M] {n k : Nat}

local infixr:42 " ⋏ " => Form.and
local infixr:37 " ⟹ " => Form.imp
local infix:50 " ≐ " => Form.eq
local infix:50 " ≺ₙ " => Form.lt
local postfix:max " ↑ₜ" => Term.lift

open YarnI3.Dyadic
variable {H : Periods} {D : YarnI3.Presentation}

variable {h s b : Nat}
def batch (A : Trial H D h s b) : Universal.Batch H h s b :=
  ⟨D,A,A.cert,fun i l => (A.run.tick i l).2.2⟩

def usingOrder (D : YarnI3.Presentation) : Universal.Condition H :=
  fun {h s b} U => ∃ A : Trial H D h s b, U = batch A

def Many (H : Periods) (D : YarnI3.Presentation) :=
  Universal.Abundant (H:=H) (usingOrder D)

def charge (D : YarnI3.Presentation) (f : Nat → Nat) (i : Nat) (x y : D.Elem) :=
  max (D.need i x y) (f i)

theorem finite_fast (f : Nat → Nat)
    (a : (budget H h).Terminal D.lt (charge D f) s b) :
    ∃ U : Universal.Batch H h s b, U.Fast f ∧ usingOrder D U := by
  obtain ⟨g,L,u,w,t⟩ := Tower.Budget.terminal_iff.mp a
  have cap := fun i l j m => Nat.max_le.mp ((w.tick i l).2.2 j m)
  have run : (budget H h).Segment D.lt D.need s b g L u := by
    refine ⟨w.first,w.init,w.live,w.good,?_,w.move⟩
    exact fun i l => ⟨(w.tick i l).1,(w.tick i l).2.1,fun j m => (cap i l j m).1⟩
  let A : Trial H D h s b := ⟨g,L,u,run,t⟩
  exact ⟨batch A,fun i l j m => (cap i l j m).2,A,rfl⟩

theorem few_well (wf : WellFounded (yarn H).lt) (no : ¬ Many H D) : WellFounded D.lt := by
  apply Classical.byContradiction
  intro ill
  apply no
  intro f h k n _
  exact finite_fast f (Classical.byContradiction fun e => ill ((budget H h).wf_of_exclusion wf e))

theorem few_bound (wf : WellFounded (yarn H).lt) (no : ¬ Many H D) (p : D.sound) :
    D.order p < (yarn H).order wf := by
  apply Classical.byContradiction
  intro bad
  apply no
  intro f h k n _
  apply finite_fast
  apply Classical.byContradiction
  intro a
  exact bad ⟨_,(budget H h).bound_of_exclusion wf (D.order p) (charge D f) _ _ a⟩

def loopOrder : YarnI3.Presentation := ⟨.zero,.zero⟩
theorem many_loop (wf : WellFounded (yarn H).lt) : Many H loopOrder := by
  apply Classical.byContradiction
  intro no
  exact no_infinite (few_well wf no) (fun _ => ⟨0,rfl⟩) (fun _ => rfl)

end Fixed

end
end YarnI3
