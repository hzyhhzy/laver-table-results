import YarnI3.FixedDescending
import YarnI3.PlainBound

/-! The height requirement may depend on the proof. The common bound for all proofs is the whole yarn order. -/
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

open ArrayRows
variable {Q : YarnI3.Presentation → Prop}

/-- For each individual proof, one prescribed chart height is enough. -/
def Admits (H : Periods) (Q : YarnI3.Presentation → Prop) : Prop :=
  ∀ D, Q D → ∃ m, ∀ J : Model H, J.extra = m → ∃ n, D.WellOrderedIn (J.R n)

variable (wf : WellFounded (yarn H).lt) (a : Admits H Q)

theorem few (p : Q D) (a : Admits H Q) (wf : WellFounded (yarn H).lt) : ¬ Many H D := by
  intro bad
  obtain ⟨m,h⟩ := a D p
  obtain ⟨J,e,t⟩ := reads_many wf bad m
  obtain ⟨n,r⟩ := h J e
  exact descending t n r

include wf a

theorem reliable : Plain.LogicalSound Q := by
  intro D p
  obtain ⟨m,h⟩ := a D p
  obtain ⟨J,e,_⟩ := reads_many wf (many_loop wf) m
  obtain ⟨n,r⟩ := h J e
  exact ⟨Presentation.linear_standard (J.world n) D r.1,few_well wf (few p a wf)⟩

theorem bound (R : Plain.LogicalSound Q) : Plain.ordinal R ≤ LTY H wf := by
  apply WO.type_le.mpr
  apply WO.sup_le
  intro d
  exact WO.le_of_lt (few_bound wf (few d.property a wf) (R _ d.property))

end Fixed

end
end YarnI3
