import YarnBridge.GroundJump
import YarnBridge.DirectStop
import YarnBridge.PrefixOrder
import YarnHu.LTF.CHOICE.SelectStage

/-! Use one fixed rule at every ordinal. Terminal and intermediate presentations agree extensionally even when obtained from different recursion histories. -/
namespace YarnBridge
open F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.B LTF.B.Fm
open LaverReflection (N T Z)
open LTF.CHOICE
open YarnI3 YarnI3.FiniteLift
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
variable {X Y U : Type} {r : X → X → Prop} {s : Y → Y → Prop} {t : U → U → Prop}

open scoped F1PA.Sets.World
attribute [local instance] World.pa
variable {A : World X} (C : Witness A)

open LTF.A.Model (num S le lt le_refl zero_le lt_succ_self)

open LTF.CHOICE.Syntax Lift
open YarnI3.DescentModel (countable)

structure History (B : Base r) (A : Recipe) (t : X) where
  log : X
  U : Build r log t
  valid : U.Valid B
  rows : A.Log r log t

namespace History
variable {B : Base r} {A₀ : Recipe} {a b : X}
    (K : History B A₀ a) (L : History B A₀ b)

theorem agree (sub : Sub r a b) : Recursion.SameAt r a K.log L.log := by
  intro x u y
  constructor
  · intro h
    obtain ⟨z,g⟩ := L.rows.1 _ (sub _ u)
    rw [Recursion.unique B A₀.rule.extendRule (K.rows.defined B K.U.F.ord u h) (L.rows.defined B L.U.F.ord (sub _ u) g)]
    exact g
  intro h
  obtain ⟨z,g⟩ := K.rows.1 _ u
  rw [Recursion.unique B A₀.rule.extendRule (L.rows.defined B L.U.F.ord (sub _ u) h) (K.rows.defined B K.U.F.ord u g)]
  exact g

def site (l : r a b) : Sites r L.U.D.tail := ⟨a,by rw [L.U.tail]; exact l⟩

theorem selected (i : Sites r L.U.D.tail) (rich : Rich r) :
    ∃ γ, A₀.Select r i.val γ (L.U.F.side i).base (L.U.F.side i).graph := by
  obtain ⟨γ,d,ν,k,l,p,x,g,f⟩ := L.U.total i.val (L.U.site i)
  obtain ⟨rfl,rfl⟩ := L.U.sideEq B rich L.rows i f
  exact ⟨γ,L.rows.select B L.U.F.ord (L.U.site i) f⟩

theorem last (l : r a b) (rich : Rich r) : K.U.L = L.U.F.side (L.site l) := by
  obtain ⟨γ,d,ν,k,m,p,x,g,f⟩ := L.U.total a l
  have e := L.U.sideEq B rich L.rows (L.site l) f
  have u := A₀.order.localEq (K.U.lastTest B rich K.rows) (K.agree L (L.U.F.ord.1 _ l))
  have t := A₀.order.unique B u (L.rows.line l f).2.2.1
  exact poset_eq (t.1.trans e.1) (t.2.trans e.2)

include L in
theorem lastSelect (l : r a b) (rich : Rich r) :
    ∃ γ, A₀.Select r a γ K.U.L.base K.U.L.graph := by
  rw [K.last L l rich]
  exact L.selected (L.site l) rich

end History

structure Iteration (C : Witness A) where
  count : countable X
  rule : Recipe
  run : ∀ (a : C.Ground), LTF.G.Ordinal C.mem a → History (groundBase C) rule a

def iteration (e : countable X) : Iteration C :=
  let q := Classical.choice recipe
  { count := e
    rule := q
    run := fun _ o => Classical.choice (show Nonempty (History (groundBase C) q _) from by
      obtain ⟨S,U,h,v⟩ := q.assemble (groundBase C) (infinite C) (ground_rich C e)
        (principle C e q.ready q.jump) o
      exact ⟨S,U,v,h⟩) }

end
end YarnBridge
