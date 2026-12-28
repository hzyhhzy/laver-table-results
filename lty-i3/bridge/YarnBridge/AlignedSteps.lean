import YarnBridge.Cuts

/-! Master conditions advance and project at every internal stage. These are pointwise assertions, without induction over an external enumeration of the critical sequence. -/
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

namespace Iteration
variable {C} (I : Iteration C)

abbrev next (i : A.NatIn) := I.cut (lt_succ_self i)

def Good (i : A.NatIn) (p : (I.Q (S i)).Cond) := Aligned (I.next i) (I.image i) p

theorem zero (p : (I.Q (S (num 0))).Cond) : I.Good (num 0) p := by
  let i := (num 0 : A.NatIn)
  obtain ⟨π,σ,T⟩ := I.triple (lt_succ_self i) (lt_succ_self (S i))
  apply Prefix.agree (groundBase C) (Prefix.triple T).1 (I.trim (lt_succ_self _))
  exact T.start (fun x => C.act_fixed (I.low _ x)) p

theorem stronger {i : A.NatIn} {p q : (I.Q (S i)).Cond} (h : I.Good i p)
    (l : (I.Q _).order.le q p) : I.Good i q :=
  fun t x u => h t x ((I.Q _).order.trans u l)

theorem advance {i : A.NatIn} {p : (I.Q (S i)).Cond} (h : I.Good i p) :
    ∃ q, (I.next (S i)).down q = p ∧ I.Good (S i) q := by
  obtain ⟨π,σ,T⟩ := I.triple (lt_succ_self i) (lt_succ_self (S i))
  obtain ⟨u,v⟩ := Prefix.triple T
  have d := Prefix.agree (groundBase C) (I.trim _) u h
  obtain ⟨q,e,g⟩ := T.advance (I.liftAct (zero_le (S i))) (I.restricts (zero_le _))
    (C.act_height (zero_le i)) (fun _ => rfl) p d
  exact ⟨q,(Prefix.one (groundBase C) (I.trim _) v q).trans e,
    Prefix.agree (groundBase C) v (I.trim _) g⟩

theorem back {i : A.NatIn} {p : (I.Q (S (S i))).Cond} (h : I.Good (S i) p) :
    I.Good i ((I.next (S i)).down p) := by
  let σ := I.next (S i)
  intro t x a b w l
  have f := (I.Q _).order.trans l a
  let u := σ.splice p w
  have e : σ.down u = w := σ.cut f
  obtain ⟨y,ey,d⟩ := I.literal (lt_succ_self i) x
  have m : (I.Q _).order.le (σ.down u) y := by
    rw [e]
    exact (d w).mpr ((I.Q _).order.trans ((I.next _).mono l) b)
  obtain ⟨v,k,g⟩ := h u y (σ.strengthen f) m u ((I.Q _).order.refl _)
  obtain ⟨z,ez,o⟩ := I.literal (lt_succ_self (S i)) (I.image i x)
  have eq : z = I.image (S i) y := Subtype.ext (ez.trans (congrArg (C.act (num 0)) ey.symm))
  subst z
  exact ⟨σ.down v,by rw [← e]; exact σ.mono k,(o v).mp g⟩

theorem extend {i : A.NatIn} {p : (I.Q (S i)).Cond} (h : I.Good i p)
    {H : (I.Q (S i)).Cond → Prop} (J : (I.Q (S i)).Context H) (m : H p) :
    ∀ x, (I.next i).project H x → H (I.image i x) :=
  fun _ q => Aligned.includes h (groundSaturated J.gen J.sep) m q

end Iteration

end
end YarnBridge
