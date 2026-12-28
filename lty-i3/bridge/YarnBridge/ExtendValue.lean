import YarnBridge.ForcedValue

/-! One-step extension of every witnessing condition and strict decrease of its ordinal in the shifted coordinates. -/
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

open Extension
open LTF.A.Model (zero_lt_succ)
variable {I} {i : A.NatIn} {G : (I.Q i).Cond → Prop} {H : (I.Q (S i)).Cond → Prop}
  {J : (I.Q i).Context G} {E : (I.Q (S i)).Context H}

variable (I) {x : C.Ground}

theorem further (p : (I.Q (S i)).Cond) (g : I.Good i p) :
    ∃ (q : (I.Q (S (S i))).Cond) (T : (I.Q (S (S i))).Cond → Prop)
      (_D : (I.Q (S (S i))).Context T),
      I.Good (S i) q ∧ T q ∧ (I.next (S i)).project T p := by
  obtain ⟨q,e,h⟩ := I.advance g
  obtain ⟨T,D,m,_⟩ := count_through (ground_count C I.count) (groundBase C) (I.Q _) q
  exact ⟨q,T,D,h,m,q,m,by rw [e]; exact (I.Q _).order.refl _⟩

variable {I}

theorem Start.next (a : I.Start x) (b : C.mem x (C.height (S (num 0)))) :
    ∃ y, C.mem y (C.height (S (S (num 0)))) ∧ C.mem y (C.act (num 0) x) ∧
      I.Gate (num 0) 1 y := by
  obtain ⟨p,h⟩ := a
  obtain ⟨q,_,l⟩ := I.literal (lt_succ_self (num 0)) p
  obtain ⟨T,D,m,_⟩ := count_through (ground_count C I.count) (groundBase C) (I.Q _) q
  have z := (reserve_iff (I.prior (num 0) D) 2 x).mpr
    ⟨p,⟨q,m,(l _).mp ((I.Q _).order.refl _)⟩,h⟩
  obtain ⟨y,d,r,t⟩ := (I.fromPrior _ D).spend b z
  exact ⟨y,d,r,gate t (I.zero q) m⟩

theorem Gate.next {n : Nat} (a : I.Gate i (n+1) x) (b : C.mem x (C.height (S (S i)))) :
    ∃ y, C.mem y (C.height (S (S (S i)))) ∧ C.mem y (C.act (S i) x) ∧ I.Gate (S i) n y := by
  obtain ⟨p,g,v⟩ := a
  obtain ⟨q,T,D,h,m,w⟩ := I.further p g
  have z := (reserve_iff (I.prior (S i) D) (n+1) x).mpr ⟨p,w,v⟩
  obtain ⟨y,d,r,t⟩ := (I.fromPrior _ D).spend b z
  exact ⟨y,d,r,gate t h m⟩

theorem Gate.enter (a : I.Gate i 0 x) :
    ∃ y, C.mem y (C.height (S (S (S i)))) ∧ C.mem y (C.act (S i) x) ∧ I.Active i y := by
  obtain ⟨p,g,v⟩ := a
  obtain ⟨q,T,D,h,m,w⟩ := I.further p g
  have z := (reserve_iff (I.prior (S i) D) 0 x).mpr ⟨p,w,v⟩
  obtain ⟨y,d,r,t⟩ := (I.fromPrior _ D).enter z h m
  exact ⟨y,d,r,active t h m⟩

theorem Active.next (a : I.Active i x) (e : lt (num 0) i) :
    ∃ y, C.mem y (C.height (S (S (S (S i))))) ∧ C.mem y (C.act (S (S i)) x) ∧
      I.Active (S i) y := by
  obtain ⟨p,n,g,u,v⟩ := a
  obtain ⟨q,T,D,h,m,w⟩ := I.further p g
  have z := value_of_active (I.prior _ D) g w u v
  obtain ⟨y,d,r,t⟩ := (I.fromPrior _ D).fall e z h m
  exact ⟨y,d,r,active t h m⟩

end Iteration

end
end YarnBridge
