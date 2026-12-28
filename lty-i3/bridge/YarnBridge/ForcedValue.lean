import YarnBridge.ForcedReserve

/-! Read the value of the specific vertex through a ground condition. After strengthening, the condition witnesses alignment and the rank claim simultaneously. -/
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
variable {I} {j : A.NatIn}
  {H : (I.Q (S (S j))).Cond → Prop} {E : (I.Q (S (S j))).Context H}

open Coding

def nodeArgs (I : Iteration C) (j : A.NatIn) (x n : C.Ground) :=
  let P := I.Q (S (S j))
  let bar := P.checkName (groundBase C)
  seven (bar (omega C)) (bar (C.height (S (S j)))) (bar (C.height (S (S (S j)))))
    (bar x) (bar (C.height j)) (bar (C.height (S j))) n

def ValueAt (I : Iteration C) (j : A.NatIn) (x n : C.Ground) (p : (I.Q (S (S j))).Cond) :=
  atName (forced branchCode) (I.Q (S (S j))) (I.nodeArgs j x n) p.val

def Active (I : Iteration C) (j : A.NatIn) (x : C.Ground) :=
  ∃ p n, I.Good (S j) p ∧ CleanPairs C (I.Q (S j)).base n ∧ I.ValueAt j x n p

theorem node_iff (E : (I.Q (S (S j))).Context H) (x n : C.Ground) :
    (∃ f p, Scored C E (S (S j)) f ∧
      Found E.mem (Extension.d C E j) (Extension.d C E (S j)) (E.eval n) p ∧
      At E.mem f p (E.check (groundBase C) x)) ↔
    ∃ p, H p ∧ I.ValueAt j x n p := by
  apply Iff.trans _ ((forcing branchCode).truth E (I.nodeArgs j x n))
  change _ ↔ ∃ W f p, Level E.mem (Extension.d C E (S (S j))) W ∧
    Tree.Score E.mem (E.check (groundBase C) (omega C)) W (Extension.d C E (S (S (S j)))) f ∧
    Found E.mem (Extension.d C E j) (Extension.d C E (S j)) (E.eval n) p ∧
    At E.mem f p (E.check (groundBase C) x)
  constructor
  · rintro ⟨f,p,s,a⟩
    exact ⟨_,f,p,rank C E _,s,a⟩
  rintro ⟨W,f,p,u,s,a⟩
  have e := u.unique (extensionPA C E).U (lim C E _).1.1 (rank C E _)
  subst W
  exact ⟨f,p,s,a⟩

theorem active {x} (v : I.Value j E x) {p} (g : I.Good (S j) p) (m : H p) :
    I.Active j x := by
  obtain ⟨f,y,s,b,a⟩ := v
  obtain ⟨n,h,t⟩ := b.found
  obtain ⟨q,u,d⟩ := (node_iff E x n).mp ⟨f,y,s,t,a⟩
  obtain ⟨z,_,l,k⟩ := E.gen.directed m u
  exact ⟨z,n,I.stronger g l,h,(forcing branchCode).mono (I.Q _) E.rows E.sep _ k d⟩

theorem value_of_active (E : (I.Q (S (S j))).Context H)
    {x n p} (g : I.Good (S j) p) (m : H p)
    (h : CleanPairs C (I.Q (S j)).base n) (t : I.ValueAt j x n p) : I.Value j E x := by
  obtain ⟨f,y,s,a,b⟩ := (node_iff E x n).mpr ⟨p,m,t⟩
  exact ⟨f,y,s,tip_of_found g m h a,b⟩

end Iteration

end
end YarnBridge
