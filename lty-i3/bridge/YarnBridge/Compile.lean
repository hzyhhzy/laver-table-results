import YarnBridge.Tip

/-! Transfer v30's first-order templates to Hu's uniformly coded predicates, so the forcing translation can be applied to formulas with internal elementarity. -/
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

open LTF.CHOICE.Syntax
open LTF.HUGE.Standard.Template
namespace Coding
variable {i j k l m n o : Nat}
theorem holds (p : Fm) (f : Nat → Nat) :
    Coded (fun r a => Holds r (fun i => a (f i)) p) := by
  induction p generalizing f with
  | eq i j => exact Coded.eq
  | mem i j => exact Coded.mem
  | neg p ih => exact (ih f).neg
  | imp p q ih jh => exact (ih f).imp (jh f)
  | all i p ih =>
    change Coded (fun r a => ∀ x, Holds r (setAt (fun j => a (f j)) i x) p)
    apply Coded.all
    apply (ih (fun j => if j = i then 0 else f j + 1)).congr
    intro X r a
    have e : (fun j => a (if j = i then 0 else f j + 1)) =
        setAt (fun j => tail a (f j)) i (a 0) := by
      funext j
      by_cases k : j = i <;> simp [k,setAt,tail]
    rw [e]

theorem view {P : Syntax.Predicate} {b : T} {z : Z}
    (h : ∀ {X : Type} (r : X → X → Prop) (a : Nat → X), View r b a z (P r a)) :
    Coded P := by
  obtain ⟨p,t,_⟩ := h (fun _ _ : Unit => False) (fun _ => ())
  exact (holds p id).congr fun r a => (h r a).atForm t

theorem elem : Coded (fun r a => Elem r (a i) (a j) (a k)) := by
  have c : Coded (fun r a => Elem r (a 0) (a 1) (a 2)) := by
    apply view (b:=N 3) (z:=LaverReflection.elementary (N 0) (N 1) (N 2))
    exact fun _ _ => view_Elem ⟨by decide,rfl⟩ ⟨by decide,rfl⟩ ⟨by decide,rfl⟩
  exact c.subst (three i j k)

theorem level : Coded (fun r a => Level r (a i) (a j)) := by
  have c : Coded (fun r a => Level r (a 0) (a 1)) := by
    apply view (b:=N 2) (z:=LaverReflection.level (N 0) (N 1))
    exact fun _ _ => view_Level ⟨by decide,rfl⟩ ⟨by decide,rfl⟩
  exact c.subst (two i j)

theorem limit : Coded (fun r a => Limit r (a i)) := by
  have c : Coded (fun r a => Limit r (a 0)) := by
    apply view (b:=N 1) (z:=LaverReflection.limitZ (N 0))
    exact fun _ _ => view_Limit ⟨by decide,rfl⟩
  exact c.subst (fun _ => i)

theorem maps : Coded (fun r a => Maps r (a i) (a j) (a k)) := by
  have c : Coded (fun r a => Maps r (a 0) (a 1) (a 2)) := by
    apply view (b:=N 3) (z:=LaverReflection.maps (N 0) (N 1) (N 2))
    exact fun _ _ => view_Maps ⟨by decide,rfl⟩ ⟨by decide,rfl⟩ ⟨by decide,rfl⟩
  exact c.subst (three i j k)

theorem atGraph : Coded (fun r a => At r (a i) (a j) (a k)) :=
  Coded.reads (i:=i) (j:=j) (k:=k)

theorem op : Coded (fun r a => OP r (a i) (a j) (a k)) :=
  Coded.op (i:=j) (j:=k) (k:=i)

end Coding

end
end YarnBridge
