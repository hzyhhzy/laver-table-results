import YarnBridge.ChoiceOn

/-! Definable recursion rule for iterating a successor function. A default output makes the rule total even for histories which are not functions. -/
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

namespace Tree
variable {x y z a b c f g p q v w A B D W H : X}
open Collapse
variable {δ i j h : X} {B₀ : Collapse.Sets r}

def Output (r : X → X → Prop) (A g h z : X) :=
  r z A ∧ ∃ i y, At r h i y ∧ (∀ j t, At r h j t → r j i ∨ j = i) ∧ At r g y z

def Unique (r : X → X → Prop) (A g h z : X) :=
  Output r A g h z ∧ ∀ y, Output r A g h y → z = y

def Walk (r : X → X → Prop) (A g x h z : X) :=
  Unique r A g h z ∨ (¬ ∃ y, Unique r A g h y) ∧ x = z

theorem outputForm (A g : X) : Formula r (Output r A g) := by
  intro Γ instScope h z hh hz
  unfold Output
  apply TypedPure.both (.mem hz (.param A))
  apply TypedPure.ex
  apply TypedPure.ex
  apply TypedPure.both (TypedPure.reads (.wk (.wk hh)) (.wk .top) .top)
  apply TypedPure.both _ (TypedPure.reads (.param g) .top (.wk (.wk hz)))
  apply TypedPure.all
  apply TypedPure.all
  exact .imp (TypedPure.reads (.wk (.wk (.wk (.wk hh)))) (.wk .top) .top)
    (.either (.mem (.wk .top) (.wk (.wk (.wk .top)))) (.eq (.wk .top) (.wk (.wk (.wk .top)))))

theorem uniqueForm (A g : X) : Formula r (Unique r A g) := by
  intro Γ instScope h z hh hz
  unfold Unique
  apply TypedPure.both (outputForm A g hh hz)
  apply TypedPure.all
  exact .imp (outputForm A g (.wk hh) .top) (.eq (.wk hz) .top)

theorem walkForm (A g x : X) : Formula r (Walk r A g x) := by
  intro Γ instScope h z hh hz
  unfold Walk
  apply TypedPure.either (uniqueForm A g hh hz)
  apply TypedPure.both _ (.eq (.param x) hz)
  apply TypedPure.neg
  apply TypedPure.ex
  exact uniqueForm A g (.wk hh) .top

theorem walkDet (r : X → X → Prop) (A g x : X) : Determinate (Walk r A g x) := by
  rintro h y z (a|⟨n,rfl⟩) (b|⟨m,rfl⟩)
  · exact a.2 _ b.1
  · exact (m ⟨_,a⟩).elim
  · exact (n ⟨_,b⟩).elim
  exact rfl

theorem path (S : Collapse.Sets r) (o : LTF.G.Ordinal r w) (a : r x A) (g : X) :
    ∃ h, Maps r h w A ∧ Collapse.Follows r (Walk r A g x) h := by
  obtain ⟨h,t,m|⟨_,_,_,no⟩⟩ := S.recursion o (walkForm A g x) (walkDet r A g x) A
  · exact ⟨h,maps.mpr m,t⟩
  by_cases k : ∃ y, Unique r A g h y
  · obtain ⟨y,b⟩ := k
    exact (no _ b.1.1 (.inl b)).elim
  exact (no _ a (.inr ⟨k,rfl⟩)).elim

end Tree

end
end YarnBridge
