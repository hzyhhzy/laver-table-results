import YarnBridge.Pieces

/-! Collect the height sequence and the sequence of graphs as sets in the ambient model. These sequences make nonstandard induction on the index legitimate. -/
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

open LTF.A.Model (Ops IsPA num S le lt lt_succ_self le_refl)
variable {M : Type} [Ops M] {P : F1PA.Sets.Presentation r w M}
  {u l : X} {n m : M}

namespace Branch
variable (L : Branch P A h)
theorem collect (S₀ : Collapse.Sets r) (P : F1PA.Sets.Presentation r w M)
    {R : X → X → Prop} (dp : Formula r R) {t : M → X}
    (low : ∀ n, r (t n) A) (read : ∀ n a, R (P.bar n) a ↔ t n = a) :
    ∃ k, Maps r k w A ∧ ∀ n, At r k (P.bar n) (t n) := by
  have all (i) (l : r i w) : ∃ x, r x A ∧ R i x := by
    obtain ⟨j,rfl⟩ := P.full i l
    exact ⟨_,low j,(read j _).mpr rfl⟩
  have one (i) (l : r i w) (x y) (_ : r x A) (_ : r y A) (h : R i x) (k : R i y) : x = y := by
    obtain ⟨j,rfl⟩ := P.full i l
    exact ((read j _).mp h).symm.trans ((read j _).mp k)
  obtain ⟨k,b,e⟩ := S₀.collect dp all one
  exact ⟨k,maps.mpr b,fun n => (e _ _).mpr ⟨P.mem _,low _,(read n _).mpr rfl⟩⟩

theorem nodeForm {Γ : Type} [LTF.CHOICE.Scope X Γ] {p a b f : Γ → X}
    (u : SlotVar id p) (v : SlotVar id a) (w : SlotVar id b) (t : SlotVar id f) :
    TypedPure r id (fun e => Node r (p e) (a e) (b e) (f e)) := by
  unfold Node
  apply TypedPure.ex
  exact .both (TypedPure.op (.wk v) .top (.wk u)) (TypedPure.op (.wk w) (.wk t) .top)

theorem heights (S₀ : Collapse.Sets r) (o : Limit r δ) (k : Level r δ A) :
    ∃ d, Maps r d w δ ∧ ∀ n, At r d (P.bar n) (L.part n).a := by
  let R := fun i a => ∃ p b f, At r h i p ∧ Node r p a b f
  have dp : Formula r R := by
    intro Γ instScope i x hi hx
    unfold R
    apply TypedPure.ex
    apply TypedPure.ex
    apply TypedPure.ex
    exact .both (TypedPure.reads (.param h) (.wk (.wk (.wk hi))) (.wk (.wk .top)))
      (nodeForm (.wk (.wk .top)) (.wk (.wk (.wk hx))) (.wk .top) .top)
  apply collect S₀ P dp (L.small o k)
  intro n a
  constructor
  · rintro ⟨_,_,_,s,t⟩
    exact (L.identify s t).1.symm
  rintro rfl
  exact ⟨_,_,_,(L.part n).row,(L.part n).node⟩

theorem graphs (S₀ : Collapse.Sets r) (t : Trans r A) :
    ∃ d, Maps r d w A ∧ ∀ n, At r d (P.bar n) (L.part n).f := by
  let R := fun i f => ∃ p a b, At r h i p ∧ Node r p a b f
  have dp : Formula r R := by
    intro Γ instScope i x hi hx
    unfold R
    apply TypedPure.ex
    apply TypedPure.ex
    apply TypedPure.ex
    exact .both (TypedPure.reads (.param h) (.wk (.wk (.wk hi))) (.wk (.wk .top)))
      (nodeForm (.wk (.wk .top)) (.wk .top) .top (.wk (.wk (.wk hx))))
  apply collect S₀ P dp (fun n => (L.low t n).2.2)
  intro n a
  constructor
  · rintro ⟨_,_,_,s,b⟩
    exact (L.identify s b).2.2.symm
  rintro rfl
  exact ⟨_,_,_,(L.part n).row,(L.part n).node⟩

end Branch

end Tree

end
end YarnBridge
