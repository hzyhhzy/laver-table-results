import YarnBridge.CoherentIdentity

/-! Membership in the union graph has an internal formula. Nestedness for arbitrary internal indices follows by internal induction from one-step extension. -/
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
open LTF.A.Model (le_antisymm zero_le lt_succ)
def Union (g : X) := ∀ z, r z g ↔ ∃ n, r z (L.part n).f

theorem union (B : Base r) (t : Trans r A) : ∃ g, L.Union g := by
  obtain ⟨d,k,h⟩ := L.graphs B.toSets t
  let F := fun z => ∃ i f, At r d i f ∧ r z f
  have pureF : TypedPure r id F := by
    unfold F
    apply TypedPure.ex
    apply TypedPure.ex
    exact .both (TypedPure.reads (.param d) (.wk .top) .top) (.mem (.wk (.wk .root)) .top)
  obtain ⟨g,u⟩ := B.sep F pureF A
  refine ⟨g,fun z => (u _).trans ?_⟩
  constructor
  · rintro ⟨_,i,f,a,b⟩
    obtain ⟨n,rfl⟩ := P.full _ (k.1.dom a)
    have e := k.1.unique a (h n)
    subst f
    exact ⟨n,b⟩
  rintro ⟨n,m⟩
  exact ⟨t _ (L.low t n).2.2 _ m,_,_,h n,m⟩

theorem nested [IsPA M] (B : Base r) (t : Trans r A) (l : le n m) :
    Sub r (L.part n).f (L.part m).f := by
  obtain ⟨d,k,h⟩ := L.graphs B.toSets t
  let R := fun j => le n j → ∀ a, At r d (P.bar j) a → Sub r (L.part n).f a
  have dp : Local r (Root P.bar) R := by
    unfold R
    apply Local.imp (Local.leM P (.const _) (Var.root _))
    apply Local.all
    exact (Local.at_ (.const _) (Var.root P.bar).wk (Var.top _)).imp
      (Local.sub (.const _) (Var.top _))
  suffices R m from this l _ (h m)
  apply P.induct dp
  · intro e a b
    have eq := le_antisymm e (zero_le _)
    subst n
    rw [k.1.unique b (h _)]
    exact fun _ z => z
  intro i ih e a b
  rw [k.1.unique b (h _)]
  rcases e with e|rfl
  · exact fun z u => (L.follows i).2 _ (ih (lt_succ.mp e) _ (h _) z u)
  exact fun _ z => z

variable {L}
theorem Union.read (v : L.Union g) : At r g x y ↔ ∃ i, At r (L.part i).f x y := by
  constructor
  · rintro ⟨p,t,o⟩
    obtain ⟨n,l⟩ := (v p).mp t
    exact ⟨n,p,l,o⟩
  rintro ⟨n,p,t,o⟩
  exact ⟨p,(v p).mpr ⟨n,t⟩,o⟩

theorem send [IsPA M] (B : Base r) (t : Trans r A) (l : le n m)
    (e : At r (L.part n).f x y) : At r (L.part m).f x y := by
  obtain ⟨p,m,o⟩ := e
  exact ⟨_,L.nested B t l _ m,o⟩

end Branch

end Tree

end
end YarnBridge
