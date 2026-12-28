import YarnBridge.BranchLimit

/-! For an elementary identity, transport sends every assignment to itself. Hence any two satisfaction tables on adjacent ranks agree on the lower assignments. -/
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

theorem fn_sub (Z : PureZF r) (m : Fn r f v)
    (a : ∀ i, r i v → ∃ y, At r f i y ∧ At r g i y) : Sub r f g := by
  intro p hp
  obtain ⟨i,l,x,k⟩ := m.1 p hp
  obtain ⟨y,e,c⟩ := a _ l
  have u := m.unique ((k.entry Z f).mp hp) e
  subst y
  exact (k.entry Z g).mpr c

theorem Ident.coherent (Z : PureZF r) (a : Ident r A B) (m : NatSet r i) {l : X} (t : Lang r i l) :
    Coherent r i l A B := by
  obtain ⟨e,p,k⟩ := a
  obtain ⟨l',d,c,q,s,v,h⟩ := p.2 _ m
  have u := q.unique Z t
  subst l'
  intro x mx a b va vb y my
  obtain ⟨z,n,g,o⟩ := h x mx
  have w (j) (l : r j i) : ∃ f, At r x j f ∧ At r z j f := by
    obtain ⟨f,j',t,u,e⟩ := g j l
    have eq := p.1.1.unique e (k _ (mx.2 _ _ t))
    subst j'
    exact ⟨_,t,u⟩
  have eq := F1PA.Sets.ext Z (a:=x) (b:=z) (fun c =>
    ⟨fn_sub Z mx.1 w c,fn_sub Z n.1 (fun j l => let ⟨f,g,h⟩ := w j l; ⟨f,h,g⟩) c⟩)
  subst z
  exact (Table.same Z t va s _ my x mx).trans ((o _ my).trans (Table.same Z t v vb _ my x n))

end Tree

end
end YarnBridge
