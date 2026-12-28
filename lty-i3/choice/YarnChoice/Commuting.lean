import YarnChoice.Restriction

/-! Initial embeddings between neighboring forcing universes. The square
with the two elementary lifts commutes even for arbitrary names. -/
namespace YarnChoice
open LTF.G LTF.CHOICE LTF.CHOICE.Lift LTF.CHOICE.Collapse.Valuation
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 7500
variable {X : Type} {r : X → X → Prop} {S : Base r}
  {P Q : Poset r} {π : Projection P.order Q.order}
  {G : P.Cond → Prop} {H : Q.Cond → Prop}

structure Inclusion (B : Base r) (C : P.Context G) (E : Q.Context H) where
  fn : C.Universe → E.Universe
  initial : Initial C.mem E.mem fn
  checks : ∀ x, fn (C.check B x) = E.check B x
  names : ∀ x, fn (C.eval x) = E.eval (Collapse.Trim.clean B P.base x)

theorem Literal.includeInto (l : Literal π) (B : Base r) (C : P.Context G) (E : Q.Context H)
    (pr : π.project H = G) : Nonempty (Inclusion B C E) := by
  obtain ⟨U,g⟩ := E.checkedFilter B
  obtain ⟨F,f,cut⟩ := l.filter B E pr (U := U) g
  refine ⟨⟨extend C (E.initial B) (E.base B) f,
    liftInitial C (E.initial B) (E.base B) f,liftCheck C B (E.initial B) (E.base B) f,?_⟩⟩
  intro x
  rw [liftEval,Collapse.Trim.trimEval (E.base B) cut,
    ← Collapse.Trim.cleanUp (E.initial B) B (E.base B)]
  exact selfValue E B g _

namespace Critical
variable {U : System r} {j : X → X} (C : Critical U S j)
  {K : U.Family} (g : U.GenericFamily C.masters K)

def inc (i : Nat) : Inclusion S (g.context i) (g.context (i+1)) :=
  Classical.choice ((C.intervals i).literal.includeInto S _ _ (g.projects i))

theorem square (i : Nat) (A : C.Lift g i) (B : C.Lift g (i+1))
    (x : C.Extensions g i) :
    B.fn ((C.inc g i).fn x) = (C.inc g (i+1)).fn (A.fn x) := by
  obtain ⟨a,rfl⟩ := (g.context i).rep x
  rw [Inclusion.names,B.names,A.names,Inclusion.names,
    clean_map (C.elementary.asTV (C.κ i)) S S,C.base]

end Critical
end
end YarnChoice
