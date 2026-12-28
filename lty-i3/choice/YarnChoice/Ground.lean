import YarnChoice.Enumerated
import LTF.CHOICE.Collection

/-! Meet every ground set of each level by one filter. The carriers are
the actual condition subtypes of the ground presentation, so the result
can be consumed by the forcing semantics without changing its order. -/
namespace YarnChoice
open LTF.CHOICE LTF.CHOICE.Lift
noncomputable section
variable {X : Type} {r : X → X → Prop}

structure System (r : X → X → Prop) where
  P : Nat → Poset r
  proj : ∀ i, Projection (P i).order (P (i+1)).order

namespace System
variable (U : System r)

def stages : Stages := ⟨fun i => (U.P i).Cond,fun i => (U.P i).order,U.proj⟩

abbrev Family := ∀ i, (U.P i).Cond → Prop

structure GenericFamily (M : U.stages.Masters) (G : U.Family) : Prop where
  context : ∀ i, (U.P i).Context (G i)
  projects : ∀ i, (U.proj i).project (G (i+1)) = G i
  contains : ∀ i x, G i x → G (i+1) (M.move i x)

variable (a : Nat → X) (inv : ∀ x, ∃ n, a n = x) (S : Base r)

open Classical in
def list (d : ∀ i, (U.P i).Cond) (i n : Nat) : (U.P i).Cond :=
  if h : r (a n) (U.P i).base then ⟨a n,h⟩ else d i

include inv in
theorem onto (d : ∀ i, (U.P i).Cond) (i : Nat) (p : (U.P i).Cond) :
    ∃ n, U.list a d i n = p := by
  obtain ⟨n,e⟩ := inv p.val
  have h : r (a n) (U.P i).base := e.symm ▸ p.property
  exact ⟨n,by rw [list,dite_eq_left h]; exact Subtype.ext e⟩

include inv S in
theorem generic (M : U.stages.Masters) (inh : ∀ i, Nonempty (U.P i).Cond)
    (start : M.valid.Node) :
    ∃ g, g start ∧ U.GenericFamily M (fun i => M.At g i) := by
  let d := fun i => Classical.choice (inh i)
  let D := fun i n (p : (U.P i).Cond) => r p.val (a n)
  obtain ⟨g,hit,t,project,image⟩ := M.simultaneous (U.list a d) D (U.onto a inv d) start
  refine ⟨g,hit,fun i => ⟨S.rows,S.sep,⟨(t i).toFilter,?_⟩⟩,project,image⟩
  intro b p h dense
  obtain ⟨n,rfl⟩ := inv b
  exact (t i).meetBelow n p h dense

include inv S in
theorem obtain_family (M : U.stages.Masters) (inh : ∀ i, Nonempty (U.P i).Cond) :
    ∃ G, U.GenericFamily M G := by
  obtain ⟨p⟩ := inh 0
  obtain ⟨g,_,u⟩ := U.generic a inv S M inh (M.root p)
  exact ⟨_,u⟩

end System
end
end YarnChoice
