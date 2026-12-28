import YarnChoice.LocalStep

/-! Assemble the generic lifts over a countable presentation of the
ground universe. The ground maps of the separate chunks need agree
only on their coded orders. The resulting lifts are elementary on
arbitrary names and agree with the original map on all check names. -/
namespace YarnChoice.Critical
open LTF.CHOICE LTF.CHOICE.Lift
noncomputable section
set_option maxHeartbeats 2200000
variable {X : Type} {r : X → X → Prop} {S : Base r} {U : System r}
  {j : X → X} (C : Critical U S j) {G : U.Family}

abbrev Extensions (g : U.GenericFamily C.masters G) (i : Nat) :=
  (g.context i).Universe

structure Lift (g : U.GenericFamily C.masters G) (i : Nat) where
  fn : C.Extensions g i → C.Extensions g (i+1)
  names : ∀ x, fn ((g.context i).eval x) = (g.context (i+1)).eval (j x)
  elem : Elementary (g.context i).mem (g.context (i+1)).mem fn
  checks : ∀ x, fn ((g.context i).check S x) = (g.context (i+1)).check S (j x)

theorem lifted (g : U.GenericFamily C.masters G) (i : Nat) :
    Nonempty (C.Lift g i) := by
  have inc (p : (U.P i).Cond) (h : G i p) :
      ∃ q : (U.P (i+1)).Cond, G (i+1) q ∧ j p.val = q.val :=
    ⟨_,g.contains i p h,rfl⟩
  obtain ⟨f,h,t,b⟩ := C.elementary.liftExtension S S (g.context i) (g.context (i+1))
    (C.base i) (C.graph i) inc
  exact ⟨⟨f,h,t,b⟩⟩

theorem simultaneous (a : Nat → X) (inv : ∀ x, ∃ n, a n = x)
    (inh : ∀ i, Nonempty (U.P i).Cond) :
    ∃ G : U.Family, ∃ g : U.GenericFamily C.masters G, Nonempty (∀ i, C.Lift g i) := by
  obtain ⟨G,h⟩ := U.obtain_family a inv S C.masters inh
  exact ⟨G,h,⟨fun i => Classical.choice (C.lifted h i)⟩⟩

theorem on_old (g : U.GenericFamily C.masters G) (i) (F : C.Lift g i)
    {x : X} (h : j x = x) :
    F.fn ((g.context i).check S x) = (g.context (i+1)).check S x :=
  (F.checks x).trans (congrArg _ h)

theorem determined (g : U.GenericFamily C.masters G) (i) (F L : C.Lift g i) :
    F.fn = L.fn := by
  funext x
  obtain ⟨y,rfl⟩ := (g.context i).rep x
  exact (F.names y).trans (L.names y).symm

end
end YarnChoice.Critical
