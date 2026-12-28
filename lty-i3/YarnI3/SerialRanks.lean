import YarnI3.SegmentWitness

/-! A definable family of possible ordinal ranks is enough. Seriality must hold at every internal natural number. -/
namespace YarnI3
open F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.B LTF.B.Fm
open LaverReflection (N T Z)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 9800
variable {X Y U : Type} {r : X → X → Prop} {s : Y → Y → Prop} {t : U → U → Prop}

namespace FiniteLift
open scoped F1PA.Sets.World
open LTF.A.Model (num S le lt add lt_succ_self le_refl)
open ArrayRows.Model
variable {A : World X}
attribute [local instance] World.pa
attribute [local instance] World.pa

namespace Witness
variable (C : Witness A)

def DefFamily (P : A.NatIn → X → Prop) :=
  ∀ {I : Type} {Γ : Scope I X} {i : I → A.NatIn} {x : I → X},
    Var Γ (fun a => (i a).val) → Var Γ x → Local A.rel Γ (fun a => P (i a) (x a))

theorem relation {P : A.NatIn → X → Prop} (defi : DefFamily (A := A) P)
    (bound : ∀ i x, P i x → A.rel x (C.κ (S i))) :
    ∃ d, ∀ i : A.NatIn, ∀ x, At A.rel d i.val x ↔ P i x := by
  obtain ⟨e,space⟩ := pair_space A.U C.l
  have formula : Local A.rel (Root id)
      (fun a => ∃ i : A.NatIn, ∃ x, OP A.rel a i.val x ∧ P i x) := by
    apply Local.existsM A.presentation
    apply Local.ex
    apply Local.both (Local.op (Var.root id).wk.wk (Var.top A.presentation.bar).wk (Var.top _))
    exact defi (Var.top A.presentation.bar).wk (Var.top _)
  obtain ⟨d,h⟩ := formula.set A.U e
  refine ⟨d,fun i x => ?_⟩
  constructor
  · rintro ⟨a,ha,op⟩
    obtain ⟨_,j,y,p,v⟩ := (h a).mp ha
    obtain ⟨eq,rfl⟩ := op.inj p
    exact (Subtype.ext eq : i = j).symm ▸ v
  · intro hx
    have tr := C.data.2.1.1.1
    obtain ⟨a,p⟩ := ordered A.U i.val x
    have m := space a _ _ (tr A.w C.data.2.2.1 i.val i.property)
      (tr _ (C.high (S i)) x (bound _ _ hx)) p
    exact ⟨a,(h _).mpr ⟨m,i,x,p,hx⟩,p⟩

theorem no_family (P : A.NatIn → X → Prop) (defi : DefFamily (A := A) P)
    (start : ∃ x, P (num 0) x) (bound : ∀ i x, P i x → A.rel x (C.κ (S i)))
    (step : ∀ i x, P i x → ∃ y z, P (S i) y ∧ At A.rel (C.power i) x z ∧ A.rel y z) :
    False := by
  obtain ⟨d,h⟩ := C.relation defi bound
  obtain ⟨x,u⟩ := start
  refine C.stop ⟨d,⟨_,x,A.presentation.zero,(h _ _).mpr u⟩,?_⟩
  intro t ht a ha
  let i : A.NatIn := ⟨t,ht⟩
  have v := (h i a).mp ha
  obtain ⟨y,z,hy,f,e⟩ := step i a v
  have tr := C.data.2.2.2.1.transitive C.data.2.1.1.1
  have b := bound i a v
  have o := A.presentation.carry_ordinal tr tr (C.elem i) f ((C.lim (S i)).1.lower b)
  exact ⟨_,y,_,_,z,A.presentation.next i,C.term i,C.bound i,b,f,o.1,(h _ _).mpr hy,e⟩

end Witness

end FiniteLift

end
end YarnI3
