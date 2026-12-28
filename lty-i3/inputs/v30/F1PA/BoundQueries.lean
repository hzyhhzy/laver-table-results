import F1PA.AtomTransport
/-! A local request in the sense of (7) for a possible bounded
counterexample. Only the behavior on individual finite trials is
specified. In particular the alternatives need not be realized there
by names for every integer below the bound. -/
namespace F1PA.Reading.Transport
open LTF.A.Model F1PA.Reading.Matrix
open LTF.A.Model.Sequence (Prov tag)
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 6300
variable {M : Type} [Ops M] [IsPA M]
variable {a b c d e f g h i j k l m n p q r s t u v w x y z : M}
variable {D : Diagram M} {A : Agenda M} {T : Trials M} {H : A.Feasible T}

namespace Chart
variable {C : Chart D} (R : C.Arithmetic H)


theorem collect_bits {P : M → Prop} (d : Definable P) (b : ∃ n, ∀ x, P x → lt x n)
    (a : ∀ x, P x → Agenda.chosen H x) :
    Persists H (fun w => ∀ x, P x → T.satisfies w x) := by
  obtain ⟨n,k⟩ := b
  obtain ⟨i,c,j,v⟩ := (A.process T H).common n d (fun x _ => a x)
  exact ⟨_,_,num 0,j,fun _ _ m x t => m _ (v _ (k _ t) t)⟩

structure Challenge (C : Chart D) (H : A.Feasible T) (h p a y : M) (P : Prop) where
  cmd : M
  prem : M → M → Prop
  query : Agenda.Query H cmd prem
  base : M
  prior : ∀ i, bit base i → Agenda.chosen H i
  depth : M
  numeric : ∀ x, (∀ i, prem x i → Agenda.chosen H i) → C.numName x
  witness : ∀ w, T.large w depth → T.meets w base → ∀ x, (∀ i, prem x i → T.satisfies w i) →
    lt (C.val w x) (C.val w y) ∧
      ∀ s, C.Slot w h a s → ¬(Holds p (pair (C.val w x) s) ↔ P)
  bar : ∀ w, T.large w depth → T.meets w base → T.satisfies w cmd →
    ∀ s, C.Slot w h a s → ∀ i, lt i (C.val w y) → (Holds p (pair i s) ↔ P)

def Requests (C : Chart D) (H : A.Feasible T) :=
  ∀ h p f, Prov Tr.rules (tag 1 [S h,p,f]) →
    ∀ a y, C.Named h a → C.numName y → ∀ P : Prop, Nonempty (Challenge C H h p a y P)

namespace Challenge
variable {P : Prop} (J : Challenge C H h p a y P)

theorem ready : Persists H (fun w => T.large w J.depth ∧ T.meets w J.base) := by
  apply (Persists.high _).both
  exact collect_bits (app₂ Packet.bit_def (dt_const _) (dt_var 0))
    ⟨J.base,fun _ => Packet.below⟩ J.prior

include R J in
theorem uniform (ny : C.numName y)
    (every : ∀ x, C.numName x → D.edge x y →
      Persists H (fun w => ∀ s, C.Slot w h a s → (Holds p (pair (C.val w x) s) ↔ P))) :
    Persists H (fun w => ∀ s, C.Slot w h a s → ∀ i, lt i (C.val w y) →
      (Holds p (pair i s) ↔ P)) := by
  have b : Agenda.chosen H J.cmd := by
    apply J.query.iff.mpr
    rintro ⟨x,k⟩
    have nx := J.numeric _ k
    have z := J.ready.both (collect_bits (J.query.arithmetic x) (J.query.bounded x) k)
    have d : D.edge x y := by
      obtain ⟨w,⟨⟨v,t⟩,l⟩,u⟩ := (z.both (R.less x y nx ny)).get
      exact u.mp (J.witness _ v t _ l).1
    obtain ⟨w,⟨⟨v,t⟩,l⟩,u⟩ := (z.both (every x nx d)).get
    obtain ⟨s,e⟩ := C.slot_exists w h a
    exact (J.witness _ v t _ l).2 s e (u _ e)
  apply (J.ready.both (Persists.sat b)).map
  exact fun w z => J.bar _ z.1.1 z.1.2 z.2

end Challenge
end Chart

end
end F1PA.Reading.Transport

