import F1PA.FromDiagram
/-! Internal histories of an arithmetically definable update in models
of PA. The clock and states are model elements. -/
namespace F1PA.Reading
open LTF.A.Model
open LTF.A.Model.Sequence
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
variable {M : Type} [Ops M]
variable {a b c d e f g h i j k l n m x y z q t u : M}

structure Update (M : Type) [Ops M] where
  start : M
  next : M → M → Prop
  code : Definable₂ next

namespace Update
variable (U : Update M)
def rule (P : M → Prop) (z : M) :=
  z = pair (num 0) U.start ∨
  ∃ i c d, z = pair (S i) d ∧ P (pair i c) ∧ U.next (pair i c) d

def Stage (i c : M) := Prov U.rule (pair i c)

theorem monotone : Monotone U.rule := by
  rintro P Q t z (e|⟨i,c,d,h,u,m⟩)
  · exact .inl e
  exact .inr ⟨_,_,_,h,t _ u,m⟩

theorem defined : Definable₂ U.Stage := by
  unfold Stage Prov Good rule Seen Read
  have d := U.code
  definable

variable [IsPA M]
theorem initial : U.Stage (num 0) U.start := emit U.monotone (.inl rfl)

theorem advance (s : U.Stage i c) (d' : U.next (pair i c) d) : U.Stage (S i) d :=
  emitOne U.monotone s (.inr ⟨i,c,d,rfl,rfl,d'⟩)

theorem last (s : U.Stage i c) :
    i = num 0 ∧ c = U.start ∨ ∃ j d, i = S j ∧ U.Stage j d ∧ U.next (pair j d) c := by
  obtain ⟨B,l,w,good,n,hl,_,hit⟩ := s
  obtain ⟨z,hz,step⟩ := good.2.2 _ hl
  rw [← hit.unique hz] at step
  rcases step with e|⟨j,d,t,e,⟨p,hp,read⟩,u⟩
  · exact .inl (pair_inj e)
  obtain ⟨eq,rfl⟩ := pair_inj e
  right
  let P := fun i => lt i l → ∀ z, Read B w i z → Prov U.rule z
  have df : Definable P := by
    have D : Definable (Prov U.rule) := by
      unfold Prov Good rule Seen Read
      have m := U.code
      definable
    unfold P
    have d := U.code
    have H := LTF.H.digit_def B w
    definable
  suffices P p from ⟨_,_,eq,this (lt_trans hp hl) _ read,u⟩
  apply strong_induction_on p df
  intro x ih xl v vx
  obtain ⟨y,yx,r⟩ := good.2.2 _ xl
  rw [vx.unique yx]
  rcases r with b|⟨k,a,t,e,⟨j,jx,m⟩,r⟩
  · exact emit U.monotone (.inl b)
  exact emitOne U.monotone (ih j jx (lt_trans jx xl) _ m) (.inr ⟨k,a,t,e,rfl,r⟩)

theorem zero (s : U.Stage (num 0) c) : c = U.start := by
  rcases U.last s with e|⟨_,_,h,_⟩
  · exact e.2
  exact (succ_ne_zero _ h.symm).elim

theorem pred (s : U.Stage (S i) c) : ∃ d, U.Stage i d ∧ U.next (pair i d) c := by
  rcases U.last s with e|⟨j,d,h,m⟩
  · exact (succ_ne_zero _ e.1).elim
  exact ⟨_,succ_inj h ▸ m⟩

end Update
end
end F1PA.Reading
