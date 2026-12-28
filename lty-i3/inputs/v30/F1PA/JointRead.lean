import F1PA.JointStage
/-! The numeric-slot proofs and the matrix can all be moved to
one condition before the arithmetic values are extracted. -/
namespace F1PA.Reading
open LTF.A.Model
open LTF.A.Model.Sequence
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
variable {M : Type} [Ops M]
variable {a b c d e f g h i j k l n m x y z q t u : M}

namespace Diagram
variable [IsPA M] (D : Diagram M) (T : TestCodes M) (P : Process M)

def NumericAt (b i c : M) := ∃ j a, D.same.r (D.entry a j) (D.entry b i) ∧
  P.has c (T.mark (ZCode.isNat j) a)

theorem numeric_def (b : M) : Definable₂ (D.NumericAt T P b) := by
  unfold Definable₂ NumericAt
  apply dp_ex; apply dp_ex
  apply dp_and
  · apply dp_change (D.codes.dp_same (dt_var 0) (dt_var 1) (dt_const b) (dt_var 2))
    intro e
    exact D.rep_eq _ _
  exact T.dp_has P (dt_var 3) (dt_natCode (dt_var 1)) (dt_var 0)

theorem simultaneous (read : ∀ p a, D.test p a ↔ P.Selected (T.mark p a))
    {b n f : M} (h : ∀ i, lt i n → D.Numeric (D.entry b i)) (q : D.test f b) :
    ∃ i c, P.Stage i c ∧ P.has c (T.mark f b) ∧
      ∀ j, lt j n → D.NumericAt T P b j c := by
  have u : ∀ j c d, P.Ext c d → D.NumericAt T P b j c → D.NumericAt T P b j d := by
    rintro j c d e ⟨x,y,m,s⟩
    exact ⟨_,_,m,e _ s⟩
  have t : ∀ j, lt j n → ∃ i c, P.Stage i c ∧ D.NumericAt T P b j c := by
    intro j v
    obtain ⟨x,y,e,m⟩ := h j v
    obtain ⟨i,c,k,g⟩ := (read _ _).mp m
    exact ⟨_,_,k,_,_,e,g⟩
  obtain ⟨i,c,p,m⟩ := P.jointly n (D.numeric_def T P b) u t
  obtain ⟨j,d,r,v⟩ := (read _ _).mp q
  obtain ⟨_,_,k,x,y⟩ := P.joins p r
  exact ⟨_,_,k,y _ v,fun a s => u _ _ _ x (m _ s)⟩

def LocalRead : Prop :=
  ∀ a n p q f, Prov Sequence.Rule (tag 3 [a,n,p,q]) → Prov Tr.rules (tag 1 [n,q,f]) →
    ∀ b c, P.viable c → (∀ i, lt i n → D.NumericAt T P b i c) → P.has c (T.mark f b) →
      ∃ s, Drops s n a ∧ Holds p s

theorem realized (read : ∀ p a, D.test p a ↔ P.Selected (T.mark p a))
    (localRead : D.LocalRead T P) : D.Realizations := by
  intro a n p q f m k b h t
  obtain ⟨i,c,u,v,w⟩ := D.simultaneous T P read h t
  exact localRead a n p q f m k b c (P.viable_at u) w v

end Diagram
end
end F1PA.Reading
