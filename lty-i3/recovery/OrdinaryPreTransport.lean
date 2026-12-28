import F1PA.OrdinaryCandidateCompose
import F1PA.OrdinaryRecordCommonFrame
/-!
Recovery for the missing v30 module. An action uses either its tagged
future slot or the untagged present slot. Both are tested by Frame.Pre.
-/
namespace F1PA.Reading.OrdinaryCandidate.Compose
open LTF.A.Model Frame
variable {M : Type} [Ops M] [IsPA M]

def Observed (F : Frame M) (base c i x s u n a w e p v z : M) : Prop :=
  ∃ j y, Action F i x s u n a w j y ∧
    ((Bottom base j ∧ e = num 1) ∨ (¬ Bottom base j ∧ F.Read j c y e p v z))

theorem observed_of_pre (F : Frame M) {base c i x y s u n a w e p v z : M}
    (pre : F.Pre base i c x y) (obs : Observed F base c i x s u n a w e p v z) :
    Observed F base c i y s u n a w e p v z := by
  rcases pre with ⟨_,rfl⟩ | ⟨_,h⟩
  · exact obs
  obtain ⟨j,b,act,read⟩ := obs
  rcases act with ⟨l,img⟩|⟨l,eq,val⟩
  · obtain ⟨k,d,q,r⟩ := h _ e p v z ⟨j,b,img,read⟩
    exact ⟨k,d,.inl ⟨l,q⟩,r⟩
  · obtain ⟨k,d,q,r⟩ := h (num 0) e p v z ⟨j,b,F.image_current.mpr ⟨eq,val⟩,read⟩
    exact ⟨k,d,.inr ⟨l,F.image_current.mp q⟩,r⟩

end F1PA.Reading.OrdinaryCandidate.Compose
