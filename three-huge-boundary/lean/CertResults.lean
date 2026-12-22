import CertSound
import ThirdWord

/-! Short proof bounds for the closed word and the seventeenth crossing. -/
set_option autoImplicit false
namespace Q5Bounds.Cert
open LaverWA0.RawEndpoint Q5 Q5.Lower
universe u

def Extraction : Prop :=
  ∀ {d}, Two.Funded d → WitnessBound ZFCthreeHuge d symbolLimit

theorem entry_threehuge (ex : Extraction) {d : Nat} (hw : word d ≠ 0) :
    WitnessBound ZFCthreeHuge d symbolLimit :=
  ex (word_funding hw)

theorem explicit_word (ex : Extraction) (h : ∃ d, word d ≠ 0) :
    Obstruction closedWord (fun d => word d ≠ 0) :=
  protectWord h (entry_threehuge ex (wordIndex_spec h).1)

/-- Assuming only H3 in the metatheory, any proof would itself give
the needed finite word, hence a witness below its own first occurrence. -/
theorem no_short_proofs (ex : Extraction) (h : ThreeHuge.H3.{u}) : NoShort closedWord :=
  sound_barrier h StandardReading.word_iff (fun hw => explicit_word ex hw)

/-- This stronger finite comparison is used only for the first-row corollary. -/
theorem explicit_seventeen (ex : Extraction) {m : Nat}
    (lt : Third.cut tables m < FiniteTable.act tables m 1 16)
    (ok : FiniteTable.act tables m 1 16 < m) :
    Obstruction seventeen (fun d => 2^17 ≤ period d 1) := by
  obtain ⟨c,w,d,⟨e,first⟩,l⟩ := comparison_to_word lt ok
  exact protect (entry_threehuge ex w) seventeen_spec (bounded _) seventeen_cost ⟨d,e⟩
    (fun k hit => l.le.trans (le_of_not_gt (fun z => hit.not_gt (first k z))))

#print axioms explicit_word
#print axioms no_short_proofs
#print axioms explicit_seventeen
end Q5Bounds.Cert
