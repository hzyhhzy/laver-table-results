import Two.Endpoint
import Q5Bounds.Q5.Lower.LeastWitness

namespace Q5Bounds.Q5.Lower

private theorem last_ge_three (v d : Nat) : 3 ≤ last v (cutCost d 18 + 11) + 1 := by
  unfold last cutCost
  omega

private theorem billPos {m l : Nat}
    (h : ∀ {n s : Nat}, n ≤ bill l → 2 ≤ s → s < n → Third.DiagramS tables m n s) : 0 < m := by
  have w : 3 ≤ bill l := last_ge_three (capCost l) (capCost l)
  obtain ⟨z,_,_,_,_,_,_,_,_,_,_,g,_⟩ := h w (Nat.le_refl 2) (by decide)
  exact (Nat.zero_le _).trans_lt g.cap

theorem Two.Funded.pos {m : Nat} (h : Two.Funded m) : 0 < m :=
  billPos (l:=symbolLimit) h

/-- The same bound for proofs in the choice-free subtheory. -/
theorem WitnessBound.threeHuge_noChoice {m L : Nat}
    (h : WitnessBound ZFCthreeHuge m L) : WitnessBound ZFthreeHuge m L := by
  have sub : ∀ s, ZFthreeHuge s → ZFCthreeHuge s := by
    intro s a
    rcases a with z | e
    · exact Or.inl (Or.inl z)
    · exact Or.inr e
  intro p hp d hd
  exact h hp (LaverWA0.RawEndpoint.extendProof sub d)
    ((proofSize_extend sub d).le.trans hd)

end Q5Bounds.Q5.Lower
