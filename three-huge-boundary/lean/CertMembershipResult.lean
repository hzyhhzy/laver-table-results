import CertMembershipLines
import CertResults
import CertMaxima

/-!
# Lower bounds for the literal pure-membership Hilbert calculus

The maximum here uses derivations in a signature with no function
symbols. Both classes of proofs are quantified over independently.
-/
set_option autoImplicit false
universe u
namespace Q5Bounds.Membership
open LaverWA0.RawEndpoint Q5 Q5.Lower
open private Q5Bounds.Shared.attained from CertMaxima

def treeAt (L : Nat) (p : Matrix) : Prop := ∃ d : Proof p, cost d ≤ L
def linesAt (L : Nat) (p : Matrix) : Prop := ∃ k ≤ L, Written p k

def minima (allowed : Matrix → Prop) : Set Nat :=
  {n | ∃ p : Matrix, Bounded p ∧ allowed p ∧ IsLeast {m | witnessed p m} n}

def Covers (allowed : Matrix → Prop) (m : Nat) : Prop :=
  ∀ p, Bounded p → allowed p → ∃ n < m, witnessed p n

theorem covers {m : Nat} (h : WitnessBound ZFCthreeHuge m symbolLimit) :
    Covers (treeAt (Hierarchy.fastEpsilon 120)) m ∧
    Covers (linesAt (Hierarchy.fastEpsilon 119)) m := by
  constructor
  · rintro p b ⟨d,l⟩
    obtain ⟨r,c⟩ := tree d
    exact h b r (c.le.trans (l.trans epsilon_le_limit))
  · rintro p b ⟨k,l,d⟩
    exact Shared.shared_witness h b (written d) l

theorem Covers.maximum {m : Nat} {a : Matrix → Prop} (h : Covers a m) (hm : 0 < m) :
    ∃ b, IsGreatest (insert 0 (minima a)) b ∧ b < m := by
  classical
  have up : m-1 ∈ upperBounds (minima a) := by
    rintro n ⟨p,v,d,l⟩
    obtain ⟨k,lt,t⟩ := h p v d
    exact Nat.le_pred_of_lt ((l.2 t).trans_lt lt)
  have ex : ∃ b, b ∈ upperBounds (minima a) := ⟨_,up⟩
  exact ⟨_,Q5Bounds.Shared.attained (Nat.find_spec ex) (fun _ => Nat.find_min' ex),
    (Nat.find_min' ex up).trans_lt (Nat.sub_lt hm Nat.one_pos)⟩

/-- One nonzero evaluation bounds every eligible proof, including
line proofs. The default zero ensures the maxima exist even for an empty set. -/
theorem from_word (ex : Cert.Extraction) {d : Nat} (hw : word d ≠ 0) :
    ∃ a b,
      Covers (treeAt (Hierarchy.fastEpsilon 120)) d ∧
      Covers (linesAt (Hierarchy.fastEpsilon 119)) d ∧
      IsGreatest (insert 0 (minima (treeAt (Hierarchy.fastEpsilon 120)))) a ∧
      IsGreatest (insert 0 (minima (linesAt (Hierarchy.fastEpsilon 119)))) b ∧
      a < d ∧ b < d := by
  have z : WitnessBound ZFCthreeHuge d symbolLimit := Cert.entry_threehuge ex hw
  have pos : 0 < d := Nat.lt_of_lt_of_le (by decide : 0 < 9) (nine_le_word hw)
  obtain ⟨tr,wr⟩ := covers z
  obtain ⟨a,u,l⟩ := tr.maximum pos
  obtain ⟨b,v,r⟩ := wr.maximum pos
  exact ⟨a,b,tr,wr,u,v,l,r⟩

/-- Explicit costs for the function-free language, independent of how
the symbols of the auxiliary signature are interpreted. -/
def Long (p : Matrix) : Prop :=
  sizeF (statement p) < 2^64 ∧
  (∀ r : Proof p, Hierarchy.fastEpsilon 120 < cost r) ∧
  (∀ k, Written p k → Two.tower 10 1 < Hierarchy.fastEpsilon 119 ∧ Hierarchy.fastEpsilon 119 < k)

private theorem transfer {p : Matrix} (l : Cert.cost p < 2^64) (h : Cert.NoShort p) : Long p := by
  refine ⟨?_,?_,?_⟩
  · rw [←sameF,statement_lift]
    exact l
  · intro r
    obtain ⟨d,e⟩ := tree r
    exact (h.1 d).trans_eq e
  · intro k r
    exact ⟨Shared.shared_budget_large,(h.2 k (written r)).2.1⟩

theorem protect {p : Matrix} {e : Nat → Prop} (o : Cert.Obstruction p e) : Long p :=
  transfer o.statementSize ⟨fun d => (o.fast d).2.2,fun _ d => Shared.fast_length o d⟩

theorem seventeen (ex : Cert.Extraction) {m : Nat}
    (lt : Third.cut tables m < FiniteTable.act tables m 1 16)
    (ok : FiniteTable.act tables m 1 16 < m) : Long Cert.seventeen :=
  protect (Cert.explicit_seventeen ex lt ok)

theorem closed_word (ex : Cert.Extraction) (h : ∃ d, word d ≠ 0) : Long Cert.closedWord :=
  protect (Cert.explicit_word ex h)

theorem no_short_proofs (ex : Cert.Extraction) (h : ThreeHuge.H3.{u}) : Long Cert.closedWord :=
  transfer Cert.word_cost (Cert.no_short_proofs ex h)

#print axioms from_word
#print axioms seventeen
#print axioms closed_word
#print axioms no_short_proofs
end Q5Bounds.Membership
