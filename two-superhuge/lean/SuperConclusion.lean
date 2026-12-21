import CertNatural
import CertMembershipSemantics

/-! # The super-2-huge lower bound in the pure language of membership

All lower bounds here are statements about finite tables and literal
Hilbert proofs.  The equivalence with the first-image convention in the
ordinary set universe is recorded separately in theory_in_sets.
-/
set_option autoImplicit false
universe u
namespace Q5Bounds.Membership
open LaverWA0.RawEndpoint Q5 Q5.Lower Q5.Lower.Two.Small

/-- For each cost convention the maximum is achieved, with 0 adjoined
to the set of least witnesses. Every allowed proof has a true witness. -/
def Below (L c : Nat) : Prop :=
  Both L c ∧ ∃ a b, IsGreatest (insert 0 (minima (treeAt L))) a ∧
    IsGreatest (insert 0 (minima (linesAt L))) b ∧ max a b < c

def ThreeBarriers (L : Nat) : Prop :=
  Longer L Cert.closedWord ∧ Longer L Cert.thirteen ∧ Longer L Cert.first

/-- Even the observation in column 64 suffices to obstruct short proofs
of *all three* statements. No assumption is made here about the existence
of either of the larger first occurrences. -/
theorem barriers_of_word (h : ∃ d, word d ≠ 0) {c L : Nat}
    (low : c ≤ wordIndex h) (room : Both L c) : ThreeBarriers L := by
  refine ⟨room.obstruction Cert.word_spec (Cert.bounded _) ?_,
    room.obstruction Cert.thirteen_spec (Cert.bounded _) ?_,
    room.obstruction Cert.first_spec (Cert.bounded _) ?_⟩
  · intro d p
    exact low.trans (le_of_not_gt fun t => p ((wordIndex_spec h).2 _ t))
  · intro d p
    let g : ∃ d, 2^17 ≤ period d 13 := ⟨d,p⟩
    exact low.trans ((wordIndex_lt_13 h g).le.trans
      (le_of_not_gt fun t => p.not_gt ((q13_17_spec g).2 _ t)))
  · intro d p
    let f : ∃ d, 32 ≤ period d 1 := ⟨d,p⟩
    let g := q13_exists_of_q5 f
    exact low.trans (((wordIndex_lt_13 h g).trans (q13_lt_q5 g f)).le.trans
      (le_of_not_gt fun t => p.not_gt ((q5_spec f).2 _ t)))

theorem Both.below {c L : Nat} (h : Both L c) (p : 0 < c) : Below L c :=
  ⟨h,h.maxima p⟩

theorem at_column64 (h : ∃ d, word d ≠ 0) :
    ∃ r c, Begins r ∧ r < c ∧ c < wordIndex h - 1 ∧
      Below r c ∧ ThreeBarriers r ∧
      Below (Hierarchy.fastEpsilon (2^2046)) c ∧
      ThreeBarriers (Hierarchy.fastEpsilon (2^2046)) ∧
      Below (budget r) c ∧ ThreeBarriers (budget r) := by
  obtain ⟨r,c,p,u,v,a,b,_,z⟩ := table_and_hierarchy (wordIndex_spec h).1
  have m : c ≤ wordIndex h := (Nat.lt_of_succ_lt v).le
  have pt := (Nat.zero_le _).trans_lt u
  exact ⟨r,c,p,u,Nat.lt_sub_of_add_lt v,a.below pt,barriers_of_word h m a,
    b.below pt,barriers_of_word h m b,z.below pt,barriers_of_word h m z⟩

/-- Main numerical statement with no hierarchy in either budget and
the same cutoff for trees and for lists of lines. -/
theorem super_two_lower_bound (h : ∃ d, 32 ≤ period d 1) :
    ∃ r i m l n c, Begins r ∧ (word i ≠ 0 ∧ ∀ d < i, word d = 0) ∧
      FirstAt 13 (2^17) m ∧ FirstAt 11 32 l ∧ FirstAt 1 32 n ∧
      r < c ∧ Below r c ∧ ThreeBarriers r ∧ c < i - 1 ∧ i < m ∧ m < l ∧ l < n := by
  let k := q13_exists_of_q5 h
  let w := word_of_13 k
  obtain ⟨r,c,a,b,t,u,v,_⟩ := at_column64 w
  obtain ⟨_,_,fl,_,lt,mt,nt⟩ := first_actions h
  exact ⟨r,wordIndex w,q13_17 k,_,q5 h,c,a,wordIndex_spec w,
    ⟨q13_exact k,(q13_17_spec k).2⟩,fl,⟨q5_exact h,(q5_spec h).2⟩,b,u,v,t,lt,mt,nt⟩

/-- If the standard universe has a proper class of super-2-huge
cardinals, an alleged proof itself supplies the corresponding event. -/
theorem three_in_sets (h : Targets.ManyFirst.{u}) :
    ThreeBarriers (Hierarchy.fastEpsilon (2^2046)) := by
  have general (p : Matrix) (run : StandardReading.TrueInV.{u} p → ∃ d, word d ≠ 0)
      (pick : ∀ L, ThreeBarriers L → Longer L p) :
      Longer (Hierarchy.fastEpsilon (2^2046)) p := by
    have lift (q : Request ZFCsuperTwo p) : Longer (Hierarchy.fastEpsilon (2^2046)) p := by
      obtain ⟨_,_,_,_,_,_,_,_,a,_⟩ := at_column64 (run (Cert.request_true h q))
      exact pick _ a
    constructor
    · intro d
      obtain ⟨q,_⟩ := tree d
      exact (lift q).1 d
    · intro m d
      obtain ⟨q,_⟩ := Shared.to_request (written d)
      exact (lift q).2 m d
  exact ⟨general Cert.closedWord (fun a => StandardReading.word_iff.mp a) (fun _ t => t.1),
    general Cert.thirteen (fun a => word_of_13 (StandardReading.thirteen_iff.mp a)) (fun _ t => t.2.1),
    general Cert.first (fun a => word_of_13 (q13_exists_of_q5 (StandardReading.first_iff.mp a)))
      (fun _ t => t.2.2)⟩

section Printing
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
variable {T : Theory memSig}

private theorem extend_line_pure {xs ys : List Line} {m n a : Nat} {x : Line}
    (prev : Valid T ys n) (before : xs ⊆ ys)
    (step : Step T ys x a) (pay : m = n + (x.cost + a)) :
    ∃ zs, Valid T zs m ∧ xs ⊆ zs ∧ x ∈ zs := by
  subst m
  exact ⟨x :: ys,.add prev step,fun _ h => List.mem_cons_of_mem _ (before h),List.mem_cons_self⟩

theorem print_tree_pure {F : SortContext memSig} {p : OpenFormula memSig F}
    (d : HilbertDerivation T F p) {xs : List Line} {k : Nat} (prev : Valid T xs k) :
    ∃ ys, Valid T ys (k + cost d) ∧ xs ⊆ ys ∧ (⟨F,p⟩ : Line) ∈ ys := by
  induction d generalizing xs k with
  | logical_axiom a => exact extend_line_pure prev (fun _ h => h) (.logic a) rfl
  | theory_axiom a => exact extend_line_pure prev (fun _ h => h) (.theory a) rfl
  | modus_ponens l r il ir =>
    obtain ⟨ys,v,i,a⟩ := il prev
    obtain ⟨zs,w,j,b⟩ := ir v
    refine extend_line_pure w (fun _ h => j (i h)) (.mp (j a) b) ?_
    simp only [Line.cost,cost]
    omega
  | forall_generalization _ ih =>
    obtain ⟨_,v,i,a⟩ := ih prev
    refine extend_line_pure v i (.generalize a) ?_
    simp only [Line.cost,cost]
    omega
  | free_strengthening _ ih =>
    obtain ⟨_,v,i,a⟩ := ih prev
    refine extend_line_pure v i (.strengthen a) ?_
    simp only [Line.cost,cost]
    omega
  | free_substitution r _ ih =>
    obtain ⟨_,v,i,a⟩ := ih prev
    refine extend_line_pure v i (.subst r a) ?_
    simp only [Line.cost,cost]
    omega

theorem print_pure {p : Matrix} (d : Proof p) : Written p (cost d) := by
  obtain ⟨xs,h,_,m⟩ := print_tree_pure d .nil
  rw [Nat.zero_add] at h
  exact ⟨xs,h,m⟩

theorem tree_subset_lines (L : Nat) : minima (treeAt L) ⊆ minima (linesAt L) := by
  rintro n ⟨p,h,⟨d,b⟩,a⟩
  exact ⟨p,h,⟨cost d,b,print_pure d⟩,a⟩

end Printing

open scoped Classical in
/-- The maximum least witness with line sharing. It also bounds proofs
charged as trees at the same budget. Below.guarantee verifies that the
fallback branch is never needed for the budgets in this development. -/
noncomputable def W (L : Nat) : Nat :=
  if h : ∃ b, IsGreatest (insert 0 (minima (linesAt L))) b then h.choose else 0

theorem Below.guarantee {L c : Nat} (h : Below L c) :
    IsGreatest (insert 0 (minima (linesAt L))) (W L) ∧
    (∀ n ∈ minima (treeAt L), n ≤ W L) ∧ W L < c := by
  obtain ⟨_,a,b,_,p,q⟩ := h
  have e : ∃ j, IsGreatest (insert 0 (minima (linesAt L))) j := ⟨b,p⟩
  have w : W L = b := by
    rw [W,dif_pos e]
    exact Nat.le_antisymm (p.2 e.choose_spec.1) (e.choose_spec.2 p.1)
  rw [w]
  exact ⟨p,fun _ z => p.2 (Set.mem_insert_of_mem _ (tree_subset_lines L z)),
    (le_max_right _ _).trans_lt q⟩

/-- The strict numerical comparison, including the earlier column-4
budget and the independent numerical budget. -/
theorem witness_chain (h : ∃ d, 32 ≤ period d 1) :
    let g := q13_exists_of_q5 h
    let w := word_of_13 g
    ∃ r l, Begins r ∧ FirstAt 11 32 l ∧
      max (W r) (W (Hierarchy.fastEpsilon (2^2046))) < wordIndex w - 1 ∧
      wordIndex w - 1 < wordIndex w ∧
      wordIndex w < q13_17 g ∧ q13_17 g < l ∧ l < q5 h := by
  let g := q13_exists_of_q5 h
  let w := word_of_13 g
  obtain ⟨r,c,st,_,b,t,_,z,_⟩ := at_column64 w
  obtain ⟨_,_,fl,_,lt,mt,nt⟩ := first_actions h
  have pos : 0 < wordIndex w := (Nat.zero_le c).trans_lt (b.trans_le (Nat.sub_le ..))
  exact ⟨r,_,st,fl,(max_lt t.guarantee.2.2 z.guarantee.2.2).trans b,
    Nat.sub_lt pos Nat.one_pos,lt,mt,nt⟩

#print axioms print_pure
#print axioms tree_subset_lines
#print axioms Below.guarantee
#print axioms witness_chain

#print axioms theory_in_sets
#print axioms at_column64
#print axioms super_two_lower_bound
#print axioms three_in_sets
/-- Exact sizes in the pure Hilbert cost convention. The additional
166 units are the net increase for the whole axiom sentence, not
a bound on the cost of any proof using that axiom. -/
theorem cardinal_axiom_cost :
    sizeF (sentence Two.single) = 12478 ∧
    sizeF (sentence Two.unbounded) = 12644 ∧
    sizeF (sentence Two.unbounded) = sizeF (sentence Two.single) + 166 := by
  decide +kernel

#print axioms cardinal_axiom_cost

end Q5Bounds.Membership
