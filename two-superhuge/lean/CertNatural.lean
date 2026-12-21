import Two.Natural
import CertMembershipResult
import CertEndpoints

/-! # A cost comparison involving only finite Laver tables

The smaller threshold r is the first table in which column 4 in
the row B is nonzero.  The larger threshold i reads column 64 in
the very same row.  The maxima in both proof conventions are below
i - 1, already when the budget is r.  A separate numerical estimate
certifies that removing the hierarchy from the statement does not
forfeit any of the earlier estimates.
-/
set_option autoImplicit false
universe u
namespace Q5Bounds.Membership
open LaverWA0.RawEndpoint Q5 Q5.Lower Q5.Lower.Two.Small

structure Both (L c : Nat) : Prop where
  trees : Covers (treeAt L) c
  lines : Covers (linesAt L) c

theorem Both.mono {L K c : Nat} (a : Both L c) (h : K ≤ L) : Both K c := by
  constructor
  · rintro p b ⟨r,l⟩
    exact a.trees p b ⟨r,l.trans h⟩
  · rintro p b ⟨k,l,r⟩
    exact a.lines p b ⟨k,l.trans h,r⟩

theorem Both.maxima {L c : Nat} (a : Both L c) (p : 0 < c) :
    ∃ b d, IsGreatest (insert 0 (minima (treeAt L))) b ∧
      IsGreatest (insert 0 (minima (linesAt L))) d ∧ max b d < c := by
  obtain ⟨b,t,u⟩ := a.trees.maximum p
  obtain ⟨d,e,v⟩ := a.lines.maximum p
  exact ⟨b,d,t,e,max_lt u v⟩

theorem both_of_bound {L c : Nat} (h : WitnessBound ZFCsuperTwo c (2^L)) : Both L c := by
  constructor
  · rintro p b ⟨r,l⟩
    obtain ⟨q,e⟩ := tree r
    exact h b q (e.le.trans (l.trans Nat.lt_two_pow_self.le))
  · rintro p b ⟨k,l,r⟩
    obtain ⟨q,e⟩ := Shared.to_request (written r)
    exact h b q (e.le.trans (Nat.pow_le_pow_right (by decide) l))

theorem diagonal_bound (r : Nat) : Hierarchy.fastEpsilon types ≤ budget r :=
  (Hierarchy.level_eq types).symm.le.trans
    ((Two.mono_level types (le_max_left types r)).trans (budget_diagonal _))

theorem table_and_hierarchy {d : Nat} (hw : word d ≠ 0) :
    ∃ r c, Begins r ∧ r < c ∧ c + 1 < d ∧
      Both r c ∧ Both (Hierarchy.fastEpsilon types) c ∧
      Both (Hierarchy.fastEpsilon 120) c ∧ Both (budget r) c := by
  obtain ⟨r,c,i,a,b,z⟩ := scales_of_word hw
  have both := both_of_bound z
  exact ⟨r,c,i,a,b,both.mono (budget_table _),both.mono (diagonal_bound _),
    both.mono (epsilon_le_limit.trans (budget_fixed _)),both⟩

/-- Table-only comparison, with no fast-growing hierarchy or tunable
numbers in either proof budget. -/
theorem table_only (hw : ∃ d, word d ≠ 0) :
    ∃ r i c a b, Begins r ∧ (word i ≠ 0 ∧ ∀ d < i, word d = 0) ∧
      Both r c ∧ IsGreatest (insert 0 (minima (treeAt r))) a ∧
      IsGreatest (insert 0 (minima (linesAt r))) b ∧
      r < c ∧ max a b < c ∧ c < i-1 := by
  obtain ⟨r,c,i,h,t,e,_⟩ := table_and_hierarchy (wordIndex_spec hw).1
  obtain ⟨a,b,v,w,z⟩ := e.maxima ((Nat.zero_le _).trans_lt h)
  exact ⟨r,wordIndex hw,c,a,b,i,wordIndex_spec hw,e,v,w,h,z,Nat.lt_sub_of_add_lt t⟩

def Longer (L : Nat) (p : Matrix) : Prop :=
  (∀ d : Proof p, L < cost d) ∧ ∀ k, Written p k → L < k

theorem Both.obstruction {L c : Nat} (a : Both L c) {p : Matrix} {goal : Nat → Prop}
    (s : Cert.Specifies p goal) (b : Bounded p) (early : ∀ d, goal d → c ≤ d) :
    Longer L p := by
  have block : ¬∃ w < c, witnessed p w := by
    rintro ⟨w,t,u⟩
    obtain ⟨d,k,l⟩ := s.sound w u
    exact t.not_ge ((early d l).trans k)
  constructor
  · intro d
    exact lt_of_not_ge fun t => block (a.trees p b ⟨d,t⟩)
  · intro k d
    exact lt_of_not_ge fun t => block (a.lines p b ⟨k,t,d⟩)

theorem Longer.mono {L K : Nat} {p : Matrix} (h : Longer L p) (l : K ≤ L) : Longer K p :=
  ⟨fun r => l.trans_lt (h.1 r),fun k d => l.trans_lt (h.2 k d)⟩

/-- No hierarchy and no primitive-recursive growth convention in the statement. -/
theorem table_barrier (h : ∃ d, 32 ≤ period d 1) :
    ∃ r i m l n, Begins r ∧ (word i ≠ 0 ∧ ∀ d < i, word d = 0) ∧
      FirstAt 13 (2^17) m ∧ FirstAt 11 32 l ∧ FirstAt 1 32 n ∧
      r < i ∧ i < m ∧ m < l ∧ l < n ∧
      Longer r Cert.closedWord ∧ Longer r Cert.thirteen ∧ Longer r Cert.first := by
  let g := q13_exists_of_q5 h
  let w := word_of_13 g
  obtain ⟨r,i,c,a,b,u,v,room,_,_,rc,_,ci⟩ := table_only w
  obtain ⟨_,_,fl,_,lt,mt,nt⟩ := first_actions h
  have e : i = wordIndex w :=
    le_antisymm (le_of_not_gt fun t => (wordIndex_spec w).1 (v.2 _ t))
      (le_of_not_gt fun t => v.1 ((wordIndex_spec w).2 _ t))
  subst i
  have cw : c ≤ wordIndex w := ci.le.trans (Nat.sub_le ..)
  have ct : c ≤ q13_17 g := cw.trans lt.le
  have cf : c ≤ q5 h := ct.trans (mt.trans nt).le
  refine ⟨r,_,_,_,_,u,v,⟨q13_exact g,(q13_17_spec g).2⟩,fl,⟨q5_exact h,(q5_spec h).2⟩,
    rc.trans_le cw,lt,mt,nt,?_,?_,?_⟩
  · exact room.obstruction Cert.word_spec (Cert.bounded _) (fun d p =>
      cw.trans (le_of_not_gt fun t => p (v.2 d t)))
  · exact room.obstruction Cert.thirteen_spec (Cert.bounded _) (fun d p =>
      ct.trans (le_of_not_gt fun t => p.not_gt ((q13_17_spec g).2 d t)))
  · exact room.obstruction Cert.first_spec (Cert.bounded _) (fun d p =>
      cf.trans (le_of_not_gt fun t => p.not_gt ((q5_spec h).2 d t)))

theorem early_persists {r d : Nat} (h : early r ≠ 0) (l : r ≤ d) : early d ≠ 0 := by
  intro a
  exact h ((early_test l).mp (l.trans ((early_test (m:=d) le_rfl).mpr a)))

theorem Both.block_first {c L : Nat} (b : Both L c) (h : ∃ d, 32 ≤ period d 1)
    (hc : c ≤ q5 h) : Longer L Cert.first :=
  b.obstruction Cert.first_spec (Cert.bounded _) (fun d p =>
      hc.trans (le_of_not_gt fun t => p.not_gt ((q5_spec h).2 d t)))

/-- The large numerical estimate is valid also with arbitrary line sharing. -/
theorem high_barrier (h : ∃ d, 32 ≤ period d 1) :
    Longer (Hierarchy.fastEpsilon (2^2046)) Cert.first ∧
    Longer (Hierarchy.fastEpsilon 120) Cert.first := by
  let g := q13_exists_of_q5 h
  let w := word_of_13 g
  obtain ⟨r,c,_,_,ci,_,newer,old,_⟩ := table_and_hierarchy (wordIndex_spec w).1
  have ht := (wordIndex_lt_13 w g).trans (q13_lt_q5 g h)
  have hc : c ≤ q5 h := (Nat.lt_of_succ_lt ci).le.trans ht.le
  exact ⟨newer.block_first h hc,old.block_first h hc⟩

/-- Equivalently, reading the proof's actual cost k gives a nonzero
ordinary table entry one order earlier.  No named large number occurs. -/
theorem proof_to_table (h : ∃ d, 32 ≤ period d 1) :
    (∀ p : Proof Cert.first, early (cost p - 1) ≠ 0) ∧
    ∀ k, Written Cert.first k → early (k - 1) ≠ 0 := by
  obtain ⟨r,_,_,_,_,a,_,_,_,_,_,_,_,_,_,_,b⟩ := table_barrier h
  exact ⟨fun p => early_persists a.1 (Nat.le_pred_of_lt (b.1 p)),
    fun k d => early_persists a.1 (Nat.le_pred_of_lt (b.2 k d))⟩

/-- Assuming only the semantic soundness supplied by a model of the
theory in the set universe, even the event premise is unnecessary. -/
theorem proof_to_table_in_sets (h : Targets.ManyFirst.{u}) :
    (∀ p : Proof Cert.first, early (cost p - 1) ≠ 0) ∧
    ∀ k, Written Cert.first k → early (k - 1) ≠ 0 := by
  constructor
  · intro p
    obtain ⟨q,_⟩ := tree p
    exact (proof_to_table (Cert.request_event h StandardReading.first_iff q)).1 p
  · intro k d
    obtain ⟨q,_⟩ := Shared.to_request (written d)
    exact (proof_to_table (Cert.request_event h StandardReading.first_iff q)).2 k d

#print axioms high_barrier
#print axioms proof_to_table
#print axioms proof_to_table_in_sets

#print axioms table_only
#print axioms table_and_hierarchy
#print axioms table_barrier
end Q5Bounds.Membership