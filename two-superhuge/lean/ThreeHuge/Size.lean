import ThreeHuge.Cover

noncomputable section
open Cardinal
open scoped Classical
set_option linter.unusedSectionVars false
namespace ThreeHuge.Tree
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]

open Set

/-- The last ordinary position below the saturation value. -/
structure Last (s : O) : Prop where
  lt : s < ⊤
  max : ∀ z, z < ⊤ → z ≤ s

variable {s : O} {a : Tree O}

theorem top_rigid (h : Large s) (ls : Last s) (ha : Good a) (hn : a ≠ E)
    (hd : a.dom = s) : a.crit = a.dom := by
  have hp := (ha.check hn).fits
  refine le_antisymm hp.cd (le_of_not_gt fun hc => ?_)
  obtain ⟨i,hi,he⟩ := hp.crosses a.dom hc le_rfl
  obtain ⟨j,hj,hij⟩ := h.next (hi.trans_eq hd)
  have h' : j < a.dom := hj.trans_eq hd.symm
  have ht := ls.max _ ((hp.into j h').trans_le le_top)
  exact (hp.mono i j hij h').not_ge (ht.trans (hd.ge.trans he))

def region (s b : O) : Set (Tree O) :=
  {a | Good a ∧ Covered (insert s (Iio b)) (prior b) a}

theorem special_covered (h : Large s) (ls : Last s) (ha : Good a) :
    ∃ b, b < s ∧ Covered (insert s (Iio b)) (prior b) a := by
  have botlt : (⊥ : O) < s := by
    by_contra hn
    have hs := h.unct
    rw [width, show s = ⊥ from le_bot_iff.mp (not_lt.mp hn)] at hs
    simp at hs
  induction a using (child_wf (O:=O)).induction with
  | h a ih =>
    by_cases hn : a = E
    · subst a; exact ⟨⊥,botlt,.nil⟩
    have hp := (ha.check hn).fits
    rcases (ls.max _ (hp.dt.trans_le le_top)).eq_or_lt with hd|hd
    · exact ⟨⊥,botlt,.rigid a (Or.inl hd) (top_rigid h ls ha hn hd)⟩
    have small : #(X a.dom) < width s := ordinary_small h hd
    obtain ⟨c,hc,hcd⟩ := h.next hd
    obtain ⟨v,hv,hval⟩ := h.bound (h.init a.dom hd)
      (fun i : Iio a.dom => if a.act i.val < s then a.act i.val else a.dom)
      (by intro i; split <;> assumption)
    choose j hj cov using fun b : X a.dom => ih (a.tab b) ⟨hn,b,rfl⟩
      (ha.tab_mem hn b.property).2
    obtain ⟨w,hw,hwj⟩ := h.bound small j hj
    let k := max c (max v w)
    have hdk : a.dom < k := hcd.trans_le (le_max_left _ _)
    refine ⟨k,max_lt hc (max_lt hv hw),.split a (Or.inr hdk)
      (Or.inr (hp.cd.trans_lt hdk)) ?_ (mem_prior hdk) ?_⟩
    · intro i hi
      refine ⟨Or.inr (hi.trans hdk),?_⟩
      rcases (ls.max _ ((hp.into i hi).trans_le le_top)).eq_or_lt with hi'|hi'
      · exact Or.inl hi'
      have e := hval ⟨i,hi⟩
      change (if a.act i < s then a.act i else a.dom) < v at e
      rw [if_pos hi'] at e
      exact Or.inr (e.trans_le ((le_max_left _ w).trans (le_max_right c _)))
    · intro b hb
      have hjk : j ⟨b,hb⟩ < k := (hwj _).trans_le ((le_max_right v _).trans (le_max_right c _))
      apply (cov ⟨b,hb⟩).mono (Set.insert_subset_insert (Iio_subset_Iio hjk.le))
      exact iUnion_subset fun d => mem_prior (d.property.trans hjk)

theorem size_top (h : Large s) (ls : Last s) : #(X (⊤ : O)) ≤ width s := by
  have cover : X (⊤ : O) ⊆ ⋃ i : Iio s, region s i.val := by
    intro a ha
    obtain ⟨b,hb,hv⟩ := special_covered h ls ha.2
    exact Set.mem_iUnion.mpr ⟨⟨b,hb⟩,ha.2,hv⟩
  refine (mk_le_mk_of_subset cover).trans (h.union_le le_rfl ?_)
  intro i
  have b : #(insert s (Iio i.val) : Set O) < width s :=
    mk_insert_le.trans_lt (add_one_lt_of_lt h.unct.le (h.init i.val i.property))
  exact (covered_small h b (prior_small h i.property) (fun _ ha => ha)).le

theorem size_all (h : Large s) (ls : Last s) (z : O) : #(X z) ≤ #O :=
  (mk_le_mk_of_subset (show X z ⊆ X (⊤ : O) from fun _ ha => mem_mono ha le_top)).trans
    ((size_top h ls).trans (mk_set_le _))

end ThreeHuge.Tree
