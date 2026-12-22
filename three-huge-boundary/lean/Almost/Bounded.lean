import Almost.Total

noncomputable section
open Cardinal Set
open scoped Classical
set_option linter.unusedSectionVars false
namespace ThreeHuge.Almost
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]

open Tree

/-- Ordinary trees at an inaccessible level already belong to a smaller level.
This will remove a would-be request for a sequence of length the height. -/
theorem level_low {s : O} (big : Large s) {a : Tree O} (ha : a ∈ X s) :
    a.level < s := by
  induction a using (op_wf (O:=O)).induction with
  | h a ih =>
    by_cases hn : a = E
    · subst a
      by_contra e
      have eq : s = ⊥ := le_bot_iff.mp (not_lt.mp e)
      have h := big.unct
      rw [eq] at h
      simp [width] at h
    have hg : Good a := ha.2
    have hd := (hg.scope hn).trans_le ha.1
    obtain ⟨r,hr,dr⟩ := big.next hd
    obtain ⟨f,hf,ef⟩ := big.bound (big.init _ hd)
      (fun i : Iio a.dom => a.act i) (fun i => (hg.into hn i.property).trans_le ha.1)
    obtain ⟨b,hb,eb⟩ := big.bound (ordinary_small big hd)
      (fun k : X a.dom => (a.op k).level) (fun k =>
        ih (a.op k) ⟨hn,k,rfl⟩ (Good.op_mem ha (mem_mono k.property hd.le)))
    let z := max r (max f b)
    have hz : z < s := max_lt hr (max_lt hf hb)
    have dz : a.dom < z := dr.trans_le (le_max_left _ _)
    have cz : a.crit < z := (hg.check hn).fits.cd.trans_lt dz
    have v := hg.view z
    have lo : ∀ i, i < a.dom → a.act i < z := fun i hi =>
      (ef ⟨i,hi⟩).trans_le (le_max_of_le_right (le_max_left _ _))
    have de : (cut z a).dom = a.dom := le_antisymm (hg.cut_dom cz)
      (le_of_not_gt fun n => (lt_irrefl _) ((v.dom cz _).mpr ⟨n,lo _ n⟩))
    have face := face_ext de (v.crit cz) (act_eq (hg.trunc z) hg de (v.act cz))
    have eq : cut z a = a := by
      refine Good.ext (hg.trunc z) hg (v.on cz) hn face ?_
      intro k hk
      have kp := hk.1.trans_eq de
      have h' := hg.projection hk.2 z
      have la : (a.op k).level ≤ z :=
        (eb ⟨k,kp,hk.2⟩).le.trans (le_max_of_le_right (le_max_right _ _))
      rw [cut_of_le la,cut_of_le (kp.trans dz.le),op_small kp,op_small hk.1] at h'
      exact h'.symm
    have h := (hg.cut_mem z).1
    rw [eq] at h
    exact h.trans_lt hz

namespace Frame
variable {S : Frame O} {s : O}

/-- The comparison at the last two levels goes in one direction only.
Only realization below s will be assumed on the source side. -/
theorem compare_top (big : Large s) (last : Last s)
    (v : Sound S) (p : ∀ t, t < s → S.Realize t) : Total S (plain O) ⊤ := by
  have small := size_all big last
  have w := plain_sound small
  have real : ∀ t : O, (plain O).Realize t := plain_realize small
  have low := fun t ht => total_both v w p (fun z _ => real z) (t:=t) ht
  have left : Total S (plain O) s :=
    total_step v w (real s) (fun z hz => (low z hz).1) (fun z hz => (low z hz).2)
  have right : Total (plain O) S s := by
    intro a ha
    have hs := level_low big ha
    obtain ⟨b,hb,e⟩ := (low _ hs).2 a ⟨le_rfl,ha.2⟩
    exact ⟨b,v.up hb hs.le,e⟩
  refine total_step v w (real ⊤) ?_ ?_
  · intro z hz
    rcases (last.max _ hz).eq_or_lt with h|h
    · exact h.symm ▸ left
    · exact (low z h).1
  · intro z hz
    rcases (last.max _ hz).eq_or_lt with h|h
    · exact h.symm ▸ right
    · exact (low z h).2

end Frame
end ThreeHuge.Almost
