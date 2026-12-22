import ThreeHuge.Conclusion

noncomputable section
open Cardinal Set
open scoped Classical
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ThreeHuge.Tree
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]
variable {a b : Tree O} {x z t : O}

/-- A least upper bound, including the case of an attained maximum. -/
structure SupAt (a : Tree O) (x z : O) : Prop where
  bound : ∀ i, i < x → a.act i ≤ z
  cofinal : ∀ w, w < z → ∃ i, i < x ∧ w < a.act i

/-- Full values up to the live inputs are the only data needed. -/
def Preserves (a b : Tree O) : Prop :=
  ∀ i, i < a.dom → ∀ y, y < a.dom → SupAt b i y →
    SupAt (a.op b) (a.act i) (a.act y)

theorem Good.live_iff (ha : Good a) (i : O) : a.act i < ⊤ ↔ i < a.dom := by
  refine ⟨fun l => lt_of_not_ge fun g => l.ne (ha.stop g),fun h => ?_⟩
  by_cases e : a = E
  · subst a; exact h
  exact (ha.into e h).trans_le le_top

theorem Good.fix_below (ha : Good a) (h : x < a.crit) : a.act x = x := by
  by_cases e : a = E
  · subst a; rfl
  exact (ha.check e).fits.fixed x h

theorem Good.eval_cut (ha : Good a) (hi : x < t)
    (low : a.act x < t ∨ (cut t a).act x < t) : (cut t a).act x = a.act x := by
  by_cases hc : a.crit < t
  · apply (ha.view t).act hc x
    rcases low with l|l
    · exact ((ha.view t).dom hc x).mpr ⟨(ha.live_iff x).mp (l.trans_le le_top),l⟩
    · exact ((ha.trunc t).live_iff x).mp (l.trans_le le_top)
  · rw [ha.cut_eq.mpr (not_lt.mp hc),unit_act,ha.fix_below (hi.trans_le (not_lt.mp hc))]

theorem SupAt.restrict (v : SupAt a x z) (ha : Good a) (hx : x ≤ t) (hz : z < t) :
    SupAt (cut t a) x z := by
  have eq (i) (hi : i < x) := ha.eval_cut (hi.trans_le hx) (.inl ((v.bound _ hi).trans_lt hz))
  constructor
  · intro i hi
    rw [eq i hi]
    exact v.bound _ hi
  · intro w hw
    obtain ⟨i,hi,e⟩ := v.cofinal _ hw
    exact ⟨i,hi,e.trans_eq (eq i hi).symm⟩

theorem SupAt.restore (v : SupAt (cut t a) x z) (ha : Good a) (hx : x ≤ t) (hz : z < t) :
    SupAt a x z := by
  have eq (i) (hi : i < x) := ha.eval_cut (hi.trans_le hx) (.inr ((v.bound _ hi).trans_lt hz))
  constructor
  · intro i hi
    rw [← eq i hi]
    exact v.bound _ hi
  · intro w hw
    obtain ⟨i,hi,e⟩ := v.cofinal _ hw
    exact ⟨i,hi,e.trans_eq (eq i hi)⟩

private theorem key_lt (ha : Good a) (ne : a ≠ E) (hb : b ∈ X a.dom) : Pred b a :=
  .inl (hb.1.trans_lt (ha.scope ne))

private theorem val_lt (ha : Good a) (ne : a ≠ E) (hb : b ∈ X a.dom) : Pred (a.op b) a := by
  rw [op_small hb.1]
  rcases (ha.tab_mem ne hb).1.eq_or_lt with e|e
  · exact .inr ⟨e,ne,b,rfl⟩
  · exact .inl e

/-- Hereditary preservation. The recursive calls are respectively at a lower
cut and at a structural child, exactly as in tree validity. -/
def Rich : Tree O → Prop :=
  pred_wf.fix fun a rec => ∀ (ha : Good a) (ne : a ≠ E) b (hb : b ∈ X a.dom),
    Preserves a b ∧ (rec b (key_lt ha ne hb) → rec (a.op b) (val_lt ha ne hb))

theorem rich_iff (a : Tree O) : Rich a ↔
    ∀ (_ : Good a) (_ : a ≠ E) b (_ : b ∈ X a.dom),
      Preserves a b ∧ (Rich b → Rich (a.op b)) := by
  rw [Rich,WellFounded.fix_eq]

theorem rich_unit : Rich (E : Tree O) := (rich_iff _).mpr fun _ ne => (ne rfl).elim

theorem Rich.trunc (ra : Rich a) (ha : Good a) (t : O) : Rich (cut t a) := by
  induction a using (pred_wf (O:=O)).induction with
  | h a ih =>
    refine (rich_iff _).mpr ?_
    intro _ ne b hb
    have hc : a.crit < t := lt_of_not_ge (mt ha.cut_eq.mpr ne)
    have na : a ≠ E := by intro h; exact ne (by simp [h])
    have key := mem_mono hb (ha.cut_dom hc)
    have e := (rich_iff _).mp ra ha na b key
    have eq : cut t (a.op b) = (cut t a).op b := by
      have le : (cut t a).dom ≤ t :=
        ((ha.trunc t).scope ne).le.trans (ha.cut_mem t).1
      rw [ha.projection hb.2,cut_of_le (hb.1.trans le)]
    refine ⟨?_,fun h => eq ▸ ih _ (val_lt ha na key) (e.2 h) (ha.prod hb.2)⟩
    intro i hi y hy v
    have vi := ((ha.view t).dom hc i).mp hi
    have vy := ((ha.view t).dom hc y).mp hy
    rw [← eq,(ha.view t).act hc i hi,(ha.view t).act hc y hy]
    exact (e.1 i vi.1 y vy.1 v).restrict (ha.prod hb.2) vi.2.le vy.2

theorem Rich.prod (ra : Rich a) (ha : Good a) (rb : Rich b) (hb : Good b) :
    Rich (a.op b) := by
  by_cases ne : a = E
  · rwa [ne,op_unit_left]
  have k := hb.cut_mem a.dom
  have e := ((rich_iff _).mp ra ha ne _ k).2 (rb.trunc hb _)
  rwa [op_small k.1] at e

theorem Rich.transfer (ra : Rich a) (ha : Good a) (hb : Good b) : Preserves a b := by
  by_cases ne : a = E
  · subst a
    intro i _ y _ h
    simpa
  intro i hi y hy v
  have k := hb.cut_mem a.dom
  have e := ((rich_iff _).mp ra ha ne _ k).1 i hi y hy (v.restrict hb hi.le hy)
  rwa [op_small k.1] at e

end ThreeHuge.Tree
