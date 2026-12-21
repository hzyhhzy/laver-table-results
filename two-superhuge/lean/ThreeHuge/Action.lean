import ThreeHuge.Good

noncomputable section
open Cardinal
open scoped Classical
set_option linter.unusedSectionVars false
namespace ThreeHuge.Tree
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]

variable {a b c : Tree O} {z y t : O}

theorem Good.scope (ha : Good a) (h : a ≠ E) : a.dom < a.level := (ha.check h).fits.dt

theorem Good.crit_lt (ha : Good a) (h : a ≠ E) : a.crit < a.level :=
  (ha.check h).fits.cd.trans_lt (ha.scope h)

theorem Good.into (ha : Good a) (h : a ≠ E) {i : O} (hi : i < a.dom) :
    a.act i < a.level := (ha.check h).fits.into i hi

theorem Good.stop (ha : Good a) {i : O} (hi : a.dom ≤ i) : a.act i = ⊤ := by
  by_cases h : a = E
  · subst a
    exact top_unique hi
  exact (ha.check h).fits.stop i hi

theorem Good.maps (ha : Good a) (ht : a.level ≤ t) {i : O} (hi : i < t) :
    a.act i < t ∨ a.act i = ⊤ := by
  by_cases h : a = E
  · exact Or.inl (by simpa [h])
  rcases lt_or_ge i a.dom with e|e
  · exact .inl ((ha.into h e).trans_le ht)
  · exact .inr (ha.stop e)

theorem Good.cut_mem (ha : Good a) (z : O) : cut z a ∈ X z := by
  rcases lt_or_ge z a.level with h|h
  · have ne : a ≠ E := by intro e; rw [e,unit_level] at h; exact not_lt_bot h
    exact (ha.check ne).cuts z h
  · rw [cut_of_le h]; exact ⟨h,ha⟩

theorem Good.trunc (ha : Good a) (z : O) : Good (Tree.cut z a) := (ha.cut_mem z).2

theorem Good.cut_le (ha : Good a) (z : O) : (Tree.cut z a).level ≤ a.level := by
  rcases lt_or_ge z a.level with h|h
  · exact (ha.cut_mem z).1.trans h.le
  · rw [cut_of_le h]

theorem Good.cut_comm (ha : Good a) (y z : O) :
    Tree.cut y (Tree.cut z a) = Tree.cut (min y z) a := by
  rcases le_or_gt z y with hz|hz
  · rw [min_eq_right hz,cut_of_le ((ha.cut_mem z).1.trans hz)]
  rw [min_eq_left hz.le]
  rcases lt_or_ge z a.level with h|h
  · have ne : a ≠ E := by intro e; rw [e,unit_level] at h; exact not_lt_bot h
    exact (ha.check ne).rules.coh z h y hz
  rw [cut_of_le h]

theorem Good.view (ha : Good a) (z : O) : View a.face z (cut z a) := by
  rcases lt_or_ge z a.level with h|h
  · have ne : a ≠ E := by intro e; rw [e,unit_level] at h; exact not_lt_bot h
    exact (ha.check ne).rules.view z h
  rw [cut_of_le h]
  by_cases he : a = E
  · subst a
    exact ⟨fun _ => rfl,fun hl => (not_top_lt hl).elim,fun _ => rfl,
      fun hl => (not_top_lt hl).elim,fun _ _ _ => rfl⟩
  exact ⟨fun h' => ((ha.crit_lt he).trans_le h).not_ge h' |>.elim,
    fun _ => he,fun _ => rfl,fun _ _ => ⟨fun hi => ⟨hi,(ha.into he hi).trans_le h⟩,
      fun hm => hm.1⟩,fun _ _ _ => rfl⟩

theorem Good.cut_eq (ha : Good a) : cut z a = E ↔ z ≤ a.crit :=
  ⟨fun h => le_of_not_gt fun h' => (ha.view z).on h' h,(ha.view z).off⟩

theorem Good.cut_crit (ha : Good a) (hz : a.crit < z) : (cut z a).crit = a.crit :=
  (ha.view z).crit hz

theorem Good.cut_dom (ha : Good a) (hz : a.crit < z) : (cut z a).dom ≤ a.dom :=
  le_of_not_gt fun h => (lt_irrefl a.dom) (((ha.view z).dom hz _).mp h).1

theorem Good.tab_mem (ha : Good a) (ne : a ≠ E) (hb : b ∈ X a.dom) :
    a.tab b ∈ X a.level := (ha.check ne).child b hb

theorem Good.op_mem (ha : a ∈ X t) (hb : b ∈ X t) : a.op b ∈ X t := by
  by_cases he : a = E
  · rw [he,op_unit_left]; exact hb
  exact mem_mono (Good.tab_mem ha.2 he (Good.cut_mem hb.2 _)) ha.1

theorem Good.prod (ha : Good a) (hb : Good b) : Good (a.op b) :=
  (Good.op_mem (t:=⊤) ⟨le_top,ha⟩ ⟨le_top,hb⟩).2

theorem Good.op_unit (ha : Good a) : a.op E = E := by
  by_cases he : a = E
  · rw [he,op_unit_left]
  rw [op,cut_unit]
  exact (ha.check he).rules.unit

theorem Good.projection (ha : Good a) (hb : Good b) (z : O) :
    cut z (a.op b) = (cut z a).op (cut z b) := by
  by_cases he : a = E
  · rw [he,cut_unit,op_unit_left,op_unit_left]
  rcases lt_or_ge z a.level with h|h
  · have hp := (ha.check he).rules.proj z h _ (hb.cut_mem a.dom)
    change cut z (a.tab (cut a.dom b)) = (cut z a).op (cut z (cut a.dom b)) at hp
    rw [op,hp,hb.cut_comm]
    rcases le_or_gt z a.dom with le|lt
    · rw [min_eq_left le]
    have hz := (ha.check he).fits.cd.trans_lt lt
    rw [min_eq_right lt.le,op,op,hb.cut_comm,hb.cut_comm,
      min_eq_left (ha.cut_dom hz),min_eq_left ((ha.cut_dom hz).trans lt.le)]
  · have hl : (a.op b).level ≤ z := (ha.tab_mem he (hb.cut_mem _)).1.trans h
    rw [cut_of_le hl,cut_of_le h,op,op,hb.cut_comm,
      min_eq_left ((ha.scope he).le.trans h)]

theorem Good.ld (ha : Good a) (hb : Good b) (hc : Good c) :
    a.op (b.op c) = (a.op b).op (a.op c) := by
  by_cases he : a = E
  · simp [he]
  change a.tab (cut a.dom (b.op c)) = (a.tab (cut a.dom b)).op (a.tab (cut a.dom c))
  rw [hb.projection hc]
  exact (ha.check he).rules.hom _ (hb.cut_mem _) _ (hc.cut_mem _)

theorem Good.op_crit (ha : Good a) (hb : Good b) : (a.op b).crit = a.act b.crit := by
  by_cases he : a = E
  · simp [he]
  have hp := (ha.check he).rules.crit _ (hb.cut_mem a.dom)
  change (a.op b).crit = a.act (cut a.dom b).crit at hp
  rw [hp]
  rcases lt_or_ge b.crit a.dom with h|h
  · rw [hb.cut_crit h]
  rw [hb.cut_eq.mpr h, unit_crit, ha.stop le_top, ha.stop h]

theorem Good.rise (ha : Good a) (i : O) : i ≤ a.act i := by
  by_cases he : a = E
  · simp [he]
  induction i using (show WellFounded ((· < ·) : O → O → Prop) from wellFounded_lt).induction with
  | h i ih =>
    rcases lt_or_ge i a.dom with h|h
    · exact le_of_not_gt fun hi => ((ha.check he).fits.mono _ _ hi h).not_ge (ih _ hi)
    · rw [ha.stop h]; exact le_top

theorem Good.op_act (ha : Good a) (hb : Good b) (i : O) :
    (a.op b).act (a.act i) = a.act (b.act i) := by
  by_cases he : a = E
  · simp [he]
  by_cases hi : i < a.dom
  · have hp := (ha.check he).rules.action _ (hb.cut_mem a.dom) i hi
    change (a.op b).act (a.act i) = a.act ((cut a.dom b).act i) at hp
    rw [hp]
    by_cases hc : b.crit < a.dom
    · rcases lt_or_ge (b.act i) a.dom with e|e
      · have hid : i < b.dom := lt_of_not_ge fun h =>
          not_top_lt (a:=a.dom) (by rw [← hb.stop h]; exact e)
        rw [(hb.view a.dom).act hc i (((hb.view a.dom).dom hc i).mpr ⟨hid,e⟩)]
      · have hm : (cut a.dom b).dom ≤ i :=
          le_of_not_gt fun l => e.not_gt ((((hb.view a.dom).dom hc i).mp l).2)
        rw [(hb.trunc _).stop hm,ha.stop le_top,ha.stop e]
    · have hd := le_of_not_gt hc
      rw [hb.cut_eq.mpr hd,unit_act]
      by_cases be : b = E
      · simp [be]
      exact congrArg a.act ((hb.check be).fits.fixed i (hi.trans_le hd)).symm
  · have hd := le_of_not_gt hi
    have he' : a.dom ≤ b.act i := hd.trans (hb.rise i)
    rw [ha.stop hd,ha.stop he',(ha.prod hb).stop le_top]

def algebra (O : Type u) [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O] :
    Falling {a : Tree O // Good a} where
  e := ⟨E, unit_good⟩
  mul a b := ⟨a.val.op b.val, Good.prod a.property b.property⟩
  unit b := Subtype.ext (op_unit_left b.val)
  zero a := Subtype.ext (Good.op_unit a.property)
  ld a b c := Subtype.ext (Good.ld a.property b.property c.property)
  wf := by
    refine Subrelation.wf ?_ (InvImage.wf Subtype.val (op_wf (O:=O)))
    intro b a h
    obtain ⟨ne,x,hx⟩ := h
    exact ⟨fun e => ne (Subtype.ext e),x.val,congrArg Subtype.val hx⟩

end ThreeHuge.Tree
