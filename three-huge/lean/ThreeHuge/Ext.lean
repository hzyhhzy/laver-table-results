import ThreeHuge.Action

noncomputable section
open Cardinal
open scoped Classical
set_option linter.unusedSectionVars false
namespace ThreeHuge.Tree
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]

variable {a b : Tree O} {p : Face O} {t z : O}

theorem face_ext {p q : Face O} (hd : p.d = q.d) (hc : p.c = q.c)
    (hf : ∀ i, p.f i = q.f i) : p = q := by
  cases p; cases q; congr; exact funext hf

theorem act_eq {a b : Tree O} (ha : Good a) (hb : Good b)
    (hd : a.dom = b.dom) (h : ∀ i, i < a.dom → a.act i = b.act i) (i : O) :
    a.act i = b.act i := by
  rcases lt_or_ge i a.dom with hi|hi
  · exact h i hi
  · exact (ha.stop hi).trans (hb.stop (hd ▸ hi)).symm

theorem view_eq (ha : Good a) (hb : Good b) (hu : View p z a) (hv : View p z b)
    (hz : p.c < z) : a.face = b.face := by
  have dom : ∀ i, i < a.dom ↔ i < b.dom :=
    fun i => (hu.dom hz i).trans (hv.dom hz i).symm
  have hd : a.dom = b.dom :=
    le_antisymm (le_of_not_gt fun h => (lt_irrefl _) ((dom _).mp h))
      (le_of_not_gt fun h => (lt_irrefl _) ((dom _).mpr h))
  exact face_ext hd ((hu.crit hz).trans (hv.crit hz).symm)
    (act_eq ha hb hd fun i hi => (hu.act hz _ hi).trans (hv.act hz _ ((dom _).mp hi)).symm)

theorem Good.ext (ha : Good a) (hb : Good b) (hna : a ≠ E) (hnb : b ≠ E)
    (hf : a.face = b.face) (hg : ∀ c ∈ X a.dom, a.tab c = b.tab c) : a = b := by
  suffices aux : ∀ t, ∀ a b : Tree O, a ∈ X t → b ∈ X t → a ≠ E → b ≠ E →
      a.face = b.face → (∀ c ∈ X a.dom, a.tab c = b.tab c) → a = b from
    aux ⊤ a b ⟨le_top,ha⟩ ⟨le_top,hb⟩ hna hnb hf hg
  intro u
  induction u using (show WellFounded ((· < ·) : O → O → Prop) from wellFounded_lt).induction with
  | h u ih =>
    intro x y hx hy nx ny eq h
    have vx := Good.check hx.2 nx
    have vy := Good.check hy.2 ny
    have d : x.dom = y.dom := congrArg Face.d eq
    have lev : x.level = y.level := by
      rcases lt_trichotomy x.level y.level with l|l|l
      · exact (vy.first x l hx.2 ⟨nx,eq,fun c hc => h c (d.symm ▸ hc)⟩).elim
      · exact l
      · exact (vx.first y l hy.2 ⟨ny,eq.symm,fun c hc => (h c hc).symm⟩).elim
    have eqv : ∀ z, z < x.level → cut z x = cut z y := by
      intro z hz
      have hu := Good.view hx.2 z
      have hv : View x.face z (cut z y) := eq.symm ▸ Good.view hy.2 z
      rcases lt_or_ge x.crit z with hcz|hcz
      · have mx := Good.cut_mem hx.2 z
        have my := Good.cut_mem hy.2 z
        have hvf := view_eq mx.2 my.2 hu hv hcz
        refine ih z (hz.trans_le hx.1) _ _ mx my (hu.on hcz) (hv.on hcz) hvf ?_
        intro c hc
        have hcz' : c.level ≤ z := hc.1.trans ((Good.scope mx.2 (hu.on hcz)).le.trans mx.1)
        have hm : c ∈ X x.dom := mem_mono hc (Good.cut_dom hx.2 hcz)
        have ex := vx.rules.proj z hz c hm
        have ey := vy.rules.proj z (hz.trans_eq lev) c (show c ∈ X y.dom from d ▸ hm)
        have dy : c.level ≤ (cut z y).dom := hc.1.trans_eq (congrArg Face.d hvf)
        rw [cut_of_le hcz', op_small hc.1] at ex
        rw [cut_of_le hcz', op_small dy] at ey
        exact ex.symm.trans ((congrArg (cut z) (h c hm)).trans ey)
      · exact (hu.off hcz).trans (hv.off hcz).symm
    have pk := vy.canonical
    rw [← lev,← d,← eq] at pk
    exact vx.canonical.trans ((pack_congr (unit_mem _) vx.small h eqv).trans pk.symm)


structure Recipe (t : O) (p : Face O) (g : Tree O → Tree O) (r : O → Tree O) : Prop where
  laws : Laws t p (X p.d) g r
  child : ∀ b ∈ X p.d, g b ∈ X t
  cuts : ∀ z, z < t → r z ∈ X z

variable {g : Tree O → Tree O} {r : O → Tree O}

theorem Recipe.match_cut (v : Recipe t p g r) (ha : Good a)
    (hs : SameRow p (X p.d) g a) (hz : z < t) : cut z a = r z := by
  obtain ⟨na,hf,ht⟩ := hs
  have hd : a.dom = p.d := congrArg Face.d hf
  have hu : View p z (cut z a) := hf ▸ ha.view z
  have hv := v.laws.view z hz
  rcases lt_or_ge p.c z with h|h
  · have hm := ha.cut_mem z
    have hn := v.cuts z hz
    have eq := view_eq hm.2 hn.2 hu hv h
    refine Good.ext hm.2 hn.2 (hu.on h) (hv.on h) eq ?_
    intro c hc
    have hdom : (cut z a).dom ≤ p.d := le_of_not_gt fun e =>
      (lt_irrefl _) (((hu.dom h _).mp e).1)
    have hc' := mem_mono hc hdom
    have hcut : c.level ≤ z := hc.1.trans ((Good.scope hm.2 (hu.on h)).le.trans hm.1)
    have dr : c.level ≤ (r z).dom := hc.1.trans_eq (congrArg Face.d eq)
    have e := ha.projection hc.2 z
    have f := v.laws.proj z hz c hc'
    rw [cut_of_le hcut,op_small hc.1,op_small (hc'.1.trans_eq hd.symm),ht c hc'] at e
    rw [cut_of_le hcut,op_small dr] at f
    exact e.symm.trans f
  · exact (hu.off h).trans (hv.off h).symm

theorem Recipe.congr (v : Recipe t p g r) {g' : Tree O → Tree O} {r' : O → Tree O}
    (hg : ∀ b ∈ X p.d, g' b = g b) (hr : ∀ z, z < t → r' z = r z) :
    Recipe t p g' r' := by
  have h := v.laws
  refine ⟨⟨h.fits,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · intro e b hb; rw [hg b hb,h.rigid e b hb]
  · rw [hg E (unit_mem _),h.unit]
  · intro b hb c hc
    rw [hg _ (Good.op_mem hb hc), hg b hb,hg c hc,h.hom b hb c hc]
  · intro b hb; rw [hg b hb,h.crit b hb]
  · intro b hb i hi; rw [hg b hb,h.action b hb i hi]
  · intro z hz; rw [hr z hz]; exact h.view z hz
  · intro z hz y hy; rw [hr z hz,hr y (hy.trans hz), h.coh z hz y hy]
  · intro z hz b hb; rw [hg b hb,hr z hz,h.proj z hz b hb]
  · intro b hb; rw [hg b hb]; exact v.child b hb
  · intro z hz; rw [hr z hz]; exact v.cuts z hz

theorem Recipe.realize (v : Recipe t p g r) (small : #(X p.d) ≤ #O) :
    ∃ a ∈ X t, SameRow p (X p.d) g a ∧ ∀ z, z < t → cut z a = r z := by
  by_cases old : ∃ b, b.level < t ∧ Good b ∧ SameRow p (X p.d) g b
  · obtain ⟨b,hb,hg,hs⟩ := old
    exact ⟨b,⟨hb.le,hg⟩,hs,fun _ => v.match_cut hg hs⟩
  let a := pack t p (X p.d) g r
  have ne : a ≠ E := pack_ne _ _ _ _ _
  have ht : ∀ b ∈ X p.d, a.tab b = g b := fun b hb => pack_tab (unit_mem _) small b hb
  have hr : ∀ z, z < t → cut z a = r z := fun _ h => pack_cut h
  have w := v.congr ht hr
  refine ⟨a,⟨le_refl t,(good_iff _).mpr (.inr ?_)⟩,⟨ne,rfl,ht⟩,hr⟩
  refine ⟨ne,v.laws.fits,small,?_,w.laws,w.child,w.cuts,?_⟩
  · exact (pack_congr (unit_mem _) small ht hr).symm
  · intro b hb hgb s
    exact old ⟨b,hb,hgb,s.1,s.2.1,fun c hc => (s.2.2 c hc).trans (ht c hc)⟩

end ThreeHuge.Tree
