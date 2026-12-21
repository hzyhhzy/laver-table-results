import ThreeHuge.Index

noncomputable section
open Cardinal
open scoped Classical
set_option linter.unusedSectionVars false
namespace ThreeHuge.Tree
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]

open Set

/-- Reindex the selected data. Only cuts up to j.d are used. The
identity's stored action must still be the identity beyond that cut. -/
def compress {j : Face O} (h : j.Fits ⊤) (a : Tree O) :=
  if a = E then (Face.one : Face O) else Face.pull h a.face

def chart {j : Face O} (h : j.Fits ⊤) (P : Set (Tree O)) : System O :=
  ⟨P,j.f,compress h⟩

namespace Conversion
variable {j : Face O} {P : Set (Tree O)} (h : j.Fits ⊤)
  (v : Selected (range j.f) P) {a b : Tree O} {t z : O}

include h v

theorem read (ha : a ∈ P) : j.Across (compress h a) a.face := by
  rw [compress]
  split
  · next e => subst a; exact Face.Across.one _ h
  · exact Face.pulled h (v.dom _ ha) (v.crit _ ha) (v.act _ ha)

theorem dom_lt (ha : a ∈ pieces P (j.f t)) (hn : a ≠ E) (ht : t ≤ j.d) :
    (compress h a).d < t :=
  (h.lt_iff ht).mp (((read h v ha.1).dom.symm).trans_lt
    ((Good.scope ha.2.2 hn).trans_le ha.2.1))

theorem read_fits (ha : a ∈ pieces P (j.f t)) (hn : a ≠ E) (ht : t ≤ j.d) :
    (compress h a).Fits t := by
  have hp := (Good.check ha.2.2 hn).fits
  have c := read h v ha.1
  have d := dom_lt h v ha hn ht
  have crit : (compress h a).c < t :=
    (h.lt_iff ht).mp (c.crit.symm.trans_lt ((hp.cd.trans_lt hp.dt).trans_le ha.2.1))
  have cd : (compress h a).c ≤ (compress h a).d :=
    (h.le_iff (crit.le.trans ht)).mp (c.crit.symm.trans_le (hp.cd.trans_eq c.dom))
  have dd := d.le.trans ht
  have raw_d (i : O) (hi : i < (compress h a).d) : j.f i < a.face.d :=
    ((h.lt_iff dd).mpr hi).trans_eq c.dom.symm
  refine ⟨cd,d,?_,?_,?_,?_,?_⟩
  · intro i hi
    exact (h.lt_iff ht).mp ((c.act i).symm.trans_lt
      ((hp.into _ (raw_d _ hi)).trans_le ha.2.1))
  · intro i hi
    have e : a.face.d ≤ j.f i := c.dom.trans_le (h.incl hi)
    change (compress h a).f i = ⊤
    rw [compress,if_neg hn]
    change h.down (a.face.f (j.f i)) = ⊤
    rw [hp.stop _ e,Face.Fits.down,if_pos rfl]
  · intro i hi
    have hl := ((h.lt_iff (crit.le.trans ht)).mpr hi).trans_eq c.crit.symm
    have li : j.Live i := .inl (hi.trans_le (crit.le.trans ht))
    exact h.inj (c.live i li) li ((c.act i).symm.trans (hp.fixed _ hl))
  · intro i k hik hk
    have hk' := raw_d k hk
    have hi := (h.lt_iff (hk.le.trans dd)).mpr hik
    have e := (c.act i).symm.trans_lt ((hp.mono _ _ hi hk').trans_eq (c.act k))
    exact lt_of_not_ge fun ge => e.not_ge (h.incl ge)
  · intro z hz l
    have cz := c.crit.trans_lt ((h.lt_iff (l.trans dd)).mpr hz)
    have zd := (h.incl l).trans_eq c.dom.symm
    obtain ⟨k,hk,u,q⟩ := v.cross _ ha.1 _ (mem_range_self z) cz zd
    obtain ⟨i,e,rfl⟩ := h.pre (l.trans dd) hk u
    exact ⟨i,e,(h.le_iff (l.trans dd)).mp (q.trans_eq (c.act i))⟩

theorem read_window (ha : a ∈ pieces P (j.f t)) (hn : a ≠ E)
    (ht : t ≤ j.d) (hz : z < t) :
    System.Window (compress h a) z (cut (j.f z) a) (compress h (cut (j.f z) a)) := by
  have p := read h v ha.1
  have q := read h v (v.cut a ha.1 _ (mem_range_self z))
  have u := Good.view ha.2.2 (j.f z)
  have zd := hz.le.trans ht
  have hl (e : (compress h a).c < z) : a.face.c < j.f z :=
    p.crit.trans_lt ((h.lt_iff zd).mpr e)
  have pd := (dom_lt h v ha hn ht).le.trans ht
  have qd (e : (compress h a).c < z) :
      (compress h (cut (j.f z) a)).d ≤ j.d :=
    (dom_lt h v ⟨v.cut a ha.1 _ (mem_range_self z),Good.cut_mem ha.2.2 _⟩
      (u.on (hl e)) zd).le.trans zd
  refine ⟨fun e => u.off ((h.incl e).trans_eq p.crit.symm),fun e => u.on (hl e),?_,?_,?_⟩
  · intro e
    exact h.inj q.liveC p.liveC (q.crit.symm.trans ((u.crit (hl e)).trans p.crit))
  · intro e i
    have key := u.dom (hl e) (j.f i)
    rw [Tree.dom,q.dom,p.dom,p.act,h.lt_iff (qd e),h.lt_iff pd,h.lt_iff zd] at key
    exact key
  · intro e i hi
    have l := ((h.lt_iff (qd e)).mpr hi).trans_eq q.dom.symm
    have li : j.Live i := .inl (hi.trans_le (qd e))
    exact h.inj (q.live _ li) (p.live _ li) ((q.act i).symm.trans
      ((u.act (hl e) _ l).trans (p.act i)))


theorem sound (ha : a ∈ (chart h P).V t) (hn : a ≠ E) (ht : t ≤ j.d) :
    (chart h P).Sheet t (compress h a) a.op (fun z => cut (j.f z) a) := by
  have p := read h v ha.1
  have f := read_fits h v ha hn ht
  have x : ∀ b ∈ (chart h P).V (compress h a).d, b ∈ X a.dom := by
    intro b hb
    exact mem_mono hb.2 p.dom.ge
  have into (b : Tree O) (hb : b ∈ (chart h P).V (compress h a).d) :
      a.op b ∈ (chart h P).V t :=
    ⟨v.op _ ha.1 _ hb.1,Good.op_mem ha.2 (mem_mono (x b hb)
      ((Good.scope ha.2.2 hn).le.trans ha.2.1))⟩
  refine ⟨f,into,fun z _ => ⟨v.cut _ ha.1 _ (mem_range_self _),Good.cut_mem ha.2.2 _⟩,
    ?_,Good.op_unit ha.2.2,fun b hb c hc => Good.ld ha.2.2 hb.2.2 hc.2.2,?_,?_,
    fun z hz => read_window h v ha hn ht hz,?_,?_⟩
  · intro e b hb
    have he := p.crit.trans ((congrArg j.f e).trans p.dom.symm)
    rw [op_small (x b hb).1]
    exact (Good.check ha.2.2 hn).rules.rigid he b (x b hb)
  · intro b hb
    have q := read h v hb.1
    have r := read h v (into b hb).1
    exact h.inj r.liveC (p.live _ q.liveC) (r.crit.symm.trans
      ((Good.op_crit ha.2.2 hb.2.2).trans ((congrArg a.act q.crit).trans (p.act _))))
  · intro b hb i hi
    have q := read h v hb.1
    have r := read h v (into b hb).1
    have li : j.Live i := .inl ((hi.trans f.dt).trans_le ht)
    apply h.inj (r.live _ (p.live _ li)) (p.live _ (q.live _ li))
    exact (r.act _).symm.trans ((congrArg (a.op b).act (p.act i).symm).trans
      ((Good.op_act ha.2.2 hb.2.2 _).trans ((congrArg a.act (q.act i)).trans (p.act _))))
  · intro z _ y hy
    exact (Good.cut_comm ha.2.2 (j.f y) (j.f z)).trans (by rw [min_eq_left (h.incl hy.le)])
  · exact fun z _ b hb => Good.projection ha.2.2 hb.2.2 _

end Conversion
end ThreeHuge.Tree
