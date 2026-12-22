import ThreeHuge.Read

noncomputable section
open Cardinal
open scoped Classical
set_option linter.unusedSectionVars false
namespace ThreeHuge.Tree
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]

open Set
namespace Conversion
variable {j p : Face O} {P : Set (Tree O)} (h : j.Fits ⊤)
  (v : Selected (range j.f) P) {g : Tree O → Tree O} {r : O → Tree O} {a : Tree O} {t : O}

include h v

/-- Write a local root in external coordinates. Only selected keys and
positions are constrained. -/
theorem push (ht : t ≤ j.d) (w : (chart h P).Sheet t p g r) :
    Local (range j.f) P (j.f t) (Face.push h p) g (fun z => r (h.down z)) := by
  let q := Face.push h p
  have e : j.Across p q := Face.pushed h ht w.fits
  have dt := w.fits.dt.trans_le ht
  have ct := w.fits.cd.trans_lt dt
  have sub (z : O) (hz : z < t) : h.down (j.f z) = z :=
    h.down_up (.inl (hz.trans_le ht))
  have ck (z : O) (hz : z < t) (l : p.c < z) :
      (compress h (r z)).d ≤ j.d :=
    (dom_lt h v (w.cuts z hz) ((w.view z hz).on l) (hz.le.trans ht)).le.trans (hz.le.trans ht)
  change Local _ _ _ q _ _
  refine ⟨mem_range_self _,mem_range_self p.d,mem_range_self p.c,fun i hi => e.forward hi,
    h.incl w.fits.cd,(h.lt_iff ht).mpr w.fits.dt,?_,?_,?_,?_,?_,w.child,?_,?_,
    w.unit,w.hom,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro _ ⟨i,rfl⟩ li
    rw [e.act]
    exact (h.lt_iff ht).mpr (w.fits.into _ ((h.lt_iff dt.le).mp li))
  · rintro _ ⟨i,rfl⟩ li
    rw [e.act,w.fits.stop i ((h.le_iff dt.le).mp li),h.stop _ le_top]
  · rintro _ ⟨i,rfl⟩ li
    rw [e.act,w.fits.fixed i ((h.lt_iff ct.le).mp li)]
  · rintro _ ⟨i,rfl⟩ _ ⟨k,rfl⟩ l lk
    have hd := (h.lt_iff dt.le).mp lk
    rw [e.act,e.act]
    exact (h.lt_iff ((w.fits.into k hd).le.trans ht)).mpr
      (w.fits.mono _ _ ((h.lt_iff (hd.le.trans dt.le)).mp l) hd)
  · intro z hz l m
    obtain ⟨i,hi,rfl⟩ := h.index hz
    obtain ⟨k,hk,he⟩ := w.fits.crosses i ((h.lt_iff hi).mp l) ((h.le_iff hi).mp m)
    exact ⟨j.f k,mem_range_self k,(h.lt_iff hi).mpr hk,(h.incl he).trans_eq (e.act k).symm⟩
  · intro z hz l
    obtain ⟨k,hk,rfl⟩ := h.pre ht hz l
    rw [sub k hk]
    exact w.cuts k hk
  · intro eq
    exact w.rigid (h.inj (.inl ct) (.inl dt) eq)
  · intro b hb
    have x := read h v hb.1
    have y := read h v (w.child _ hb).1
    exact y.crit.trans ((congrArg j.f (w.crit _ hb)).trans
      ((e.act _).symm.trans (congrArg q.f x.crit.symm)))
  · rintro b hb _ ⟨i,rfl⟩ li
    have x := read h v hb.1
    have y := read h v (w.child _ hb).1
    rw [e.act]
    exact (y.act _).trans ((congrArg j.f (w.action _ hb _ ((h.lt_iff dt.le).mp li))).trans
      ((e.act _).symm.trans (congrArg q.f (x.act i).symm)))
  · intro z hz l m
    obtain ⟨i,hi,rfl⟩ := h.pre ht hz l
    rw [sub i hi]
    exact (w.view i hi).off ((h.le_iff (hi.le.trans ht)).mp m)
  · intro z hz l m
    obtain ⟨i,hi,rfl⟩ := h.pre ht hz l
    rw [sub i hi]
    exact (w.view i hi).on ((h.lt_iff (hi.le.trans ht)).mp m)
  · intro z hz l m
    obtain ⟨i,hi,rfl⟩ := h.pre ht hz l
    rw [sub i hi]
    have c := (w.view i hi).crit ((h.lt_iff (hi.le.trans ht)).mp m)
    exact (read h v (w.cuts i hi).1).crit.trans ((congrArg j.f c).trans e.crit.symm)
  · intro z hz l m
    obtain ⟨i,hi,rfl⟩ := h.pre ht hz l
    have lt := (h.lt_iff (hi.le.trans ht)).mp m
    have x := read h v (w.cuts i hi).1
    rintro _ ⟨k,rfl⟩
    rw [sub i hi,Tree.dom,x.dom,e.dom,e.act,h.lt_iff (ck _ hi lt),
      h.lt_iff dt.le,h.lt_iff (hi.le.trans ht)]
    exact (w.view i hi).dom lt k
  · intro z hz l m
    obtain ⟨i,hi,rfl⟩ := h.pre ht hz l
    have lt := (h.lt_iff (hi.le.trans ht)).mp m
    have x := read h v (w.cuts i hi).1
    rintro _ ⟨k,rfl⟩
    rw [sub i hi,Tree.dom,x.dom,h.lt_iff (ck _ hi lt)]
    intro hk
    exact (x.act _).trans ((congrArg j.f ((w.view i hi).act lt k hk)).trans (e.act k).symm)
  · intro z hz l y hy e
    obtain ⟨i,hi,rfl⟩ := h.pre ht hz l
    obtain ⟨k,hk,rfl⟩ := h.pre (hi.le.trans ht) hy e
    rw [sub i hi,sub k (hk.trans hi)]
    exact w.coh i hi k hk
  · intro z hz l b hb
    obtain ⟨i,hi,rfl⟩ := h.pre ht hz l
    rw [sub i hi]
    exact w.proj i hi b hb

theorem realize (filled : Filled (range j.f) P)
    (ht : t ≤ j.d) (w : (chart h P).Sheet t p g r) :
    ∃ a, (chart h P).Displays t p g r a := by
  obtain ⟨a,s⟩ := filled _ _ _ _ (push h v ht w)
  have u := read h v s.mem.1
  have e := Face.pushed h ht w.fits
  have f := read_fits h v s.mem s.ne ht
  have hd := w.fits.dt.trans_le ht
  have dom : (compress h a).d = p.d :=
    h.inj u.liveD e.liveD (u.dom.symm.trans (s.dom.trans e.dom))
  have crit : (compress h a).c = p.c :=
    h.inj u.liveC e.liveC (u.crit.symm.trans (s.crit.trans e.crit))
  refine ⟨a,s.mem,s.ne,face_ext dom crit ?_,s.app,?_⟩
  · intro i
    rcases lt_or_ge i j.d with hi|hi
    · exact h.inj (u.live i (.inl hi)) (e.live i (.inl hi))
        ((u.act i).symm.trans ((s.act (j.f i) (mem_range_self i)).trans (e.act i)))
    · have l := hd.le.trans hi
      exact (f.stop i (dom.trans_le l)).trans (w.fits.stop i l).symm
  · intro z hz
    exact (s.proj _ (mem_range_self z) ((h.lt_iff ht).mpr hz)).trans
      (congrArg r (h.down_up (.inl (hz.trans_le ht))))

theorem jump (filled : Filled (range j.f) P) : Jump j (chart h P) := by
  have fu : (chart h P).Full j.d := by
    refine ⟨fun _ _ e _ => h.incl e,v.one,?_,?_,fun _ a _ b => v.op _ a.1 _ b.1,
      fun _ a _ _ => v.cut _ a.1 _ (mem_range_self _),
      fun _ ht _ ha hn => sound h v ha hn ht,
      fun _ ht _ _ _ w => realize h v filled ht w,?_⟩
    · change compress h E = _
      rw [compress,if_pos rfl]
    · exact fun _ ha _ => (read h v ha.1).dom.symm
    · intro a ha b hb na nb eq apps
      change compress h a = compress h b at eq
      have u := read h v ha.1
      have w := read h v hb.1
      rw [← eq] at w
      refine v.separate a ha.1 b hb.1 na nb (u.dom.trans w.dom.symm)
        (u.crit.trans w.crit.symm) ?_ ?_
      · rintro _ ⟨i,rfl⟩
        exact (u.act i).trans (w.act i).symm
      · intro k hk
        exact apps k ⟨hk.1,mem_mono hk.2 u.dom.le⟩
  exact ⟨h,rfl,fu,fun _ ha => (read h v ha.1).crit,
    fun _ ha i _ => (read h v ha.1).act i⟩

end Conversion
end ThreeHuge.Tree
