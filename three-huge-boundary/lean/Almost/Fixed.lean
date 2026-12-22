import Almost.Decode

noncomputable section
open Cardinal Set
open scoped Classical
set_option linter.unusedSectionVars false
namespace ThreeHuge.Almost.Tower
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]

open Tree Seed Seed.Obj
variable {V : Seed O} (T : Tower V)

theorem ks : T.k < V.s := (T.kl.trans T.lm).trans T.ms
theorem kt : T.k < ⊤ := T.ks.trans T.endpt.lt

theorem jcrit (V : Seed O) (a : Tree O) : (label (V.j a)).c = V.j a.crit := by
  rw [label_lit]; exact Obj.map_j V Face.c a.face

theorem jdom (V : Seed O) (a : Tree O) : (label (V.j a)).d = V.j a.dom := by
  rw [label_lit]; exact Obj.map_j V Face.d a.face

theorem jact (V : Seed O) (a : Tree O) (i : O) :
    (label (V.j a)).f (V.j i) = V.j (a.act i) := by
  rw [label_lit]; exact profile_j V a.face i

theorem fixed_face {a : V.Raw} (h : a ∈ T.slice.V T.k) (ne : a ≠ V.base) :
    label a = label (V.j (T.decode a)) := by
  let b := T.decode a
  have z := T.decode_face h
  have hb : b ∈ X T.k := T.decode_mem h
  have bn : b ≠ E := mt (T.link h).step.unit.mpr ne
  have p := (Tree.System.plain_sound hb bn).laws.fits
  have dm : (label a).d = V.j b.dom := z.dom.symm.trans (T.fixed p.dt)
  have cr : (label a).c = V.j b.crit := z.crit.symm.trans (T.fixed (p.cd.trans_lt p.dt))
  change label a = label (V.j b)
  have d := dm.trans (jdom V b).symm
  have ma := (T.wideOk.sound _ _ (T.high h) ne).fits
  have bv : V.j b ∈ low (V.j T.k) := (low_lit V).mpr hb
  have mb := (T.wideOk.sound (V.j T.k) (V.j b) bv (fun q => bn (V.j_inj q))).fits
  refine face_ext d (cr.trans (jcrit V b).symm) ?_
  intro i
  rcases lt_or_ge i (label a).d with hi|hi
  · obtain ⟨y,hy,rfl⟩ := T.before (p.dt.trans T.ks) (hi.trans_eq z.dom.symm)
    have e := z.act y
    have l := T.fixed (hy.trans p.dt)
    rw [T.fixed (p.into y hy),l] at e
    rw [l,jact]
    exact e.symm
  · exact (ma.stop _ hi).trans (mb.stop _ (d.symm.trans_le hi)).symm

theorem fixed_obj {a : V.Raw} (h : a ∈ T.slice.V T.k) :
    V.j (T.decode a) = a := by
  have s := T.slice_ok
  induction a using (show WellFounded (prior (V:=V)) from s.wf).induction with
  | h a ih =>
    by_cases na : a = V.base
    · rw [na,T.decode_unit]; rfl
    have ha := T.slice_top h
    have bn : T.decode a ≠ E := mt (T.link h).step.unit.mpr na
    have nb : V.j (T.decode a) ≠ V.base := fun e => bn (V.j_inj e)
    have hb : V.j (T.decode a) ∈ low (V.j T.k) := (low_lit V).mpr (T.decode_mem h)
    symm
    refine internal_ext (T.high h) (good_low (low_good hb)) na nb (T.fixed_face h na) ?_
    intro x hx
    have u := (T.on_key h na).mpr hx
    have lo := T.slice_up u (T.live_fit h na).dt.le
    have eq : V.j (T.decode x) = x := ih _ (s.lower_key ha na u) lo
    have p : mul a x ∈ T.slice.V T.k := s.op h lo
    have e := ih (mul a x) (s.lower_app ha na u) p
    rw [T.decode_op h lo,← mul_lit,eq] at e
    exact e.symm

end ThreeHuge.Almost.Tower
