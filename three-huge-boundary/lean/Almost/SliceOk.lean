import Almost.Slice

noncomputable section
open Cardinal Set
open scoped Classical
set_option linter.unusedSectionVars false
namespace ThreeHuge.Almost.Tower
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]

open Seed Seed.Obj Tree
variable {V : Seed O} (T : Tower V)

theorem label_eq {a b : V.Raw} (ha : a ∈ T.slice.V ⊤)
    (hb : b ∈ T.slice.V ⊤) (na : a ≠ V.base) (nb : b ≠ V.base)
    (e : T.slice.read a = T.slice.read b) : label a = label b := by
  have u := T.live_sync ha
  have w := T.live_sync hb
  have p := (T.wideOk.sound (V.j T.n) _ (T.slice_last.mp ha) na).fits
  have q := (T.wideOk.sound (V.j T.n) _ (T.slice_last.mp hb) nb).fits
  rw [e] at u
  refine face_ext (u.dom.symm.trans w.dom) (u.crit.symm.trans w.crit) ?_
  intro i
  rcases lt_or_ge i (V.j T.n) with l|l
  · obtain ⟨y,_,rfl⟩ := T.findBar l
    exact (u.act _).symm.trans (w.act _)
  · exact (p.stop _ (p.dt.le.trans l)).trans (q.stop _ (q.dt.le.trans l)).symm

theorem slice_ok : T.slice.Sound := by
  have v := T.wideOk
  refine ⟨v.wf,fun t => v.mem (T.stage t),?_,v.left,fun t => v.clear (T.bar t),
    fun h z => T.slice_up h z,?_,fun h z => T.slice_proj h z,?_,?_,?_,?_,?_,?_⟩
  · change T.readFace (V.wide.read V.wide.e) = _
    rw [v.unit,T.unit_read]
  · intro a b t h k
    exact v.op (t:=T.stage t) h k
  · intro a z h
    exact v.res_eq (v.up (y:=T.stage z) h (T.stage_le z))
  · exact fun _ _ h n => T.slice_rule h n
  · intro a ha b hb na nb e f
    refine v.ext a (T.high ha) b (T.high hb) na nb (T.label_eq ha hb na nb e) ?_
    exact fun k hk => f _ ((T.on_key ha na).mpr hk)
  · intro a b h n e
    exact v.lower_key (T.high h) n ((T.on_key h n).mp e)
  · intro a b h n e
    exact v.lower_app (T.high h) n ((T.on_key h n).mp e)
  · intro a b h n e
    change mul a (clipAt (T.bar (T.slice.read a).d) b) = mul a b
    rw [(T.live_sync h).dom]
    exact v.reduce (T.high h) n (T.high e)

end ThreeHuge.Almost.Tower
