import Almost.SliceOk
import Almost.Profile

noncomputable section
open Cardinal Set
open scoped Classical
set_option linter.unusedSectionVars false
namespace ThreeHuge.Almost.Tower
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]

open Seed Seed.Obj Tree
variable {V : Seed O} (T : Tower V)

/-- Transfer a cut condition, including the invisible indices which are
above every ordinary position of the shorter frame. -/
theorem restore_window {p : Face O} {q : Face V.Ord} (v : T.Sync p q)
    {z : O} {a : V.Raw} (ha : a ∈ T.slice.V z) (hp : p.d < ⊤)
    (h : T.slice.Window p z a (T.slice.read a)) :
    V.wide.Window q (T.bar z) a (label a) := by
  have u := T.live_sync ha
  have lt := fun (l : q.c < T.bar z) => T.mono.lt_iff_lt.mp (v.crit.trans_lt l)
  refine ⟨fun l => h.off (T.mono.le_iff_le.mp (l.trans_eq v.crit.symm)),fun l => h.on (lt l),
    fun l => u.crit.symm.trans ((congrArg T.bar (h.crit (lt l))).trans v.crit),?_,?_⟩
  · intro l i
    rcases lt_or_ge i (V.j T.n) with e|e
    · obtain ⟨x,_,rfl⟩ := T.findBar e
      rw [← u.dom,← v.dom,← v.act,T.mono.lt_iff_lt,T.mono.lt_iff_lt,T.mono.lt_iff_lt]
      exact h.dom (lt l) x
    · have w := (T.live_fit ha (h.on (lt l))).dt.trans_le le_top
      have wd : (label a).d < V.j T.n := (u.dom.symm.trans_le (T.below_top w)).trans_lt (j_mono V T.mn)
      have pd : q.d < V.j T.n := (v.dom.symm.trans_le (T.below_top hp)).trans_lt (j_mono V T.mn)
      exact iff_of_false (not_lt.mpr (wd.le.trans e)) (fun h => h.1.not_ge (pd.le.trans e))
  · intro l i hi
    have w := (T.live_fit ha (h.on (lt l))).dt.trans_le le_top
    obtain ⟨x,_,rfl⟩ := T.under
      (hi.trans_eq (u.dom.symm.trans (T.at_stage w).symm))
    exact (u.act x).symm.trans
      ((congrArg T.bar (h.act (lt l) _ (T.mono.lt_iff_lt.mp (hi.trans_eq u.dom.symm)))).trans (v.act _))

theorem restore {p : Face O} {q : Face V.Ord} {t : O} (_ht : t < V.s)
    {g : V.Raw → V.Raw} {r : V.Ord → V.Raw}
    (u : T.Sync p q) (f : q.Fits (T.stage t))
    (h : T.slice.Sheet t p g (fun i => r (T.bar i))) :
    V.wide.Sheet (T.stage t) q g r := by
  have dt := h.fits.dt.trans_le le_top
  have key : ∀ b ∈ low q.d, b ∈ T.slice.V p.d := by
    intro b hb
    apply (T.slice_at dt).mpr
    rwa [u.dom]
  have lower := fun z (hz : z < t) => T.at_stage (hz.trans_le le_top)
  refine ⟨f,fun b hb => h.child b (key _ hb),?_,?_,h.unit,
    fun b hb c hc => h.hom _ (key _ hb) _ (key _ hc),?_,?_,?_,?_,?_⟩
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := T.under hz
    exact (T.slice_at (hi.trans_le le_top)).mp (h.cuts _ hi)
  · intro e b hb
    exact h.rigid (T.mono.injective (u.crit.trans (e.trans u.dom.symm))) _ (key _ hb)
  · intro b hb
    have v := key b hb
    change (label (g b)).c = q.f (label b).c
    rw [← (T.live_sync (h.child _ v)).crit,← (T.live_sync v).crit,← u.act]
    exact congrArg T.bar (h.crit _ v)
  · intro b hb i hi
    have v := key b hb
    obtain ⟨y,_,rfl⟩ := T.under (hi.trans f.dt)
    have l := T.mono.lt_iff_lt.mp (hi.trans_eq u.dom.symm)
    change (label (g b)).f (q.f (T.bar y)) = q.f ((label b).f (T.bar y))
    rw [← u.act,← (T.live_sync (h.child _ v)).act,← (T.live_sync v).act,← u.act]
    exact congrArg T.bar (h.action _ v _ l)
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := T.under hz
    exact T.restore_window u (h.cuts _ hi) dt (h.view _ hi)
  · intro z hz y hy
    obtain ⟨i,hi,rfl⟩ := T.under hz
    obtain ⟨j,hj,rfl⟩ := T.under (hy.trans_eq (lower _ hi).symm)
    exact h.coh _ hi _ hj
  · intro z hz b hb
    obtain ⟨i,hi,rfl⟩ := T.under hz
    exact h.proj _ hi _ (key _ hb)

end ThreeHuge.Almost.Tower
