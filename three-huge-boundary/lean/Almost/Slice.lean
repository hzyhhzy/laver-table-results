import Almost.Align
import Almost.Sound
import Almost.Small

noncomputable section
open Cardinal Set
open scoped Classical
set_option linter.unusedSectionVars false
namespace ThreeHuge.Almost.Tower
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]

open Seed Seed.Obj Tree
variable {V : Seed O} (T : Tower V)

def slice : Frame O :=
  ⟨V.Raw,V.base,mul,fun i => low (T.stage i),fun a => T.readFace (label a),
    fun i => clipAt (T.bar i),prior⟩

include T in
theorem wideOk : V.wide.Sound := wide_sound V T.small_tree

theorem slice_at {a : V.Raw} {i : O} (h : i < ⊤) :
    a ∈ T.slice.V i ↔ a ∈ low (T.bar i) := by
  change a ∈ low (T.stage i) ↔ _
  rw [T.at_stage h]

theorem slice_last {a : V.Raw} :
    a ∈ T.slice.V ⊤ ↔ a ∈ low (V.j T.n) := by
  change a ∈ low (T.stage ⊤) ↔ _
  rw [T.top_stage]

theorem slice_up {a : V.Raw} {t z : O} (h : a ∈ T.slice.V t) (hz : t ≤ z) :
    a ∈ T.slice.V z := T.wideOk.up h (T.stage_mono.monotone hz)

theorem slice_top {a : V.Raw} {t : O} (h : a ∈ T.slice.V t) :
    a ∈ T.slice.V ⊤ := T.slice_up h le_top

theorem high {a : V.Raw} {t : O} (h : a ∈ T.slice.V t) : a ∈ low (⊤ : V.Ord) :=
  T.wideOk.up_top (t:=T.stage t) h

theorem live_sync {a : V.Raw} {t : O} (h : a ∈ T.slice.V t) :
    T.Sync (T.slice.read a) (label a) := by
  by_cases ne : a = V.base
  · subst a
    change T.Sync (T.readFace (V.wide.read V.wide.e)) (V.wide.read V.wide.e)
    rw [T.wideOk.unit,T.unit_read]
    exact T.aligned_one
  exact T.clipped (T.wideOk.sound (V.j T.n) a (T.slice_last.mp (T.slice_top h)) ne).fits

theorem live_fit {a : V.Raw} {t : O} (h : a ∈ T.slice.V t) (n : a ≠ V.base) :
    (T.slice.read a).Fits t :=
  (T.live_sync h).down (T.wideOk.sound (T.stage t) a h n).fits

theorem on_key {a : V.Raw} {t : O} (h : a ∈ T.slice.V t) (n : a ≠ V.base) {k : V.Raw} :
    k ∈ T.slice.V (T.slice.read a).d ↔ k ∈ low (label a).d := by
  have p := (T.live_fit h n).dt.trans_le le_top
  rw [T.slice_at p,(T.live_sync h).dom]

theorem slice_proj {a : V.Raw} (h : a ∈ T.slice.V ⊤) (z : O) :
    T.slice.res z a ∈ T.slice.V z := by
  rcases (show z ≤ ⊤ from le_top).eq_or_lt with e|e
  · subst z
    change clipAt (T.bar ⊤) a ∈ T.slice.V ⊤
    rw [T.bar_top,show clipAt (⊤ : V.Ord) a = a from T.wideOk.res_eq (T.high h)]
    exact h
  · exact (T.slice_at e).mpr (T.wideOk.proj (T.high h) _)

theorem slice_rule {a : V.Raw} {t : O} (ha : a ∈ T.slice.V t) (na : a ≠ V.base) :
    T.slice.Sheet t (T.slice.read a) (mul a) (fun z => T.slice.res z a) := by
  have w := T.wideOk.sound (T.stage t) a ha na
  have v := T.live_sync ha
  have fk := T.live_fit ha na
  have key := fun b (hb : b ∈ T.slice.V (T.slice.read a).d) => (T.on_key ha na).mp hb
  have kid : ∀ b ∈ T.slice.V (T.slice.read a).d, mul a b ∈ T.slice.V t :=
    fun b hb => w.child b (key b hb)
  refine ⟨fk,kid,fun z _ => T.slice_proj (T.slice_top ha) z,?_,w.unit,?_,?_,?_,?_,?_,?_⟩
  · intro e b hb
    exact w.rigid (v.crit.symm.trans ((congrArg T.bar e).trans v.dom)) _ (key _ hb)
  · exact fun b h c k => w.hom b (key _ h) c (key _ k)
  · intro b h
    apply T.mono.injective
    rw [(T.live_sync (kid b h)).crit,v.act,(T.live_sync h).crit]
    exact w.crit b (key _ h)
  · intro b h i hi
    apply T.mono.injective
    rw [(T.live_sync (kid b h)).act,v.act,v.act,(T.live_sync h).act]
    exact w.action b (key _ h) _ ((T.mono hi).trans_eq v.dom)
  · intro z hz
    have f := w.view (T.bar z) (T.stages.mpr hz)
    have u := T.live_sync (T.slice_proj (T.slice_top ha) z)
    have lt := fun e => v.crit.symm.trans_lt (T.mono (show (T.slice.read a).c < z from e))
    refine ⟨fun l => f.off ((T.mono.monotone l).trans_eq v.crit),fun l => f.on (lt l),?_,?_,?_⟩
    · exact fun l => T.mono.injective (u.crit.trans ((f.crit (lt l)).trans v.crit.symm))
    · intro l i
      have w' := f.dom (lt l) (T.bar i)
      have e₁ : T.bar (T.slice.read (T.slice.res z a)).d = (V.wide.read (V.wide.res (T.bar z) a)).d := u.dom
      have e₂ : T.bar (T.slice.read a).d = (V.wide.read a).d := v.dom
      have e₃ : T.bar ((T.slice.read a).f i) = (V.wide.read a).f (T.bar i) := v.act i
      rw [← e₁,← e₂,← e₃,T.mono.lt_iff_lt,T.mono.lt_iff_lt,T.mono.lt_iff_lt] at w'
      exact w'
    · intro l i il
      apply T.mono.injective
      rw [u.act,v.act]
      exact f.act (lt l) _ ((T.mono il).trans_eq u.dom)
  · exact fun z hz y hy => w.coh _ (T.stages.mpr hz) _ (T.mono hy)
  · exact fun z hz b h => w.proj _ (T.stages.mpr hz) _ (key _ h)

end ThreeHuge.Almost.Tower
