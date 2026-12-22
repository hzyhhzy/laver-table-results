import Almost.Lift
import Almost.Row
import Almost.Calc

noncomputable section
open Cardinal Set
open scoped Classical
set_option linter.unusedSectionVars false
namespace ThreeHuge.Almost.Tower
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]

open Tree Seed Seed.Obj
variable {V : Seed O} (T : Tower V) {t z : O} {a b : V.Raw}

structure Actor (t : O) (a : V.Raw) : Prop where
  mem : a ∈ low (V.j t)
  ne : a ≠ V.base
  face : label a = T.J t
  row : ∀ b ∈ low (T.bar t), mul a b = T.image b

theorem fits_inside (ht : T.n ≤ t) (ts : t < V.s) : (T.J t).Fits (V.j t) := by
  have p := T.fit_j ht ts
  exact ⟨p.cd,(T.lt_m ts).trans (j_mono V (T.mn.trans_le ht)),fun i l =>
    (T.j_cut ts _).mp l,p.stop,p.fixed,p.mono,p.crosses⟩

theorem exists_actor (ht : T.n ≤ t) (ts : t < V.s) :
    ∃ a, T.Actor t a := by
  obtain ⟨p,g,q,eq,m⟩ := T.has_jump ht ts
  have f : (profile p).Fits (V.j t) := q.symm ▸ T.fits_inside ht ts
  have range : ∀ b ∈ low (profile p).d, g.app b ∈ low (V.j t) := by
    rw [q]
    intro b hb
    rw [eq _ hb]
    exact T.image_mem ((T.slice_at (ts.trans T.endpt.lt)).mpr hb)
  obtain ⟨a,u,n,e,w⟩ := internal_row T.small_tree m f range
  rw [q] at w
  exact ⟨a,u,n,e.trans q,fun b h => (w b h).trans (eq b h)⟩

variable {T}
theorem Actor.crit (v : T.Actor t a) : (label a).c = T.bar T.k :=
  congrArg Face.c v.face

theorem Actor.dom (v : T.Actor t a) : (label a).d = T.bar t :=
  congrArg Face.d v.face

theorem Actor.full {i : V.Ord} (v : T.Actor t a) (hb : b ∈ low i) :
    mul a b = T.image (clipAt (T.bar t) b) :=
  (op_reduce v.mem v.ne hb v.dom.le).symm.trans (v.row _ (clip_low hb _))

theorem Actor.unique (v : T.Actor t a) (w : T.Actor t b) : a = b := by
  refine internal_ext (good_up v.mem) (good_up w.mem) v.ne w.ne (v.face.trans w.face.symm) ?_
  rw [v.dom]
  exact fun k h => (v.row _ h).trans (w.row _ h).symm

theorem Actor.project (v : T.Actor t a) (ts : t < V.s) (nz : T.n ≤ z) (zt : z ≤ t) :
    T.Actor z (clipAt (V.j z) a) := by
  let b := clipAt (V.j z) a
  have ks := T.below_J nz
  have k : (label a).c < V.j z := v.crit.trans_lt ks
  have zt' : z < V.s := zt.trans_lt ts
  have v₀ := T.wideOk.sound _ _ (good_up v.mem) v.ne
  have jz : V.j z < (⊤ : V.Ord) := (j_mono V) (zt'.trans T.endpt.lt)
  have w : V.wide.Window (label a) (V.j z) b (label b) := v₀.view _ jz
  have ne : b ≠ V.base := w.on k
  have dom : ∀ i, i < (label b).d ↔ i < T.bar z := by
    intro i
    have e := w.dom k i
    rw [v.face] at e
    rw [e, ← T.j_lower ts zt]
    exact and_iff_right_of_imp (fun h => h.trans_le (T.mono.monotone zt))
  have de : (label b).d = T.bar z := le_antisymm
    (le_of_not_gt fun e => (lt_irrefl _) ((dom _).mp e))
    (le_of_not_gt fun e => (lt_irrefl _) ((dom _).mpr e))
  refine ⟨clip_low v.mem _,ne,face_ext de ((w.crit k).trans v.crit) ?_,?_⟩
  · intro i
    rcases lt_or_ge i (T.bar z) with hi|hi
    · obtain ⟨x,hx,rfl⟩ := T.before zt' hi
      have eq := w.act k (T.bar x) ((dom _).mpr hi)
      rw [v.face,T.ju (hx.trans_le zt)] at eq
      exact eq.trans (T.ju hx).symm
    · have rules := (T.wideOk.sound _ b (clip_low v.mem (V.j z)) ne).fits
      exact (rules.stop _ (de.trans_le hi)).trans (T.joff hi).symm
  · intro x hx
    have lowx := monotone_low hx (T.mono.monotone zt)
    have xz := monotone_low hx T.ge
    have r := clip_mul v.mem hx (V.j z)
    rw [v.row _ lowx,Seed.clip_eq xz,Seed.clip_eq (T.image_mem
      ((T.slice_at (zt'.trans T.endpt.lt)).mpr hx))] at r
    exact r.symm

end ThreeHuge.Almost.Tower
