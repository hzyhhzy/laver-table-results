import Almost.Coordinates

noncomputable section
open Cardinal Set
open scoped Classical
set_option linter.unusedSectionVars false
namespace ThreeHuge.Almost.Tower
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]

open Seed Seed.Obj Tree
variable {V : Seed O} (T : Tower V)

/-- A face is compared only at genuine positions and at saturation. -/
structure Sync (p : Face O) (q : Face V.Ord) : Prop where
  dom : T.bar p.d = q.d
  crit : T.bar p.c = q.c
  act : ∀ i, T.bar (p.f i) = q.f (T.bar i)

def readFace (q : Face V.Ord) : Face O :=
  ⟨T.unbar q.d,T.unbar q.c,fun i => T.unbar (q.f (T.bar i))⟩

variable {T} {p : Face O} {q : Face V.Ord} {t : O}

theorem Sync.down (r : T.Sync p q) (h : q.Fits (T.stage t)) : p.Fits t := by
  have hdt := T.stages.mp (r.dom.trans_lt h.dt)
  have into (i : O) (hi : i < p.d) : T.bar i < q.d := (T.mono hi).trans_eq r.dom
  refine ⟨T.mono.le_iff_le.mp (r.crit.trans_le (h.cd.trans_eq r.dom.symm)),hdt,
    fun i hi => T.stages.mp ((r.act i).trans_lt (h.into _ (into i hi))),?_,?_,?_,?_⟩
  · intro i hi
    exact T.mono.injective ((r.act i).trans
      ((h.stop _ (r.dom.symm.trans_le (T.mono.monotone hi))).trans T.bar_top.symm))
  · intro i hi
    exact T.mono.injective ((r.act i).trans (h.fixed _ ((T.mono hi).trans_eq r.crit)))
  · intro i j e l
    exact T.mono.lt_iff_lt.mp ((r.act i).trans_lt
      ((h.mono _ _ (T.mono e) (into _ l)).trans_eq (r.act j).symm))
  · intro z hz vz
    have g := (T.mono.monotone vz).trans_eq r.dom
    obtain ⟨a,e,w⟩ := h.crosses (T.bar z) (r.crit.symm.trans_lt (T.mono hz)) g
    obtain ⟨i,_,rfl⟩ := T.under (e.trans (g.trans_lt h.dt))
    exact ⟨i,T.mono.lt_iff_lt.mp e,T.mono.le_iff_le.mp (w.trans_eq (r.act i).symm)⟩

theorem Sync.up (r : T.Sync p q) (h : p.Fits t)
    (off : ∀ i, q.d ≤ i → q.f i = ⊤) : q.Fits (T.stage t) := by
  have d := r.dom.symm.trans_lt (T.stages.mpr h.dt)
  refine ⟨r.crit.symm.trans_le ((T.mono.monotone h.cd).trans_eq r.dom),d,?_,off,?_,?_,?_⟩
  · intro i hi
    obtain ⟨j,_,rfl⟩ := T.under (hi.trans d)
    exact (r.act _).symm.trans_lt (T.stages.mpr (h.into _ (T.mono.lt_iff_lt.mp (hi.trans_eq r.dom.symm))))
  · intro i hi
    have f := hi.trans_eq r.crit.symm
    obtain ⟨j,_,rfl⟩ := T.under ((f.trans_le (T.mono.monotone h.cd)).trans (r.dom.trans_lt d))
    exact (r.act _).symm.trans (congrArg T.bar (h.fixed _ (T.mono.lt_iff_lt.mp f)))
  · intro i j hi hj
    obtain ⟨b,_,rfl⟩ := T.under (hj.trans d)
    obtain ⟨a,_,rfl⟩ := T.under ((hi.trans hj).trans d)
    rw [← r.act,← r.act]
    exact T.mono (h.mono _ _ (T.mono.lt_iff_lt.mp hi) (T.mono.lt_iff_lt.mp (hj.trans_eq r.dom.symm)))
  · intro z hz vz
    obtain ⟨x,_,rfl⟩ := T.under (vz.trans_lt d)
    obtain ⟨i,hi,y⟩ := h.crosses x (T.mono.lt_iff_lt.mp (r.crit.trans_lt hz))
      (T.mono.le_iff_le.mp (vz.trans_eq r.dom.symm))
    exact ⟨T.bar i,T.mono hi,(T.mono.monotone y).trans_eq (r.act i)⟩

theorem Sync.read (r : T.Sync p q) : T.readFace q = p :=
  face_ext ((congrArg T.unbar r.dom.symm).trans (T.back _))
    ((congrArg T.unbar r.crit.symm).trans (T.back _))
    (fun i => (congrArg T.unbar (r.act i).symm).trans (T.back _))

variable (T)
theorem clipped {q : Face V.Ord} (h : q.Fits (V.j T.n)) : T.Sync (T.readFace q) q := by
  refine ⟨T.forward h.dt,T.forward (h.cd.trans_lt h.dt),?_⟩
  intro i
  change T.bar (T.unbar (q.f (T.bar i))) = _
  rcases lt_or_ge (T.bar i) q.d with e|e
  · exact T.forward (h.into _ e)
  · rw [h.stop _ e,T.down_top,T.bar_top]

theorem unit_read : T.readFace Face.one = Face.one :=
  face_ext T.down_top T.down_top (fun i => T.back i)

theorem aligned_one : T.Sync Face.one Face.one :=
  ⟨T.bar_top,T.bar_top,fun _ => rfl⟩

theorem scarce {a : V.Ord} (ha : a ≤ V.j T.m) :
    ∃ i, i ≤ V.s ∧ T.bar i = a := by
  rcases ha.eq_or_lt with h|h
  · exact ⟨_,le_rfl,T.bar_s.trans h.symm⟩
  obtain ⟨i,t,e⟩ := T.through h
  exact ⟨_,t.le,e⟩

end ThreeHuge.Almost.Tower
