import ZTruth
/-! Extensional names of labels. We may put both argument places of
    edge into the observational equivalence. -/
set_option autoImplicit false
namespace Zerm

def Board.same (B : Board) (x y : B.D) :=
  B.rel .line x y ∧ B.rel .eqN x y ∧
  ∀ z, (B.edge z x ↔ B.edge z y) ∧ (B.edge x z ↔ B.edge y z)

namespace Road
variable (R : Road)

def obs (i j : Nat) := R.raw.same i j
theorem obsEquiv : Equivalence R.obs where
  refl i := by
    refine ⟨(R.rel .line i i).mpr (Ev.all fun _ => rfl),
      (R.rel .eqN i i).mpr (Ev.all fun _ => rfl),fun _ => ⟨Iff.rfl,Iff.rfl⟩⟩
  symm := by
    intro i j h
    exact ⟨(R.rel .line j i).mpr (((R.rel .line i j).mp h.1).lift fun _ v => Eq.symm v),
      (R.rel .eqN j i).mpr (((R.rel .eqN i j).mp h.2.1).lift fun _ v => Eq.symm v),
      fun x => ⟨(h.2.2 x).1.symm,(h.2.2 x).2.symm⟩⟩
  trans := by
    intro i j k h g
    exact ⟨(R.rel .line i k).mpr ((((R.rel .line i j).mp h.1).both
        ((R.rel .line j k).mp g.1)).lift fun _ v => Eq.trans v.1 v.2),
      (R.rel .eqN i k).mpr ((((R.rel .eqN i j).mp h.2.1).both
        ((R.rel .eqN j k).mp g.2.1)).lift fun _ v => Eq.trans v.1 v.2),
      fun x => ⟨(h.2.2 x).1.trans (g.2.2 x).1,(h.2.2 x).2.trans (g.2.2 x).2⟩⟩

theorem relObs (r : Rel) {i j u v : Nat} (hi : R.obs i j) (hu : R.obs u v) :
    R.Win (.rel r i u) ↔ R.Win (.rel r j v) := by
  have p := ((R.rel .line i j).mp hi.1).both ((R.rel .eqN i j).mp hi.2.1)
  have q := ((R.rel .line u v).mp hu.1).both ((R.rel .eqN u v).mp hu.2.1)
  apply ((p.both q).both ((R.stable r i u).both (R.stable r j v))).elim
  intro n e
  let l := (R.stage n).label
  have a : cell (l i) = cell (l j) := e.1.1.1
  have b : coord (l i) = coord (l j) := e.1.1.2
  have c : cell (l u) = cell (l v) := e.1.2.1
  have d : coord (l u) = coord (l v) := e.1.2.2
  refine e.2.1.trans (Iff.trans ?_ e.2.2.symm)
  change plain r (l i) (l u) ↔ plain r (l j) (l v)
  unfold plain;rw [a,b,c,d]

theorem edgeObs {i j u v : Nat} (hi : R.obs i j) (hu : R.obs u v) :
    R.Win (.edge i u) ↔ R.Win (.edge j v) :=
  (hi.2.2 u).2.trans (hu.2.2 j).1

theorem baseObs {i j : Nat} (u : R.Win (.rel .base i i)) (v : R.Win (.rel .base j j))
    (e : R.num i = R.num j) : R.obs i j := by
  have p : R.Win (.rel .eqN i j) := (R.rel ..).mpr ((R.numEq _ _).mp e)
  have q : R.Win (.rel .eqN j i) := (R.rel ..).mpr ((R.numEq _ _).mp e.symm)
  refine ⟨(R.rel .line i j).mpr ((((R.rel ..).mp u).both ((R.rel ..).mp v)).lift
    fun _ h => Eq.trans h.1 (Eq.symm h.2)),p,?_⟩
  intro k
  exact ⟨⟨fun a => Classical.byContradiction fun l => R.bottomSub u v p k a ((R.flip _).mpr l),
           fun a => Classical.byContradiction fun l => R.bottomSub v u q k a ((R.flip _).mpr l)⟩,
         ⟨fun a => (R.noBaseAbove (R.edgeEarlier i k a) u).elim,
           fun a => (R.noBaseAbove (R.edgeEarlier j k a) v).elim⟩⟩

abbrev Label := Cls R.obs
def nick (i : Nat) : R.Label := Cls.put R.obs i
theorem nickGet (x : R.Label) : R.nick x.get = x := Cls.back _
theorem getObs (i : Nat) : R.obs (R.nick i).get i :=
  (Cls.eq R.obsEquiv _ _).mp (R.nickGet (R.nick i))
noncomputable def labels : Board where
  D := R.Label
  rel r x y := R.Win (.rel r x.get y.get)
  edge x y := R.Win (.edge x.get y.get)

theorem labels_rel (r : Rel) (i j : Nat) :
    R.Win (.rel r i j) ↔ R.labels.rel r (R.nick i) (R.nick j) :=
  (R.relObs r (R.getObs i) (R.getObs j)).symm
theorem labels_edge (i j : Nat) :
    R.Win (.edge i j) ↔ R.labels.edge (R.nick i) (R.nick j) :=
  (R.edgeObs (R.getObs i) (R.getObs j)).symm

theorem labelEq (x y : R.Label) : R.labels.same x y ↔ x = y := by
  have e : R.obs x.get y.get ↔ x = y := by
    have e := Cls.eq R.obsEquiv x.get y.get
    rw [Cls.back,Cls.back] at e
    exact e.symm
  rw [←e]
  constructor
  · intro h
    refine ⟨h.1,h.2.1,?_⟩
    intro i
    have f := R.getObs i
    exact ⟨(f.2.2 x.get).2.symm.trans (((h.2.2 (R.nick i)).1).trans (f.2.2 y.get).2),
      (f.2.2 x.get).1.symm.trans (((h.2.2 (R.nick i)).2).trans (f.2.2 y.get).1)⟩
  · intro h
    exact ⟨h.1,h.2.1,fun z => h.2.2 (Cls.get (r:=R.obs) z)⟩

theorem labels_truth (a : Syn) :
    R.Win a ↔ R.labels.holds a R.nick :=
  (R.truth a).trans (R.raw.cover R.labels R.nick (fun x =>
    ⟨_,R.nickGet (show R.Label from x)⟩) R.labels_rel R.labels_edge a id R.nick (fun _ => rfl))

theorem labels_fill (x : R.Label) (h : ¬R.labels.rel .base x x)
    (a : Syn) (v : Nat → R.Label) :
    ∃ z, R.labels.rel .line z x ∧ ∀ y, R.labels.rel .earlier y z →
      (R.labels.edge z y ↔ R.labels.holds a (push y v)) := by
  let ρ := raise (fun i => (v i).get)
  obtain ⟨i,e,f⟩ := R.fill x.get h (a.rename ρ)
  have q : R.labels.rel .line (R.nick i) (R.nick x.get) := (R.labels_rel ..).mp e
  rw [R.nickGet] at q
  refine ⟨R.nick i,q,?_⟩
  intro y d
  obtain ⟨j,rfl⟩ : ∃ j, R.nick j = y := ⟨_,R.nickGet y⟩
  have u := f j ((R.labels_rel ..).mpr d)
  rw [←(R.labels_edge ..),u,R.labels_truth]
  refine (R.labels.ren _ _ (fun k => R.nick (plug j k)) (plug j) (fun _ => rfl)).trans ?_
  apply R.labels.ren
  rintro (_|k)
  · rfl
  · exact R.nickGet _
end Road
end Zerm
