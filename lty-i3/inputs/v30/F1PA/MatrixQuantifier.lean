import F1PA.MatrixDP
/-! The availability interval includes the endpoint, even if the
quantifier itself is empty. Collection is performed on that full interval. -/
namespace F1PA.Reading.Matrix
open LTF.A.Model LTF.A.Model.Cutoff
open LTF.A.Model.Sequence (Prov tag)
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000
variable {M : Type} [Ops M]
variable {a b c d e f g h i j k l n m x y z q t u v w p r s B : M}

variable [IsPA M] {P : M → Prop}

def Range (a y v B : M) (P : M → Prop) :=
  ∀ i, lt i (S v) → Marked y (pair i a) B (P i)

theorem interval (d : Definable₂ (fun i B => Marked y (pair i a) B (P i)))
    (h : ∀ i, Verdict y (pair i a) (P i)) (v : M) : Large (fun B => Range a y v B P) :=
  collect (S v) _ d (fun i => (h i).1)

theorem Range.info (r : Range a y v B P) (e : Closed B s u) :
    Ready B s a y v ∧ ∀ i, lt i v → (mark u y (pair i a) ↔ P i) := by
  constructor
  · exact fun i p => ⟨(r i p).2.1,((r i p).2.2 s u e).1⟩
  exact fun i p => ((r i (lt_succ.mpr (.inl p))).2.2 s u e).2

theorem info_small (r : ∀ i, Verdict y (pair i a) (P i))
    (t : Accurate B B s u) (k : lt y B) (p : Ready B s a y v) :
    ∀ i, lt i v → (mark u y (pair i a) ↔ P i) := by
  intro i g
  obtain ⟨w,l⟩ := p i (lt_succ.mpr (.inl g))
  exact (r i).2 _ _ _ k w t l

theorem Verdict.all (d : Definable₂ (fun i B => Marked y (pair i a) B (P i)))
    (h : Term x a v) (r : ∀ i, Verdict y (pair i a) (P i)) :
    Verdict (node 11 x y) a (∀ i, lt i v → P i) := by
  constructor
  · apply (((interval d r v).both h).both ((Large.bound (node 11 x y)).both (Large.bound a))).map
    rintro B ⟨⟨l,k⟩,g,z⟩
    have w := lt_trans (node_right ..) g
    refine ⟨g,z,fun s u t => ?_⟩
    obtain ⟨j,f⟩ := l.info t
    have m := (((t _ z).2 _ k.1 _ w).2.2 v k j).1 g
    exact ⟨m.1,m.2.trans (forall_congr' fun i => imp_congr_right (f i))⟩
  intro B s u g z t m
  obtain ⟨j,k,l,_⟩ := entry_all.mp ((t _ _ g g z).1.mp m)
  rw [h.unique k]
  have w := lt_trans (node_right ..) g
  have f := info_small r t w l
  exact ((((t.closed _ z).2 _ k.1 _ w).2.2 j k l).1 g).2.trans
    (forall_congr' fun i => imp_congr_right (f i))

theorem Verdict.ex (d : Definable₂ (fun i B => Marked y (pair i a) B (P i)))
    (h : Term x a v) (r : ∀ i, Verdict y (pair i a) (P i)) :
    Verdict (node 12 x y) a (∃ i, lt i v ∧ P i) := by
  constructor
  · apply (((interval d r v).both h).both ((Large.bound (node 12 x y)).both (Large.bound a))).map
    rintro B ⟨⟨l,k⟩,g,z⟩
    have w := lt_trans (node_right ..) g
    refine ⟨g,z,fun s u t => ?_⟩
    obtain ⟨j,f⟩ := l.info t
    have m := (((t _ z).2 _ k.1 _ w).2.2 v k j).2 g
    exact ⟨m.1,m.2.trans (exists_congr fun i => and_congr_right (f i))⟩
  intro B s u g z t m
  obtain ⟨j,k,l,_⟩ := entry_ex.mp ((t _ _ g g z).1.mp m)
  rw [h.unique k]
  have w := lt_trans (node_right ..) g
  have f := info_small r t w l
  exact ((((t.closed _ z).2 _ k.1 _ w).2.2 j k l).2 g).2.trans
    (exists_congr fun i => and_congr_right (f i))

namespace Agree
theorem of_common {P : Prop} (d : Verdict p s P) (e : Verdict q t P) : Agree p s q t :=
  ⟨d.change e.exact.symm,e.change e.exact.symm⟩

theorem quant (l : Twin x s z t) (r : ∀ i, Agree y (pair i s) w (pair i t))
    (e : Sequence.Same p q x y z w 11 ∨ Sequence.Same p q x y z w 12) :
    Agree p s q t := by
  obtain ⟨v,a,b⟩ := l
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact of_common (Verdict.all (two_def y s w t) a (fun i => (r i).1))
      (Verdict.all (two_def w t w t) b (fun i => (r i).2))
  exact of_common (Verdict.ex (two_def y s w t) a (fun i => (r i).1))
    (Verdict.ex (two_def w t w t) b (fun i => (r i).2))

end Agree

end
end F1PA.Reading.Matrix

