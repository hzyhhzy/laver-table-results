import YarnI3.WidthData

/-! The domain of the limiting embedding is the rank at the supremum of the internally indexed sequence. Equality with the first upper cutoff is allowed. -/
namespace YarnI3
open F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.B LTF.B.Fm
open LaverReflection (N T Z)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 9800
variable {X Y U : Type} {r : X → X → Prop} {s : Y → Y → Prop} {t : U → U → Prop}

namespace Interval
open LTF.A.Model (Ops IsPA num add S mul lt le pair pow le_refl le_trans zero_le lt_succ_self)
variable {M I : Type} [Ops M] {w v k u b f g x y z l D V : X} {Γ : Scope I X}
  {A : F1PA.Sets.Presentation r w M}

namespace Scheme
variable (D : Scheme A)

structure Peak (D : Scheme A) where
  k : X
  l : X
  v : X
  sup : F1PA.Sets.Supremum A k D.a l
  vf : Level r l v
  atK : ∀ i, At r k (A.bar i) (D.κ i)

theorem peak : Nonempty D.Peak := by
  obtain ⟨k,u,v⟩ := D.sequence D.a
  obtain ⟨l,h⟩ := critical_sup A D.la.1 u (by
    intro i x y f g
    rw [u.1.unique f (v i),u.1.unique g (v (S i))]
    exact D.asc i)
  have t : r l D.b := by
    rcases Ordinal.subset A.U h.limit.1.1 D.la.1 h.below with e|e
    · exact D.lb.1.1 _ D.ab _ e
    exact e.symm ▸ D.ab
  have w := D.lc.1.1 _ D.bc _ t
  obtain ⟨z,o⟩ := D.sourceRank.lower A.U D.lc.1 w
  exact ⟨⟨k,l,z,h,o,v⟩⟩

namespace Peak
variable {D} (B : D.Peak)

theorem at_iff (i : M) (x : X) : At r B.k (A.bar i) x ↔ x = D.κ i :=
  ⟨fun t => B.sup.sequence.1.unique t (B.atK i),fun e => e.symm ▸ B.atK i⟩

theorem above (i : M) : r (D.κ i) B.l :=
  B.sup.sequence.2 _ _ (B.atK i)

theorem rankBelow : Sub r B.v D.base := by
  rcases Ordinal.subset A.U B.sup.limit.1.1 D.la.1 B.sup.below with h|h
  · exact D.baseRank.below A.U D.la.1 h B.vf
  have d := B.vf
  rw [h] at d
  have e := d.unique A.U D.la.1.1 D.baseRank
  rw [e]
  exact fun _ t => t

theorem inside : r B.v D.src := by
  have t : r B.l D.b := by
    rcases Ordinal.subset A.U B.sup.limit.1.1 D.la.1 B.sup.below with e|e
    · exact D.lb.1.1 _ D.ab _ e
    exact e.symm ▸ D.ab
  exact D.sourceRank.member A.U D.lc.1 (D.lc.1.1 _ D.bc _ t) B.vf

theorem big : r w B.l := by
  let i : M := num 0
  have e := D.rank (S i)
  have o := D.la.1.lower (D.low (S i))
  have t := e.member A.U o (D.asc i) (D.rank i)
  have h := (D.frame (S i)).omega_mem t (D.frame i) A.omega
  have m := F1PA.Labels.Arena.Interpretation.Full.omega_ord A.U A.omega
  exact B.sup.limit.1.1 _ (B.above _) _ (e.ord_height A.U o m h)

def chain : F1PA.Sets.Chain A B.l B.v B.k where
  lim := B.sup.limit
  rank := B.vf
  seq := B.sup.sequence
  unbounded := B.sup.cofinal
  asc := by
    intro i x y e f
    rw [(B.at_iff _ _).mp e,(B.at_iff _ _).mp f]
    exact D.asc i
  part := D.part
  isPart := fun i => ⟨_,B.atK i,D.rank i⟩
end Peak

end Scheme

end Interval

end
end YarnI3
