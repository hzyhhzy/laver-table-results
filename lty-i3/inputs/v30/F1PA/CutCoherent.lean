import F1PA.CutAmbient
/-! Completeness for members descends one board at a time. -/
namespace F1PA.Labels
open F1PA.Sets F1PA.Reading Board LTF.A.Model
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500
variable {X Z M : Type} {r : Z → Z → Prop} {U V z : Z} {a b c d x y : X}
namespace Arena
variable {H : Arena X}

namespace Interpretation
variable {K : Interpretation H r}

structure Coherent (K : Interpretation H r) (b : X) : Prop extends K.Agreement b where
  covers : ∀ (x : H.Cut b), K.good x.val → ∀ z, r z (K.val x.val) → ∃ y, K.names b y z

theorem root (D : Collapse (H.part c) r) (z : Z) : (ambient D z).Coherent c := by
  classical
  refine ⟨base D z,?_⟩
  intro _ _ a _
  obtain ⟨x,g,rfl⟩ := D.onto a
  exact ⟨x.val,x.property,⟨x.property,g⟩,by simp only [ambient,dite_eq_left x.property]⟩

namespace Coherent
variable (B : K.Coherent b)
include B
theorem prev (p : Neighbor H a b) : K.Coherent a := by
  have h := B.toAgreement.prev p
  refine ⟨h,?_⟩
  intro x g z t
  let f := embed p.inside
  obtain ⟨y,u,w,rfl⟩ := B.covers (f x) g z t
  let v : H.Cut b := ⟨y,u⟩
  have e := (B.mem v (f x) w g).mp t
  obtain ⟨l,_,d,q⟩ := p.inclusion.representative ((h.well x).mpr g) e
  have m := (h.well l).mp d
  exact ⟨_,l.property,m,((B.eq v (f l) w m).mpr q).symm⟩

theorem valid (h : K.represents b U) : K.Valid b U := by
  refine ⟨h,?_,B.well,B.eq,B.mem⟩
  intro j e i q
  obtain ⟨x,⟨p,w,rfl⟩,_⟩ := (h _).mp e
  obtain ⟨y,o⟩ := B.covers ⟨x,p⟩ w _ q
  exact (h _).mpr ⟨y,o,trivial⟩

theorem earlier (p : Neighbor H a b) : ∃ U, K.Valid a U ∧ ∃ x, K.names b x U := by
  obtain ⟨s,t,j⟩ := p.inclusion.universe_set
  have v := (B.well s).mp t
  have C := B.prev p
  refine ⟨K.val s.val,C.valid ?_,s.val,s.property,v,rfl⟩
  intro z
  constructor
  · intro d
    obtain ⟨y,u,w,rfl⟩ := B.covers s v z d
    let l : H.Cut b := ⟨y,u⟩
    obtain ⟨x,k,q⟩ := (j l).mp ((B.mem l s w v).mp d)
    have g := (C.well x).mp k
    exact ⟨x.val,⟨x.property,g,((B.eq l (embed p.inside x) w g).mpr q).symm⟩,trivial⟩
  rintro ⟨x,⟨m,g,rfl⟩,_⟩
  let d : H.Cut a := ⟨x,m⟩
  let l := embed p.inside d
  exact (B.mem l s g v).mpr ((j l).mpr ⟨d,(C.well d).mpr g,(B.eq l l g g).mp rfl⟩)
end Coherent
end Interpretation
end Arena
end
end F1PA.Labels
