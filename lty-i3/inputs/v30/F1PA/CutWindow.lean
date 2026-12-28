import F1PA.CutReflect
import F1PA.OldRank
/-! Produce the four rank segments and one further cut for
collection from a window of adjacent label inclusions. -/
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

open LTF.B (Fm)
open LTF.B.Fm (Holds)


theorem full_root (D : Collapse (H.part c) r) (z : Z) : (ambient D z).Full c := by
  classical
  refine ⟨root D z,?_⟩
  intro s t p
  exact D.test (fun i => ⟨t i,by simp only [ambient,dite_eq_left (s i).property]⟩) p

structure Band (K : Interpretation H r) (l c d e j : X) : Prop where
  outer : ∃ V, K.Valid j V
  full : K.Full j
  p : Neighbor H l c
  q : Neighbor H c d
  s : Neighbor H d e
  t : Neighbor H e j
  nonempty : Nonempty (H.Cut l)

variable {l e j : X}
structure Window (K : Interpretation H r) (l c d e j : X) where
  T : Tower K
  before : T.lo = l
  src : T.c = c
  dst : T.d = d
  upper : T.e = e
  complete : K.Full T.c
  frame : Frame r T.src
  small : r T.small T.src
  rich : (H.part T.c).Rich
  collect : (∃ U, K.Valid j U) ∧ H.Within T.e j

theorem Band.build (b : Band K l c d e j) (u : LTF.HUGE.Standard.PureZF r) :
    Nonempty (Window K l c d e j) := by
  obtain ⟨V,J⟩ := b.outer
  obtain ⟨x⟩ := b.nonempty
  have E := b.full.prev b.t
  have D := E.prev b.s
  have C := D.prev b.q
  obtain ⟨top,h,_⟩ := b.full.lower b.t J
  obtain ⟨dst,k,_⟩ := E.lower b.s h
  obtain ⟨src,m,r'⟩ := D.lower b.q k
  obtain ⟨low,p,i⟩ := C.lower b.p m
  let y := embed b.p.inside x
  let z := embed b.q.inside y
  let T : Tower K := ⟨l,c,d,e,low,src,dst,top,p,m,k,h,b.p.inside,b.q.inside,b.s.inside,
    r',D.frame u k b.s.inclusion.small z,E.frame u h b.t.inclusion.small (embed b.s.inside z)⟩
  exact ⟨T,rfl,rfl,rfl,rfl,C,C.frame u m b.q.inclusion.small y,i,b.q.inclusion.small,
    ⟨V,J⟩,b.t.inside⟩
end Interpretation
end Arena
end
end F1PA.Labels
