import F1PA.SegmentValue
/-! A record before and after transport. The input is pointwise data
on actual representatives. No relation between the two restricted
graphs is assumed. -/
namespace F1PA.Labels
open F1PA.Sets
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
variable {X Y Z : Type} {x y z a b c d u v s t p q w : X}
variable {r : Z → Z → Prop} {D E U V g h : Z}
open Board


variable {F G P J K : Z}

structure ReadingPair (r : Z → Z → Prop) (U V D E P F G : Z) where
  Small : Type
  Big : Type
  B : Board Small
  C : Board Big
  old : Segment B r U
  new : Segment C r V
  lift : Small → Big
  low : Small → Small → Prop
  high : Big → Big → Prop
  preserves : B.Elementary C lift low high
  acts : ∀ a, B.W a → At r P (old.val a) (new.val (lift a))
  source : ∀ z, r z D → ∃ x y, B.W x ∧ B.W y ∧ old.val x = z ∧
    low x y ∧ At r F z (old.val y)
  target : ∀ x y, C.W x → C.W y → r (new.val x) E → high x y → At r G (new.val x) (new.val y)

namespace ReadingPair
variable (R : ReadingPair r U V D E P F G)

theorem encode (f : Fn r F U) (j : Restricted r F D J)
    {d a : R.Small} (b : R.B.W d) (c : R.B.W a) (q : R.old.val d = D)
    (t : R.old.val a = J) : R.B.Witnesses R.low d a := by
  intro z w h
  have e := (R.old.mem w b).mpr h
  rw [q] at e
  obtain ⟨x,y,p,l,u,m,k⟩ := R.source _ e
  refine ⟨_,_,p,l,(R.old.eq p w).mp u,m,(R.old.value c p l).mpr ?_⟩
  rw [t,u]
  exact (j.at_iff f e).mpr k

theorem decode {d a : R.Big} (b : R.C.W d) (c : R.C.W a) (q : R.new.val d = E)
    (t : R.new.val a = K) (j : Fn r K E) (m : R.C.Witnesses R.high d a) :
    Restricted r G E K := by
  refine ⟨j,?_⟩
  intro z u h
  have e := j.dom h
  obtain ⟨i,w,rfl⟩ := R.new.child b (q.symm ▸ e : r z (R.new.val d))
  obtain ⟨x,y,p,l,n,f,g⟩ := m i w ((R.new.mem w b).mp (q.symm ▸ e))
  have v := (R.new.eq p w).mpr n
  have k := (R.new.value c p l).mp g
  rw [t,v] at k
  have o := R.target x y p l (v.symm ▸ e) f
  rw [v,← j.unique h k] at o
  exact o

include R
theorem transport (p : Fn r P U) (f : Fn r F U) (d : At r P D E)
    (u : At r P J K) (j : Restricted r F D J) (k : Fn r K E) : Restricted r G E K := by
  obtain ⟨x,b,q⟩ := R.old.onto _ (p.dom d)
  obtain ⟨y,c,t⟩ := R.old.onto _ (p.dom u)
  have a := R.acts x b
  have z := R.acts y c
  rw [q] at a
  rw [t] at z
  exact R.decode ((R.preserves.well x).mp b) ((R.preserves.well y).mp c)
    (p.unique a d) (p.unique z u) k
    ((R.preserves.witnesses x y).mp (R.encode f j b c q t))

end ReadingPair
end
end F1PA.Labels
