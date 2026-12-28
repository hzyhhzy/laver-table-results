import F1PA.FiniteTests

/-! Elementarity for graph membership and domain, derived from the
actual coded syntax and the two satisfaction tables. -/
namespace F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.B.Fm (setAt)
open LTF.A.Model (Ops IsPA num S le lt)
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 4500
variable {X M : Type} [Ops M] {r : X → X → Prop} {w v l k p g f u x y z a b c e j : X}
variable {n i h : Nat} {s t : Nat → X}

def PairIn (r : X → X → Prop) (v p x y : X) :=
  ∀ a, r a v → (r a p ↔ a = x ∨ a = y)
def InGraph (r : X → X → Prop) (v f x y : X) :=
  ∃ p, r p v ∧ r p f ∧ ∃ a, r a v ∧ ∃ b, r b v ∧
    PairIn r v a x x ∧ PairIn r v b x y ∧ PairIn r v p a b

theorem PairIn.exact (T : Trans r v) (hp : r p v) (hx : r x v) (hy : r y v) :
    PairIn r v p x y ↔ Pair r p x y := by
  refine ⟨fun d z => ?_,fun d z _ => d z⟩
  constructor
  · exact fun h => (d z (T _ hp z h)).mp h
  · rintro (rfl|rfl)
    · exact (d _ hx).mpr (.inl rfl)
    · exact (d _ hy).mpr (.inr rfl)

theorem InGraph.exact (T : Trans r v) (hf : r f v) (hx : r x v) (hy : r y v) :
    InGraph r v f x y ↔ At r f x y := by
  constructor
  · rintro ⟨p,hp,q,a,ha,b,hb,k,m,d⟩
    exact ⟨p,q,a,b,(PairIn.exact T ha hx hx).mp k,(PairIn.exact T hb hx hy).mp m,
      (PairIn.exact T hp ha hb).mp d⟩
  · rintro ⟨p,q,a,b,k,m,d⟩
    have hp := T _ hf _ q
    have ha := T _ hp _ d.left
    have hb := T _ hp _ d.right
    exact ⟨p,hp,q,a,ha,b,hb,(PairIn.exact T ha hx hx).mpr k,(PairIn.exact T hb hx hy).mpr m,
      (PairIn.exact T hp ha hb).mpr d⟩

theorem At.value_mem (T : Trans r v) (hf : r f v) (d : At r f x y) : r y v := by
  obtain ⟨p,q,a,b,_,m,g⟩ := d
  exact T _ (T _ (T _ hf _ q) _ g.right) _ m.right

namespace Presentation
variable [IsPA M] (A : Presentation r w M)
open Test in
theorem pair_test {a b c : Nat} (pa : a < 6) (pb : b < 6) (pc : c < 6) :
    A.Test 7 (fun V s => PairIn r V (s a) (s b) (s c)) := by
  have g := ((Test.mem A (by decide : 6 < 7) (Nat.lt_succ_of_lt pa)).iff
    ((Test.eq A (by decide : 6 < 7) (Nat.lt_succ_of_lt pb)).either
      (Test.eq A (by decide : 6 < 7) (Nat.lt_succ_of_lt pc)))).all (by decide : 6 < 7)
  apply g.change
  intro V s
  simp [PairIn,setAt,Nat.ne_of_lt pa,Nat.ne_of_lt pb,Nat.ne_of_lt pc]

theorem graph_test :
    A.Test 7 (fun V s => InGraph r V (s 0) (s 1) (s 2)) := by
  have e := A.pair_test (by decide : 4 < 6) (by decide : 1 < 6) (by decide : 1 < 6)
  have f := A.pair_test (by decide : 5 < 6) (by decide : 1 < 6) (by decide : 2 < 6)
  have p := A.pair_test (by decide : 3 < 6) (by decide : 4 < 6) (by decide : 5 < 6)
  have q := ((e.both (f.both p)).ex (by decide : 5 < 7)).ex (by decide : 4 < 7)
  have a := ((Test.mem A (by decide : 3 < 7) (by decide : 0 < 7)).both q).ex (by decide : 3 < 7)
  apply a.change
  intro V s
  simp [InGraph,setAt]

theorem domain_test :
    A.Test 7 (fun V s => ∃ y, r y V ∧ InGraph r V (s 0) (s 1) y) := by
  apply (A.graph_test.ex (by decide : 2 < 7)).change
  intro V s
  simp [setAt]

def three (f a b : X) (i : Nat) := if i = 0 then f else if i = 1 then a else b
omit [IsPA M] in
theorem at_three {d : X} (hf : At r e f d) (hx : At r e x a) (hy : At r e y b) (i : Nat) :
    At r e (three f x y i) (three d a b i) := by
  unfold three; split
  · exact hf
  split
  · exact hx
  exact hy

include A in
theorem at_transfer {d : X} (T : Trans r v) (E : Elem r e v v)
    (hf : At r e f d) (hx : At r e x a) (hy : At r e y b) : At r f x y ↔ At r d a b := by
  have h := A.graph_test.transfer (s:=three f x y) (t:=three d a b) E
    (fun i _ => at_three hf hx hy i)
  exact (InGraph.exact T (E.1.1.dom hf) (E.1.1.dom hx) (E.1.1.dom hy)).symm.trans
    (h.trans (InGraph.exact T (E.1.2 _ _ hf) (E.1.2 _ _ hx) (E.1.2 _ _ hy)))

include A in
theorem domain_pull {d : X} (T : Trans r v) (E : Elem r e v v)
    (hf : At r e f d) (hx : At r e x a) (hy : At r d a b) : ∃ y, At r f x y := by
  have h := A.domain_test.transfer (s:=three f x x) (t:=three d a a) E
    (fun i _ => at_three hf hx hx i)
  have bv := hy.value_mem T (E.1.2 _ _ hf)
  obtain ⟨y,yv,g⟩ := h.mpr ⟨b,bv,(InGraph.exact T (E.1.2 _ _ hf)
    (E.1.2 _ _ hx) bv).mpr hy⟩
  exact ⟨y,(InGraph.exact T (E.1.1.dom hf) (E.1.1.dom hx) yv).mp g⟩

/- The term j(f) may have elements that are not pointwise images.
Use the existence of a pair in the union to reflect domain membership,
and then use the function law to identify its value. -/
include A in
theorem commute (T : Trans r v) (E : Elem r j v v)
    (F : Fn r f v) (G : Fn r g v) (L : Applied r l j f g)
    (hx : At r j x a) (hy : At r j y b) (h : At r f x y) : At r g a b := by
  obtain ⟨t,p,hp,op⟩ := G.get (E.1.2 _ _ hx)
  obtain ⟨i,il,D,m,u,lev,R,ju,pu⟩ := (L p).mp hp
  obtain ⟨z,hz⟩ := A.domain_pull T E ju hx (show At r u a t from ⟨p,pu,op⟩)
  have eq := F.unique (R.2 _ _ hz) h
  subst z
  obtain ⟨q,hq,pair⟩ := (A.at_transfer T E ju hx hy).mp hz
  exact ⟨q,(L q).mpr ⟨i,il,D,m,u,lev,R,ju,hq⟩,pair⟩

end Presentation
end
end F1PA.Sets
