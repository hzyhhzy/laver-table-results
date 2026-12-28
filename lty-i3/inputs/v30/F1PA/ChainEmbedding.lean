import F1PA.ChainUnion
/-! A map assembled from elementary restrictions on cofinally many
members is elementary on the union, in the exact language of core. -/
namespace F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.A.Model (Ops IsPA num S add le lt lt_succ_self lt_succ le_of_lt le_trans le_refl
  le_of_not_lt lt_of_lt_of_le lt_of_le_of_lt zero_le add_zero zero_add add_succ succ_add
  add_comm lt_trans add_le_add_left le_add_left le_add_right lt_irrefl not_lt_of_le
  zero_or_succ succ_inj)
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500
variable {X M I : Type} {r : X → X → Prop} {w v l k p g f u x y z a b c e j : X}
variable {Γ : Scope I X} [Ops M] {A : Presentation r w M}
variable {i n t m o d : M}

variable {D E Y Z B U V W F H J L N P Q T : X}

namespace Chain
variable (C : Chain A l v k) [IsPA M]


variable {C} (Tg : C.Adjacent)
include Tg

theorem elementary (m : Maps r f v v)
    (g : ∀ i, ∃ n e, le i n ∧ Elem r e (C.part n) (C.part (S n)) ∧
      ∀ x y, At r e x y → At r f x y) : Elem r f v v := by
  refine ⟨m,?_⟩
  intro N d
  obtain ⟨_,_,_,q,_⟩ := g (num 0)
  obtain ⟨L,h⟩ := q.available N d
  obtain ⟨T,z⟩ := large_table Tg d h
  refine ⟨L,T,T,h,z,z,?_⟩
  intro a s
  obtain ⟨i,t⟩ := C.contains d s
  obtain ⟨n,e,u,l,w⟩ := g i
  have b := t.weaken (C.monotone u)
  obtain ⟨L',B,D,h',p,r,y⟩ := l.2 _ d
  have eq := h'.unique A.U h
  subst L'
  obtain ⟨x,k,X,F⟩ := y a b
  refine ⟨x,k.weaken (C.sub _),?_,?_⟩
  · intro i l
    obtain ⟨v,q,g,t,y⟩ := X i l
    exact ⟨_,_,g,t,w _ _ y⟩
  intro i j
  have c := union_truth Tg d h z _ j
  exact (c n _ (C.isPart n) a b B p).symm.trans
    ((F _ j).trans (c _ _ (C.isPart _) x k D r))

end Chain

namespace Grid
variable {G : Grid A} (R : G.Rows m l k) [IsPA M]
include R

theorem final_unique (a : G.finalValue i x y) (b : G.finalValue i x z) : y = z := by
  obtain ⟨s,p⟩ := a
  obtain ⟨t,q⟩ := b
  exact R.unique_act (p (add s t) (le_add_right ..)) (q _ (le_add_left ..))

def Pieces (G : Grid A) (C : Chain A l v k) (i : M) :=
  ∀ d, ∃ n e, le d n ∧ Elem r e (C.part n) (C.part (S n)) ∧
    ∀ x y, At r e x y → G.finalValue i x y

variable {C : Chain A l v k}

theorem limitGraph.maps (d : G.limitGraph v i f) (s : G.Pieces C i) : Maps r f v v := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro q a
    obtain ⟨x,y,h,_,p,_⟩ := (d _).mp a
    exact ⟨_,h,_,p⟩
  · intro x h
    obtain ⟨b,t⟩ := C.cover h
    obtain ⟨n,e,u,k,y⟩ := s b
    obtain ⟨z,o⟩ := k.1.1.get (C.monotone u _ t)
    exact ⟨z,d.read.mpr ⟨h,C.sub _ _ (k.1.2 _ _ o),y _ _ o⟩,
      fun _ g => final_unique R (y _ _ o) (d.read.mp g).2.2⟩
  exact fun _ _ q => (d.read.mp q).2.1

theorem limitGraph.elementary (d : G.limitGraph v i f) (t : C.Adjacent) (s : G.Pieces C i) :
    Elem r f v v := by
  apply Chain.elementary t (d.maps R s)
  intro a
  obtain ⟨n,e,u,k,y⟩ := s a
  exact ⟨n,e,u,k,fun x z q =>
    d.read.mpr ⟨C.sub _ _ (k.1.1.dom q),C.sub _ _ (k.1.2 _ _ q),y x z q⟩⟩

end Grid

end
end F1PA.Sets

