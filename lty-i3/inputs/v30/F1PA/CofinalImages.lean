import F1PA.RowStability
/-! Recover the literal union-of-images definition of application
from cofinal whole-graph images. In particular no preimage of an
arbitrary new argument is chosen. -/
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


variable {q B D E Y Z : X}

theorem Restricted.subgraph (U : PureZF r) (h : Restricted r f D g) : Sub r g f := by
  intro z a
  obtain ⟨x,_,y,e⟩ := h.1.1 _ a
  exact (e.entry U _).mpr (h.2 x y ⟨_,a,e⟩)

theorem Restricted.nested (U : PureZF r) (F : Fn r f v)
    (s : Restricted r f D g) (t : Restricted r f E p) (u : Sub r D E) : Sub r g p := by
  intro z a
  obtain ⟨x,b,y,e⟩ := s.1.1 _ a
  exact (e.entry U _).mpr ((t.at_iff F (u _ b)).mpr (s.2 _ _ ⟨_,a,e⟩))

def Images (r : X → X → Prop) (l j f g : X) :=
  ∀ a B, r a l → Level r a B → ∃ d D E u t, r d l ∧ Level r d D ∧
    Sub r B D ∧ Sub r B E ∧ Restricted r f D u ∧ At r j u t ∧ Restricted r g E t

theorem Images.application [IsPA M] (A : Presentation r w M)
    (lim : Limit r l) (rank : Level r l v) (J : Elem r j v v)
    (F : Fn r f v) (G : Fn r g v) (h : Images r l j f g) : Applied r l j f g := by
  intro q
  constructor
  · intro d
    obtain ⟨x,b,y,e⟩ := G.1 q d
    obtain ⟨a,B,al,L,xb⟩ := rank.down A.U lim b
    obtain ⟨c,D,E,u,t,cl,R,_,k,p,z,m⟩ := h a B al L
    exact ⟨c,cl,D,u,t,R,p,z,(e.entry A.U _).mpr
      ((m.at_iff G (k x xb)).mpr ⟨q,d,e⟩)⟩
  rintro ⟨a,al,B,u,t,L,s,k,d⟩
  obtain ⟨c,D,E,b,z,_,_,f,_,p,w,h⟩ := h a B al L
  have big := s.nested A.U F p f
  have e := A.carry_sub (rank.transitive lim.1.1) J k w big
  exact h.subgraph A.U _ (e q d)

theorem Restricted.transfer (U : PureZF r) (G : Fn r g v)
    (P : Restricted r f D u) (Q : Restricted r g D x)
    (e : ∀ a b, r a D → At r f a b → At r g a b) : u = x := by
  apply ext U
  intro z
  constructor
  · intro k
    obtain ⟨a,d,b,p⟩ := P.1.1 _ k
    exact (p.entry U _).mpr ((Q.at_iff G d).mpr (e _ _ d (P.2 _ _ ⟨_,k,p⟩)))
  intro k
  obtain ⟨a,d,b,p⟩ := Q.1.1 _ k
  obtain ⟨c,s⟩ := P.1.get d
  have eq := G.unique (e _ _ d (P.2 _ _ s)) (Q.2 _ _ ⟨_,k,p⟩)
  exact (p.entry U _).mpr (eq ▸ s)

end
end F1PA.Sets

