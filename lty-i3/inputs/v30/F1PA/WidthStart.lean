import F1PA.WidthDescent
/-! Start the new descent invariant from exactly the coded descent
occurring in Seg. Only the stable ordinal restrictions of the powers
and the fixed portions of the diagonal are used. -/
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

namespace Grid
variable {G : Grid A} (L : G.Laws m)


structure Aligned (G : Grid A) (m : M) (l k p : X) : Prop where
  bottom : ∀ x, r x l → G.low (num 0) x
  fixes : ∀ i, le G.start i → ∀ b x, At r k (A.bar (add i m)) b → r x b → G.turn i m x x
  reads : ∀ i, le G.start i → ∀ b x f z, At r k (A.bar (add i m)) b → r x b →
    At r p (A.bar i) f → At r f x z → G.act i m x z

variable [IsPA M]
omit [IsPA M] in
theorem address (a : Bound r k (A.bar i) (A.bar m) b) :
    At r k (A.bar (add i m)) b := by
  obtain ⟨z,s,t⟩ := a
  rwa [(A.plus _ _ _).mp s] at t

theorem first_walk (D : Descent r (A.bar m) w l k p u) (Z : G.Aligned m l k p) :
    G.Walk m (num 0) u := by
  refine ⟨D.1.1.get (A.mem _),?_⟩
  intro i h x q
  refine ⟨Z.bottom x (D.1.2 _ _ q),?_⟩
  obtain ⟨s,y,z,f,b,t,g,j,e,a',c,d,k',v'⟩ := D.2 _ (A.mem i)
  have es := g.unique A.U (A.next i)
  have ex := D.1.1.unique j q
  subst s y
  have hl := le_trans h (le_of_lt (lt_succ_self _))
  obtain ⟨_,z',_,_,b',_,_,u',_,_,c',d',_,_⟩ := D.2 _ (A.mem (S i))
  have ez := D.1.1.unique u' e
  subst z'
  exact ⟨z,z,t,e,Z.fixes _ hl _ _ (address c') d',Z.reads _ h _ _ _ _ (address c) d a' k',v'⟩

include L in
theorem excludes (Z : G.Aligned m l k p) (D : Descent r (A.bar m) w l k p u) : False :=
  no_live L (n:=m) ⟨num 0,add_zero _,u,first_walk D Z⟩

end Grid

/-- All objects are internal except for a choice of coordinates on
the inner omega and the two accompanying proofs of their properties. -/
def HasGrid (r : X → X → Prop) (x : X) :=
  ∃ w l v j k p, Core r w l v j k p ∧
    ∃ (M : Type) (_ : Ops M) (_ : IsPA M) (A : Presentation r w M)
      (m : M) (G : Grid A), A.bar m = x ∧ G.Laws m ∧ G.Aligned m l k p

omit [Ops M] in
theorem HasGrid.seg (s : HasGrid r x) (h : ¬Empty r x) : HasSeg r x := by
  obtain ⟨w,l,v,j,k,p,c,N,o,u,B,t,H,rfl,L,Z⟩ := s
  letI : Ops N := o
  letI : IsPA N := u
  exact ⟨(B.omega _).mp (B.mem t),h,w,l,v,j,k,p,c,fun ⟨_,d⟩ => Grid.excludes L Z d⟩

end
end F1PA.Sets

