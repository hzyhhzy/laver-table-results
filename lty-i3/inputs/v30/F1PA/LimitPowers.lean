import F1PA.LimitOrbit
/-! Put the orbit, the actual sequence of applications and the
width argument together. The input no longer contains a core or
an iteration sequence. -/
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
variable {G : Grid A}


namespace Summit
variable [IsPA M] (R : G.Rows m l k) (Z : G.Summit l v k)
include R Z

theorem powers (P : G.Collected v p) (J : G.limitGraph v (num 0) j) :
    Powers r w l v j p := by
  refine ⟨P.function,⟨_,A.zero,(P.exact ..).mpr J⟩,?_⟩
  intro x t
  obtain ⟨i,rfl⟩ := A.full _ t
  obtain ⟨f,a,F⟩ := P.get i
  obtain ⟨g,b,H⟩ := P.get (S i)
  have f' := Z.elementary _ _ F
  have g' := Z.elementary _ _ H
  have j' := Z.elementary _ _ J
  have e := (Z.patches i).images R Z.limit Z.rank F H J f' g' j'
  exact ⟨_,f,g,A.next i,a,b,f',e.application A Z.limit Z.rank j' f'.1.1 g'.1.1⟩

theorem core (P : G.Collected v p) (J : G.limitGraph v (num 0) j) :
    Core r w l v j k p :=
  ⟨A.omega,Z.limit,Z.big,Z.rank,Z.elementary _ _ J,Z.orbit R J,Z.powers R P J⟩

theorem grid (h : lt (num 0) m) : HasGrid r (A.bar m) := by
  obtain ⟨p,P⟩ := G.collect v
  obtain ⟨j,_,J⟩ := P.get (num 0)
  have c := Z.core R P J
  exact ⟨w,l,v,j,k,p,c,M,inferInstance,inferInstance,A,m,G,rfl,R.laws,R.aligned h c P⟩

end Summit
end Grid

def HasRows (r : X → X → Prop) (x : X) :=
  ∃ (w l v k : X) (M : Type) (_ : Ops M) (_ : IsPA M) (A : Presentation r w M)
      (m : M) (G : Grid A), A.bar m = x ∧ Nonempty (G.Rows m l k) ∧ G.Summit l v k

omit [Ops M] in
theorem HasRows.grid (s : HasRows r x) (h : ¬ Empty r x) : HasGrid r x := by
  obtain ⟨w,l,v,k,N,o,z,B,t,H,rfl,⟨R⟩,S'⟩ := s
  letI : Ops N := o
  letI : IsPA N := z
  apply S'.grid R
  rcases zero_or_succ t with rfl|⟨t,rfl⟩
  · exact (h B.zero).elim
  exact LTF.A.Model.zero_lt_succ _


end
end F1PA.Sets

