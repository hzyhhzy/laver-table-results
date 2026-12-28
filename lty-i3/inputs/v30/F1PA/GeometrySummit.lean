import F1PA.StablePieces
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

variable {R : G.Rows m l k} {C : Chain A l v k}
namespace Geometry
variable (Z : Geometry R C) [IsPA M]
include Z


theorem patches (i : M) : G.Patches l v i := by
  intro a B d h
  obtain ⟨t,y,e,j⟩ := C.unbounded a d
  obtain ⟨b,s,rk⟩ := C.isPart t
  have eq := C.seq.1.unique e s
  subst y
  have low := rk.below A.U (C.lim.1.lower (C.seq.2 _ _ s)) j h
  have inc : Sub r B (C.part (add i t)) := fun x a => C.monotone (le_add_left ..) _ (low x a)
  obtain ⟨z,u,g⟩ := C.isPart (add i t)
  have k := Z.steady (S i) t
  rw [succ_add] at k
  exact ⟨_,_,_,C.seq.2 _ _ u,g,inc,fun _ m => C.next _ _ (inc _ m),C.sub _,
    Z.steady _ _,k,Z.image _ _⟩

theorem elementary (F : G.limitGraph v i f) : Elem r f v v :=
  F.elementary R Z.adjacent (Z.pieces i)

theorem summit : G.Summit l v k := by
  refine ⟨C.lim,Z.big,C.rank,C.seq,C.unbounded,C.asc,Z.frequent (num 0),?_,
    fun _ _ F => Z.elementary F,Z.patches⟩
  intro n f a x e d h
  obtain ⟨b,s,p⟩ := C.isPart (num 0)
  have eq := C.seq.1.unique d s
  subst a
  exact Z.fixed _ _ _ e _ (p.contains A.U (C.lim.1.lower (C.seq.2 _ _ s)).1 _ h)

end Geometry
end Grid

def HasGeometry (r : X → X → Prop) (x : X) :=
  ∃ (w l v k : X) (M : Type) (_ : Ops M) (_ : IsPA M) (A : Presentation r w M)
      (m : M) (G : Grid A) (R : G.Rows m l k) (C : Chain A l v k),
      A.bar m = x ∧ G.Geometry R C

omit [Ops M] in
theorem HasGeometry.rows (s : HasGeometry r x) : HasRows r x := by
  obtain ⟨w,l,v,k,N,o,z,B,t,H,R,C,q,Z⟩ := s
  letI : Ops N := o
  letI : IsPA N := z
  exact ⟨w,l,v,k,N,o,z,B,t,H,q,⟨R⟩,Z.summit⟩


end
end F1PA.Sets

