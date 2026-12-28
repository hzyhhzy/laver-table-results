import F1PA.CriticalFrames
/-! Construct both set-sized graphs of (16). Transfer the domain
and the label test separately. This also works off the pointwise
range of the embedding. -/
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

variable {R : G.Rows m l k} {C : Chain A l v k} {θ : X}
namespace Approximants
variable (Z : Approximants R C θ) [IsPA M]
include Z


theorem image (i t : M) : G.ShiftAt i (C.part (add i t)) (C.part (S (add i t))) := by
  intro o
  obtain ⟨n,b,f,g,P,h,q,d,⟨W⟩⟩ := Z.records i t (add t o)
  have tn := le_trans (le_add_right ..) b
  have u := Z.motion h tn
  have up : At r P (C.part (add i t)) (C.part (S (add i t))) := by
    rw [add_succ] at d
    have a := Z.motion d (add_le_add_left tn i)
    rwa [zero_add] at a
  have E := (Z.map h).elem
  have F := Z.map d
  obtain ⟨j,rst⟩ := E.1.1.truncate A.U (b:=C.part (add i t))
    (fun x y => Z.sub _ (C.sub _ _ y))
  have jm : Maps r j (C.part (add i t)) (C.part (S (add i t))) :=
    ⟨rst.1,fun _ _ a => E.preserves A.U (rst.2 _ _ a) u (rst.1.dom a)⟩
  have jv := C.rank.maps_mem A.U C.lim (C.inside _) (C.inside _) jm
  obtain ⟨z,y⟩ := F.elem.1.1.get (Z.sub _ jv)
  obtain ⟨Y,e⟩ := F.elem.1.1.get (Z.sub _ (C.inside (S (add i t))))
  have zm := (F.maps A y up e).mp jm
  exact ⟨n,le_trans (le_add_left ..) b,_,_,_,_,_,h,q,d,rst,
    W.transport F.elem.1.1 E.1.1 up y rst zm.1,y⟩

theorem geometry : Geometry R C :=
  ⟨Z.big,Z.source,Z.dst,Z.inside,Z.frames,Z.frequent,
    fun _ _ _ h => Z.fixed_rank h,Z.exchange,Z.image⟩

end Approximants
end Grid

def HasApproximants (r : X → X → Prop) (x : X) :=
  ∃ (w l v k θ : X) (M : Type) (_ : Ops M) (_ : IsPA M) (A : Presentation r w M)
      (m : M) (G : Grid A) (R : G.Rows m l k) (C : Chain A l v k),
      A.bar m = x ∧ G.Approximants R C θ

omit [Ops M] in
theorem HasApproximants.geometry (s : HasApproximants r x) : HasGeometry r x := by
  obtain ⟨w,l,v,k,θ,N,o,z,B,t,H,R,C,q,Z⟩ := s
  letI : Ops N := o
  letI : IsPA N := z
  exact ⟨w,l,v,k,N,o,z,B,t,H,R,C,q,Z.geometry⟩


end
end F1PA.Sets

