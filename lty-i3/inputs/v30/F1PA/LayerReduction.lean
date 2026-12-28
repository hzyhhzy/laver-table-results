import F1PA.LayerRows
/-! From the three sets of readings and actions on label segments to
the internal grid of elementary maps and the rank calculations. -/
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
variable {i n t m o : M}


namespace Layer
variable (L : Layer A) {q D E F P B : X}

variable {θ : X} {G : Grid A} {L}
namespace Data
variable (H : L.Data m l v k θ) (d : L.Compiled G) [IsPA M]


theorem annotated (C : Chain A l v k) (i t : M) : Grid.Annotated (H.rows d) C i t := by
  intro o
  obtain ⟨a,u,q⟩ := C.isPart (add i t)
  obtain ⟨b,w,p⟩ := C.isPart (S (add i t))
  obtain ⟨n,h,⟨J⟩⟩ := H.marked i t _ _ _ _ u q w p (add o G.start)
  have nn := le_trans (le_add_left ..) h
  have ns := le_trans nn (le_of_lt (lt_succ_self _))
  obtain ⟨f,e⟩ := d.frequent (i:=i) ns
  obtain ⟨g,k⟩ := d.frequent (i:=S i) nn
  obtain ⟨P,s⟩ := d.frequent (i:=num 0) (le_trans ns (le_add_left i (S n)))
  exact ⟨_,le_trans (le_add_right ..) h,_,_,_,e,k,s,
    ⟨J.record (fun {_ _} => (d.read s).mpr) (fun {_ _} => (d.read e).mpr)
      (fun {_ _} => (d.read k).mpr)⟩⟩

theorem approximants (C : Chain A l v k) : Grid.Approximants (H.rows d) C θ := by
  refine ⟨H.big,H.height,H.src,H.dst,H.above,fun _ _ a => d.frequent a,?_,?_,H.annotated d C⟩
  · intro i n f a h s x t
    exact (d.read h).mpr (H.fixed _ _ _ (d.active h) s _ t)
  intro i n f g B a b c x y z u h m j v o k
  exact H.square i n (d.active a) _ _ _ _ _ (.inl m)
    ((d.read c).mp j) ((d.read b).mp v) ((d.read a).mp o) ((d.read c).mp k)

include H in
theorem assemble : HasApproximants r (A.bar m) := by
  obtain ⟨G,d⟩ := L.compile
  obtain ⟨C⟩ := H.chain_exists
  exact ⟨w,l,v,k,θ,M,inferInstance,inferInstance,A,m,G,H.rows d,C,rfl,H.approximants d C⟩

end Data
end Layer

def HasLayer (r : X → X → Prop) (x : X) :=
  ∃ (w l v k θ : X) (M : Type) (_ : Ops M) (_ : IsPA M) (A : Presentation r w M)
      (m : M) (L : Layer A), A.bar m = x ∧ Nonempty (L.Data m l v k θ)

omit [Ops M] in
theorem HasLayer.geometry (s : HasLayer r x) : HasGeometry r x := by
  obtain ⟨w,l,v,k,θ,N,o,z,B,t,H,rfl,⟨Z⟩⟩ := s
  letI : Ops N := o
  letI : IsPA N := z
  exact Z.assemble.geometry


end
end F1PA.Sets

