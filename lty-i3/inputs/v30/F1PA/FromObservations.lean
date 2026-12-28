import F1PA.ObservedRows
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

variable {D E Y Z B U V W F H J L N P Q R T : X}


/-- Restriction changes only the range of high cuts that must be checked. -/
def Layer.Observed.lower {L : Layer A} {θ : X} [IsPA M] (H : L.Observed m k θ)
    (s : le n m) : L.Observed n k θ where
  cap := H.cap
  bottom := H.bottom
  base := H.base
  big := H.big
  height := H.height
  src := H.src
  dst := H.dst
  above := H.above
  sequence := H.sequence
  strict := H.strict
  high := fun _ p => H.high _ (le_trans p (lt_succ.mp (LTF.A.Model.succ_lt_succ (lt_succ.mpr s))))
  unique_high := fun _ p => H.unique_high _
    (le_trans p (lt_succ.mp (LTF.A.Model.succ_lt_succ (lt_succ.mpr s))))
  contains := fun _ p => H.contains _ (le_trans p s)
  action := H.action
  advance := fun _ _ q _ p => H.advance _ _ q _ (le_trans p s)
  fixed := H.fixed
  move := H.move
  square := by
    intro i n u x y z w h q
    apply H.square i n u x y z w h
    rcases q with a|⟨t,p,b⟩
    · exact .inl a
    exact .inr ⟨t,lt_of_lt_of_le p s,b⟩
  marked := H.marked

def HasObservations (r : X → X → Prop) (x : X) :=
  ∃ (w k θ : X) (M : Type) (_ : Ops M) (_ : IsPA M) (A : Presentation r w M)
      (m : M) (L : Layer A), A.bar m = x ∧ Nonempty (L.Observed m k θ)

omit [Ops M] in
theorem HasObservations.lower (s : HasObservations r x) (d : NatSet r y) (h : r y x) :
    HasObservations r y := by
  obtain ⟨w,k,θ,N,o,z,B,t,H,rfl,⟨Z⟩⟩ := s
  letI : Ops N := o
  letI : IsPA N := z
  obtain ⟨i,rfl⟩ := B.full _ ((B.omega _).mpr d)
  exact ⟨w,k,θ,N,o,z,B,i,H,rfl,⟨Z.lower (le_of_lt ((B.order _ _).mp h))⟩⟩

omit [Ops M] in
theorem HasObservations.layer (s : HasObservations r x) : HasLayer r x := by
  obtain ⟨w,k,θ,N,o,z,B,t,H,rfl,⟨Z⟩⟩ := s
  letI : Ops N := o
  letI : IsPA N := z
  obtain ⟨l,v,D⟩ := Z.build
  exact ⟨w,l,v,k,θ,N,o,z,B,t,H,rfl,D⟩


end
end F1PA.Sets


namespace F1PA.Labels
open F1PA.Reading LTF.A.Model
noncomputable section

def Observations : Prop :=
  ∀ (M : Type) [Ops M] [IsPA M], sat (Internal.empty (M:=M)) Tot →
    ∀ b : M, lt (num 1) b → ∃ L : LocalBase M .seg,
      Sets.HasObservations L.D.mem (L.D.interpretation.name b)

theorem layers (H : Observations) : LayerConstruction := by
  intro M _ _ t b l
  obtain ⟨L,e⟩ := H M t b l
  exact ⟨L,fun m _ k => (e.lower (L.numerical m) ((L.order _ _).mpr k)).layer⟩

end
end F1PA.Labels
namespace F1PA

theorem observed_positive (H : Labels.Observations) :
    Laver.Arith.PA (Tot.imp (RF .seg)) :=
  from_layers_positive (Labels.layers H)

theorem of_observations (H : Labels.Observations) : Target :=
  of_layers (Labels.layers H)

end F1PA
