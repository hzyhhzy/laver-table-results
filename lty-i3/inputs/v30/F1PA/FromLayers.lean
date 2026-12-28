import F1PA.LayerReduction
/-! The remaining construction is phrased at the level of three sets
of codes, label actions and the local finite-trial interpretation. -/
namespace F1PA.Labels
open F1PA.Reading LTF.A.Model
noncomputable section

def LayerConstruction : Prop :=
  ∀ (M : Type) [Ops M] [IsPA M], sat (Internal.empty (M:=M)) Tot →
    ∀ b : M, lt (num 1) b → ∃ L : LocalBase M .seg,
      ∀ m, lt (num 0) m → lt m b → Sets.HasLayer L.D.mem (L.D.interpretation.name m)

theorem layer_geometry (H : LayerConstruction) : Geometric := by
  intro M _ _ t b l
  obtain ⟨L,e⟩ := H M t b l
  exact ⟨L,fun m p k => (e m p k).geometry⟩

end
end F1PA.Labels
namespace F1PA

theorem from_layers_positive (H : Labels.LayerConstruction) :
    Laver.Arith.PA (Tot.imp (RF .seg)) :=
  direct_positive (Labels.rows_direct (Labels.geometric_rows (Labels.layer_geometry H)))

theorem of_layers (H : Labels.LayerConstruction) : Target :=
  Laver.Arith.Proof.pair (from_layers_positive H) seg_to_tot

end F1PA
