import F1PA.GeometrySummit
/-! Route to the PA derivation requiring only finite embeddings,
without assuming any statement about elementarity of limits. -/
namespace F1PA.Labels
open F1PA.Reading LTF.A.Model
noncomputable section

def Geometric : Prop :=
  ∀ (M : Type) [Ops M] [IsPA M], sat (Internal.empty (M:=M)) Tot →
    ∀ b : M, lt (num 1) b → ∃ L : LocalBase M .seg,
      ∀ m, lt (num 0) m → lt m b → Sets.HasGeometry L.D.mem (L.D.interpretation.name m)

theorem geometric_rows (H : Geometric) : RowsConstruction := by
  intro M _ _ t b l
  obtain ⟨L,e⟩ := H M t b l
  exact ⟨L,fun m p k => (e m p k).rows⟩

end
end F1PA.Labels
namespace F1PA

theorem of_geometry (H : Labels.Geometric) : Target :=
  of_rows (Labels.geometric_rows H)

end F1PA
