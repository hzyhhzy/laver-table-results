import F1PA.LimitPowers
/-! This route uses stable finite rows in place of a supplied
iteration or a family of cones. -/
namespace F1PA.Labels
open F1PA.Reading LTF.A.Model
noncomputable section

def RowsConstruction : Prop :=
  ∀ (M : Type) [Ops M] [IsPA M], sat (Internal.empty (M:=M)) Tot →
    ∀ b : M, lt (num 1) b → ∃ L : LocalBase M .seg,
      ∀ m, lt (num 0) m → lt m b → Sets.HasRows L.D.mem (L.D.interpretation.name m)

theorem rows_direct (H : RowsConstruction) : Direct := by
  intro M _ _ t b l
  obtain ⟨L,e⟩ := H M t b l
  exact ⟨L,fun m p k => (e m p k).grid (Interpretation.positive (V:=L.D.interpretation) p)⟩

end
end F1PA.Labels
namespace F1PA

theorem of_rows (H : Labels.RowsConstruction) : Target :=
  of_grid (Labels.rows_direct H)

end F1PA

