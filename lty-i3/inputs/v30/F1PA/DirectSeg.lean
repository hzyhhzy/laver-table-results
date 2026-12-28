import F1PA.FromTrials
/-! Direct PA route to the equivalence. It is enough to build
compatible ordinal tables, without collecting elementary cone maps
and without a backward recursion below the starting index. -/
namespace F1PA.Labels
open F1PA.Reading LTF.A.Model
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

variable {M : Type} [Ops M] [IsPA M] {b : M}

namespace LocalBase
variable (L : LocalBase M .seg)

def Tables (b : M) := ∀ m, lt (num 0) m → lt m b →
  Sets.HasGrid L.D.mem (L.D.interpretation.name m)

theorem no_descent (h : L.Tables b) : L.D.interpretation.Widths .seg b := by
  intro m p l s d
  exact (L.D.interpretation.seg_view d _).mpr
    ((h m p l).seg (Interpretation.positive (V:=L.D.interpretation) p))

theorem numerical (m : M) : Sets.NatSet L.D.mem (L.D.interpretation.name m) :=
  Interpretation.natural L.D.codes L.pure m

theorem order (i j : M) : L.D.mem (L.D.interpretation.name i) (L.D.interpretation.name j) ↔
    lt i j := Interpretation.name_mem L.D.codes L.pure i j
end LocalBase

def Direct : Prop :=
  ∀ (M : Type) [Ops M] [IsPA M], sat (Internal.empty (M:=M)) Tot →
    ∀ b : M, lt (num 1) b → ∃ L : LocalBase M .seg, L.Tables b

theorem direct (H : Direct) : Construction .seg := by
  intro M _ _ t b v
  obtain ⟨L,g⟩ := H M t b v
  exact ⟨_,_,L.work (L.no_descent g)⟩

end
end F1PA.Labels

namespace F1PA

theorem direct_positive (H : Labels.Direct) : Laver.Arith.PA (Tot.imp (RF .seg)) :=
  (lower_iff .seg).mpr (Reading.readback (Labels.direct H))

theorem of_grid (H : Labels.Direct) : Target :=
  Laver.Arith.Proof.pair (direct_positive H) seg_to_tot

end F1PA

