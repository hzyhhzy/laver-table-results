import YarnI3.EdgeProof

/-! Pure proofs over a nonstandard arithmetic. The induction hypothesis
is separate from the Tarski clauses. Treating the truth predicate as
automatically arithmetically definable would be unsound. -/
namespace YarnI3.Universal
open F1PA.Reading
open LTF.A.Model
open LTF.A.Model.Sequence (Prov Read Seen Good)
open LTF.HUGE.Rows (row plain finite TheoremAt)
open LTF.Transfer.Tapes (monotone)
noncomputable section
variable {M X : Type} [Ops M] (V : Interpretation M X)

/-- Induction needed on the finite proof carried by a certificate. -/
def TapeInduction :=
  ∀ B l c : M, let P := fun i => lt i l → ∀ r, Read B c i r → V.CheckRow .seg r
               (∀ j, (∀ i, lt i j → P i) → P j) → ∀ i, P i

variable [IsPA M]

theorem tapeInduction_of_definable (d : Definable (V.CheckRow .seg)) :
    TapeInduction V := by
  intro B l c P step i
  have dp : Definable P := by
    unfold Definable P
    apply dp_imp (dp_lt (dt_var 0) (dt_const l))
    apply dp_all
    exact dp_imp (app₂ (LTF.H.digit_def B c) (dt_var 1) (dt_var 0))
      (app₁ d (dt_var 0))
  exact strong_induction_on i dp step

/-- No use of an additional scheme or of an I3 axiom as a proof rule. -/
theorem plain_step (z : V.ZFData .seg) {r : M}
    (d : row plain (V.CheckRow .seg) r) : V.CheckRow .seg r := by
  rcases d with a|⟨q,rfl,_,b⟩|f
  · exact V.syntax_ok a
  · refine .inr (.inr (.inr (.inr (.inr ⟨q,rfl,?_⟩))))
    rcases b with h|h|f|⟨p,u,v⟩|⟨x,p,u,rfl⟩
    · exact V.logical (k := .seg) h
    · exact V.zf z h
    · contradiction
    · exact fun s g => (V.imp g p q).mp (V.row5 v _ g) (V.row5 u _ g)
    · exact V.all_valid x (V.row5 u)
  · contradiction

theorem plain_sound (z : V.ZFData .seg) (ind : TapeInduction V)
    {r : M} (pr : Provable r) : V.CheckRow .seg r := by
  obtain ⟨B,l,c,t,i,il,_,e⟩ := pr
  refine ind B l c ?_ i il r e
  intro j ih jl s h
  obtain ⟨a,ha,valid⟩ := t.2.2 j jl
  rw [h.unique ha]
  apply plain_step V z
  refine monotone (finite plain) ?_ a valid
  rintro u ⟨m,mj,b⟩
  exact ih m mj (lt_trans mj jl) u b

theorem theorem_sound (z : V.ZFData .seg) (ind : TapeInduction V)
    {q : M} (pr : TheoremAt plain q) : V.TrueAtAll q :=
  V.row5 (plain_sound V z ind pr)

theorem confirm_sound (z : V.ZFData .seg) (ind : TapeInduction V)
    {q x y : M} (pr : Confirm q x y) {s : M → X} (g : V.good s)
    (u : s (num 0) = V.name x) (v : s (num 1) = V.name y) : V.holds q s := by
  obtain ⟨a,b,ha,hb,p⟩ := pr
  have mx := V.row4 (plain_sound V z ind ha)
  have my := V.row4 (plain_sound V z ind hb)
  exact (V.imp g b q).mp ((V.imp g a _).mp (theorem_sound V z ind p _ g)
    (mx.2 _ g u)) (my.2 _ g v)

end
end YarnI3.Universal
