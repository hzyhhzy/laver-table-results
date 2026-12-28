import F1PA.TranslationInduction
/-! Transfer all *standard* scheme instances back out of the arithmetic
checker. The only use of standardness is in extracting a model in
which we can reason with the ordinary ZF library. -/
namespace F1PA.Reading.Interpretation
open LTF.A.Model
open LTF.HUGE.Standard (PureZF TrueIn)
open LTF.HUGE.Standard.Template (ix View)
open LTF.B (Fm)
open LTF.B.FromTape.Source
open LTF.B.ZFHelpers (span above)
noncomputable section
set_option maxRecDepth 6600
set_option maxHeartbeats 2500000
variable {M X : Type} [Ops M] [IsPA M] {k : Kind}
variable (V : Interpretation M X)


theorem form_at (p : Fm) {n : Nat} (h : span p ≤ n) :
    V.CheckRow k (LTF.H.pack 0 [num p.code,num n]) := by
  induction p with
  | eq i j =>
    simp only [span] at h
    rw [Fm.code,pack2]
    exact .inl ⟨_,_,rfl,V.wf (.inl ⟨num i,num j,.inl rfl,num_lt.mpr (by omega),num_lt.mpr (by omega)⟩)⟩
  | mem i j =>
    simp only [span] at h
    rw [Fm.code,pack2]
    exact .inl ⟨_,_,rfl,V.wf (.inl ⟨num i,num j,.inr rfl,num_lt.mpr (by omega),num_lt.mpr (by omega)⟩)⟩
  | neg p ih =>
    rw [Fm.code,pack1]
    exact .inl ⟨_,_,rfl,V.wf (.inr (.inl ⟨_,rfl,ih h⟩))⟩
  | imp p q ih jh =>
    simp only [span] at h
    rw [Fm.code,pack2]
    exact .inl ⟨_,_,rfl,V.wf (.inr (.inr (.inl ⟨_,_,rfl,ih (by omega),jh (by omega)⟩)))⟩
  | all i p ih =>
    simp only [span] at h
    rw [Fm.code,pack2]
    exact .inl ⟨_,_,rfl,V.wf (.inr (.inr (.inr ⟨num i,_,rfl,num_lt.mpr (by omega),ih (by omega)⟩)))⟩

theorem approximate (a : ∃ s, V.good s) (t : Nat → X) (n : Nat) :
    ∃ s, V.good s ∧ ∀ i, i < n → standard s i = t i := by
  induction n with
  | zero =>
    obtain ⟨s,g⟩ := a
    exact ⟨s,g,fun i h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨s,g,d⟩ := ih
    refine ⟨_,V.update g (num n) (t n),?_⟩
    intro i e
    rcases Nat.lt_succ_iff_lt_or_eq.mp e with h|rfl
    · unfold standard
      rw [away _ _ (fun k => Nat.ne_of_lt h (num_inj.mp k))]
      exact d i h
    exact here ..

theorem true_in (a : ∃ s, V.good s) (p : Fm) (u : V.TrueAtAll (num p.code)) :
    TrueIn V.mem p := by
  intro t
  obtain ⟨s,g,e⟩ := V.approximate a t (span p)
  apply (Fm.holds_congr p (s:=standard s) (t:=t) ?_).mp ((V.fm g p).mp (u _ g))
  intro i k
  apply e
  exact Nat.lt_of_not_ge fun l => Bool.noConfusion ((above l).symm.trans k)

theorem sep_code (p : Fm) : (num (LTF.B.ZFHelpers.separation p).code : M) =
    separation (num (span p)) (num p.code) := by
  simp only [LTF.B.ZFHelpers.separation,LTF.B.ZFHelpers.exF,LTF.B.ZFHelpers.iffF,LTF.B.ZFHelpers.andF,
    Fm.code,pack1,pack2,num_add]
  rfl

theorem rep_code (p : Fm) : (num (LTF.B.ZFHelpers.replacement p).code : M) =
    replacement (num (span p)) (num p.code) := by
  have add4 : span p + 4 = span p + 2 + 1 + 1 := rfl
  simp only [LTF.B.ZFHelpers.replacement,add4,LTF.B.ZFHelpers.uniqueOutput,
    LTF.B.ZFHelpers.exF,LTF.B.ZFHelpers.iffF,LTF.B.ZFHelpers.andF,Fm.code,pack1,pack2,num_add]
  rfl

end
end F1PA.Reading.Interpretation

