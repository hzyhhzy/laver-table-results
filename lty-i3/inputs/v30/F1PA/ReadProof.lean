import F1PA.ReadRows

namespace F1PA.Reading
open LTF.A.Model
open LTF.A.Model.Sequence (Prov Read Seen Good)
open LTF.B.FromTape.Source
noncomputable section
set_option maxHeartbeats 1100000
variable {M X : Type} [Ops M] {p q a b c h i j x y z m : M} {k : Kind}

/-! Proof induction in the outer model. Use the input tape's own
base B as a strict upper bound for each requested positive width. -/
namespace Interpretation
open F1PA.ZF (step derive refs body)
variable (V : Interpretation M X) [IsPA M]

theorem logical (d : Logical (refs (V.CheckRow k)) q) : V.TrueAtAll q := by
  intro s g
  rcases d with ⟨a,b,rfl⟩|⟨a,b,c,rfl⟩|⟨a,b,rfl⟩|⟨i,a,b,abs,rfl⟩|
    ⟨x,rfl⟩|⟨a,i,j,b,re,h⟩
  · rw [V.imp g,V.imp g]
    exact fun h _ => h
  · simp only [V.imp g]
    exact fun f h u => f u (h u)
  · simp only [V.imp g,V.neg g]
    exact fun h u => Classical.byContradiction fun n => h n u
  · rw [V.imp g,V.all g,V.imp g,V.all g]
    intro f h u
    exact (V.imp (V.update g _ _) _ _).mp (f u) ((V.row1 abs s g u).mpr h)
  · exact (V.eqn g x x).mpr rfl
  · rcases h with rfl|rfl
    · rw [V.imp g,V.all g,V.row2 re _ g]
      exact fun h => h _
    · rw [V.imp g,V.eqn g,V.imp g,V.row2 re _ g]
      intro e h
      rw [← e,same]
      exact h

theorem zf (Z : V.ZFData k) (d : LTF.B.FromTape.Source.ZF (refs (V.CheckRow k)) q) :
    V.TrueAtAll q := by
  rcases d with f|⟨p,h,t,c⟩
  · exact Z.fixed q f
  · obtain ⟨wf,b⟩ := V.row0 t
    rcases c with s|s
    · exact V.row3 s (V.separation_valid Z wf b)
    · exact V.row3 s (V.replacement_valid Z wf b)

/-- This is a local demand on the work model for this one proof.
Only terms with positive outer index m below B occur. -/
def Widths (k : Kind) (B : M) :=
  ∀ m, lt (num 0) m → lt m B → ∀ s, V.good s →
    V.holds (body k) (put s (num 0) (V.name m))

theorem infer {B : M} (Z : V.ZFData k) (W : V.Widths k B)
    (d : derive k (refs (fun r => lt r B ∧ V.CheckRow k r)) q) :
    V.TrueAtAll q := by
  rcases d.2 with l|z|⟨m,a,pos,⟨small,marked⟩,rfl⟩|⟨p,hp,hpq⟩|⟨x,p,hp,rfl⟩
  · apply V.logical (k := k)
    rcases l with t|t|t|⟨i,a,b,h,e⟩|t|⟨a,i,j,b,h,e⟩
    · exact .inl t
    · exact .inr (.inl t)
    · exact .inr (.inr (.inl t))
    · exact .inr (.inr (.inr (.inl ⟨_,_,_,h.2,e⟩)))
    · exact .inr (.inr (.inr (.inr (.inl t))))
    · exact .inr (.inr (.inr (.inr (.inr ⟨_,_,_,_,h.2,e⟩))))
  · apply V.zf Z
    rcases z with t | ⟨p,h,w,s|s⟩
    · exact .inl t
    · exact .inr ⟨_,_,w.2,.inl s.2⟩
    · exact .inr ⟨_,_,w.2,.inr s.2⟩
  · have mB := lt_trans (F1PA.ZF.smallFirst 4 m [num 0,a]) small
    intro s g
    have gm := V.update g (num 0) (V.name m)
    exact (V.exists_ g _ _).mpr ⟨_,(V.conj gm _ _).mpr
      ⟨(V.row4 marked).2 _ gm (here ..),W m pos mB s g⟩⟩
  · exact fun s g => (V.imp g p q).mp (V.row5 hpq.2 _ g) (V.row5 hp.2 _ g)
  · exact V.all_valid x (V.row5 hp.2)

/-- The *semantic* invariant is required to be arithmetically definable.
This is weaker than assuming induction for arbitrary external predicates. -/
theorem sound_row {B l c i r : M} (Z : V.ZFData k) (W : V.Widths k B)
    (D : Definable (V.CheckRow k)) (tape : Good (step k) B l c)
    (il : lt i l) (entry : Read B c i r) : V.CheckRow k r := by
  let P := fun i => lt i l → ∀ r, Read B c i r → V.CheckRow k r
  have DP : Definable P := by
    unfold Definable P
    apply dp_imp
    · exact dp_lt (dt_var 0) (dt_const l)
    apply dp_all
    exact dp_imp (app₂ (LTF.H.digit_def B c) (dt_var 1) (dt_var 0)) (app₁ D (dt_var 0))
  suffices P i from this il r entry
  apply strong_induction_on i DP
  intro j ih jl t rt
  obtain ⟨u,ru,rule⟩ := tape.2.2 j jl
  rw [rt.unique ru]
  have prior : ∀ v, Seen B c j v → V.CheckRow k v := by
    rintro v ⟨y,yj,d⟩
    exact ih y yj (lt_trans yj jl) v d
  have bounded : ∀ v, Seen B c j v → lt v B ∧ V.CheckRow k v :=
    fun v hv => ⟨by obtain ⟨_,_,r⟩ := hv; exact r.1,prior v hv⟩
  rcases LTF.Transfer.Tapes.monotone (F1PA.ZF.finite k) bounded _ rule with syn | ⟨q,rfl,t⟩
  · have r := LTF.Transfer.Tapes.monotone (F1PA.ZF.finite k)
      (P := fun v => lt v B ∧ V.CheckRow k v) (Q := V.CheckRow k)
      (fun _ hv => hv.2) u (.inl syn)
    rcases r with d|⟨p,e,_⟩
    · exact V.syntax_ok d
    · rcases syn with ⟨_,_,s,_⟩|⟨_,_,s,_⟩|⟨_,_,_,_,s,_⟩|⟨_,_,_,s,_⟩|⟨_,_,_,s,_⟩ <;>
        simp [e,LTF.H.pack,Internal.pair_eq,num_inj] at s
  · exact .inr (.inr (.inr (.inr (.inr ⟨_,rfl,V.infer Z W t⟩))))

end Interpretation

end
end F1PA.Reading

