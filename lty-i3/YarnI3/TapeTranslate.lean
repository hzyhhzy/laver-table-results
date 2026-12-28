import YarnI3.TapeRows
import YarnI3.TapeFixed
import YarnI3.TapeSchemes

/-! Translate a numerical ZF derivation to a checked finite tape. The proof is by induction on the addresses in the given numerical tape. -/
namespace YarnI3
open F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.B LTF.B.Fm
open LaverReflection (N T Z)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 9800
variable {X Y U : Type} {r : X → X → Prop} {s : Y → Y → Prop} {t : U → U → Prop}

namespace Hilbert
open LTF.B.ZFHelpers
open scoped LTF.HUGE.Finite
variable {a b c d : Fm} {x y i j : Nat}

open LTF.B.FromTape.Source
open LTF.HUGE.Rows (row justZF refs plain TheoremAt)
open LTF.A.Model.Sequence (Read Good Seen)
open Plain (parse_all parse_imp parse_member parse_equal parse_neg)
local notation "dec" => Plain.parse
variable {P : Nat → Prop} {n p q h u v : Nat}

theorem logical_read (ih : ∀ i, P i → Record i)
    (w : Logical (refs P) q) : Der (dec q) := by
  rcases w with ⟨a,b,rfl⟩|⟨a,b,c,rfl⟩|⟨a,b,rfl⟩|⟨x,a,b,t,rfl⟩|⟨x,rfl⟩|⟨a,x,y,b,t,h⟩
  · simp only [parse_imp]
    exact K _ _
  · simp only [parse_imp]
    exact S _ _ _
  · simp only [parse_imp,parse_neg]
    exact contrap _ _
  · simp only [parse_imp,parse_all]
    exact ax (.dist x (dec a) (dec b)) (by simp [Origin.read,absent_record.mp (ih _ t)])
  · rw [parse_equal]
    exact ax (.refl x) rfl
  obtain ⟨f,e⟩ := replace_record.mp (ih _ t)
  rcases h with rfl|rfl
  · rw [parse_imp,parse_all,← e]
    exact inst f
  simp only [parse_imp,parse_equal,← e]
  exact ax (.subst x y (dec a)) (by simp [Origin.read,f])

theorem sep_read (h p : Nat) : dec (LTF.B.FromTape.Source.separation h p) =
    sepAt (dec p) (h+2) (h+3) := by
  simp only [LTF.B.FromTape.Source.separation,exS,iffS,andS,
    parse_all,parse_neg,parse_imp,parse_member]
  rfl

theorem rep_read (h p : Nat) : dec (LTF.B.FromTape.Source.replacement h p) =
    repAt (dec p) (h+2) (h+3) (h+4) := by
  simp only [LTF.B.FromTape.Source.replacement,exS,iffS,andS,
    parse_all,parse_neg,parse_imp,parse_member,parse_equal]
  rfl

theorem zf_read (ih : ∀ i, P i → Record i) (w : ZF (refs P) q) : Der (dec q) := by
  rcases w with h|⟨p,h,t,z⟩
  · exact fixed h
  have l := (wf_record.mp (ih _ t)).1
  rcases z with z|z
  · apply closed_record.mp (ih _ z)
    rw [sep_read]
    exact separationAt l
  apply closed_record.mp (ih _ z)
  rw [rep_read]
  exact replacementAt l

theorem step (ih : ∀ i, P i → Record i) (w : row plain P n) : Record n := by
  rcases w with z|⟨q,rfl,⟨_,wf⟩,h⟩|z
  · exact syntax_read ih z
  · refine theorem_record.mpr ⟨(wf_record.mp (ih _ wf)).2,?_⟩
    rcases h with g|g|g|⟨p,d,m⟩|⟨x,p,d,rfl⟩
    · exact logical_read ih g
    · exact zf_read ih g
    · contradiction
    · have t := (theorem_record.mp (ih _ m)).2
      rw [parse_imp] at t
      exact t.mp ((theorem_record.mp (ih _ d)).2)
    rw [parse_all]
    exact ((theorem_record.mp (ih _ d)).2).gen _
  contradiction

theorem of_rows (h : TheoremAt plain q) : (dec q).code = q ∧ Der (dec q) := by
  obtain ⟨B,l,c,⟨_,_,rows⟩,i,b,_,r⟩ := h
  have valid (j : Nat) : j < l → ∀ z, Read B c j z → Record z := by
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro o z g
      obtain ⟨v,t,e⟩ := rows j o
      rw [g.unique t]
      apply step _ e
      rintro u ⟨k,a,d⟩
      exact ih k a (Nat.lt_trans a o) u d
  exact theorem_record.mp (valid i b _ r)

theorem accepted (h : TheoremAt plain q) : ∃ d, Prf .zf d q = true := by
  obtain ⟨c,w,e⟩ := of_rows h
  exact ⟨_,(congrArg (Prf .zf (tapeCode w)) c.symm).trans ((Prf_code _ w _).trans e)⟩

end Hilbert

end
end YarnI3
