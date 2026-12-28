import F1PA.ZFRow
import F1PA.Instance

/-! A characterisation of the last row of a genuine, possibly nonstandard,
proof tape. Closure below produces a fresh tape, not a proof tree. -/
namespace F1PA.ZF
open LTF.A.Model
open LTF.A.Model.Sequence (Prov Good Seen Read)
open LTF.B.FromTape.Source
open LTF.Transfer.Tapes
noncomputable section
variable {M : Type} [Ops M] {k : Kind} {p q r h x : M}

set_option maxHeartbeats 1000000
private theorem syntax_support (r : M) : Supported (fun P => syntaxRow (refs P) r) := by
  unfold syntaxRow WF Absent Replace Closure Numeral refs
  repeat' first | apply fixed | apply atom | apply either | apply both | (apply witness; intro)

private theorem derive_support (k : Kind) (q : M) :
    Supported (fun P => derive k (refs P) q) := by
  unfold derive Logical LTF.B.FromTape.Source.ZF ax refs
  repeat' first | apply fixed | apply atom | apply either | apply both | (apply witness; intro)

theorem finite (k : Kind) : Finitary (step k (M:=M)) := by
  intro r
  exact either (syntax_support r) (witness fun q => both (fixed _) (derive_support k q))

variable [IsPA M]

theorem append_row (s : step k (Prov (step k)) r) : Prov (step k) r :=
  close (finite k) s

theorem at_row {B l c i : M} (g : Good (step k) B l c) (hi : lt i l)
    (d : Read B c i r) : Prov (step k) r := by
  let P := fun j => lt j l → ∀ t, Read B c j t → Prov (step k) t
  have dp : Definable P := by
    unfold Definable P
    apply dp_imp
    · exact dp_lt (dt_var 0) (dt_const l)
    apply dp_all
    exact dp_imp (app₂ (LTF.H.digit_def B c) (dt_var 1) (dt_var 0))
      (app₁ (defProv k) (dt_var 0))
  suffices P i from this hi _ d
  apply strong_induction_on i dp
  intro j ih hj t ht
  obtain ⟨u,hu,s⟩ := g.2.2 j hj
  rw [ht.unique hu]
  apply append_row
  refine monotone (finite k) ?_ u s
  rintro w ⟨v,hv,rw⟩
  exact ih v hv (lt_trans hv hj) w rw

theorem last_row (hr : Prov (step k) r) : step k (Prov (step k)) r := by
  obtain ⟨B,l,c,g,i,hi,_,d⟩ := hr
  obtain ⟨u,hu,s⟩ := g.2.2 i hi
  rw [d.unique hu]
  refine monotone (finite k) ?_ u s
  rintro t ⟨j,hj,rd⟩
  exact at_row g (lt_trans hj hi) rd

def Formed (k : Kind) (p : M) := ∃ h, Row k 0 [p,h]
def Self (k : Kind) (p x : M) := Row k 2 [p,x,x,p]

theorem wf_out (d : Row k 0 [p,h]) : WF (refs (Prov (step k))) p h := by
  have a := last_row d
  simpa [step,syntaxRow,LTF.H.pack,Internal.pair_eq,num_inj,and_assoc] using a

theorem wf_in (d : WF (refs (Prov (step k))) p h) : Row k 0 [p,h] :=
  append_row (.inl (.inl ⟨_,_,rfl,d⟩))

theorem self_in (d : Replace (refs (Prov (step k))) p x x p) : Self k p x :=
  append_row (.inl (.inr (.inr (.inl ⟨_,_,_,_,rfl,d⟩))))

theorem absent_in (d : Absent (refs (Prov (step k))) p x) : Row k 1 [p,x] :=
  append_row (.inl (.inr (.inl ⟨_,_,rfl,d⟩)))

theorem proof_out (d : TheoremOf k p) : derive k (refs (Prov (step k))) p := by
  have a := last_row d
  simpa [step,syntaxRow,LTF.H.pack,Internal.pair_eq,num_inj,and_assoc] using a

theorem proof_in (d : derive k (refs (Prov (step k))) p) : TheoremOf k p :=
  append_row (.inr ⟨p,rfl,d⟩)

theorem typed (d : TheoremOf k p) : Formed k p := (proof_out d).1

end
end F1PA.ZF
