import F1PA.ReadFinish

namespace F1PA.ZF
open LTF.A.Model hiding slot
open LTF.A.Model.Sequence (Prov Read Seen Good)
open LTF.B.FromTape.Source
noncomputable section
set_option maxHeartbeats 1100000
variable {M X : Type} [Ops M] {p q a b c h i j x y z m : M} {k : Kind}

/- Lift a fixed pure proof to either scheme checker in any PA model. -/
open LTF.HUGE.Finite in
theorem lift_pure [IsPA M] {A : LTF.B.Fm} (k : Kind) (d : LTF.HUGE.Standard.Proved A) :
    TheoremOf k (num A.code : M) := by
  obtain ⟨t,h⟩ := (code_iff k A.code).mpr (LTF.HUGE.Rows.into_scheme d)
  have std : StdN.sat (StdN.values A.code t) (Prf k) := (Sets.satNat _ _).mp h
  exact (code_iff ..).mp ⟨_,finite_tape k _ _ std⟩

variable [IsPA M]
theorem formed_body (k : Kind) : Formed k (body (M:=M) k) := by
  obtain ⟨A,c,d⟩ := Sets.pure_derivation
  have h := lift_pure (M:=M) k d
  rw [c,uniform_value] at h
  have u := of_imp (of_all (typed h))
  cases k
  · exact u.2
  · exact u.1

theorem formed_atom (k : Kind) (g : IsAtom p i j) : Formed k p :=
  ⟨S (add i j),wf_in (.inl ⟨_,_,g,lt_succ.mpr (le_add_right ..),lt_succ.mpr (le_add_left ..)⟩)⟩
theorem formed_equal (k : Kind) (i j : M) : Formed k (equal i j) :=
  formed_atom k (.inl rfl : IsAtom _ i j)
theorem formed_mem (k : Kind) (i j : M) : Formed k (member i j) :=
  formed_atom k (.inr rfl : IsAtom _ i j)
theorem formed_empty (k : Kind) (i : M) : Formed k (emptyAt i) :=
  (formed_mem k (num 2) i).neg.all _
theorem formed_succ (k : Kind) (j i : M) : Formed k (succAt j i) := by
  have l := formed_mem k (num 2) i
  have r := (formed_mem k (num 2) j).neg.imp (formed_equal k (num 2) j)
  exact ((l.imp r).and (r.imp l)).all _

/-- Both names 0 and 1 are needed, as successive numeral rows alternate. -/
def Name (k : Kind) (x i p : M) := Row k 4 [x,i,p] ∧ Formed k p

omit [IsPA M] in
theorem nameDef (k : Kind) (i : M) : Definable (fun x => ∃ p, Name k x i p) := by
  unfold Definable
  apply dp_ex; apply dp_and
  · exact app₁ (defProv k) (Reading.dt_tag3 4 (dt_var 1) (dt_const i) (dt_var 0))
  · apply dp_ex
    exact app₁ (defProv k) (Internal.dt_tag2 0 (dt_var 1) (dt_var 0))

theorem name_zero (k : Kind) (hi : lt i (num 2)) : Name k (num 0) i (emptyAt i) :=
  ⟨append_row (.inl (.inr (.inr (.inr (.inr ⟨_,_,_,rfl,hi,.inl ⟨rfl,rfl⟩⟩))))),
    formed_empty k i⟩

theorem Name.succ (d : Name k x j q) (hi : lt i (num 2)) (eq : add i j = num 1) :
    Name k (S x) i (exS j (andS q (succAt j i))) :=
  ⟨append_row (.inl (.inr (.inr (.inr (.inr
    ⟨_,_,_,rfl,hi,.inr ⟨_,_,_,rfl,eq,d.1,rfl⟩⟩))))),
   (d.2.and (formed_succ k j i)).ex j⟩

theorem both_names (k : Kind) (x : M) :
    (∃ p, Name k x (num 0) p) ∧ (∃ p, Name k x (num 1) p) := by
  have h : lt (num 1 : M) (num 2) := num_lt.mpr (by decide)
  apply induction_on (P := fun t => (∃ p, Name k t (num 0) p) ∧ (∃ p, Name k t (num 1) p)) x (dp_and (nameDef k (num 0)) (nameDef k (num 1)))
  · exact ⟨⟨_,name_zero k zero_lt_two⟩,⟨_,name_zero k h⟩⟩
  · rintro t ⟨⟨a,d⟩,⟨b,e⟩⟩
    exact ⟨⟨_,e.succ zero_lt_two (zero_add _)⟩,⟨_,d.succ h (add_zero _)⟩⟩

theorem use_name (d : Name k (S x) (num 0) p) : TheoremOf k (sentence k p) :=
  proof_in ⟨(d.2.and (formed_body k)).ex _,.inr (.inr (.inl ⟨_,_,zero_lt_succ x,d.1,rfl⟩))⟩

theorem axiom_for (k : Kind) (x : M) :
    ∃ a d, Row k 4 [S x,num 0,a] ∧ sat (Internal.values (sentence k a) d) (Prf k) := by
  obtain ⟨a,h⟩ := (both_names k (S x)).1
  obtain ⟨d,t⟩ := (code_iff k _).mpr (use_name h)
  exact ⟨a,d,h.1,t⟩

end
end F1PA.ZF
