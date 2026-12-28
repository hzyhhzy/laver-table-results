import F1PA.MachineUnique

namespace F1PA.Machine
open LTF.A.Model hiding slot
open LTF.A.Model.Sequence
open LTF.Transfer.Tapes (Finitary Supported fixed atom witness either both close monotone)
noncomputable section
set_option maxHeartbeats 1600000
variable {M : Type} [Ops M] {d i b a c y t z j u v w f q l : M} {n : Nat}

open F1PA.Internal (dt_tag2 dt_tag4)
open F1PA.Reading (dt_tag3)
variable [IsPA M]

def Rejected (i b z : M) :=
  le b z ∧ ∀ t, le b t → lt t z → Query i b t (size t)

theorem skipped (i b z : M) : Skip i b z ↔ Rejected i b z := by
  let P (z : M) := Skip i b z ↔ Rejected i b z
  have dp : Definable P := by
    unfold Definable P Rejected le Skip Query
    apply dp_iff
    · exact app₁ prov_def (dt_tag3 3 (dt_const i) (dt_const b) (dt_var 0))
    apply dp_and
    · exact dp_or (dp_lt (dt_const b) (dt_var 0)) (dp_eq (dt_const b) (dt_var 0))
    apply dp_all; apply dp_imp
    · exact dp_or (dp_lt (dt_const b) (dt_var 0)) (dp_eq (dt_const b) (dt_var 0))
    apply dp_imp
    · exact dp_lt (dt_var 0) (dt_var 1)
    exact app₁ prov_def (dt_tag4 2 (dt_const i) (dt_const b) (dt_var 0)
      (dt_pow (dt_const _) (dt_var 0)))
  change P z
  apply strong_induction_on z dp
  intro j ih
  constructor
  · intro h
    rcases h.out with rfl | ⟨x,rfl,k,t⟩
    · exact ⟨.inr rfl,fun _ u v => False.elim (not_lt_of_le u v)⟩
    · have g := (ih x (lt_succ_self x)).mp k
      refine ⟨.inl (lt_succ.mpr g.1),?_⟩
      intro l bl lj
      rcases lt_succ.mp lj with lx|rfl
      · exact g.2 l bl lx
      · exact t
  · rintro ⟨bj,k⟩
    rcases bj with bj | rfl
    · obtain ⟨x,rfl⟩ := pos_is_succ (lt_of_le_of_lt (zero_le b) bj)
      have bx : le b x := lt_succ.mp bj
      have prior := (ih x (lt_succ_self _)).mpr
        ⟨bx,fun t l e => k t l (lt_trans e (lt_succ_self _))⟩
      exact Skip.make (.inr ⟨_,rfl,prior,k _ bx (lt_succ_self _)⟩)
    · exact Skip.make (.inl rfl)

def First (i b z : M) :=
  Rejected i b z ∧ ∃ c, Query i b z c ∧ lt c (size z)

theorem First.least (h : First i b z) (q : Query i b t c) (p : lt c (size t)) :
    le z t := by
  apply le_of_not_lt
  intro tz
  have eq := q.unique (h.1.2 t (lt_succ.mp q.out.1) tz)
  exact lt_irrefl _ (eq ▸ p : lt (size t) (size t))

theorem First.unique (h : First i b z) (g : First i b t) : z = t := by
  obtain ⟨_,l,m⟩ := h.2
  obtain ⟨_,p,q⟩ := g.2
  exact le_antisymm (h.least p q) (g.least l m)

theorem unfold_stop (i b : M) :
    Stops i b ↔ b = num 0 ∨
      (lt (num 0) b ∧ ∃ y, First i b (add y (num 2)) ∧ Stops (S i) y) := by
  constructor
  · intro h
    rcases h.out with e|⟨p,z,c,y,s,q,l,rfl,t⟩
    · exact .inl e
    · exact .inr ⟨p,y,⟨(skipped ..).mp s,c,q,l⟩,t⟩
  · rintro (e|⟨p,y,⟨k,c,q,l⟩,t⟩)
    · exact Stops.make (.inl e)
    · exact Stops.make (.inr ⟨p,_,c,y,(skipped ..).mpr k,q,l,rfl,t⟩)

theorem run_step (h : lt (num 0) b) (s : First i b (add y (num 2))) :
    Stops i b ↔ Stops (S i) y := by
  rw [unfold_stop]
  constructor
  · rintro (e|⟨_,v,f,g⟩)
    · exact False.elim (lt_irrefl _ (e ▸ h : lt (num 0) (num 0 : M)))
    have eq := add_right_cancel (f.unique s)
    exact eq ▸ g
  · exact fun t => .inr ⟨h,y,s,t⟩

theorem running (h : ¬ Stops i b) : lt (num 0) b := by
  rcases zero_le b with p|e
  · exact p
  · exact False.elim (h (Stops.make (.inl e.symm)))

theorem first_row (b z c : M) :
    Query (num 0) b z c ↔ le b z ∧ Look (size z) (num 1) (size b) c := by
  constructor
  · intro h
    obtain ⟨l,a,p,t⟩ := h.out
    rcases Power.out p with ⟨_,rfl⟩|⟨j,_,e,_⟩
    · exact ⟨lt_succ.mp l,t⟩
    · exact False.elim (succ_ne_zero j e.symm)
  · rintro ⟨l,t⟩
    exact Query.make ⟨lt_succ.mpr l,_,Power.make (.inl ⟨rfl,rfl⟩),t⟩

theorem unbounded (H : sat (Internal.empty (M:=M)) Tot) (b : M) (p : lt (num 0) b) :
    ∃ z c, le b z ∧ Look (size z) (num 1) (size b) c ∧ lt c (size z) := by
  have t := total.mp H b
  rcases (unfold_stop ..).mp t with e|⟨_,y,⟨_,c,q,l⟩,_⟩
  · exact False.elim (lt_irrefl _ (e ▸ p : lt (num 0) (num 0 : M)))
  · have a := (first_row ..).mp q
    exact ⟨_,c,a.1,a.2,l⟩

end
end F1PA.Machine

