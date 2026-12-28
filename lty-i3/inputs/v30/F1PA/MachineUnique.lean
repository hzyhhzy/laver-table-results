import F1PA.Machine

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

local macro "read_rule" : tactic =>
  `(tactic| (intro h; simpa [step,tag,Internal.pair_eq,num_inj,and_assoc] using unfold_record h))
theorem Look.out : Look d a b c → checkLook (Prov step) d a b c := by read_rule
theorem Power.out : Power d i a → checkPower (Prov step) d i a := by read_rule
theorem Query.out : Query i b z c → checkQuery (Prov step) i b z c := by read_rule
theorem Skip.out : Skip i b z → checkSkip (Prov step) i b z := by read_rule
theorem Stops.out : Stops i b → checkStop (Prov step) i b := by read_rule

theorem Look.make (h : checkLook (Prov step) d a b c) : Look d a b c :=
  LTF.Transfer.Tapes.close finite (.inl ⟨_,_,_,_,rfl,h⟩)
theorem Power.make (h : checkPower (Prov step) d i a) : Power d i a :=
  LTF.Transfer.Tapes.close finite (.inr (.inl ⟨_,_,_,rfl,h⟩))
theorem Query.make (h : checkQuery (Prov step) i b z c) : Query i b z c :=
  LTF.Transfer.Tapes.close finite (.inr (.inr (.inl ⟨_,_,_,_,rfl,h⟩)))
theorem Skip.make (h : checkSkip (Prov step) i b z) : Skip i b z :=
  LTF.Transfer.Tapes.close finite (.inr (.inr (.inr (.inl ⟨_,_,_,rfl,h⟩))))
theorem Stops.make (h : checkStop (Prov step) i b) : Stops i b :=
  LTF.Transfer.Tapes.close finite (.inr (.inr (.inr (.inr ⟨_,_,rfl,h⟩))))

theorem Look.bounds (h : Look d a b c) : lt (num 0) c ∧ le c d :=
  ⟨h.out.2.2.2.2.1,lt_succ.mp h.out.2.2.2.2.2.1⟩

theorem not_one (h : lt (num 0) a) : S a ≠ num 1 := by
  rw [numeral 0]
  intro e
  exact lt_irrefl _ (succ_inj e ▸ h : lt (num 0) (num 0 : M))

/-- Uniqueness does not require assuming the existence of a full table.
Only two successful (possibly nonstandard) lookup records are needed. -/
theorem Look.unique (h : Look d a b c) (g : Look d a b w) : c = w := by
  let Q (r : M) := ∀ d a b c, r = tag 0 [d,a,b,c] → ∀ w, Look d a b w → c = w
  have defQ : Definable Q := by
    unfold Definable Q
    apply dp_all; apply dp_all; apply dp_all; apply dp_all; apply dp_imp
    · exact dp_eq (dt_var 4) (dt_tag4 0 (dt_var 3) (dt_var 2) (dt_var 1) (dt_var 0))
    apply dp_all; apply dp_imp
    · exact app₁ prov_def (dt_tag4 0 (dt_var 4) (dt_var 3) (dt_var 2) (dt_var 0))
    · exact dp_eq (dt_var 1) (dt_var 0)
  suffices Q (tag 0 [d,a,b,c]) from this _ _ _ _ rfl _ g
  apply trace_induction defQ _ h
  intro r st d a b c eq w other
  subst r
  have q : checkLook (fun x => Prov step x ∧ Q x) d a b c := by
    simpa [step,tag,Internal.pair_eq,num_inj,and_assoc] using st
  have q' := other.out.2.2.2.2.2.2
  rcases q.2.2.2.2.2.2 with ⟨rfl,rfl⟩ | ⟨ad,v⟩
  · rcases q' with ⟨_,eq⟩ | ⟨no,_⟩
    · exact eq.symm
    · exact False.elim (lt_irrefl _ no)
  rcases q' with ⟨rfl,_⟩ | ⟨_,v'⟩
  · exact False.elim (lt_irrefl _ ad)
  rcases v with ⟨e,f⟩ | ⟨y,t,py,ey,first,second⟩
  · rcases v' with ⟨_,k⟩ | ⟨z,_,pz,ez,_⟩
    · exact f.trans k.symm
    · exact False.elim (not_one pz (ez.symm.trans e))
  · rcases v' with ⟨e,_⟩ | ⟨z,u,_,ez,left,right⟩
    · exact False.elim (not_one py (ey.symm.trans e))
    have yz := succ_inj (ey.symm.trans ez)
    subst z
    have tu := first.2 _ _ _ _ rfl u left
    subst u
    exact second.2 _ _ _ _ rfl w right

theorem Power.unique (h : Power d i a) (g : Power d i b) : a = b := by
  let P (j : M) := ∀ u v, Power d j u → Power d j v → u = v
  have dp : Definable P := by
    unfold Definable P
    apply dp_all; apply dp_all; apply dp_imp
    · exact app₁ prov_def (dt_tag3 1 (dt_const d) (dt_var 2) (dt_var 1))
    apply dp_imp
    · exact app₁ prov_def (dt_tag3 1 (dt_const d) (dt_var 2) (dt_var 0))
    exact dp_eq (dt_var 1) (dt_var 0)
  suffices P i from this a b h g
  apply induction_on i dp
  · intro u v l r
    rcases l.out with ⟨_,rfl⟩|⟨j,_,eq,_⟩
    · rcases r.out with ⟨_,rfl⟩|⟨j,_,eq,_⟩
      · rfl
      · exact False.elim (succ_ne_zero j eq.symm)
    · exact False.elim (succ_ne_zero j eq.symm)
  · intro j ih u v l r
    rcases l.out with ⟨e,_⟩|⟨j₁,t,e₁,p₁,h₁⟩
    · exact False.elim (succ_ne_zero _ e)
    rcases r.out with ⟨e,_⟩|⟨j₂,s,e₂,p₂,h₂⟩
    · exact False.elim (succ_ne_zero _ e)
    have a₁ := succ_inj e₁
    have a₂ := succ_inj e₂
    subst j₁; subst j₂
    have e := ih t s p₁ p₂
    subst s
    exact Look.unique h₁ h₂

theorem Query.unique (h : Query i b z c) (g : Query i b z w) : c = w := by
  obtain ⟨a,p,t⟩ := h.out.2
  obtain ⟨a',p',t'⟩ := g.out.2
  have e := Power.unique p p'
  subst a'
  exact Look.unique t t'

end
end F1PA.Machine

