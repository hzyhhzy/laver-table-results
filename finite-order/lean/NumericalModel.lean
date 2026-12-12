import Truth
/-! The numerical reduct obeys the Peano and elementary recursion equations.
    Each equation is checked in a common finite numerical diagram. -/
set_option autoImplicit false
namespace ZOmega.Henkin
open FiniteTypes (Lev V VN Ren Ctx wk lift plug keepArg)
open FiniteTypes.Lev
variable {i : Nat}

theorem equation (t u : Tm (CtxAt i)) (h : ∀ e, t.val e = u.val e) :
    val t = val u := by
  obtain ⟨e,p⟩ := actual (i:=i) [.eq t u]
  exact (val_eq ..).mpr ((p _ List.mem_cons_self).mpr (h e))

theorem arithmetic : M.Arithmetic := by
  constructor
  · intro x
    obtain ⟨i,v,rfl⟩ := express x
    have h : val (.succ (.v v)) ≠ val (i:=i) .zero := by
      obtain ⟨e,p⟩ := actual (i:=i) [.ne (.succ (.v v)) .zero]
      exact (neq ..).mp ((p _ List.mem_cons_self).mpr (Nat.succ_ne_zero _))
    simp only [val_succ,val_var,val_zero] at h
    exact h
  · intro x y
    obtain ⟨i,v,w,rfl,rfl⟩ := two x y
    intro h
    have hs : val (.succ (.v v)) = val (.succ (.v w)) := by
      rw [val_succ,val_succ,val_var,val_var]
      exact h
    obtain ⟨e,p⟩ := actual (i:=i) [.eq (.succ (.v v)) (.succ (.v w)),.eq (.v v) (.v w)]
    have eq : (e v).succ = (e w).succ := (p _ List.mem_cons_self).mp ((val_eq ..).mp hs)
    exact tokenEq.mpr ((p (.eq (.v v) (.v w)) (by simp)).mpr (Nat.succ.inj eq))
  · intro x
    obtain ⟨i,v,rfl⟩ := express x
    have h := equation (.bin .add (.v v) .zero) (.v v)
      (fun _ => rfl)
    simp only [val_bin,val_var,val_zero] at h
    exact h
  · intro x y
    obtain ⟨i,v,w,rfl,rfl⟩ := two x y
    have h := equation (.bin .add (.v v) (.succ (.v w))) (.succ (.bin .add (.v v) (.v w)))
      (fun _ => rfl)
    simp only [val_bin,val_var,val_succ] at h
    exact h
  · intro x
    obtain ⟨i,v,rfl⟩ := express x
    have h := equation (.bin .mul (.v v) .zero) .zero
      (fun _ => rfl)
    simp only [val_bin,val_var,val_zero] at h
    exact h
  · intro x y
    obtain ⟨i,v,w,rfl,rfl⟩ := two x y
    have h := equation (.bin .mul (.v v) (.succ (.v w))) (.bin .add (.bin .mul (.v v) (.v w)) (.v v))
      (fun _ => rfl)
    simp only [val_bin,val_var,val_succ] at h
    exact h
  · intro x
    obtain ⟨i,v,rfl⟩ := express x
    have h := equation (.bin .pow (.v v) .zero) (.succ .zero)
      (fun _ => rfl)
    simp only [val_bin,val_var,val_zero,val_succ] at h
    exact h
  · intro x y
    obtain ⟨i,v,w,rfl,rfl⟩ := two x y
    have h := equation (.bin .pow (.v v) (.succ (.v w))) (.bin .mul (.bin .pow (.v v) (.v w)) (.v v))
      (fun _ => rfl)
    simp only [val_bin,val_var,val_succ] at h
    exact h
  · intro x
    obtain ⟨i,v,rfl⟩ := express x
    have h := equation (.bin .sub (.v v) .zero) (.v v)
      (fun _ => rfl)
    simp only [val_bin,val_var,val_zero] at h
    exact h
  · intro x
    obtain ⟨i,v,rfl⟩ := express x
    have h := equation (.bin .sub .zero (.v v)) .zero
      (fun _ => Nat.zero_sub _)
    simp only [val_bin,val_var,val_zero] at h
    exact h
  · intro x y
    obtain ⟨i,v,w,rfl,rfl⟩ := two x y
    have h := equation (.bin .sub (.succ (.v v)) (.succ (.v w))) (.bin .sub (.v v) (.v w))
      (fun _ => Nat.succ_sub_succ_eq_sub ..)
    simp only [val_bin,val_var,val_succ] at h
    exact h
  · intro x
    obtain ⟨i,v,rfl⟩ := express x
    have h := equation (.bin .div (.v v) .zero) .zero
      (fun _ => Nat.div_zero _)
    simp only [val_bin,val_var,val_zero] at h
    exact h
  · intro x
    obtain ⟨i,v,rfl⟩ := express x
    have h := equation (.bin .mod (.v v) .zero) (.v v)
      (fun _ => Nat.mod_zero _)
    simp only [val_bin,val_var,val_zero] at h
    exact h
  · intro x y
    obtain ⟨i,v,w,rfl,rfl⟩ := two x y
    have h := equation (.bin .add (.bin .mod (.v v) (.v w)) (.bin .mul (.v w) (.bin .div (.v v) (.v w)))) (.v v)
      (fun _ => Nat.mod_add_div _ _)
    simp only [val_bin,val_var] at h
    exact h
  · intro x y
    obtain ⟨i,v,w,rfl,rfl⟩ := two x y
    have h := equation (.bin .sub (.bin .mod (.v v) (.succ (.v w))) (.v w)) .zero
      (fun _ => Nat.sub_eq_zero_of_le (Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))))
    simp only [val_bin,val_var,val_zero,val_succ] at h
    exact h

end ZOmega.Henkin
