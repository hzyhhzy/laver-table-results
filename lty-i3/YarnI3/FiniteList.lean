import YarnI3.OffsetTable

/-! An internal list of any standard finite length in a possibly nonstandard arithmetic presentation. -/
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

namespace Interval
open LTF.A.Model (Ops IsPA num add S mul lt le pair pow le_refl le_trans zero_le lt_succ_self)
variable {M I : Type} [Ops M] {w v k u b f g x y z l D V : X} {Γ : Scope I X}
  {A : F1PA.Sets.Presentation r w M}

open LTF.A.Model (numeral num_inj num_lt lt_succ lt_num_iff)
variable [IsPA M]

theorem finite_list (A : F1PA.Sets.Presentation r w M) (u : M → X) (n : Nat) :
    ∃ f, Fn r f (A.bar (num n)) ∧ ∀ i, lt i (num n) → At r f (A.bar i) (u i) := by
  induction n with
  | zero =>
    refine ⟨A.bar (num 0),⟨fun x h => (A.zero _ h).elim,fun x h => (A.zero _ h).elim⟩,?_⟩
    intro i h
    exact (LTF.A.Model.not_lt_zero i h).elim
  | succ n ih =>
    obtain ⟨f,h,t⟩ := ih
    rw [A.numeral n]
    obtain ⟨g,j,k,l⟩ := h.extend A.U (A.next _) (u (num n))
    refine ⟨g,j,fun i e => ?_⟩
    rcases lt_succ.mp e with a|rfl
    · exact l _ _ (t i a)
    exact k

theorem below_one {i : M} (h : lt i (num 1)) : i = num 0 := by
  obtain ⟨a,t,rfl⟩ := lt_num_iff.mp h
  exact congrArg num (by omega)

theorem at_most_one {i : M} (h : le i (num 1)) : i = num 0 ∨ i = num 1 :=
  h.imp_left below_one

open scoped Classical in
def cap (a b c : X) (i : M) := if i = num 0 then a else if i = num 1 then b else c

omit [IsPA M] in
theorem cap_zero (a b c : X) : cap a b c (num 0 : M) = a := by simp [cap]

theorem cap_one (a b c : X) : cap a b c (num 1 : M) = b := by
  simp [cap,num_inj]

theorem cap_two (a b c : X) : cap a b c (num 2 : M) = c := by
  simp [cap,num_inj]

theorem three_values (A : F1PA.Sets.Presentation r w M) (u : M → X) :
    ∃ f, ∀ i, le i (S (num 1)) → ∀ y, At r f (A.bar i) y ↔ y = u i := by
  obtain ⟨f,h,t⟩ := finite_list A u 3
  refine ⟨f,fun i d y => ?_⟩
  have k : lt i (num 3) := by rw [A.numeral 2,A.numeral 1]; exact lt_succ.mpr d
  exact ⟨fun e => h.unique e (t _ k),fun e => e.symm ▸ t _ k⟩

end Interval

end
end YarnI3
