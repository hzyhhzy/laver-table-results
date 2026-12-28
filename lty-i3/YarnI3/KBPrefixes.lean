import YarnI3.KBCompare

/-! Prefix calculations work uniformly up to any internal index. A strict first difference always occurs before the end of the smaller word. -/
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

namespace Bounded
open LTF.A.Model (Ops IsPA num S le lt zero_le lt_succ_self le_refl lt_of_le_of_lt
  lt_of_lt_of_le lt_trans le_trans le_of_lt lt_irrefl add mul pow DP DT Definable Definable₂
  dt_var dt_const dt_add dt_mul dt_pow dp_eq dp_lt dp_and dp_or dp_imp dp_all dp_ex dp_not)
open scoped F1PA.Sets.World LTF.HUGE.Finite
attribute [local instance] World.pa
variable {M : Type} [Ops M] [IsPA M] {n k : Nat}

open LTF.A.Model (numeral add_zero add_succ mul_zero mul_succ pow_zero pow_succ zero_or_succ
  succ_ne_zero succ_inj not_lt_zero lt_succ)
variable {E : Engine M} {x : Fin n → M} {a b c i j : M} {p q g : PR n}

open F1PA (Matrix)
open LTF.A.Model (sat val sat_ex sat_and val_lift)
open LTF.A.Model.Cutoff (dp_sat)
open Laver.Arith (Term Form)
open F1PA.Internal (every_iff either_iff)

open LTF.A.Model (pair pair_inj pow_lt_pow_two)
open LTF.A.Model.Cutoff (Large)
open LTF.A.Model.Sequence (tag Read)
open F1PA.Machine (First size skipped)
local infixr:38 " ⋏ " => Matrix.both
local infixr:36 " ⋎ " => Matrix.either
local infixr:34 " ⟹ " => implies
local infix:50 " ≐ " => Matrix.eq
local infix:50 " ≺ₙ " => Matrix.lt
local postfix:max " ↑ₜ" => Laver.Arith.Term.lift

namespace KB
open LTF.A.Model (lt_trichotomy le_of_not_lt not_lt_of_le le_add_left le_add_right
  fst_lt_pair snd_lt_pair pair_pos lt_asymm zero_lt_succ)
variable {u v w t z l B h e d : M}

variable {m : M}

theorem Ahead.ne (h : Ahead a b) : a ≠ b := by
  rintro rfl
  exact h.2.elim h.1 (lt_irrefl _)
omit [IsPA M] in
theorem Ahead.first (h : Ahead a b) (q : b ≠ num 0) : lt a b := h.2.resolve_left q

theorem Ahead.trans (h : Ahead a b) (g : Ahead b c) : Ahead a c :=
  ⟨h.1,g.2.imp id (lt_trans (h.first g.1))⟩

theorem ahead_total (a b : M) : Ahead a b ∨ a = b ∨ Ahead b a := by
  by_cases h : a = num 0
  · by_cases t : b = num 0
    · exact .inr (.inl (h.trans t.symm))
    exact .inr (.inr ⟨t,.inl h⟩)
  by_cases g : b = num 0
  · exact .inl ⟨h,.inl g⟩
  exact (lt_trichotomy a b).imp (fun l => ⟨h,.inr l⟩)
    (Or.imp id (fun l => ⟨g,.inr l⟩))

theorem Digit.equal (p : Digit u i a) (q : Digit v i a) : Equal u v i :=
  ⟨a,p.bound,p,q⟩

theorem Equal.left (h : Equal u v i) (q : Digit v i a) : Digit u i a := by
  obtain ⟨b,_,d,e⟩ := h
  exact e.unique q ▸ d

theorem Equal.symm (h : Equal u v i) : Equal v u i := by
  obtain ⟨a,_,d,e⟩ := h
  exact e.equal d

theorem Equal.right (h : Equal u v i) (q : Digit u i a) : Digit v i a := h.symm.left q

theorem Equal.trans (h : Equal u v i) (q : Equal v w i) : Equal u w i := by
  obtain ⟨a,_,d,e⟩ := h
  exact d.equal (q.right e)

theorem diff (p : Digit u i a) (q : Digit v i b) (h : Ahead a b) : Different u v i :=
  ⟨a,p.bound,b,q.bound,p,q,h⟩

theorem Different.order (h : Different u v i) (p : Digit u i a) (q : Digit v i b) : Ahead a b := by
  obtain ⟨a',_,b',_,d,e,h⟩ := h
  rwa [← d.unique p,← e.unique q]

theorem Different.conflict (h : Different u v i) (q : Equal u v i) : False := by
  obtain ⟨a,_,d,e⟩ := q
  exact (h.order d e).ne rfl

theorem Different.bound (h : Different u v i) : lt i u := by
  obtain ⟨_,_,_,_,d,_,p⟩ := h
  exact Classical.byContradiction fun g => p.1 (d.after (le_of_not_lt g))

theorem Different.left (h : Different u v i) (l : Equal w u i) : Different w v i := by
  obtain ⟨_,_,_,_,d,e,p⟩ := h
  exact diff (l.left d) e p

theorem Different.right (h : Different u v i) (l : Equal v w i) : Different u w i := by
  obtain ⟨_,_,_,_,d,e,p⟩ := h
  exact diff d (l.right e) p

theorem Different.trans (h : Different u v i) (l : Different v w i) : Different u w i := by
  obtain ⟨_,_,_,_,d,e,p⟩ := h
  obtain ⟨_,_,_,_,g,t,q⟩ := l
  rw [← e.unique g] at q
  exact diff d t (p.trans q)

theorem Prefix.symm (h : Prefix u v i) : Prefix v u i := fun j k => (h j k).symm

theorem Prefix.trans (h : Prefix u v i) (g : Prefix v w i) : Prefix u w i :=
  fun j k => (h j k).trans (g j k)

theorem Prefix.shrink (h : Prefix u v i) (s : le j i) : Prefix u v j :=
  fun _ l => h _ (lt_of_lt_of_le l s)

theorem Prefix.next (h : Prefix u v i) (s : Equal u v i) : Prefix u v (S i) := by
  intro j l
  rcases lt_succ.mp l with t|rfl
  · exact h j t
  exact s

theorem Node.refl (q : Node m u) (i : M) : Equal u u i := by
  obtain ⟨_,h⟩ := q.total i
  exact h.equal h

theorem Node.after (q : Node m u) (l : le u i) : Digit u i (num 0) := by
  obtain ⟨a,h⟩ := q.total i
  exact h.after l ▸ h

theorem Node.same (p : Node m u) (q : Node m v) (h : Prefix u v (add u v)) : Same u v := by
  intro i
  by_cases k : lt i (add u v)
  · exact h i k
  have l := le_of_not_lt k
  exact (p.after (le_trans (le_add_right ..) l)).equal (q.after (le_trans (le_add_left ..) l))

theorem lex (h : Prefix u v i) (d : Different u v i) : Lex u v := ⟨i,d.bound,h,d⟩

end KB

end Bounded

end
end YarnI3
