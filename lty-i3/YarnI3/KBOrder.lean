import YarnI3.KBPrefixes

/-! Linearity, transitivity and the two tests for proper end markers. The order of alternative certificates for an identical word cannot by itself cause a descent. -/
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

theorem Less.irrefl (h : Less u u) : False := by
  rcases h with ⟨i,_,_,_,_,_,_,p,q,r⟩|⟨_,q⟩
  · exact r.ne (p.unique q)
  exact lt_irrefl _ q

theorem Lex.trans (h : Lex u v) (g : Lex v w) : Lex u w := by
  obtain ⟨i,_,p,q⟩ := h
  obtain ⟨j,_,s,t⟩ := g
  rcases lt_trichotomy i j with l|rfl|l
  · exact lex (p.trans (s.shrink (le_of_lt l))) (q.right (s _ l))
  · exact lex (p.trans s) (q.trans t)
  exact lex ((p.shrink (le_of_lt l)).trans s) (t.left (p _ l))

omit [IsPA M] in
theorem Same.prefix (h : Same u v) (i : M) : Prefix u v i := fun j _ => h j

theorem Less.trans (p : Node m u) (q : Node m v) (r : Node m w)
    (h : Less u v) (g : Less v w) : Less u w := by
  rcases h with h|⟨s,k⟩ <;> rcases g with g|⟨t,l⟩
  · exact .inl (h.trans g)
  · obtain ⟨i,_,a,b⟩ := h
    have e := q.same r t
    exact .inl (lex (a.trans (e.prefix _)) (b.right (e _)))
  · obtain ⟨i,_,a,b⟩ := g
    have e := p.same q s
    exact .inl (lex ((e.prefix _).trans a) (b.left (e _)))
  exact .inr ⟨((p.same q s).prefix _).trans ((q.same r t).prefix _),lt_trans k l⟩

theorem compare_of_prefix (p : Node m u) (q : Node m v) (e : Prefix u v i)
    (h : ¬ Equal u v i) : Less u v ∨ u = v ∨ Less v u := by
  obtain ⟨a,da⟩ := p.total i
  obtain ⟨b,db⟩ := q.total i
  rcases ahead_total a b with t|rfl|t
  · exact .inl (.inl (lex e (diff da db t)))
  · exact (h (da.equal db)).elim
  exact .inr (.inr (.inl (lex e.symm (diff db da t))))

theorem Less.at_next (p : Node m u) (q : Node m v) (l : Less u v) (h : Prefix u v i) :
    Equal u v i ∨ Different u v i := by
  rcases l with ⟨j,_,e,d⟩|⟨e,_⟩
  · rcases lt_trichotomy i j with t|rfl|t
    · exact .inl (e _ t)
    · exact .inr d
    exact (d.conflict (h _ t)).elim
  exact .inl (p.same q e i)

theorem Less.at_end (p : Node m u) (q : Node m v) (l : Less u v) (h : Prefix u v i)
    (e : Digit u i (num 0)) : lt u v := by
  rcases l with ⟨j,_,_,d⟩|⟨_,t⟩
  · rcases lt_trichotomy j i with t|rfl|t
    · exact (d.conflict (h _ t)).elim
    · obtain ⟨_,b⟩ := q.total j
      exact ((d.order e b).1 rfl).elim
    obtain ⟨_,b⟩ := q.total j
    exact ((d.order (p.ended e (le_of_lt t)) b).1 rfl).elim
  exact t

variable (A : World X)

theorem trichotomy {m u v : A.NatIn} (p : Node m u) (q : Node m v) :
    Less u v ∨ u = v ∨ Less v u := by
  by_cases e : Same u v
  · rcases lt_trichotomy u v with l|g|l
    · exact .inl (.inr ⟨e.prefix _,l⟩)
    · exact .inr (.inl g)
    exact .inr (.inr (.inr ⟨(e.prefix _).symm,l⟩))
  obtain ⟨i,g⟩ := Classical.not_forall.mp e
  have d : Local A.rel (Root A.presentation.bar) (fun i => Equal u v i) := by
    apply Local.change (P:=fun i => ok (cons i (two u v)) (equalZ (.var 1) (.var 2) (.var 0)))
    · apply Local.sat_formula A.presentation
      intro t
      refine Fin.cases (Var.root _) (fun j => ?_) t
      exact Var.const (A.presentation.bar (two u v j))
    intro j
    exact ok_equal ..
  obtain ⟨j,a,b⟩ := A.presentation.first d.neg g
  exact compare_of_prefix p q (fun _ h => Classical.byContradiction (b _ h)) a

theorem linear (m : A.NatIn) : OrderTest (Node m) Less :=
  ⟨fun _ _ => Less.irrefl,fun _ _ => trichotomy A,fun _ _ _ p q r => Less.trans p q r⟩

end KB

end Bounded

end
end YarnI3
