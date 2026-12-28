import YarnI3.WordSum

/-! Linearity of the single order is inherited from linearity on each width, using the exact pairing function in the compiled presentation. -/
namespace YarnI3
open F1PA.Sets hiding pair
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

namespace Series.Family

variable (F : Family) {j : M}

theorem part (h : F.Member (pair i u)) : F.P i u := by
  rcases h with z|⟨j,v,e,t⟩
  · exact (nonzero_pair i u z).elim
  obtain ⟨rfl,rfl⟩ := pair_inj e
  exact t

omit [IsPA M] in
theorem includePair (t : F.P i u) : F.Member (pair i u) := .inr ⟨_,_,rfl,t⟩

theorem at_top (i u : M) : F.Before (pair i u) (num 0) := .inl ⟨nonzero_pair i u,rfl⟩

theorem top_last (v : M) : ¬ F.Before (num 0) v := by
  rintro (⟨h,_⟩|⟨i,u,_,_,h,_⟩)
  · exact h rfl
  exact nonzero_pair i u h.symm

theorem pairs : F.Before (pair i u) (pair j v) ↔ F.Earlier i u j v := by
  constructor
  · rintro (⟨_,h⟩|⟨a,x,b,y,p,q,r⟩)
    · exact (nonzero_pair j v h).elim
    obtain ⟨rfl,rfl⟩ := pair_inj p
    obtain ⟨rfl,rfl⟩ := pair_inj q
    exact r
  exact fun h => .inr ⟨i,u,j,v,rfl,rfl,h⟩

theorem same_width : F.Before (pair i u) (pair i v) ↔ F.R i u v :=
  (F.pairs).trans ⟨fun h => (h.resolve_left (lt_irrefl _)).2,fun h => .inr ⟨rfl,h⟩⟩

theorem linear (ord : ∀ i : M, OrderTest (F.P i) (F.R i)) : OrderTest (M:=M) F.Member F.Before := by
  constructor
  · rintro x (rfl|⟨i,u,rfl,p⟩)
    · exact F.top_last _
    exact fun h => (ord _).irrel _ p ((F.same_width).mp h)
  · rintro x y (rfl|⟨i,u,rfl,p⟩) h
    · rcases h with rfl|⟨j,v,rfl,q⟩
      · exact .inr (.inl rfl)
      exact .inr (.inr (F.at_top _ _))
    rcases h with rfl|⟨j,v,rfl,q⟩
    · exact .inl (F.at_top _ _)
    rcases lt_trichotomy i j with l|rfl|l
    · exact .inl ((F.pairs).mpr (.inl l))
    · exact ((ord _).tri _ _ p q).imp (F.same_width).mpr
        (Or.imp (congrArg (pair _)) (F.same_width).mpr)
    exact .inr (.inr ((F.pairs).mpr (.inl l)))
  rintro x y z (rfl|⟨i,u,rfl,p⟩) t s l m
  · exact (F.top_last _ l).elim
  rcases t with rfl|⟨j,v,rfl,q⟩
  · exact (F.top_last _ m).elim
  rcases s with rfl|⟨k,w,rfl,b⟩
  · exact F.at_top _ _
  apply (F.pairs).mpr
  rcases (F.pairs).mp l with a|⟨rfl,a⟩
  · rcases (F.pairs).mp m with c|⟨rfl,_⟩
    · exact .inl (lt_trans a c)
    exact .inl a
  rcases (F.pairs).mp m with c|⟨rfl,c⟩
  · exact .inl c
  exact .inr ⟨rfl,(ord _).trans _ _ _ p q b a c⟩

end Series.Family

end KB

end Bounded

end
end YarnI3
