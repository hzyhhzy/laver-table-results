import YarnI3.UniformTheories

/-! External interpretation of the ordinal sum. Its well-foundedness is equivalent to that of each summand, and all summands embed below the single last point. -/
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
variable {u v w t z l B h d : M}

namespace Series

structure Represents (F : Family) (Q : Nat → YarnI3.Presentation) : Prop where
  dom : ∀ i u, (Q i).member u ↔ F.P i u
  cmp : ∀ i u v, (Q i).before u v ↔ F.R i u v

namespace Family
variable (F : Family)

def top : F.whole.Elem := ⟨0,F.member.mpr (.inl rfl)⟩

theorem linear_whole (l : ∀ i : Nat, OrderTest (F.P i) (F.R i)) : Linear F.whole.lt := by
  have t := F.linear l
  have d (x : F.whole.Elem) := F.member.mp x.property
  exact ⟨fun x e => t.irrel _ (d x) (F.before.mp e),
    fun {x y z} p q => F.before.mpr
      (t.trans _ _ _ (d x) (d y) (d z) (F.before.mp p) (F.before.mp q)),
    fun x y => (t.tri _ _ (d x) (d y)).imp F.before.mpr (Or.imp Subtype.ext F.before.mpr)⟩

end Family

namespace Represents
variable {F : Family} {Q : Nat → YarnI3.Presentation} (e : Represents F Q)

def inject (i : Nat) (x : (Q i).Elem) : F.whole.Elem :=
  ⟨pair i x.val,F.member.mpr (F.includePair ((e.dom ..).mp x.property))⟩

theorem inject_iff (i : Nat) (x y : (Q i).Elem) :
    F.whole.lt (e.inject i x) (e.inject i y) ↔ (Q i).lt x y :=
  F.before.trans ((F.same_width).trans (e.cmp ..).symm)

theorem below (i : Nat) (x : (Q i).Elem) : F.whole.lt (e.inject i x) F.top :=
  F.before.mpr (F.at_top ..)

include e

theorem cut (i : Nat) (s : (Q i).sound) (t : F.whole.sound) :
    (Q i).order s ≤ (F.whole.order t).cut F.top :=
  ⟨⟨fun x => ⟨e.inject i x,e.below i x⟩,fun h => (e.inject_iff ..).mpr h⟩⟩

theorem linear (l : ∀ i, Linear (Q i).lt) : Linear F.whole.lt := by
  apply F.linear_whole
  intro i
  have p := l i
  let f := fun u (h : F.P i u) => (⟨u,(e.dom ..).mpr h⟩ : (Q i).Elem)
  exact ⟨fun x h g => p.irrefl (f x h) ((e.cmp ..).mpr g),
    fun x y a b => (p.tri (f x a) (f y b)).imp (e.cmp ..).mp
      (Or.imp (congrArg Subtype.val) (e.cmp ..).mp),
    fun x y z a b c g h => (e.cmp ..).mp
      (p.trans (x:=f x a) (y:=f y b) (z:=f z c) ((e.cmp ..).mpr g) ((e.cmp ..).mpr h))⟩

theorem wf_iff : WellFounded F.whole.lt ↔ ∀ i, WellFounded (Q i).lt := by
  refine ⟨fun h i => wf_pull h (e.inject i) fun t => (e.inject_iff ..).mpr t,?_⟩
  intro h
  apply wf_by_chains
  intro f step
  let U := fun i (x : (Q i).Elem) => ∃ n, (f n).val = pair i x.val
  have decomp (n : Nat) : ∃ i, ∃ x : (Q i).Elem, (f (n+1)).val = pair i x.val := by
    have a := F.before.mp (step n)
    rcases F.member.mp (f (n+1)).property with p|⟨i,u,p,q⟩
    · rw [p] at a
      exact (F.top_last _ a).elim
    exact ⟨i,⟨u,(e.dom ..).mpr q⟩,p⟩
  obtain ⟨k,y,t⟩ := decomp 0
  obtain ⟨i,p,low⟩ := least Nat.lt_wfRel.wf (fun i => ∃ x, U i x) ⟨k,y,1,t⟩
  obtain ⟨u,⟨n,g⟩,min⟩ := least (h i) (U i) p
  obtain ⟨j,v,q⟩ := decomp n
  have a := F.before.mp (step n)
  rw [g,q] at a
  rcases (F.pairs).mp a with b|⟨rfl,b⟩
  · exact low _ b ⟨v,n+1,q⟩
  exact min v ((e.cmp ..).mpr b) ⟨n+1,q⟩

theorem sound (s : ∀ i, (Q i).sound) : F.whole.sound :=
  ⟨e.linear (fun i => (s i).1),e.wf_iff.mpr (fun i => (s i).2)⟩

end Represents

theorem records_rep : Represents records (fun i => wordOrder (i+1)) :=
  ⟨fun _ _ => word_domain,fun _ _ _ => word_less⟩

theorem records_sound (R : Traces.Tests) : whole.sound := records_rep.sound R.words

theorem records_linear : Linear whole.lt :=
  records.linear_whole fun _ => ⟨fun _ _ => Less.irrefl,fun _ _ => linear_external,
    fun _ _ _ => Less.trans⟩

end Series

end KB

end Bounded

end
end YarnI3
