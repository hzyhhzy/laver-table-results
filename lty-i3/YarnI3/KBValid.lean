import YarnI3.KBLeast

/-! The descending-word order of width m is provably well ordered from just the m-th segment axiom. No dependent choice or standardness in the object model is used. -/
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

variable {A : World X} {D : X} {m i u v a : A.NatIn}

theorem continuing (sub : ∀ x : A.NatIn, A.rel x.val D → Node m x)
    (bad : Bad A D u (num 0)) : Upper.Continuing (Live A D) m := by
  constructor
  · obtain ⟨v,b,e,h,_,d⟩ := next_bad sub bad
    exact ⟨b,e,(sub _ h.1).starts d,v,h,d⟩
  rintro i b e ⟨v,h,d⟩
  obtain ⟨w,c,f,k,p,q⟩ := next_bad sub h
  exact ⟨c,f,⟨w,k,q⟩,(sub _ k.1).step ((p _ (lt_succ_self _)).right d) q⟩

theorem founded (s : HasSeg A.rel m.val) : Founded A (Node m) Less := by
  intro V dv sub nonempty smaller
  obtain ⟨D,f⟩ := cut_of_local A dv
  obtain ⟨u,hu⟩ := nonempty
  have bad : Bad A D u (num 0) := by
    refine ⟨(f _).mpr hu,fun v hv => ?_⟩
    obtain ⟨w,hw,h⟩ := smaller v ((f v).mp hv.1)
    exact ⟨w,⟨(f w).mpr hw,fun j t => (not_lt_zero j t).elim⟩,h⟩
  exact Upper.no_continuing (local_live A D) (m:=m) s
    (continuing (m:=m) (fun x h => sub x ((f x).mp h)) bad)

theorem word_valid (A : World X) {m : Nat} (s : SegmentTheory.HoldsAt A m) :
    (wordOrder m).WellOrderedIn A.rel :=
  well_presented (fun x => ok_node (one x) (.num m) (.var 0))
    (fun x y => ok_less (two x y) (.var 0) (.var 1)) (linear A (num m)) (founded s)

theorem word_proved {m : Nat} (pos : 0 < m) : SegmentTheory.Proves (wordOrder m) :=
  SegmentTheory.single _ pos fun A s => word_valid A s

end KB

end Bounded

end
end YarnI3
