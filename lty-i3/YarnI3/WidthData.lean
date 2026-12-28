import YarnI3.Thresholds
import F1PA.CutOmega

/-! Data sufficient for the width-one case of the verified v30 theorem. All quantified indices live in the model of arithmetic. -/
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

structure Scheme (A : F1PA.Sets.Presentation r w M) where
  base : X
  src : X
  dst : X
  a : X
  b : X
  c : X
  second : X
  κ : M → X
  part : M → X
  row : M → M → X
  table : X
  baseRank : Level r a base
  sourceRank : Level r c src
  la : Limit r a
  lb : Limit r b
  lc : Limit r c
  ab : r a b
  bc : r b c
  target : Frame r dst
  low : ∀ i, r (κ i) a
  asc : ∀ i, r (κ i) (κ (S i))
  rank : ∀ i, Level r (κ i) (part i)
  frame : ∀ i, Frame r (part i)
  read : Tabulates A table row
  elem : ∀ i n, Elem r (row i n) src dst
  jump : ∀ i n, At r (row i n) a b ∧ At r (row i n) b second
  exit : ∀ i x, At r (row i (num 0)) x a ↔ x = κ i
  fixed : ∀ i n x, r x (part i) → At r (row i n) x x
  move : ∀ i n t, le t n → At r (row i (S n)) (κ (add i t)) (κ (S (add i t)))
  square : ∀ i n x y z u v, r x base →
    At r (row (add i (S n)) (num 0)) x y → At r (row i (S n)) x z →
    At r (row i n) y u → At r (row (add i (S n)) (num 0)) z v → u = v
  application : ∀ i t n, le t n → ∃ u z,
    Restricted r (row i (S n)) (part (add i t)) u ∧
    Restricted r (row (S i) n) (part (S (add i t))) z ∧
    At r (row (num 0) (add i (S n))) u z

namespace Scheme
variable (D : Scheme A)

abbrev capAt : M → X := cap D.a D.b D.second
abbrev grid (d : X) : Grid A := ⟨num 0,d,D.table⟩

theorem entry (d : X) (i n : M) (y : X) : (D.grid d).entry i n y ↔ y = D.row i n :=
  D.read _ _ _

theorem diagonal (d : X) (i : M) (x : X) :
    (D.grid d).act i (num 0) x D.a ↔ x = D.κ i := by
  rw [Grid.action,← D.exit i x]
  constructor
  · rintro ⟨f,e,k⟩
    rwa [(D.entry _ _ _ _).mp e] at k
  exact fun t => ⟨_,(D.entry _ _ _ _).mpr rfl,t⟩

theorem old : Frame r D.base := ⟨A.U,D.a,D.la,D.baseRank⟩
theorem source : Frame r D.src := ⟨A.U,D.c,D.lc,D.sourceRank⟩

theorem in_base (i : M) : r (D.κ i) D.base :=
  D.baseRank.contains A.U D.la.1.1 _ (D.low _)

theorem sequence (d : X) :
    ∃ k, Maps r k w D.a ∧ ∀ i, At r k (A.bar i) (D.κ i) :=
  collect_critical D.old (fun i => D.old.nat_mem ((A.omega _).mp (A.mem i)))
    D.in_base D.low (D.diagonal d)
end Scheme

end Interval

end
end YarnI3
