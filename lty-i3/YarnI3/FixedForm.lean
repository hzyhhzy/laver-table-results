import YarnI3.Oracle

/-! First-order arithmetic formulas for evaluation certificates of any one fixed primitive recursive program. All atoms are interpreted uniformly in the choice of arithmetic structure. -/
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

namespace Fixed
open LTF.A.Model (Ops IsPA num S le lt add pair bit mark sat val val_lift sat_ex sat_and)
open Laver.Arith (Term Form)
open scoped F1PA.Sets.World LTF.HUGE.Finite
attribute [local instance] World.pa
variable {M : Type} [Ops M] {n k : Nat}

local infixr:42 " ⋏ " => Form.and
local infixr:37 " ⟹ " => Form.imp
local infix:50 " ≐ " => Form.eq
local infix:50 " ≺ₙ " => Form.lt
local postfix:max " ↑ₜ" => Term.lift

def inc (a : Term n) := Term.add a (.num 1)
def couple (x y : Term n) := Term.mul (.pow (.num 2) x) (inc (.mul (.num 2) y))
def leF (x y : Term n) : Form n := Form.imp (.neg (.lt x y)) (.eq x y)

def marked (s c a : Term n) : Form n :=
  let i := couple c a
  Form.ex (.var 0 ≺ₙ inc s↑ₜ ⋏ Form.ex (.var 0 ≺ₙ .pow (.num 2) i↑ₜ↑ₜ ⋏
    s↑ₜ↑ₜ ≐ .add (couple i↑ₜ↑ₜ (.var 1)) (.var 0)))

theorem read_le (e : Fin n → M) (x y : Term n) :
    sat e (leF x y) ↔ le (val e x) (val e y) := by
  change (¬ lt _ _ → _ = _) ↔ (_ ∨ _)
  exact ⟨fun h => Classical.or_iff_not_imp_left.mpr h,fun t h => t.resolve_left h⟩

theorem read_couple (e : Fin n → M) (a b : Term n) :
    val e (couple a b) = pair (val e a) (val e b) := rfl

theorem read_marked (e : Fin n → M) (s c a : Term n) :
    sat e (marked s c a) ↔ mark (val e s) (val e c) (val e a) := by
  simp only [marked,inc,sat_ex,sat_and,sat,val,val_lift,read_couple]
  exact Iff.rfl

def allDigits (g k : Term n) : Form n :=
  Form.all (leF (.var 0) k↑ₜ ⟹ Form.ex (.var 0 ≺ₙ g↑ₜ↑ₜ ⋏ marked g↑ₜ↑ₜ (.var 1) (.var 0)))

def uniqueDigits (g k : Term n) : Form n :=
  Form.all (leF (.var 0) k↑ₜ ⟹ Form.all (Form.all (
    .var 1 ≺ₙ g↑ₜ↑ₜ↑ₜ ⟹ .var 0 ≺ₙ g↑ₜ↑ₜ↑ₜ ⟹
    marked g↑ₜ↑ₜ↑ₜ (.var 2) (.var 1) ⟹ marked g↑ₜ↑ₜ↑ₜ (.var 2) (.var 0) ⟹ .var 1 ≐ .var 0)))

def followDigits (g k : Term n) (p : Form (n+3)) : Form n :=
  Form.all (.var 0 ≺ₙ k↑ₜ ⟹ Form.all (.var 0 ≺ₙ g↑ₜ↑ₜ ⟹ marked g↑ₜ↑ₜ (.var 1) (.var 0) ⟹
    Form.ex (.var 0 ≺ₙ g↑ₜ↑ₜ↑ₜ ⋏ marked g↑ₜ↑ₜ↑ₜ (inc (.var 2)) (.var 0) ⋏ p)))

def endDigit (g k y : Term n) : Form n :=
  Form.all (.var 0 ≺ₙ g↑ₜ ⟹ marked g↑ₜ k↑ₜ (.var 0) ⟹ y↑ₜ ≐ .var 0)

theorem read_all (e : Fin n → M) (g k : Term n) :
    sat e (allDigits g k) ↔ ∀ i, le i (val e k) → ∃ u, lt u (val e g) ∧ mark (val e g) i u := by
  simp only [allDigits,sat,sat_ex,sat_and,read_le,read_marked,val,val_lift]
  exact Iff.rfl

theorem read_unique (e : Fin n → M) (g k : Term n) :
    sat e (uniqueDigits g k) ↔ ∀ i, le i (val e k) → ∀ u v, lt u (val e g) → lt v (val e g) →
      mark (val e g) i u → mark (val e g) i v → u = v := by
  simp only [uniqueDigits,sat,read_le,read_marked,val,val_lift]
  exact Iff.rfl

theorem read_follow (e : Fin n → M) (g k : Term n) (p : Form (n+3)) :
    sat e (followDigits g k p) ↔ ∀ i, lt i (val e k) → ∀ u, lt u (val e g) → mark (val e g) i u →
      ∃ v, lt v (val e g) ∧ mark (val e g) (S i) v ∧ sat (cons v (cons u (cons i e))) p := by
  simp only [followDigits,sat,sat_ex,sat_and,read_marked,val,val_lift]
  exact Iff.rfl

theorem read_end (e : Fin n → M) (g k y : Term n) :
    sat e (endDigit g k y) ↔ ∀ v, lt v (val e g) → mark (val e g) (val e k) v → val e y = v := by
  simp only [endDigit,sat,read_marked,val,val_lift]
  exact Iff.rfl

end Fixed

end
end YarnI3
