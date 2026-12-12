import PiOne
import Existence

/-! Reading the concrete digit codes in a possibly nonstandard arithmetic.
    A single positive shift, common to all the orders at once, will witness
    boundedness in the countermodel. -/
set_option autoImplicit false
namespace ZOmega
open FiniteTypes (Lev V VN Ctx Ren wk lift)
open FiniteTypes.Lev
variable {g h : Ctx}

theorem Bounded.ren {a : Form g} (ha : Bounded a) (ρ : Ren g h) : Bounded (a.ren ρ) := by
  induction ha generalizing h with
  | ar t => exact .ar (t.ren ρ)
  | neg _ ih => exact .neg (ih ρ)
  | conj _ _ ih jh => exact .conj (ih ρ) (jh ρ)
  | @quant g d a _ ih =>
    have commute (d : Tm g) :
        (d.ren (wk n)).ren (lift n ρ) = (d.ren ρ).ren (wk n) := by
      induction d <;> simp_all only [Tm.ren]
      rfl
    unfold LT.someLt
    simp only [Form.ren,Test.ren,Tm.ren,commute]
    exact .quant _ (ih (lift n ρ))

namespace Model
variable (S : Model)
abbrev Num := S.D n
def lt (x y : S.Num) : Prop := S.op .sub y x ≠ S.zero
def one := S.suc S.zero
def size (m : S.Num) := S.op .pow (S.suc S.one) m
def room (m : S.Num) := S.op .pow (S.size m) (S.op .mul (S.size m) (S.size m))
def cell (m t a b : S.Num) : S.Num :=
  let d := S.size m
  let i := S.op .add (S.op .mul (S.op .mod a d) d) (S.op .mod b d)
  S.op .mod (S.op .div t (S.op .pow d i)) d

def Laws (m t : S.Num) : Prop :=
  let d := S.size m
  let f := S.cell m t
  (∀ a, S.lt a d → f a S.one = S.op .mod (S.suc a) d) ∧
  (∀ a, S.lt a d → ∀ b, S.lt b d → ∀ c, S.lt c d →
    f a (f b c) = f (f a b) (f a c))

def Code (m t : S.Num) : Prop := S.lt t (S.room m) ∧ S.Laws m t

def Long (m t x : S.Num) : Prop :=
  ∀ b, S.lt b x → S.cell m t S.one (S.suc b) ≠ S.zero

theorem sat_imp (a b : Form g) (e : S.Env g) :
    S.sat (a.imp b) e ↔ (S.sat a e → S.sat b e) := by
  simp [Form.imp,sat]

theorem someLt (d : Tm g) (a : Form (n::g)) (e : S.Env g) :
    S.sat (LT.someLt d a) e ↔
      ∃ b, S.lt b (S.val e d) ∧ S.sat a (S.push e b) := by
  simp only [LT.someLt,sat,test,val,val_ren]
  rfl

theorem allLt (d : Tm g) (a : Form (n::g)) (e : S.Env g) :
    S.sat (LT.allLt d a) e ↔
      ∀ b, S.lt b (S.val e d) → S.sat a (S.push e b) := by
  rw [LT.allLt,sat,someLt]
  simp [sat]

theorem satLaws (e : S.Env [n,n,n]) :
    S.sat (LT.successor.conj LT.distributive) e ↔ S.Laws (e (.s .z)) (e .z) := by
  simp only [LT.successor,LT.distributive,sat,allLt]
  rfl

theorem satLong (e : S.Env [n,n,n]) :
    S.sat LT.long e ↔ S.Long (e (.s .z)) (e .z) (e (.s (.s .z))) := by
  rw [LT.long,allLt]
  rfl

theorem satTest (e : S.Env [n,n]) :
    S.sat LT.test e ↔ ∃ t, S.Code (e .z) t ∧ S.Long (e .z) t (e (.s .z)) := by
  rw [LT.test,someLt]
  apply exists_congr
  intro t
  have h := S.satLaws (S.push e t)
  rw [sat] at h
  rw [sat,sat,satLong,←and_assoc (a:=S.sat LT.successor (S.push e t)),h,←and_assoc]
  rfl

def BinaryTables : Prop :=
  ∀ m, (∃ t, S.Code m t) ∧
    (∀ t, S.Code m t → ∀ a b, S.lt (S.cell m t a b) (S.size m)) ∧
    (∀ t u, S.Code m t → S.Code m u → ∀ a b, S.cell m t a b = S.cell m u a b)

def CommonPeriod : Prop :=
  ∃ p, S.lt S.zero p ∧ ∀ m t, S.Code m t → ∀ b,
    S.cell m t S.one (S.op .add p b) = S.cell m t S.one b
end Model

theorem std_lt (a b : Nat) : standardModel.lt a b ↔ a < b := by
  change b - a ≠ 0 ↔ _
  omega

open PeriodTest
theorem std_laws (m t : Nat) :
    standardModel.Laws m t ↔ Check (2^m) t 0 := by
  change ((∀ a : Nat, standardModel.lt a (2^m : Nat) →
       cell (2^m) t a 1 = (a+1) % 2^m) ∧
    (∀ a : Nat, standardModel.lt a (2^m : Nat) → ∀ b : Nat, standardModel.lt b (2^m : Nat) →
      ∀ c : Nat, standardModel.lt c (2^m : Nat) →
        cell (2^m) t a (cell (2^m) t b c) =
          cell (2^m) t (cell (2^m) t a b) (cell (2^m) t a c))) ↔ _
  simp [std_lt,Check]

theorem std_long (m t x : Nat) :
    standardModel.Long m t x ↔ ∀ i < x, cell (2^m) t 1 (i+1) ≠ 0 := by
  change (∀ i : Nat, standardModel.lt i x → cell (2^m) t 1 (i+1) ≠ 0) ↔ _
  simp only [std_lt]

theorem std_table (m t : Nat) (u : standardModel.Laws m t) :
    ∃ T : LaverLowerBounds.FiniteTable (2^m), ∀ a b, cell (2^m) t a b = T.mul a b :=
  ⟨decode (Nat.two_pow_pos _) ((std_laws m t).mp u),fun _ _ => (cell_mod ..).symm⟩

end ZOmega
