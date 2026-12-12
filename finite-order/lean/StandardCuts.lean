import CommonShift
import LeastPeriod
/-! A common period is equivalent to failure of the target sentence in any
    model of the true Π⁰₁ statements. If standard periods are unbounded, no
    standard numeral can be such a common period in the countermodel. -/
set_option autoImplicit false
namespace ZOmega
open FiniteTypes (VN Ctx)
open FiniteTypes.Lev

namespace LT
variable {g : Ctx}
def noPeriod (m t x : VN g) : Form g :=
  (laws m t).imp ((moreThan m t x).imp
    ((Form.ar (.lt .zero (.v x))).imp (.ar (.ne
      (cell (size m) (.v t) one (.bin .add (.v x) .zero))
      (cell (size m) (.v t) one .zero)))))

theorem deny_iff (S : Model) (e : S.Env g) (m t x) :
    S.sat (noPeriod m t x) e ↔
    (S.Laws (e m) (e t) → S.Long (e m) (e t) (e x) → S.lt S.zero (e x) →
      S.cell (e m) (e t) S.one (S.op .add (e x) S.zero) ≠
      S.cell (e m) (e t) S.one S.zero) := by
  rw [noPeriod,Model.sat_imp,Model.sat_imp,Model.sat_imp,laws_iff,moreThan_iff];rfl

theorem std_deny (m t x : VN g) (e : standardModel.Env g) :
    standardModel.sat (noPeriod m t x) e := by
  rw [deny_iff]
  intro laws h p
  obtain ⟨T,q⟩ := std_table _ _ laws
  let a : Nat := e x
  have lt : 0 < a := (std_lt _ _).mp p
  have nz := (std_long _ _ _).mp h (a-1) (show a-1 < a by omega)
  rw [show a-1+1=a by omega] at nz
  intro eq
  exact nz (Eq.trans eq ((q 1 0).trans (T.mul_zero 1)))

def At (S : Model) (x : S.Num) : Prop :=
  ∃ m t, S.Code m t ∧ S.Long m t x

theorem at_iff (S : Model) (e : S.Env [n]) :
    S.sat (.ex n test) e ↔ At S (e .z) := by
  rw [Model.sat]
  exact exists_congr fun _ => S.satTest _

theorem conflict {S : Model} (h : S.TruePiOne) {p : S.Num}
    (pos : S.lt S.zero p)
    (period : ∀ m t, S.Code m t → ∀ b, S.cell m t S.one (S.op .add p b) = S.cell m t S.one b)
    (ex : At S p) : False := by
  obtain ⟨m,t,c,l⟩ := ex
  let e : S.Env [n,n,n] := S.push (S.push (S.push S.empty p) t) m
  have d := h ((bLaws _ _).imp ((bMoreThan _ _ _).imp ((Bounded.ar _).imp (.ar _))))
    (std_deny .z (.s .z) (.s (.s .z))) e
  exact (deny_iff _ _ _ _ _).mp d c.2 l pos (period m t c S.zero)

theorem common_iff {S : Model} (h : S.TruePiOne) :
    S.CommonPeriod ↔ ¬S.sat unbounded S.empty := by
  refine ⟨?_,shared h⟩
  rintro ⟨p,pos,per⟩ u
  exact conflict h pos per ((at_iff _ _).mp ((S.sat_all _ _).mp u p))

def num (S : Model) : Nat → S.Num
  | 0 => S.zero
  | i+1 => S.suc (num S i)
def numeral : Nat → Tm g
  | 0 => .zero
  | i+1 => .succ (numeral i)
theorem numeral_val (S : Model) (e : S.Env g) (i) :
    S.val e (numeral i) = num S i := by
  induction i <;> simp_all only [numeral,Model.val,num]
theorem std_num (i : Nat) : num standardModel i = i := by
  induction i with
  | zero => rfl
  | succ i h => rw [num,h];rfl

def instanceOf (x m : Nat) : Form [n,n] :=
  (Form.ar (.eq (.v (.s .z)) (numeral x))).imp
    ((Form.ar (.eq (.v .z) (numeral m))).imp test)

theorem standard_cut {S : Model} (h : S.TruePiOne)
    (u : ∀ x : Nat, ∃ m : Nat, x < p m) (x : Nat) : At S (num S x) := by
  obtain ⟨m,v⟩ := u x
  have a : ∀ e, standardModel.sat (instanceOf x m) e := by
    intro e
    rw [instanceOf,Model.sat_imp,Model.sat_imp]
    intro i j
    rw [Model.sat,Model.test,Model.val,numeral_val,std_num] at i j
    apply (StdTruth.formula _ _).mpr
    apply (test_iff e).mpr
    change StableRows.Above (e (.s .z)) (e .z)
    rw [i,j,StableRows.firstZero_iff]
    exact ⟨LaverConstruction.family m,p m,firstZero m,v⟩
  have bd : Bounded (instanceOf x m) := (Bounded.ar _).imp ((Bounded.ar _).imp bTest)
  have t := h bd a (S.push (S.push S.empty (num S x)) (num S m))
  rw [instanceOf,Model.sat_imp,Model.sat_imp,Model.satTest] at t
  exact ⟨num S m,t (numeral_val _ _ _).symm (numeral_val _ _ _).symm⟩

theorem nonstandard {S : Model} (h : S.TruePiOne)
    (u : ∀ x : Nat, ∃ m : Nat, x < p m) {q : S.Num} (pos : S.lt S.zero q)
    (period : ∀ m t, S.Code m t → ∀ b, S.cell m t S.one (S.op .add q b) = S.cell m t S.one b) :
    ∀ i, q ≠ num S i := by
  rintro i rfl
  exact conflict h pos period (standard_cut h u i)

#print axioms common_iff
#print axioms nonstandard
end LT
end ZOmega
