import TableSemantics
/-! A direct, uniform period in the countermodel. The auxiliary transfers
    use only truths of bounded arithmetic, universally closed. -/
set_option autoImplicit false
namespace ZOmega
open FiniteTypes (Lev V VN Ctx Ren)
open FiniteTypes.Lev
open LaverLowerBounds
variable {g : Ctx}

namespace LT
theorem bSucc : Bounded successor := .allLt _ (.ar _)
theorem bLD : Bounded distributive := .allLt _ (.allLt _ (.allLt _ (.ar _)))
theorem bLong : Bounded long := .allLt _ (.ar _)
theorem bTest : Bounded test := .quant _ (.conj bSucc (.conj bLD bLong))

def args (m t x : VN g) : Ren [n,n,n] g
  | _,.z => t
  | _,.s .z => m
  | _,.s (.s .z) => x

def laws (m t : VN g) := (successor.conj distributive).ren (args m t m)
def moreThan (m t x : VN g) := long.ren (args m t x)
theorem bLaws (m t : VN g) : Bounded (laws m t) := (bSucc.conj bLD).ren _
theorem bMoreThan (m t x : VN g) : Bounded (moreThan m t x) := bLong.ren _
theorem laws_iff (S : Model) (e : S.Env g) (m t : VN g) :
    S.sat (laws m t) e ↔ S.Laws (e m) (e t) := by
  rw [laws,Model.sat_ren,Model.satLaws];rfl
theorem moreThan_iff (S : Model) (e : S.Env g) (m t x : VN g) :
    S.sat (moreThan m t x) e ↔ S.Long (e m) (e t) (e x) := by
  rw [moreThan,Model.sat_ren,Model.satLong];rfl

def existsLaw : Form [n,n] := (zeroF (.s .z)).imp test

theorem std_exists (e : standardModel.Env [n,n]) : standardModel.sat existsLaw e := by
  rw [existsLaw,Model.sat_imp]
  intro z
  apply (StdTruth.formula _ _).mpr
  apply (test_iff e).mpr
  change e (.s .z) = standardModel.zero at z
  obtain ⟨T⟩ := LaverConstruction.exists_table (e .z)
  change StableRows.Above (e (.s .z)) (e .z)
  rw [z]
  exact ⟨T,fun _ h _ => h⟩

theorem tables {S : Model} (h : S.TruePiOne) (m : S.Num) : ∃ t, S.Code m t := by
  have b : Bounded existsLaw := (.ar _ : Bounded (zeroF _)).imp bTest
  have t := h b std_exists (S.push (S.push S.empty S.zero) m)
  rw [existsLaw,Model.sat_imp,Model.satTest] at t
  obtain ⟨t,u,_⟩ := t rfl
  exact ⟨t,u⟩

def rangeLaw (m t a b : VN g) : Form g :=
  .ar (.lt (cell (size m) (.v t) (.v a) (.v b)) (size m))
def uniqueLaw (m t u a b : VN g) : Form g :=
  (laws m t).imp ((laws m u).imp (.ar (.eq (cell (size m) (.v t) (.v a) (.v b))
    (cell (size m) (.v u) (.v a) (.v b)))))

theorem range_iff (S : Model) (e : S.Env g) (m t a b) :
    S.sat (rangeLaw m t a b) e ↔ S.lt (S.cell (e m) (e t) (e a) (e b)) (S.size (e m)) := Iff.rfl

theorem unique_iff (S : Model) (e : S.Env g) (m t u a b) :
    S.sat (uniqueLaw m t u a b) e ↔
      (S.Laws (e m) (e t) → S.Laws (e m) (e u) →
       S.cell (e m) (e t) (e a) (e b) = S.cell (e m) (e u) (e a) (e b)) := by
  rw [uniqueLaw,Model.sat_imp,Model.sat_imp,laws_iff,laws_iff];rfl

theorem std_range (m t a b : VN g) (e : standardModel.Env g) :
    standardModel.sat (rangeLaw m t a b) e := by
  rw [range_iff]
  exact (std_lt _ _).mpr (Nat.mod_lt _ (Nat.two_pow_pos _))

theorem std_unique (m t u a b : VN g) (e : standardModel.Env g) :
    standardModel.sat (uniqueLaw m t u a b) e := by
  rw [unique_iff]
  intro l k
  obtain ⟨T,p⟩ := std_table _ _ l
  obtain ⟨U,q⟩ := std_table _ _ k
  exact (p _ _).trans ((T.mul_unique U _ _).trans (q _ _).symm)

theorem binary {S : Model} (h : S.TruePiOne) : S.BinaryTables := by
  intro m
  refine ⟨tables h m,?_,?_⟩
  · intro t _ a b
    let e : S.Env [n,n,n,n] := S.push (S.push (S.push (S.push S.empty b) a) t) m
    have z := h (.ar _) (std_range .z (.s .z) (.s (.s .z)) (.s (.s (.s .z)))) e
    exact (range_iff _ _ _ _ _ _).mp z
  intro t u ht hu a b
  let e : S.Env [n,n,n,n,n] := S.push (S.push (S.push (S.push (S.push S.empty b) a) u) t) m
  have z := h ((bLaws _ _).imp ((bLaws _ _).imp (.ar _)))
    (std_unique .z (.s .z) (.s (.s .z)) (.s (.s (.s .z))) (.s (.s (.s (.s .z))))) e
  exact (unique_iff _ _ _ _ _ _ _).mp z ht.2 hu.2
def shift (m t x b : VN g) : Form g :=
  (laws m t).imp ((moreThan m t x).neg.imp
    (.ar (.eq (cell (size m) (.v t) one (.bin .add (size x) (.v b)))
              (cell (size m) (.v t) one (.v b)))))

theorem shift_iff (S : Model) (e : S.Env g) (m t x b) :
    S.sat (shift m t x b) e ↔
      (S.Laws (e m) (e t) → ¬S.Long (e m) (e t) (e x) →
       S.cell (e m) (e t) S.one (S.op .add (S.size (e x)) (e b)) =
       S.cell (e m) (e t) S.one (e b)) := by
  rw [shift,Model.sat_imp,Model.sat_imp,laws_iff,Model.sat,Model.sat,moreThan_iff];rfl

/-- A first-row zero by column x forces 2^x to be a period.
    This is a universal bounded-arithmetic truth. -/
theorem common {m t x : Nat} (h : standardModel.Laws m t)
    (l : ¬standardModel.Long m t x) (b : Nat) :
    PeriodTest.cell (2^m) t 1 (2^x+b) = PeriodTest.cell (2^m) t 1 b := by
  let F := LaverConstruction.family
  obtain ⟨T,s⟩ := std_table _ _ h
  have q (a b) : PeriodTest.cell (2^m) t a b = (F m).mul a b :=
    (s a b).trans (T.mul_unique (F m) _ _)
  obtain ⟨p,hp⟩ := (F m).exists_firstZero 1
  have low : p ≤ x := by
    apply Classical.byContradiction
    intro lt
    apply l
    apply (std_long m t x).mpr
    intro i hi
    rw [q]
    exact hp.2.2 _ (by omega) (by omega)
  obtain ⟨k,_,e⟩ := FiniteTable.period_is_power_two F m 1 p hp
  have small : k < 2^k := Nat.lt_two_pow_self
  have dv : p ∣ 2^x := e.symm ▸ Nat.pow_dvd_pow 2 (show k ≤ x by omega)
  rw [q,q]
  exact (F m).periodic_of_zero (((F m).firstZero_iff_mod hp _).mpr
    (Nat.mod_eq_zero_of_dvd dv)) _

theorem std_shift (m t x b : VN g) (e : standardModel.Env g) :
    standardModel.sat (shift m t x b) e := by
  rw [shift_iff]
  exact fun h l => common h l _

theorem shared {S : Model} (h : S.TruePiOne) (l : ¬S.sat unbounded S.empty) :
    S.CommonPeriod := by
  obtain ⟨x,v⟩ : ∃ x : S.Num, ¬ S.sat (.ex n test) (S.push S.empty x) :=
    Classical.byContradiction fun u => l ((S.sat_all _ _).mpr fun x =>
      Classical.byContradiction fun z => u ⟨x,z⟩)
  have b : Bounded (.ar (.lt .zero (size (.z : VN [n])))) := .ar _
  have gt : ∀ e, standardModel.sat (.ar (.lt .zero (size (.z : VN [n])))) e :=
    fun e => (std_lt 0 (2^(show Nat from e .z))).mpr (Nat.two_pow_pos _)
  refine ⟨S.size x,h b gt (S.push S.empty x),?_⟩
  intro m t ht r
  let e : S.Env [n,n,n,n] := S.push (S.push (S.push (S.push S.empty r) x) t) m
  have z := h ((bLaws _ _).imp ((bMoreThan _ _ _).neg.imp (.ar _)))
    (std_shift .z (.s .z) (.s (.s .z)) (.s (.s (.s .z)))) e
  apply (shift_iff _ _ _ _ _ _).mp z ht.2
  exact fun u => v ⟨m,(S.satTest _).mpr ⟨t,ht,u⟩⟩
end LT

/-- No mention of tableaux or proof transformations. All orders exist,
    the equations determine the entries uniquely at each order, and one
    positive period works simultaneously for all first rows. -/
theorem common_period_model :
    ∃ S : Model, S.Axioms ∧ S.TruePiOne ∧ S.BinaryTables ∧ S.CommonPeriod ∧
      ¬ S.sat LT.unbounded S.empty :=
  ⟨Henkin.M,Henkin.satisfies,Henkin.truePiOne,LT.binary Henkin.truePiOne,
    LT.shared Henkin.truePiOne Henkin.bounded,Henkin.bounded⟩

#print axioms common_period_model
end ZOmega
