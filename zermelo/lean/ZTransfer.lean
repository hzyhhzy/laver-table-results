import ZNum
/-! Truth of bounded arithmetic including both directions of
    bounded existential quantification. -/
set_option autoImplicit false
namespace Zerm.Road
open ZOmega
open FiniteTypes (VN V Ctx assign)
noncomputable section
variable (R : Road) {g : Ctx}

def describes (e : R.M.Env g) (ρ : VN g → Nat) :=
  ∀ x : VN g, e x = R.num (ρ x)

theorem usePush (ρ : VN g → Nat) (v : Val) (i : Nat) :
    @useAt (.n::g) (assign ρ i) v =
      @Model.push g .n standardModel (useAt ρ v) (v i) := by
  funext j x
  cases x with
  | z => rfl
  | s x => cases j <;> rfl

theorem lifted {e : R.M.Env g} {ρ : VN g → Nat} (h : R.describes e ρ) (i : Nat) :
    R.describes (R.M.push (k:=.n) e (R.num i)) (assign ρ i) := by
  intro x;cases x with
  | z => rfl
  | s x => exact h x

theorem step {e : R.M.Env g} {ρ : VN g → Nat} (h : R.describes e ρ) (a : Tm g) :
    Ev fun n => R.cv n (R.M.val e a) = a.val (fun v => R.atD n (ρ v)) := by
  induction a with
  | zero => exact R.zeroAt
  | v i =>
    simp only [Model.val,Tm.val,h i]
    exact R.numAt _
  | succ t ih =>
    exact ((R.sucAt _).both ih).lift fun _ v => v.1.trans (congrArg Nat.succ v.2)
  | bin o a b l r =>
    exact (((R.opAt o _ _).both l).both r).lift fun _ v =>
      v.1.1.trans (congr (congrArg o.run v.1.2) v.2)

theorem test {e : R.M.Env g} {ρ : VN g → Nat} (h : R.describes e ρ) (a : Test g) :
    Ev fun n => R.M.test e a ↔ standardModel.test (useAt ρ (R.atD n)) a := by
  cases a with
  | eq x y =>
    refine (((R.eqStable (R.M.val e x) (R.M.val e y)).both (R.step h x)).both
      (R.step h y)).lift fun n v => ?_
    rw [Model.test,Model.test,StdTruth.term,StdTruth.term]
    exact v.1.1.trans (by rw [v.1.2,v.2];rfl)
  | ne x y =>
    refine (((R.eqStable (R.M.val e x) (R.M.val e y)).both (R.step h x)).both
      (R.step h y)).lift fun n v => ?_
    rw [Model.test,Model.test,StdTruth.term,StdTruth.term]
    apply not_congr
    exact v.1.1.trans (by rw [v.1.2,v.2];rfl)
  | lt x y =>
    refine (((R.ltAt (R.M.val e x) (R.M.val e y)).both (R.step h x)).both
      (R.step h y)).lift fun n v => ?_
    rw [StdTruth.atom]
    exact v.1.1.trans (by rw [v.1.2,v.2];rfl)

theorem stdLt (x y : Nat) :
    standardModel.lt x y ↔ x < y := (show y - x ≠ 0 ↔ x < y from by omega)

theorem stdExists (ρ : VN g → Nat) (v : Val) (d : Tm g) (a : Form (.n::g)) :
    standardModel.sat (LT.someLt d a) (useAt ρ v) ↔
    ∃ j, j < d.val (fun t => v (ρ t)) ∧ condition a ρ v j := by
  rw [Model.someLt,StdTruth.term]
  exact exists_congr fun x => and_congr (stdLt ..) Iff.rfl

theorem transfer {a : Form g} (b : Bounded a) (e : R.M.Env g) (ρ : VN g → Nat)
    (h : R.describes e ρ) :
    Ev fun n => R.M.sat a e ↔ standardModel.sat a (useAt ρ (R.atD n)) := by
  induction b with
  | ar t => exact R.test h t
  | neg _ ih => exact (ih e ρ h).lift fun _ u => not_congr u
  | conj _ _ l r => exact ((l _ _ h).both (r _ _ h)).lift fun _ u => and_congr u.1 u.2
  | @quant g d a _ ih =>
    let z : R.Number := R.M.val e d
    have du : Ev (fun n => R.atD n z.get = d.val (fun v => R.atD n (ρ v))) := R.step h d
    have ev (i : Nat) : Ev fun n =>
        (R.M.lt (R.num i) z ∧ R.M.sat a (R.M.push e (R.num i))) ↔
        (R.atD n i < R.atD n z.get ∧ condition a ρ (R.atD n) (R.atD n i)) := by
      have q := ih _ _ (R.lifted h i)
      refine (((R.ltAt (R.num i) z).both (R.numAt i)).both q).lift fun n u => ?_
      have v := u.2
      rw [usePush] at v
      exact and_congr (u.1.1.trans (by rw [u.1.2];rfl)) v
    let c := Calc.find a ρ z.get
    let i := R.addr c
    have choices : Ev fun n => CorrectChoice a ρ (R.atD n) z.get (R.atD n i) := by
      refine (R.value c).lift fun n v => ?_
      change R.atD n i = _ at v
      rw [v]
      exact Classical.choose_spec (choice_exists a ρ (R.atD n) z.get)
    by_cases yes : R.M.sat (LT.someLt d a) e
    · obtain ⟨x,l,u⟩ := (R.M.someLt d a e).mp yes
      have p : R.M.lt (R.num (Cls.get (r:=R.sameNum) x)) z ∧
          R.M.sat a (R.M.push e (R.num (Cls.get (r:=R.sameNum) x))) := by
        exact Eq.mpr (congrArg (fun t : R.Number => R.M.lt t z ∧
          R.M.sat a (R.M.push e t)) (R.backN x)) ⟨l,u⟩
      refine ((ev (Cls.get (r:=R.sameNum) x)).both du).lift fun n v =>
        ⟨fun _ => (stdExists _ _ _ _).mpr ?_,fun _ => yes⟩
      rw [←v.2]
      exact ⟨_,v.1.mp p⟩
    refine (((ev i).both du).both choices).lift fun n v =>
      ⟨fun p => (yes p).elim,fun p => ?_⟩
    have t := (stdExists _ _ _ _).mp p
    rw [←v.1.2] at t
    exact (R.M.someLt _ _ _).mpr ⟨_,v.1.1.mpr (v.2.2 t)⟩

theorem piOne : R.M.TruePiOne := by
  intro g a b pos e
  let ρ : VN g → Nat := fun x => Cls.get (r:=R.sameNum) (e x)
  exact (R.transfer b e ρ (fun x => (R.backN _).symm)).elim fun _ h => h.mpr (pos _)

theorem notU : ¬ R.M.sat LT.unbounded R.M.empty := by
  intro h
  obtain ⟨x,p⟩ := (R.M.sat_all _ _).mp h (R.num 0)
  let k := Cls.get (r:=R.sameNum) x
  let e := @Model.push [.n] .n R.M (R.M.push R.M.empty (R.num 0)) x
  let ρ : VN [.n,.n] → Nat := assign (assign (fun j => nomatch j) 0) k
  have d : R.describes e ρ := by
    intro i
    cases i with
    | z => exact (R.backN _).symm
    | s i => cases i with
      | z => rfl
      | s i => cases i
  apply (R.transfer LT.bTest e ρ d).elim
  intro n w
  exact (R.bars n).noLong k ((LT.test_iff _).mp
    ((StdTruth.formula _ _).mp (w.mp p)))
end
end Zerm.Road
