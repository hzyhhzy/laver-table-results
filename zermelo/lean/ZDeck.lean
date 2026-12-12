import ZRepresent
/-! Interface for the interpretation by internally well-founded graphs. -/
set_option autoImplicit false
namespace Zerm
open ZOmega

structure Deck where
  B : Board
  M : Model
  pi : M.TruePiOne
  barred : ¬ M.sat LT.unbounded M.empty
  same : ∀ x y, B.same x y ↔ x = y
  irr : ∀ x, ¬B.rel .earlier x x
  trans : ∀ {x y z}, B.rel .earlier x y → B.rel .earlier y z → B.rel .earlier x z
  up : ∀ x y, ∃ z, B.rel .earlier x z ∧ B.rel .earlier y z
  move : ∀ {x y}, B.rel .line x y → ∀ z,
    (B.rel .earlier x z ↔ B.rel .earlier y z) ∧ (B.rel .earlier z x ↔ B.rel .earlier z y)
  lower : ∀ {z y}, B.edge z y → B.rel .earlier y z
  notBase : ∀ {x y}, B.rel .earlier x y → ¬B.rel .base y y
  first : ∀ {x y}, B.rel .base x x → ¬B.rel .base y y → B.rel .earlier x y
  fill : ∀ x, ¬B.rel .base x x → ∀ (a : Syn) (v : Nat → B.D),
    ∃ z, B.rel .line z x ∧ ∀ y, B.rel .earlier y z → (B.edge z y ↔ B.holds a (push y v))
  nu : M.Num → B.D
  base : ∀ i, B.rel .base (nu i) (nu i)
  allBase : ∀ x, B.rel .base x x → ∃ y, nu y = x
  unique : ∀ {x y}, nu x = nu y → x = y
  lt : ∀ x y, B.rel .ltN (nu x) (nu y) ↔ M.lt x y
  op : ∀ o x y z, B.evaluates o (nu x) (nu y) (nu z) ↔ M.op o x y = z
  rowInd : ∀ z, B.edge z (nu M.zero) →
    (∀ x, B.edge z (nu x) → B.edge z (nu (M.suc x))) → ∀ x, B.edge z (nu x)

namespace Road
variable (R : Road)
theorem line_move {i j} (h : R.Win (.rel .line i j)) (k) :
    (R.Win (.rel .earlier i k) ↔ R.Win (.rel .earlier j k)) ∧
    (R.Win (.rel .earlier k i) ↔ R.Win (.rel .earlier k j)) := by
  have a := (R.stable .earlier i k).both (R.stable .earlier j k)
  have b := (R.stable .earlier k i).both (R.stable .earlier k j)
  apply (((R.rel ..).mp h).both (a.both b)).elim
  intro n v
  have eq : cell ((R.stage n).label i) = cell ((R.stage n).label j) := v.1
  refine ⟨v.2.1.1.trans (Iff.trans ?_ v.2.1.2.symm),v.2.2.1.trans (Iff.trans ?_ v.2.2.2.symm)⟩
    <;> simp only [plain,eq]

theorem first {i j} (a : R.Win (.rel .base i i)) (b : ¬R.Win (.rel .base j j)) :
    R.Win (.rel .earlier i j) := by
  apply (R.rel ..).mpr
  apply (((R.rel ..).mp a).both (R.stable .base j j)).lift
  intro n v
  let l := (R.stage n).label
  have x : cell (l i) = [] := v.1
  have y : cell (l j) ≠ [] := fun h => b (v.2.mpr h)
  change Under (cell (l i)) (cell (l j))
  rw [x]
  exact ⟨List.length_pos_iff.mpr y,by simp⟩

noncomputable def deck : Deck where
  B := R.labels
  M := R.M
  pi := R.piOne
  barred := R.notU
  same := R.labelEq
  irr := by
    intro x d
    let i := Cls.get (r:=R.obs) x
    apply ((R.rel .earlier i i).mp d).elim
    intro n e
    have u : Under (cell ((R.stage n).label i)) (cell ((R.stage n).label i)) := e
    exact Nat.lt_irrefl _ u.1
  trans := by
    intro x y z h l
    let i := Cls.get (r:=R.obs) x
    let j := Cls.get (r:=R.obs) y
    let k := Cls.get (r:=R.obs) z
    exact (R.rel .earlier i k).mpr ((((R.rel .earlier i j).mp h).both
      ((R.rel .earlier j k).mp l)).lift fun _ d => Under.trans d.1 d.2)
  up := by
    intro x y
    let i := Cls.get (r:=R.obs) x
    let j := Cls.get (r:=R.obs) y
    obtain ⟨k,h,l⟩ := R.above i j
    have f := R.getObs k
    exact ⟨R.nick k,(R.relObs .earlier (R.obsEquiv.refl i) f).mpr h,
      (R.relObs .earlier (R.obsEquiv.refl j) f).mpr l⟩
  move := fun {x y} h z => R.line_move (i:=Cls.get (r:=R.obs) x) (j:=Cls.get (r:=R.obs) y)
    h (Cls.get (r:=R.obs) z)
  lower := fun {z y} h => R.edgeEarlier (Cls.get (r:=R.obs) z) (Cls.get (r:=R.obs) y) h
  notBase := fun {x y} h => R.noBaseAbove (i:=Cls.get (r:=R.obs) x) (j:=Cls.get (r:=R.obs) y) h
  first := fun {x y} h k => R.first (i:=Cls.get (r:=R.obs) x) (j:=Cls.get (r:=R.obs) y) h k
  fill := R.labels_fill
  nu := R.nu
  base := R.nuBase
  allBase := R.nuSurj
  unique := R.nuInj
  lt := R.nuLt
  op := R.evaluation
  rowInd := R.rowInduction
end Road
end Zerm
