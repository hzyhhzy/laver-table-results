import Rich.Coordinates

noncomputable section
open Cardinal Set
open scoped Classical
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ThreeHuge.Tree
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]
variable {a b : Tree O} {x z t : O}

open Q5Bounds.FiniteTable

/-- Only four movements are required below the absorbing point. -/
structure LowRoom (a : Tree O) : Prop where
  valid : Good a
  laws : Rich a
  live : a.act (a.act (a.act (a.act a.crit))) < ⊤

structure LowChart (O : Type u) [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O] where
  g : State O
  m : Nat
  phase : (algebra O).OrderAt g m
  gen : LowRoom g.val

namespace LowChart
variable (C : LowChart O)

def row (i : Nat) : Tree O := orbitVal C.g i
def pt (i : Nat) : O := (C.row (2^i)).crit

theorem good (i : Nat) : Good (C.row i) := orbital C.g _
theorem rich (i : Nat) : Rich (C.row i) := by
  induction i with
  | zero => exact rich_unit
  | succ i ih => exact ih.prod (C.good i) C.gen.laws C.g.property

theorem one : C.row 1 = C.g.val := congrArg Subtype.val ((algebra O).orbit_one C.g)

theorem plus (i : Nat) : (C.row i).op (C.row 1) = C.row (i+1) := by
  rw [C.one]; rfl

theorem mul (i j : Nat) : (C.row i).op (C.row j) = C.row ((Q5Bounds.tables C.m).mul i j) :=
  congrArg Subtype.val (C.phase.mul i j)

theorem cap : C.pt C.m = ⊤ :=
  congrArg (fun x : State O => x.val.crit) C.phase.endpt

theorem test (t : O) :
    ∃ d, d ≤ C.m ∧ ∀ i, t ≤ (C.row i).crit ↔ d ≤ signature C.m i := by
  obtain ⟨d,hd⟩ := orbit_at C.g t
  have le : d ≤ C.m := (pow_mod_zero_iff _ _).mp
    ((hd (2^C.m)).mp (show t ≤ C.pt C.m by rw [C.cap]; exact le_top))
  exact ⟨d,le,fun i => (hd i).trans (le_signature _ _ _ le).symm⟩

theorem at_signature (i : Nat) : (C.row i).crit = C.pt (signature C.m i) := by
  suffices eq : ∀ t : O, t ≤ (C.row i).crit ↔ t ≤ C.pt (signature C.m i) from
    le_antisymm ((eq _).mp le_rfl) ((eq _).mpr le_rfl)
  intro t
  obtain ⟨d,_,v⟩ := C.test t
  rw [pt,v i,v,signature_pow _ _ (signature_le _ _)]

theorem read (i j : Nat) :
    (C.row i).act (C.pt j) = C.pt (Q5Bounds.FiniteTable.act Q5Bounds.tables C.m i j) := by
  change (C.row i).act (C.row (2^j)).crit = _
  rw [← (C.good i).op_crit (C.good _),C.mul,C.at_signature]; rfl

theorem inc {i j : Nat} (l : i ≤ j) (jm : j ≤ C.m) : C.pt i ≤ C.pt j := by
  obtain ⟨d,_,v⟩ := C.test (C.pt i)
  have h := (v (2^i)).mp le_rfl
  rw [signature_pow _ _ (l.trans jm)] at h
  exact (v _).mpr (by rw [signature_pow _ _ jm];exact h.trans l)

theorem strict {i j : Nat} (l : i < j) (jm : j ≤ C.m) : C.pt i < C.pt j := by
  refine (C.inc l.le jm).lt_of_ne ?_
  intro eq
  obtain ⟨k,hj,hi⟩ := C.phase.separate l jm
  have top : ((C.row k).op (C.row (2^j))).crit = ⊤ :=
    congrArg (fun z : State O => z.val.crit) hj
  have ne : (C.row k).op (C.row (2^i)) ≠ E := fun e => hi (Subtype.ext e)
  have pos := ((C.good k).prod (C.good _)).crit_lt ne
  rw [(C.good _).op_crit (C.good _)] at top pos
  change (C.row k).act (C.pt i) < _ at pos
  rw [eq,show (C.row k).act (C.pt j) = ⊤ from top] at pos
  exact not_top_lt pos

theorem live {i : Nat} (hi : i < C.m) : C.pt i < ⊤ :=
  (C.strict hi le_rfl).trans_eq C.cap

theorem cut_same {i j k : Nat} (hk : k ≤ C.m) (eq : i % 2^k = j % 2^k) :
    cut (C.pt k) (C.row i) = cut (C.pt k) (C.row j) := by
  let g : State O := ⟨cut (C.pt k) C.g.val,C.g.property.trunc _⟩
  have e : (algebra O).orbit g (2^k) = (algebra O).e := by
    apply Subtype.ext
    change orbitVal _ (2^k) = E
    dsimp only [g]
    rw [← orbit_cut,(orbital _ _).cut_eq]
    exact le_rfl
  unfold row
  rw [orbit_cut,orbit_cut]
  exact congrArg Subtype.val (((algebra O).orbitMod g e i).symm.trans
    ((congrArg ((algebra O).orbit g) eq).trans ((algebra O).orbitMod g e j)))

end LowChart

end ThreeHuge.Tree
