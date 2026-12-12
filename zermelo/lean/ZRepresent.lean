import ZRows
/-! Definability, not just external totality, of operations on numbers. -/
set_option autoImplicit false
namespace Zerm
open ZOmega

def Board.evaluates (B : Board) (o : Op) (x y z : B.D) :=
  ∃ p, B.rel (.field .left) p x ∧ B.rel (.field .right) p y ∧ B.rel (.field (.out o)) p z

namespace Road
noncomputable section
variable (R : Road)

def paired (x y : R.Number) : R.Number :=
  let z := R.M.op .add x y
  R.M.op .add (R.M.op .mul z z) x
theorem pairedAt (x y : R.Number) :
    Ev fun n => R.cv n (R.paired x y) = pairCode (R.cv n x) (R.cv n y) := by
  let z := R.M.op .add x y
  have u := R.opAt .add (R.M.op .mul z z) x
  have v := R.opAt .mul z z
  refine ((u.both v).both (R.opAt .add x y)).lift fun n h => ?_
  change R.cv n (R.M.op .add (R.M.op .mul z z) x) = _
  rw [h.1.1,h.1.2]
  have e : R.cv n z = R.cv n x + R.cv n y := h.2
  rw [e];rfl

theorem field (f : Field) (p : Nat) (x : R.Number) :
    R.labels.rel (.field f) (R.nick p) (R.nu x) ↔
      Ev fun n => f.has (R.atD n p) (R.cv n x) := by
  refine (R.labels_rel (.field f) p (R.ni x)).symm.trans ((R.rel ..).trans ?_)
  change Ev (fun n => f.has (R.atD n p) (R.atD n (R.ni x))) ↔ _
  constructor
  · exact fun h => (h.both (R.niAt x)).lift fun n s => by rw [←s.2];exact s.1
  exact fun h => (h.both (R.niAt x)).lift fun n s => by rw [s.2];exact s.1

theorem evaluation (o : Op) (x y z : R.Number) :
    R.labels.evaluates o (R.nu x) (R.nu y) (R.nu z) ↔ R.M.op o x y = z := by
  constructor
  · rintro ⟨p,u,v,w⟩
    obtain ⟨i,rfl⟩ : ∃ i, R.nick i = p := ⟨_,R.nickGet (show R.Label from p)⟩
    apply (R.eqIff _ _).mpr
    have a := (R.field .left i x).mp u
    have b := (R.field .right i y).mp v
    have c := (R.field (.out o) i z).mp w
    exact (((a.both b).both c).both (R.opAt o x y)).lift fun n s =>
      s.2.trans (has_eval o _ _ _ _ s.1.1.1 s.1.1.2 s.1.2)
  rintro rfl
  let i := (R.paired x y).get
  refine ⟨R.nick i,(R.field .left i x).mpr ?_,(R.field .right i y).mpr ?_,
    (R.field (.out o) i _).mpr ?_⟩
  · exact (R.pairedAt x y).lift fun _ s => ⟨_,_,s.symm,rfl⟩
  · exact (R.pairedAt x y).lift fun _ s => ⟨_,_,s.symm,rfl⟩
  exact ((R.pairedAt x y).both (R.opAt o x y)).lift fun _ s => ⟨_,_,s.1.symm,s.2.symm⟩
end
end Road
end Zerm
