import ZArithmeticSentence
/-! The Zermelo schemes as pure formulas. Variables displayed in an
    axiom are free parameters. The conclusion of interest is closed. -/
set_option autoImplicit false
namespace Zerm
namespace SF
variable {α : Type}

def extensionality (x y : α) : SF α :=
  (all ((mem none (some x)).iffF (mem none (some y)))).imp (eq x y)
def emptyAx : SF α := ex (zero none)
def pairing (x y : α) : SF α := ex (double (some x) (some y) none)
def unionAx (x : α) : SF α :=
  ex (all ((mem none (some none)).iffF
    (ex ((mem none (vars3 x)).conj (mem (some none) none)))))
def powerAx (x : α) : SF α :=
  ex (all ((mem none (some none)).iffF (sub none (vars2 x))))
def infinity : SF α := ex (ind none)
def foundation (x : α) : SF α :=
  (ex (mem none (some x))).imp
    (ex ((mem none (some x)).conj
      (all ((mem none (some none)).imp (neg (mem none (vars2 x)))))))
def under (i : Option α) : Option (Option α) := Option.map some i
def sep (x : α) (a : SF (Option α)) : SF α :=
  ex (all ((mem none (some none)).iffF ((mem none (vars2 x)).conj (a.ren under))))

inductive Axiom : {α : Type} → SF α → Prop
  | ext {α : Type} (x y : α) : Axiom (extensionality x y)
  | empty {α : Type} : Axiom (emptyAx (α:=α))
  | pair {α : Type} (x y : α) : Axiom (pairing x y)
  | union {α : Type} (x : α) : Axiom (unionAx x)
  | power {α : Type} (x : α) : Axiom (powerAx x)
  | inf {α : Type} : Axiom (infinity (α:=α))
  | found {α : Type} (x : α) : Axiom (foundation x)
  | sep {α : Type} (x : α) (a : SF (Option α)) : Axiom (sep x a)
end SF

namespace World
variable {α : Type} (W : World)

theorem sat_ext (x y : α) (v : α → W.D) :
    W.sat (SF.extensionality x y) v ↔ ((∀ z, W.mem z (v x) ↔ W.mem z (v y)) → v x = v y) := by
  simp only [SF.extensionality,sat_imp,sat_all,sat_iff,sat];rfl
theorem sat_empty (v : α → W.D) : W.sat SF.emptyAx v ↔ ∃ z, W.Zero z := by
  simp only [SF.emptyAx,sat,sat_zero];rfl
theorem sat_pairing (x y : α) (v : α → W.D) :
    W.sat (SF.pairing x y) v ↔ ∃ z, W.Double (v x) (v y) z := by
  simp only [SF.pairing,sat,sat_double];rfl
theorem sat_union (x : α) (v : α → W.D) :
    W.sat (SF.unionAx x) v ↔ ∃ z, ∀ y, W.mem y z ↔ ∃ w, W.mem w (v x) ∧ W.mem y w := by
  simp only [SF.unionAx,sat,sat_all,sat_iff];rfl
theorem sat_power (x : α) (v : α → W.D) :
    W.sat (SF.powerAx x) v ↔ ∃ z, ∀ y, W.mem y z ↔ W.Sub y (v x) := by
  simp only [SF.powerAx,sat,sat_all,sat_iff,sat_sub];rfl
theorem sat_infinity (v : α → W.D) :
    W.sat SF.infinity v ↔ ∃ w, W.Ind w := by
  simp only [SF.infinity,sat,sat_ind];rfl
theorem sat_foundation (x : α) (v : α → W.D) :
    W.sat (SF.foundation x) v ↔
      ((∃ y, W.mem y (v x)) → ∃ y, W.mem y (v x) ∧ ∀ t, W.mem t y → ¬W.mem t (v x)) := by
  simp only [SF.foundation,sat_imp,sat,sat_all];rfl
theorem sat_sep (x : α) (a : SF (Option α)) (v : α → W.D) :
    W.sat (SF.sep x a) v ↔
      ∃ z, ∀ y, W.mem y z ↔ W.mem y (v x) ∧ W.sat a (bind v y) := by
  simp only [SF.sep,sat,sat_all,sat_iff]
  refine exists_congr fun z => forall_congr' fun y =>
    iff_congr Iff.rfl (and_congr Iff.rfl ?_)
  exact W.sat_ren _ _ _ _ (by rintro (_|i) <;> rfl)

theorem ax (p : W.Z) {a : SF α} (d : SF.Axiom a) (v : α → W.D) : W.sat a v := by
  cases d with
  | ext x y => exact (W.sat_ext _ _ _).mpr (p.ext _ _)
  | empty => exact (W.sat_empty _).mpr p.empty
  | pair x y => exact (W.sat_pairing _ _ _).mpr (p.pair _ _)
  | union x => exact (W.sat_union _ _).mpr (p.union _)
  | power x => exact (W.sat_power _ _).mpr (p.power _)
  | inf => exact (W.sat_infinity _).mpr p.infinity
  | found x => exact (W.sat_foundation _ _).mpr (p.foundation _)
  | sep x a => exact (W.sat_sep _ _ _).mpr (p.separation a v _)

/-- Conversely the displayed schemes include the full separation
    scheme, including instances with no prior free parameter. -/
theorem ofAxioms (h : ∀ {α : Type} {a : SF α}, SF.Axiom a → ∀ v, W.sat a v) : W.Z where
  ext x y := (W.sat_ext x y id).mp (h (.ext ..) _)
  empty := (W.sat_empty (α:=Empty) Empty.elim).mp (h .empty _)
  pair x y := (W.sat_pairing x y id).mp (h (.pair ..) _)
  union x := (W.sat_union x id).mp (h (.union ..) _)
  power x := (W.sat_power x id).mp (h (.power ..) _)
  infinity := (W.sat_infinity (α:=Empty) Empty.elim).mp (h .inf _)
  foundation x := (W.sat_foundation x id).mp (h (.found ..) _)
  separation := by
    intro α a v x
    obtain ⟨z,k⟩ := (W.sat_sep none (a.ren SF.under) (bind v x)).mp (h (.sep ..) _)
    exact ⟨z,fun y => (k y).trans (and_congr Iff.rfl
      (W.sat_ren _ _ _ _ (by rintro (_|i) <;> rfl)))⟩
end World
end Zerm
