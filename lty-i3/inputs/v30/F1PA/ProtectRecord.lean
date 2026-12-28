import F1PA.ProtectCost
/-! Assembly of the two conclusions of Lemma 11.1. The binding
from X to W adds low arguments. The binding from Y to X adds
the cell qualifications for the *same* arguments. -/
namespace F1PA.Protect
open LTF.A.Model
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {M W X Y : Type} [Ops M]
variable {k n m g d h t : M} {x y z u : W}
variable {P Q R T U V : W → Prop}

open Path
variable {F : Path M W}

variable {e : Bool}


variable [IsPA M] {G : Path M X} {H : Path M Y}

structure Record (F : Path M W) (G : Path M X) (H : Path M Y) (g : M) where
  low : Binding F G
  cells : Binding G H
  formula : Signs H g
  guard : Guard cells formula
  data : ∀ e, Source guard.test.signs e
  archive : Archive F
  L : W → Prop
  stable : F.Stable L
  first : Double F (low.pack (both (data true).comparison.reads (data false).comparison.reads))
    L (archive.D true)
  second : Double F (low.pack (both (data true).refuse (data false).refuse))
    (archive.D false) (archive.forbid false)

namespace Record
variable (Z : Record F G H g)

abbrev read (e : Bool) (x : X) := ((Z.data e).look x).result
abbrev oppose (e : Bool) := Z.cells.pack (Z.formula.yes (!e))

theorem compare (e : Bool) : G.Clash (S (denTime g)) (Z.oppose e) (Z.read e) :=
  Z.guard.compare e (Z.data e).comparison

/-- Apply the clash at T to inputs at its predecessor U. The
comparison world on the right already carries the shift Px. -/
theorem predecessor {a b : X} (m : G.step (S (num 0)) a b)
    (r : G.room b (S (denTime g))) (p : Z.read e a) (h : Z.oppose e b) : False :=
  Z.compare _ b r h ((Z.data _).reading (G.future m) p)

theorem qualified (r : F.room x (add (S (jointTime (denTime g))) (add (S (S (num 0))) n)))
    (h : Z.archive.E x) :
    ∃ y, F.step (add (S (jointTime (denTime g))) (S (S (num 0)))) x y ∧
      F.room y n ∧ Z.archive.full y :=
  Z.archive.qualified (Z.data true).comparison (Z.data false).comparison
    Z.first Z.second Z.stable r h

/-- The initial three edges may belong to a separate domain.
A record requires that the source prefix already be in the past. -/
theorem from_source (starts : W → Prop)
    (h : ∀ t, le (add (num 3) t) (add (paper (denTime g)) n) →
      ∃ x, starts x ∧ F.room x t ∧ Z.archive.E x) :
    ∃ x y, starts x ∧ F.step (add (S (jointTime (denTime g))) (S (S (num 0)))) x y ∧
      F.room y n ∧ Z.archive.full y := by
  obtain ⟨x,k,r,e⟩ := h _ (reserve _ _)
  obtain ⟨y,d,a,b⟩ := Z.qualified r e
  exact ⟨x,y,k,d,a,b⟩

theorem screening :
    F.Clash (S (num 0)) Z.archive.full (Z.low.pack (both (Z.read true) (Z.read false))) ∧
    F.Clash (num 0) Z.archive.full
      (Z.low.pack (both (Z.data true).refuse (Z.data false).refuse)) :=
  ⟨Z.archive.not_twice Z.first,Z.archive.not_refused Z.second⟩

end Record
end
end F1PA.Protect
