import F1PA.ProtectTransfer
/-! Derive the two comparison hypotheses from the order, slot,
and length data. The short and long directions use distinct
position witnesses b+1 and 2. -/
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

open F1PA.Reading F1PA.Reading.Rays

namespace Look
variable (L : Look M)

/-- The long direction uses an actual choice of the old head and
of the truncated last column. The lift is only needed if the
composite preserves that last column. -/
structure Long (g : M) (e : Bool) where
  top : M
  earlier : le (L.PO L.b) top
  gap : lt top (L.T (num 0))
  lift : ∀ w D, L.valid w → L.rays.survives D (L.T (S (num 1))) →
    L.rays.survives (L.rays.pre D w) top → Nonempty ((L.box w D).Landing g e)

variable {L} [IsPA M]
theorem Long.reach (t : L.Long g e) :
    ∃ w, ∀ D, Nonempty ((L.test.atImage w D).Landing g e) := by
  obtain ⟨w,k⟩ := L.forward t.earlier t.gap
  exact ⟨w,fun D => t.lift _ _ w.property D.property (k _ D.property)⟩

end Look

/-- Interface between the paper's synchronized chains and the
comparison calculus. Each world keeps the previous column U
as well as the current column T. -/
structure Source (B : Signs F g) (e : Bool) where
  look : W → Look M
  refuse : W → Prop
  reading : F.Stable (fun x => (look x).result)
  stays : F.Stable refuse
  identity : ∀ x, (look x).result → refuse x → False
  cut : ∀ {n x y}, F.step (S n) x y →
    Nonempty (Cut F (fun x => (look x).result) refuse n x y)
  negative : ∀ x, (look x).Refusal
  meaning : ∀ x, B.no e x → (negative x).here
  short : ∀ x, (look x).Short (negative x)
  long : ∀ {x y}, F.step (S (six g)) x y → B.yes e x → Nonempty ((look y).Long g e)

def Source.comparison [IsPA M] {B : Signs F g} (C : Source B e) : Comparison B e where
  test := fun x => (C.look x).test
  refusal := C.refuse
  reading := C.reading
  stays := C.stays
  command := Cut.block C.identity C.cut
  arrival := by
    intro x y s p
    obtain ⟨k⟩ := C.long s p
    exact k.reach
  back := fun x p => (C.short x).back (C.meaning x p)

end
end F1PA.Protect
