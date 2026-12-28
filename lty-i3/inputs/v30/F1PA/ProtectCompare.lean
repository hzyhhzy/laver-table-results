import F1PA.ProtectCommand
/-! Two comparisons with the same protected formula imply both
joint exclusions required for setting the bits. -/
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


def jointTime (g : M) := add (S (S (six g))) g

variable [IsPA M]

theorem Guard.compare {G : Path M X} {J : Binding F G} {A : Signs G g}
    (D : Guard J A) (e : Bool) (C : Comparison D.test.signs e) :
    F.Clash (S (denTime g)) (J.pack (A.yes (!e))) C.reads :=
  C.compare (D.stable _) (D.cross e)

namespace Comparison
variable {B : Signs F g} (C : Comparison B e) (K : Comparison B (!e))
include C K

theorem refusals : F.Clash (jointTime g) C.refusal K.refusal :=
  two_after C.no_after K.no_after (B.no_clash e)

theorem readings : F.Clash (S (S g)) C.reads K.reads := by
  have opp : F.Clash (S g) K.reads (B.yes e) := by
    intro x r a b
    have t : F.room x (add (S g) (num 0)) := by rwa [add_zero]
    obtain ⟨y,s,d⟩ := F.next t
    have k := (B.command (!e)).compress (B.stays e) (B.yes_clash e) s b
    exact K.excludes _ d (K.reading (F.future s) a) k
  intro x r a b
  have t : F.room x (add (S (S g)) (num 0)) := by rwa [add_zero]
  obtain ⟨y,s,d⟩ := F.next t
  exact C.excludes _ d (C.reading (F.future s) a) ((B.command e).compress K.reading opp s b)

theorem joint : F.Clash (jointTime g) C.reads K.reads := by
  apply (C.readings K).enlarge
  rw [jointTime,succ_add,succ_add]
  exact next_le (next_le (le_add_left ..))

end Comparison
end
end F1PA.Protect
