import F1PA.CutOrdinal
/-! One formula covers the set of all old elements and the ordinal
cut consisting of just the old ordinals. -/
namespace F1PA.Labels
open F1PA.Sets Board
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 6200
variable {X Z M : Type} {x y z a b c d e u v p q t j : X}
variable {r : Z → Z → Prop} {D E U V F Y W : Z}

variable {Y' : Type} {B : Board X} {C : Board Y'} {f : X → Y'}
variable {P : X → X → Prop} {Q : Y' → Y' → Prop}

namespace Board

def FilterOrd (B : Board X) (o : Bool) (x : X) : Prop :=
  match o with
  | true => B.OrdCode x
  | false => x = x

def Profile (B : Board X) (P : X → X → Prop) (o : Bool) (t : X) :=
  ∀ x, B.W x → (B.Member x t ↔ ∃ z, B.W z ∧ P z z ∧ B.FilterOrd o z ∧ B.Sim z x)

theorem Elementary.profile (h : B.Elementary C f P Q) (o : Bool) (t : X) :
    B.Profile P o t ↔ C.Profile Q o (f t) := by
  apply h
  unfold Profile
  apply Mirror.all
  apply Mirror.arr (Mirror.good (.pos 0))
  apply Mirror.iff (Mirror.member (.pos 0) (.lit t))
  apply Mirror.ex
  apply Mirror.both (Mirror.good (.pos 0))
  apply Mirror.both (Mirror.extra (.pos 0) (.pos 0))
  apply Mirror.both
  · cases o
    · exact Mirror.id (.pos 0) (.pos 0)
    exact Mirror.ordCode (.pos 0)
  exact Mirror.same (.pos 0) (.pos 1)
end Board

def ordinalFilter (r : Z → Z → Prop) (o : Bool) (x : Z) : Prop :=
  match o with
  | true => Ordinal r x
  | false => True

namespace Segment
variable (L : Segment B r U)
def atCut (P : X → X → Prop) (o : Bool) (D : Z) :=
  ∀ y, r y D ↔ ∃ z, B.W z ∧ P z z ∧ ordinalFilter r o (L.val z) ∧ L.val z = y

theorem filterOrd (h : B.W x) (o : Bool) :
    B.FilterOrd o x ↔ ordinalFilter r o (L.val x) := by
  cases o
  · exact iff_of_true rfl trivial
  exact L.ordCode h

theorem profile (h : B.W t) (o : Bool) (P : X → X → Prop) :
    B.Profile P o t ↔ L.atCut P o (L.val t) := by
  constructor
  · intro a y
    constructor
    · intro e
      obtain ⟨x,b,rfl⟩ := L.child h e
      obtain ⟨z,w,c,d,q⟩ := (a x b).mp ((L.mem b h).mp e)
      exact ⟨_,w,c,(L.filterOrd w o).mp d,(L.eq w b).mpr q⟩
    rintro ⟨z,w,c,d,rfl⟩
    exact (L.mem w h).mpr ((a z w).mpr ⟨z,w,c,(L.filterOrd w o).mpr d,(L.eq w w).mp rfl⟩)
  intro a x b
  rw [← L.mem b h,a]
  exact ⟨fun ⟨z,w,c,d,q⟩ => ⟨z,w,c,(L.filterOrd w o).mpr d,(L.eq w b).mp q⟩,
    fun ⟨z,w,c,d,q⟩ => ⟨z,w,c,(L.filterOrd w o).mp d,(L.eq w b).mpr q⟩⟩

theorem send_cut (K : Segment C r V) (e : B.Elementary C f P Q)
    (zf : LTF.HUGE.Standard.PureZF r) {o : Bool}
    (i : r D U) (a : L.atCut P o D) (b : K.atCut Q o E) : L.lifted K f D E := by
  obtain ⟨x,g,rfl⟩ := L.onto _ i
  have m := (e.profile o x).mp ((L.profile g o P).mpr a)
  have d := (K.profile ((e.well x).mp g) o Q).mp m
  exact ⟨_,g,rfl,ext zf fun y => (d y).trans (b y).symm⟩
end Segment
end
end F1PA.Labels
