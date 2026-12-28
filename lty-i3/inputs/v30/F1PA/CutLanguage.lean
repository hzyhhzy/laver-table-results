import F1PA.FromObservations
/-! Relativization to two cuts of the same ambient structure. -/
namespace F1PA.Labels
open F1PA.Sets Board
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 6200
variable {X Z M : Type} {x y z a b c d e u v p q t j : X}
variable {r : Z → Z → Prop} {D E U V F Y W : Z}


structure Arena (X : Type) extends Board X where
  below : X → X → Prop

namespace Arena
variable {H : Arena X} {f : X → X}
abbrev Cut (H : Arena X) (c : X) := {x : X // H.below x c}
def part (H : Arena X) (c : X) : Board (H.Cut c) :=
  ⟨fun x y => H.child x.val y.val,fun x y z => H.read x.val y.val z.val⟩
abbrev Shift (H : Arena X) (f : X → X) :=
  H.toBoard.Elementary H.toBoard f H.below H.below
def push (s : H.Shift f) (a : f c = d) (x : H.Cut c) : H.Cut d :=
  ⟨f x.val, a ▸ (s.extra _ _).mp x.property⟩

abbrev Link (H : Arena X) (f : X → X) {n : Nat} :=
  Board.Mirror (n:=n) H.toBoard H.toBoard f H.below H.below

def Compatible (H : Arena X) (f : X → X) (P Q : X → X → Prop) :=
  ∀ {n} {i j k l : Vars X n → X}, Parallel f i k → Parallel f j l →
    H.Link f (fun s => P (i s) (j s)) (fun s => Q (k s) (l s))

def marked (H : Arena X) (b z : X) (x y : X) := H.below x b ∧ H.read z x y

theorem mark_compat (H : Arena X) (f : X → X) (b z : X) :
    H.Compatible f (H.marked b z) (H.marked (f b) (f z)) := by
  intro n i j k l a h
  exact Mirror.both (Mirror.extra a (.lit b)) (Mirror.tri (.lit z) a h)

def extend {n : Nat} (s : Vars (H.Cut c) n) : Vars X n := fun i => (s i).val

variable {n : Nat} {s : H.Shift f} {a' : f c = d}
theorem parallel {i : Vars (H.Cut c) n → H.Cut c} {j : Vars (H.Cut d) n → H.Cut d}
    (p : Parallel (push s a') i j) :
    ∃ k l, Parallel (n:=n) f k l ∧ (∀ e, k (extend e) = (i e).val) ∧
      (∀ e, l (extend e) = (j e).val) := by
  cases p with
  | pos i => exact ⟨_,_,.pos i,fun _ => rfl,fun _ => rfl⟩
  | lit x => exact ⟨_,_,.lit x.val,fun _ => rfl,fun _ => rfl⟩

end Arena
end
end F1PA.Labels
