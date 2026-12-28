import YarnI3.MoveCut

/-! The upper structure can be used at any externally given finite height, independently of a truncation parameter. -/
namespace YarnI3
open YarnI3.Dyadic F1PA.Machine Scene LTF.HUGE.Finite Label
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {H : Periods} {P Q S T : Domain H} {W : Scene H} {i j k : W.Ix}
  {n m a q : Nat}

namespace SortOf
variable {A B C D : SortOf H} {u : Coordinated P}

open F1PA.Labels
namespace Pilot
variable {V : Ambient u} (K : Pilot V)

abbrev L (n : Nat) := Cut.Seg V.space (K.step n)
abbrev Bn (n : Nat) := V.space.board (K.step n)

def incl (n : Nat) (x : K.L n) : K.L (n+1) := ⟨x.val,Obj.lower_trans x.property (K.grow n)⟩

theorem full (n : Nat) : (K.Bn n).Rich := by
  have r := K.rich (Nat.lt_succ_self n)
  change (V.space.board (K.step (min n (n+1)))).Rich at r
  rwa [Nat.min_eq_left (Nat.le_succ _)] at r

theorem step_inc (n : Nat) : (K.Bn n).Inclusion (K.Bn (n+1)) (K.incl n) := by
  have h := K.inclusion (i := n) (b := n+2) (by omega)
  have via (c d : Obj u) (f : Cut.Seg V.space c → Cut.Seg V.space d)
      (i : (V.space.board c).Inclusion (V.space.board d) f)
      (v : ∀ x, (f x).val = x.val) (a : c = K.step n) (b : d = K.step (n+1)) :
      (K.Bn n).Inclusion (K.Bn (n+1)) (K.incl n) := by
    subst c d
    have k : f = K.incl n := funext fun x => Subtype.ext (v x)
    exact k ▸ i
  exact via _ _ _ h (fun _ => rfl) (congrArg K.step (Nat.min_eq_left (by omega : n ≤ n+2)))
    (congrArg K.step (Nat.min_eq_left (by omega : n+1 ≤ n+2)))

theorem above_zero (n : Nat) : V.zero.Lower (K.step n) := by
  induction n with
  | zero => exact K.positive
  | succ n ih => exact Obj.lower_trans ih (K.grow n)

def origin (n : Nat) : K.L n := ⟨V.zero,K.above_zero n⟩

def row (n : Nat) : RowModel (K.Bn n) := RowModel.fromLabel (K.full n) (K.origin n)

abbrev N (n : Nat) := (K.row n).Set
abbrev rel (n : Nat) := (K.row n).mem
abbrev up (n : Nat) := (K.row n).inc (K.row (n+1)) (K.step_inc n)

theorem pure (n : Nat) : LTF.HUGE.Standard.PureZF (K.rel n) :=
  (K.row n).zf (K.step_inc n)

def whole (n : Nat) := (K.row n).whole (K.row (n+1)) (K.step_inc n)

theorem image (n : Nat) (v : K.N (n+1)) :
    K.rel (n+1) v (K.whole n) ↔ ∃ a, K.up n a = v :=
  (K.row n).range (K.row (n+1)) (K.step_inc n) v

end Pilot

end SortOf

end
end YarnI3
