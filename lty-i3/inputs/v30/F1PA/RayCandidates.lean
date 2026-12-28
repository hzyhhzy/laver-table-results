import F1PA.RayFront
/-! Earlier entries have qualified images, even for an
arbitrary retained stage with an arbitrary valid local factor. -/
namespace F1PA.Machine.Ray
open LTF.A.Model
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6800
variable {M : Type} [Ops M] [IsPA M]
variable {a b i j k h m n t u v r z : M} {U W X Y : M → M}

variable {H : sat (Internal.empty (M:=M)) Tot} {x q : M}
namespace OpenStage
variable (R : OpenStage H z h a k u n)
include R

theorem qualifiedAt (r : Nat) (e : lt (num r) h) (l : lt i j) (t : le j n) :
    Qualified z h (num r) (atStage H z h a k u i) (atStage H z h a k u j) :=
  (earlier_cell H r e l (R.raw t).room).carry (cvalid R.valid (vt z h (delta h h) k u))
    (fun _ d => prefix_image H R.valid
      ((R.raw (le_trans (le_of_lt l) t)).inRange (le_trans d (succ_le_of_lt e))))
    (fun _ d => prefix_image H R.valid ((R.raw t).inRange d)) (R.earlier t).room

theorem below (e : lt r h) (l : lt i j) (t : le j n) :
    lt (atStage H z h a k u i (S r)) (atStage H z h a k u j (num 0)) := by
  have g := (R.earlier t).edge l
  exact lt_of_le_of_lt (g.left.high (succ_le_of_lt e)) g.gap

theorem cellAt (e : lt r h) (l : lt i j) (t : le j n) :
    Cell z r (critical H h) (atStage H z h a k u j (num 0)) (atStage H z h a k u i) := by
  have g := R.raw (le_trans (le_of_lt l) t)
  refine ⟨(R.earlier (le_trans (le_of_lt l) t)).col.lower (succ_le_of_lt e),?_,R.below e l t⟩
  rw [← prefix_image H R.valid (g.inRange (zero_le h))]
  exact lt_of_lt_of_le (critical_lt H (idx_high ..))
    (expansive (cvalid R.valid (vt ..)) (le_of_lt (g.inRange (zero_le h))))

theorem first_cut (l : le k n) :
    height (Q z a h (delta h h) k k u) = atStage H z h a k u k (num 0) :=
  P_first_cut H R.valid u (le_of_lt ((R.raw l).inRange (zero_le _)))
end OpenStage

theorem stage_initial (t : lt (V H h n h) z) (k : M) :
    OpenStage H z h (size z) k (num 0) n := by
  refine ⟨Valid.top (two_pow_pos _),t,?_⟩
  unfold atStage tailRow act
  rw [b0,top (vpow (le_of_lt t)),height_size,top (vpow (le_of_lt t)),height_size]
  exact t

end
end F1PA.Machine.Ray
