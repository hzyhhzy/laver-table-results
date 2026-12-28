import F1PA.RayStage
/-! The current column alone controls all earlier entries. -/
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


theorem not_saturated (l : le i n) (g : le k i) (m : le x h) :
    lt (critical H (add (idx h i x) u)) z := by
  have p := (R.earlier l).col.inRange m
  have b := (R.raw l).inRange m
  have s := le_of_lt b
  have f := act_bound (vt z h (delta h h) k u) s
  have q := lt_of_le_of_lt (expansive R.valid f) p
  unfold V at b q
  unfold tailRow at q
  rw [← cover H b,← crit_app (vb ..) (vk ..),block_K z (idx_after h x g)] at q
  rwa [critical_eq H q]

theorem high {m : M} (e : k = add m q) (l : le (add j q) n)
    (g : le m j) (t : le x h) : atStage H z h a k u (add j q) x =
      atStage H z h a m (add (mul q (delta h h)) u) j x := by
  subst k
  exact high_stage H g (R.not_saturated l (add_le_add_right g q) t)

theorem low (l : le j n) (g : lt j k) (t : le x h) :
    atStage H z h a k u j x = act z a (V H h j x) :=
  early_stage H g t ((R.raw l).inRange t)

theorem front (g : le k n) :
    atStage H z h a k u k (num 0) =
      act z a (critical H (add (start h (delta h h) k) u)) := by
  have p := R.not_saturated g (le_refl _) (zero_le h)
  unfold atStage V tailRow
  rw [acts_block H (idx_after h _ (le_refl _)) (le_of_lt p),idx_first]

theorem action (t : le x h) (p : le i j) (v : le (S j) n) :
    act z (Q z a h (delta h h) i k u) (atStage H z h a k u j x) =
      atStage H z h a k u (S j) x :=
  Q_column H R.valid k u x p (le_of_lt ((R.raw v).inRange t))

theorem crit (l : le i n) (e : lt i k) :
    height (Q z a h (delta h h) i k u) = atStage H z h a k u i (num 0) := by
  rw [R.low l e (zero_le _)]
  exact Q_first_cut H R.valid u e ((R.raw l).inRange (zero_le h))

end OpenStage
end
end F1PA.Machine.Ray
