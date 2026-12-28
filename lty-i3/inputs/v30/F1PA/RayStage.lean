import F1PA.RayQualified
/-! Use one residue of the stage displacement for every cell.
The reverse block fixes all earlier columns. -/
namespace F1PA.Machine.Ray
open LTF.A.Model
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6800
variable {M : Type} [Ops M] [IsPA M]
variable {a b i j k h m n t u v r z : M} {U W X Y : M → M}

variable (H : sat (Internal.empty (M:=M)) Tot)

def atStage (z h a k u j x : M) :=
  act z a (act z (tailRow z h (delta h h) k u) (V H h j x))

theorem early_stage {x : M} (l : lt j k) (r : le x h) (g : lt (V H h j x) z) :
    atStage H z h a k u j x = act z a (V H h j x) := by
  unfold atStage tailRow V
  rw [fixed_block H (idx_before l r) g]

theorem high_stage {x q : M} (l : le m j)
    (g : lt (critical H (add (idx h (add j q) x) u)) z) :
    atStage H z h a (add m q) u (add j q) x =
    atStage H z h a m (add (mul q (delta h h)) u) j x := by
  have e : add (idx h (add j q) x) u = add (idx h j x) (add (mul q (delta h h)) u) := by
    simp only [idx,add_mul,add_assoc]
  unfold atStage tailRow V
  rw [acts_block H (idx_after h x (add_le_add_right l q)) (le_of_lt g)]
  rw [e] at g ⊢
  rw [acts_block H (idx_after h x l) (le_of_lt g)]

theorem prefix_image {x : M} (p : Valid (size z) a) (n : lt (V H h j x) z) :
    act z (comp (size z) a (tailRow z h (delta h h) k u)) (V H h j x) =
      atStage H z h a k u j x := act_comp p (vt ..) (le_of_lt n)

structure OpenStage (z h a k u n : M) : Prop where
  valid : Valid (size z) a
  before : lt (V H h n h) z
  room : lt (atStage H z h a k u n h) z

namespace OpenStage
variable {H} (R : OpenStage H z h a k u n)
include R

theorem raw (l : le j n) : Column z h (V H h j) :=
  colV H (lt_of_le_of_lt (Vle H h h l) R.before)

theorem col : Column z h (atStage H z h a k u n) :=
  (R.raw (le_refl n)).image (cvalid R.valid (vt z h (delta h h) k u))
    (fun _ r => prefix_image H R.valid ((R.raw (le_refl n)).inRange r)) R.room

theorem edge (l : lt j n) : Edge z h (atStage H z h a k u j) (atStage H z h a k u n) :=
  (any_edge H l R.before).carry (cvalid R.valid (vt z h (delta h h) k u))
    (fun _ r => prefix_image H R.valid ((R.raw (le_of_lt l)).inRange r))
    (fun _ r => prefix_image H R.valid ((R.raw (le_refl n)).inRange r)) R.room

theorem earlier (l : le j n) : OpenStage H z h a k u j := by
  rcases l with l|l
  · exact ⟨R.valid,(R.raw (le_of_lt l)).room,(R.edge l).left.room⟩
  subst j; exact R

end OpenStage
end
end F1PA.Machine.Ray
