import F1PA.RayMixed
/-! The formal arrow laws of §5.3 with intermediate local rows
actually reduced at their own heights. -/
namespace F1PA.Machine.Ray
open LTF.A.Model
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6800
variable {M : Type} [Ops M] [IsPA M]
variable {a b i j k h m n t u v r z : M} {U V W X Y : M → M}
variable {x y d c e w : M}

namespace Pair
variable {D E F : Pair w}

def thenAt (l : le z w) (E D : Pair w) := (E.join D).norm l

theorem thenAt_proj (l : le z w) (E D : Pair w) :
    (thenAt l E D).proj z = (E.proj z).join (D.proj z) := by
  rw [thenAt,norm_proj,proj_join E D l]

theorem thenAt_path (l : le z w) (p : D.path = block w t u)
    (q : E.path = block w (add t u) v) :
    (thenAt l E D).path = block w t (add u v) := join_path p q

theorem thenAt_assoc (l : le z w) (m : le b w) (v : Absorbs b z F) (E D : Pair w) :
    thenAt l (thenAt l F E) D = thenAt l F (thenAt m E D) := by
  have u := (((F.join E).norm_same l).left l D).norm_eq l
  have r := (((E.join D).norm_same m).right l v).norm_eq l
  unfold thenAt
  rw [u,r,join_assoc]

theorem thenAt_alpha (l : le z w) (m : le b w) (v : Absorbs b z E) (D : Pair w)
    (p : Valid (size w) a) :
    ((thenAt l E D).proj z).alpha ((localOnly p).proj z).localRow =
      (E.proj z).alpha ((thenAt m D (localOnly p)).proj z).localRow := by
  have e := thenAt_assoc l m v D (localOnly p)
  have g := congrArg Pair.localRow e
  change (((thenAt l E D).join (localOnly p)).proj z).localRow =
    ((E.join (thenAt m D (localOnly p))).proj z).localRow at g
  rw [proj_join _ _ l,proj_join _ _ l] at g
  exact g

theorem thenAt_local (l : le z w) (D : Pair w) (p : Valid (size w) a) :
    thenAt l D (localOnly p) = thenAt l (localOnly (D.vr p)) D := by
  unfold thenAt; rw [same_pair]

theorem thenAt_recompute (l : le z w) (D : Pair w) (p : Valid (size w) a)
    (q : Valid (size w) x) :
    thenAt l (thenAt l D (localOnly p)) (localOnly q) =
      thenAt l (localOnly (D.vr p)) (thenAt l D (localOnly q)) := by
  rw [thenAt_local l D p]
  have h : Absorbs z z (localOnly (D.vr p)) := act_sat ((localOnly (D.vr p)).proj z).vp
  exact thenAt_assoc l l h D (localOnly q)
end Pair
end
end F1PA.Machine.Ray
