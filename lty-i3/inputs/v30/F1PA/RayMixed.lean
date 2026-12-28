import F1PA.RayPairsProject
import F1PA.RaySuccessor
import F1PA.RayStop
/-! Mixed-height composition. At a common height w, save only the
local row modulo the target size, leaving the full change of tables
available for the next composition. -/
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
def Same (b : M) (D E : Pair w) :=
  (D.proj b).localRow = (E.proj b).localRow ∧ D.path = E.path

def Absorbs (b z : M) (E : Pair w) := act z (E.proj z).path b = z

theorem absorbs_block (H : sat (Internal.empty (M:=M)) Tot)
    (l : le (limitAt H t b d) w) (p : E.path = block w t d) :
    Absorbs b (limitAt H t b d) E := by
  unfold Absorbs
  rw [(E.projects _).stage l p,block_top H (bound_limit H t b d)]

def norm (D : Pair w) (l : le z w) : Pair w :=
  ⟨(D.proj z).localRow,D.path,
   ⟨(D.proj z).vl.1,le_trans (D.proj z).vl.2 (pow_le_pow_two l)⟩,D.vp⟩

theorem norm_proj (D : Pair w) (l : le z w) : (D.norm l).proj z = D.proj z :=
  ((D.norm l).projects z).unique ⟨Residue.start (D.proj z).vl,(D.projects z).2⟩

theorem norm_same (D : Pair w) (l : le z w) : Same z (D.norm l) D :=
  ⟨by rw [norm_proj],rfl⟩

theorem Same.norm_eq (e : Same z D E) (l : le z w) : D.norm l = E.norm l := ext e.1 e.2

theorem Same.eq_proj (e : Same z D E) : D.proj z = E.proj z := by
  refine ext e.1 ?_
  have g := (D.projects z).2
  rw [e.2] at g
  exact g.unique (E.projects z).2

theorem Same.left (e : Same z D E) (l : le z w) (F : Pair w) :
    Same z (D.join F) (E.join F) := by
  constructor
  · rw [proj_join D F l,proj_join E F l,e.eq_proj]
  exact congrArg (fun y => comp (size w) y F.path) e.2

theorem Same.right (e : Same b D E) (l : le z w) (v : Absorbs b z F) :
    Same z (F.join D) (F.join E) := by
  refine ⟨?_,congrArg (comp (size w) F.path) e.2⟩
  rw [proj_join F D l,proj_join F E l,local_join,local_join]
  apply congrArg (comp (size z) (F.proj z).localRow)
  rcases lt_trichotomy b z with g|g|g
  · have p := res_trans (le_of_lt g) (D.projects z).1 ((D.proj z).projects b).1
    have q := res_trans (le_of_lt g) (E.projects z).1 ((E.proj z).projects b).1
    have r := (p.unique (D.projects b).1).trans (e.1.trans (q.unique (E.projects b).1).symm)
    have s := ((D.proj z).projects b).1
    have t := ((E.proj z).projects b).1
    rw [r] at s
    have u : Valid (size z) ((E.proj z).proj b).localRow :=
      ⟨t.1.1,le_trans t.1.2 (pow_le_pow_two (le_of_lt g))⟩
    obtain ⟨i,a⟩ := s.2
    obtain ⟨j,h⟩ := t.2
    exact (invariant (F.proj z).vp v u (D.proj z).vl a).trans
      (invariant (F.proj z).vp v u (E.proj z).vl h).symm
  · subst z; rw [e.1]
  · rw [← proj_proj D (le_of_lt g),← proj_proj E (le_of_lt g),e.eq_proj]
end Pair
end
end F1PA.Machine.Ray
