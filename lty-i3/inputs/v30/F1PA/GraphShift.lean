import F1PA.StableRows
/-! The finite whole-graph equation (16), together with stability
on two domains, yields the cofinal image property for (17).
Here shifts of the first index use the same column k. -/
namespace F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.A.Model (Ops IsPA num S add le lt lt_succ_self lt_succ le_of_lt le_trans le_refl
  le_of_not_lt lt_of_lt_of_le lt_of_le_of_lt zero_le add_zero zero_add add_succ succ_add
  add_comm lt_trans add_le_add_left le_add_left le_add_right lt_irrefl not_lt_of_le
  zero_or_succ succ_inj)
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500
variable {X M I : Type} {r : X → X → Prop} {w v l k p g f u x y z a b c e j : X}
variable {Γ : Scope I X} [Ops M] {A : Presentation r w M}
variable {i n t m o d : M}

namespace Grid
variable {G : Grid A}

variable {q D E Y Z : X}


def ShiftAt (G : Grid A) (i : M) (D E : X) :=
  ∀ o, ∃ n, le o n ∧ ∃ f g P u z,
    G.entry i (S n) f ∧ G.entry (S i) n g ∧
    G.entry (num 0) (add i (S n)) P ∧
    Restricted r f D u ∧ Restricted r g E z ∧ At r P u z

def Patches (G : Grid A) (l v : X) (i : M) :=
  ∀ a B, r a l → Level r a B → ∃ d D E, r d l ∧ Level r d D ∧
    Sub r B D ∧ Sub r B E ∧ Sub r E v ∧
    G.Steady i D ∧ G.Steady (S i) E ∧ G.ShiftAt i D E

variable [IsPA M] (R : G.Rows m l k)
include R

theorem ShiftAt.transfer (F : G.limitGraph v i f) (H : G.limitGraph v (S i) g)
    (J : G.limitGraph v (num 0) j) (J' : Fn r j v)
    (d : G.Steady i D) (e : G.Steady (S i) E) (h : G.ShiftAt i D E)
    (fu : Restricted r f D u) (gz : Restricted r g E z) (uv : r u v) : At r j u z := by
  obtain ⟨y,uy⟩ := J'.get uv
  obtain ⟨a,fa⟩ := d.restrict R F
  obtain ⟨b,hb⟩ := e.restrict R H
  obtain ⟨c,jc⟩ := (J.read.mp uy).2.2
  obtain ⟨n,o,X,Y,P,U,Z,x,y',p,s,t,l⟩ := h (add (add a b) c)
  have m := le_trans (le_add_right ..) o
  have ka := le_trans (le_add_right ..) m
  have kb := le_trans (le_add_left ..) m
  have kc := le_trans (le_add_left ..) o
  have ex := fa (S n) (le_trans ka (le_of_lt (lt_succ_self _))) _ x _ fu
  have ez := hb n kb _ y' _ gz
  have eq₁ := ex.transfer A.U (R.elementary _ _ _ x).1.1 s (fun _ _ _ => id)
  have eq₂ := ez.transfer A.U (R.elementary _ _ _ y').1.1 t (fun _ _ _ => id)
  subst U Z
  have q := jc (add i (S n)) (le_trans kc (le_trans (le_of_lt (lt_succ_self _)) (le_add_left ..)))
  have eq := (R.elementary _ _ _ p).1.1.unique (R.identify p q) l
  exact eq ▸ uy

theorem Patches.images (h : G.Patches l v i) (lim : Limit r l) (rank : Level r l v)
    (F : G.limitGraph v i f) (H : G.limitGraph v (S i) g) (J : G.limitGraph v (num 0) j)
    (F' : Elem r f v v) (H' : Elem r g v v) (J' : Elem r j v v) :
    Images r l j f g := by
  intro a B al L
  obtain ⟨d,D,E,t,b,p,q,z,s,u,c⟩ := h a B al L
  obtain ⟨x,e⟩ := F'.1.1.truncate A.U (rank.below A.U lim.1 t b)
  obtain ⟨y,g⟩ := H'.1.1.truncate A.U z
  have xv := rank.restriction_mem A.U lim (rank.member A.U lim.1 t b) F' e
  exact ⟨d,D,E,x,y,t,b,p,q,e,c.transfer R F H J J'.1.1 s u e g xv,g⟩

end Grid

end
end F1PA.Sets

