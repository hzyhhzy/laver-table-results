import F1PA.EmbeddingSquares
/-! Stability in (15) and (18) on the ordinal part, including the
boundary n=m. Minimize the offset with the prescribed value in the
inner model, without an external induction starting at m. -/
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

namespace Rows
open LTF.A.Model (succ_le_of_lt succ_lt_succ)
variable (R : G.Rows m l k) [IsPA M]
include R

variable (C : Core r w l v j k p)
include C

theorem adjacent (h : lt (num 0) m) (a : le G.start i) (e : le m n)
    (b : At r k (A.bar (add i m)) u) (d : r x u) (q : G.act i (S n) x z) :
    G.act i n x z := by
  have s := le_trans a (le_add_right i (S n))
  have l := add_le_add_left e i
  have bx : G.turn i (S n) x x := R.fixes s (C.later A
    (le_trans l (by rw [add_succ]; exact le_of_lt (lt_succ_self _))) ⟨_,b,d⟩)
  obtain ⟨f,t,g⟩ := action.mp q
  obtain ⟨_,y,_,w,_⟩ := C.next_orbit A (add i m)
  have gy := R.shift _ _ _ t _ e _ _ b w
  have zy := (R.elementary _ _ _ t).preserves A.U g gy d
  have bz : G.turn i (S n) z z := R.fixes s (C.later A (by
    rw [add_succ]; exact lt_succ.mp (succ_lt_succ (lt_succ.mpr l))) ⟨_,w,zy⟩)
  have xl := C.2.1.1.1 _ (C.orbit.1.2 _ _ b) _ d
  have low := (R.at_level (zero_le _)).mpr (R.startBelow _ xl)
  obtain ⟨c,k',t'⟩ := R.square a h low q bx
  exact R.unique_act k' bz ▸ t'

theorem stable (h : lt (num 0) m) (a : le G.start i)
    (b : At r k (A.bar (add i m)) u) (d : r x u) (q : ∃ n, le m n ∧ G.act i n x z) :
    G.act i m x z := by
  have p : Local r (Root A.bar) (fun n => le m n ∧ G.act i n x z) :=
    (Local.leM A (.const _) (Var.root _)).both
      (G.act_def (.const _) (Var.root _) (.const _) (.const _))
  obtain ⟨n,g,t⟩ := q
  obtain ⟨n,⟨e,j⟩,l⟩ := A.first p (m:=n) ⟨g,t⟩
  rcases e with e|rfl
  · rcases zero_or_succ n with rfl|⟨n,rfl⟩
    · exact (LTF.A.Model.not_lt_zero _ e).elim
    exact (l n (lt_succ_self _) ⟨lt_succ.mp e,R.adjacent C h a (lt_succ.mp e) b d j⟩).elim
  exact j

end Rows
end Grid

end
end F1PA.Sets

