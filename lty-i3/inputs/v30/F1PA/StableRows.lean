import F1PA.GridSequence
/-! Agreement with every sufficiently late row on each whole
bounded domain. Offsets need not be standard. -/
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

variable {D : X}

theorem aligned (h : lt (num 0) m) (C : Core r w l v j k p) (P : G.Collected v p) :
    G.Aligned m l k p := by
  refine ⟨fun x t => (R.at_level (zero_le _)).mpr (R.startBelow _ t),?_,?_⟩
  · intro i a b x q d
    exact R.fixes (le_trans a (le_add_right ..)) ⟨_,q,d⟩
  intro i a b x f z u v t q
  exact R.stable C h a u v ((((P.exact _ _).mp t).read.mp q).2.2.later m)

theorem excludes (h : lt (num 0) m) (C : Core r w l v j k p) (P : G.Collected v p)
    (d : Descent r (A.bar m) w l k p u) : False :=
  Grid.excludes R.laws (R.aligned h C P) d

omit R
end Rows

def Steady (G : Grid A) (i : M) (D : X) :=
  ∃ o, ∀ n, le o n → ∀ x y, r x D → G.act i (S n) x y → G.act i n x y

variable {D : X} [IsPA M]

theorem Steady.late (d : G.Steady i D) :
    ∃ o, ∀ n, le o n → ∀ x y, r x D → G.finalValue i x y → G.act i n x y := by
  obtain ⟨o,e⟩ := d
  refine ⟨o,?_⟩
  intro n v x y h a
  have p : Local r (Root A.bar) (fun t => le n t ∧ G.act i t x y) :=
    (Local.leM A (.const _) (Var.root _)).both
      (G.act_def (.const _) (Var.root _) (.const _) (.const _))
  obtain ⟨t,w,j⟩ := a.later n
  obtain ⟨b,⟨k,u⟩,z⟩ := A.first p (m:=t) ⟨w,j⟩
  rcases k with k|rfl
  · rcases zero_or_succ b with rfl|⟨b,rfl⟩
    · exact (LTF.A.Model.not_lt_zero _ k).elim
    have m := lt_succ.mp k
    exact (z _ (lt_succ_self b) ⟨m,e b (le_trans v m) _ _ h u⟩).elim
  exact u

theorem Steady.restrict (R : G.Rows m l k) (d : G.Steady i D) (p : G.limitGraph v i f) :
    ∃ o, ∀ n, le o n → ∀ g, G.entry i n g → ∀ u, Restricted r f D u → Restricted r g D u := by
  obtain ⟨o,h⟩ := d.late
  refine ⟨o,?_⟩
  intro n k g e u t
  refine ⟨t.1,?_⟩
  intro x y s
  exact R.identify e (h _ k _ _ (t.1.dom s) (p.read.mp (t.2 x y s)).2.2)

end Grid

end
end F1PA.Sets

