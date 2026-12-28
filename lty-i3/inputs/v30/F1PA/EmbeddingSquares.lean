import F1PA.EmbeddingRows
/-! The ordinal sweep needs just the first commuting square in (15).
Each intermediate element is shown to be in the source rank. -/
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


theorem square (a : le G.start i) (b : lt t m) (q : G.low t x)
    (d : G.act i (S n) x z) (e : G.turn i (S n) x y) :
    ∃ u, G.turn i (S n) z u ∧ G.act i n y u := by
  obtain ⟨f,hf⟩ := R.present i n a
  obtain ⟨g,hg,xz⟩ := action.mp d
  obtain ⟨B,hB,xy⟩ := action.mp e
  have xl := (R.at_level (le_of_lt (lt_trans b (lt_succ_self _)))).mp q
  have ys := R.contains _ (succ_le_of_lt b) _ (R.rises hB (le_of_lt b) xl xy)
  have zs := R.contains _ (succ_le_of_lt b) _ (R.rises hg (le_of_lt b) xl xz)
  obtain ⟨u,yu⟩ := (R.elementary _ _ _ hf).1.1.get ys
  obtain ⟨v,zv⟩ := (R.elementary _ _ _ hB).1.1.get zs
  have t := R.commute i n _ _ _ _ a b hf hg hB x y z u v xl xy xz yu zv
  subst v
  exact ⟨u,action.mpr ⟨B,hB,zv⟩,action.mpr ⟨f,hf,yu⟩⟩

theorem laws : G.Laws m := by
  refine ⟨fun t h => ⟨_,fun _ d => (R.at_level h).mp d⟩,
    fun _ _ _ _ _ => R.unique_act,?_,?_,?_,fun _ _ _ a b _ _ _ => R.square a b⟩
  · intro i t k a x e
    obtain ⟨f,q⟩ := R.present i (num 0) k
    have y := (R.at_level (le_trans a (le_of_lt (lt_succ_self _)))).mp e
    obtain ⟨z,s⟩ := (R.elementary _ _ _ q).1.1.get (R.contains _ a _ y)
    exact ⟨z,action.mpr ⟨f,q,s⟩⟩
  · intro i t k a x y d z
    obtain ⟨f,q,s⟩ := action.mp z
    have b := (R.at_level (le_trans a (le_of_lt (lt_succ_self _)))).mp d
    exact (R.at_level (lt_succ.mp (succ_lt_succ (lt_succ.mpr a)))).mpr (R.rises q a b s)
  intro i x y a b d e o
  obtain ⟨f,q,u⟩ := action.mp d
  exact (R.elementary _ _ _ q).preserves A.U u (R.identify q e) o

omit [IsPA M] in
theorem fixes (h : le G.start i) (b : taller r (A.bar i) k x) : G.act i (num 0) x x := by
  obtain ⟨a,d,t⟩ := b
  obtain ⟨f,e⟩ := R.present i (num 0) h
  exact action.mpr ⟨f,e,R.fixed _ _ _ e d _ t⟩

end Rows
end Grid

end
end F1PA.Sets

