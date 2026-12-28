import F1PA.FiniteGeometry
/-! Derive eventual equality on the entire open rank segment.
No use of the exchange equation at its ordinal endpoint. -/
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

variable {R : G.Rows m l k} {C : Chain A l v k}
namespace Geometry
variable (Z : Geometry R C) [IsPA M]
include Z

open LTF.A.Model (succ_lt_succ)

theorem steady (i t : M) : G.Steady i (C.part (add i t)) := by
  refine ⟨add t G.start,?_⟩
  intro n a x z d q
  have b := le_trans (le_add_right ..) a
  have c := le_trans (le_add_left ..) a
  obtain ⟨f,h⟩ := Z.frequent i n c
  obtain ⟨g,e,w⟩ := action.mp q
  obtain ⟨B,j⟩ := R.present (add i (S n)) (num 0)
    (le_trans c (le_trans (le_of_lt (lt_succ_self _)) (le_add_left ..)))
  have step := Z.motion e b
  have zmem := (Z.map e).elem.preserves A.U w step d
  have l : le (S (add i t)) (add i (S n)) := by
    rw [add_succ]
    exact lt_succ.mp (succ_lt_succ (lt_succ.mpr (add_le_add_left b i)))
  have bx := Z.fixed _ _ _ j _ (C.monotone l _ (C.next _ _ d))
  have bz := Z.fixed _ _ _ j _ (C.monotone l _ zmem)
  have h' := C.sub _ _ d
  obtain ⟨u,k⟩ := (Z.map h).elem.1.1.get (Z.sub _ h')
  have eq := Z.exchange _ _ _ _ _ h e j _ _ _ _ _ h' bx w k bz
  subst u
  exact action.mpr ⟨_,h,k⟩

theorem persistent (s : le G.start n) (b : ∀ j, le n j → ∀ x y, r x (C.part t) →
    G.act i (S j) x y → G.act i j x y)
    (d : r x (C.part t)) (q : G.act i n x y) : G.finalValue i x y := by
  refine ⟨n,?_⟩
  intro j a
  let P := fun u => le n u → G.act i u x y
  have p : Local r (Root A.bar) P :=
    (Local.leM A (.const _) (Var.root _)).imp
      (G.act_def (.const _) (Var.root _) (.const _) (.const _))
  suffices P j from this a
  apply A.induct p
  · intro t
    rwa [LTF.A.Model.le_antisymm t (zero_le n)] at q
  intro u ih h
  rcases h with h|rfl
  · have v := lt_succ.mp h
    obtain ⟨f,e⟩ := Z.frequent i (S u) (le_trans s (le_of_lt h))
    obtain ⟨z,t⟩ := (Z.map e).elem.1.1.get (Z.sub _ (C.sub _ _ d))
    have m := action.mpr ⟨_,e,t⟩
    have eq := R.unique_act (b u v _ _ d m) (ih v)
    subst z
    exact m
  exact q

theorem pieces (i : M) : G.Pieces C i := by
  intro d
  obtain ⟨o,p⟩ := Z.steady i d
  let n := add d (add o G.start)
  have a : le d n := le_add_right ..
  have b : le o (S n) := le_trans (le_add_right o G.start)
    (le_trans (le_add_left ..) (le_of_lt (lt_succ_self _)))
  have c : le G.start (S n) := le_trans (le_add_left o G.start)
    (le_trans (le_add_left ..) (le_of_lt (lt_succ_self _)))
  obtain ⟨f,h⟩ := Z.frequent i (S n) c
  have m := Z.motion h a
  obtain ⟨e,t⟩ := (Z.map h).elem.1.1.truncate A.U (b:=C.part (add i d))
    (fun x u => Z.sub _ (C.sub _ _ u))
  refine ⟨add i d,e,le_add_left ..,(Z.map h).restrict_elem A (Z.frames _) (Z.frames _) m t,?_⟩
  intro x y q
  exact Z.persistent c (fun j s => p j (le_trans b s)) (t.1.dom q) (action.mpr ⟨_,h,t.2 _ _ q⟩)

end Geometry
end Grid

end
end F1PA.Sets

