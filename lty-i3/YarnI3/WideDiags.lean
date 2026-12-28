import YarnI3.WidePower

/-! Movement of the first diagonal under one trace application, and a nonidentity test along a prescribed finite orbit. -/
namespace YarnI3
open F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.B LTF.B.Fm
open LaverReflection (N T Z)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 9800
variable {X Y U : Type} {r : X → X → Prop} {s : Y → Y → Prop} {t : U → U → Prop}

namespace Wide
open LTF.A.Model (Ops IsPA num S add mul pair lt le le_refl zero_le lt_succ lt_succ_self lt_trans
  zero_lt_succ lt_of_le_of_lt lt_of_lt_of_le le_trans le_of_lt)
variable {M I : Type} [Ops M] {w v f x y z : X} {Γ : Scope I X}

variable {θ V η W F R T' a b Y' : X} (A : F1PA.Sets.Presentation r w M)

include A in
theorem diagonal (lim : Limit r θ) (L : Level r θ V) (e : Fn r F V)
    (t : MemTrace r V F R) (h : r a θ) (d : At r F a b) (q : r a b)
    (z : ∀ y, r y a → At r F y y) : FirstDiagonal r θ R a := by
  have u := L.contains A.U lim.1.1
  refine ⟨h,(t.at_value A.U e (u _ h) (u _ h) d).mpr q,?_⟩
  intro y l p
  have s := u _ (lim.1.1 _ h _ l)
  exact irreflexive A.U _ ((t.at_value A.U e s s (z y l)).mp p)

variable [IsPA M]
include A
theorem diagonal_next (lim : Limit r θ) (L : Level r θ V) (tr : F1PA.Sets.Trans r W)
    (t : MemTrace r V F R) (e : Elem r F V W) (p : Compose r θ V R T' Y')
    (first : FirstDiagonal r θ T' a) (d : At r F a b) (q : r b θ) :
    FirstDiagonal r θ Y' b := by
  have u := L.contains A.U lim.1.1
  have l := L.transitive lim.1.1
  refine ⟨q,?_,?_⟩
  · obtain ⟨_,_,m,h,n,_⟩ := p.window A.U lim L t e (u _ q) (u _ first.1)
    exact h.mpr (A.carry_diag l tr e d m (n.mpr first.2.1))
  intro x h y
  obtain ⟨s,_,m,k,_,g⟩ := p.window A.U lim L t e (u _ (lim.1.1 _ q _ h)) (u _ first.1)
  have v : Quiet r a s := fun z p a => first.2.2 _ p (g z a)
  exact A.carry_quiet l tr e d m v _ h (k.mp y)

theorem nontrivial (ranks : Traces.Ranks r θ V η W)
    (t : MemTrace r V F R) (e : Elem r F V W) (ok : Traces.Allowed r θ V η R)
    (p : Nat → X) (first : FirstDiagonal r θ R (p 0)) (k : Nat)
    (low : ∀ i, i ≤ k → r (p i) θ) (step : ∀ i, i < k → At r F (p i) (p (i+1))) :
    ∃ y, Traces.RightPower r θ V R (A.bar (num k)) y ∧ ¬ IdTrace r V y := by
  obtain ⟨G,h⟩ := Traces.surface (A:=A) ranks
  have m := (h _).mpr (Traces.allowed_target A ranks.1 ranks.2.1 ok)
  let C := G.chart A m
  have d (i : Nat) (u : i ≤ k) : FirstDiagonal r θ (C.letter (num i)) (p i) := by
    induction i with
    | zero => rw [C.initial]; exact first
    | succ i ih =>
      rw [A.numeral,C.step]
      exact diagonal_next (A:=A) ranks.1 ranks.2.1 (ranks.2.2.2.1.transitive ranks.2.2.1.1.1)
        t e (G.geo.law m (C.L.valid _)) (ih (by omega)) (step i u) (low _ u)
  refine ⟨_,C.right _,?_⟩
  intro id
  have a := d k (Nat.le_refl _)
  have b := ranks.2.1.contains A.U ranks.1.1.1 _ a.1
  exact irreflexive A.U _ ((id.at_ A.U b b).mp a.2.1)

end Wide

end
end YarnI3
