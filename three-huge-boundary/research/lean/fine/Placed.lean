import SingleClass
set_option maxHeartbeats 3400000

noncomputable section
open Cardinal Set
open scoped Classical
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ThreeHuge.Tree
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]
variable {a b : Tree O} {x z t : O}

open Q5Bounds.FiniteTable
namespace Chart
variable (C : Chart O)
local notation "J" => Q5Bounds.FiniteTable.act Q5Bounds.tables C.m
local notation "j" => Q5Bounds.FiniteTable.act Q5Bounds.tables C.m 1
local notation "B" => Q5Bounds.FiniteTable.act Q5Bounds.tables C.m 2
set_option quotPrecheck false

open Q5Bounds.FiniteTable.JWindow
local infixl:70 " ⋆ " => (Q5Bounds.tables C.m).mul
local notation "H" => (J 1 15)
local notation "σ" => signature C.m


local infixl:65 " ⊚ " => (Q5Bounds.tables C.m).comp

theorem nineImage {a u : Nat} (l : u < B 12)
    (ok : J (1 ⋆ a) (j 8) ≤ H) :
    J (1 ⋆ a) u < j (J a 8+1) := by
  have hi := C.preimage_ge ok C.ceiling16
  have low := C.fix7 hi
  rcases eq_or_lt_of_le low with e|e
  · have ix := C.earlier (by decide : 8 ≤ 17)
    have v := act_gt_input Q5Bounds.tables C.m a 8 e.ge ix
    have pair := initialRun e.symm (hi.trans (C.earlier (by decide)))
    have key := bumpNine (F:=Q5Bounds.tables) C.h17.le v (Nat.le_of_lt_succ hi)
    have y := act_application Q5Bounds.tables C.m 1 (2^(J a 8)-2^8) 9
    rw [key] at y
    have jlow := (act_mono Q5Bounds.tables C.m 1 (show J a 8+1 ≤ 16 from hi)).trans_lt C.locate.2.2.2
    have k := (act_strict_below_cap Q5Bounds.tables C.m _ _ _ (l.trans C.b12j9)
      (y.trans_lt jlow)).trans_eq y
    have q := congruent_transport Q5Bounds.tables C.m (congruent_symm pair) 1
    exact (congruent_read _ _ q k).symm.trans_lt k
  rw [fixes_below_signature Q5Bounds.tables C.m _ _ e]
  have x := l.trans C.b12j9
  have y : j 9 ≤ σ (1 ⋆ a) := by
    rw [signature_mul]
    exact act_mono Q5Bounds.tables C.m 1 e
  exact (fixes_below_signature Q5Bounds.tables C.m _ _ (x.trans_le y)).trans_lt x

theorem placeStep {a b i x y d : Nat} (lo : 1 ≤ i) (hi : i ≤ 32)
    (e : a = i ⋆ b) (lt : x < y) (xy : x < d) (yd : y < d) (loc : B 12 ≤ d) (dl : d ≤ H)
    (ps : C.Placed x y) (fit : J a d ≤ H) : C.Placed (J a x) (J a y) := by
  obtain ⟨b',z,t,l,g⟩ := ps
  have mx := act_strict_below_cap Q5Bounds.tables C.m a _ _ xy (fit.trans_lt C.belowH)
  rcases eq_or_lt_of_le lo with h|h
  · subst i
    subst a
    refine ⟨b ⊚ b',z,t,?_,?_⟩
    · rw [(Q5Bounds.tables C.m).mul_comp,act_composition]
      exact act_strict_below_cap Q5Bounds.tables C.m _ _ _ l (mx.trans (fit.trans_lt C.belowH))
    rw [(Q5Bounds.tables C.m).mul_comp,act_composition,g]
  have f : d ≤ σ a ∨ y < B 12 ∧ B 12 ≤ σ a ∧ x < B 12 := by
    by_cases t9 : j 9 ≤ d
    · left
      rw [e]
      exact dl.trans (C.head2 h hi ((act_mono Q5Bounds.tables C.m _ t9).trans (e ▸ fit))).le
    right
    have p : J (1 ⋆ b') (j 8) < j 9 := l.trans (xy.trans (lt_of_not_ge t9))
    rw [act_application] at p
    have f : 8 < σ b' := by
      by_contra! r
      have v := act_gt_input Q5Bounds.tables C.m b' 8 r (C.earlier (by decide))
      exact p.not_ge (act_mono Q5Bounds.tables C.m 1 v)
    have v : z < σ (1 ⋆ b') := by
      rw [signature_mul]
      exact (t.trans C.b12j9).trans_le (act_mono Q5Bounds.tables C.m 1 f)
    rw [fixes_below_signature Q5Bounds.tables C.m _ _ v] at g
    have lk : B 12 ≤ σ a := by
      rw [e]
      exact C.holdsB h hi ((act_mono Q5Bounds.tables C.m _ loc).trans (e ▸ fit))
    exact ⟨g.trans_lt t,lk,lt.trans (g.trans_lt t)⟩
  obtain ⟨fx,fy⟩ : x < σ a ∧ y < σ a := by
    rcases f with v|⟨p,t',u⟩
    · exact ⟨xy.trans_le v,yd.trans_le v⟩
    · exact ⟨u.trans_le t',p.trans_le t'⟩
  rw [fixes_below_signature Q5Bounds.tables C.m _ _ fx,fixes_below_signature Q5Bounds.tables C.m _ _ fy]
  exact ⟨b',z,t,l,g⟩
#print axioms placeStep
#print axioms nineImage

end Chart
end ThreeHuge.Tree
