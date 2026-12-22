import WindowZones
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


theorem late3 {a b : Nat} (lo : 3 ≤ a) (hi : a ≤ 32)
    (sig : J 3 5 < σ (a ⋆ b)) (upper : σ (a ⋆ b) ≤ H) :
    H < J (a ⋆ b) (J (a ⋆ b) (σ (a ⋆ b))) := by
  rw [signature_mul] at sig upper ⊢
  rw [act_application,act_application]
  have big := C.R5K.trans sig
  rcases lt_or_ge a 6 with e|e
  · rcases (show a = 3 ∨ a = 4 ∨ a = 5 by omega) with rfl|rfl|rfl
    · have y : 6 ≤ σ b := lt_of_not_ge fun v => sig.not_ge
        (act_mono Q5Bounds.tables C.m 3 v)
      have z : σ b < 8 := lt_of_not_ge fun v => C.R8.not_ge
        ((act_mono _ _ _ v).trans upper)
      apply C.R8.trans_le
      apply act_mono
      have t := act_gt_input Q5Bounds.tables C.m b _ le_rfl (z.trans (C.earlier (by decide)))
      have q := le_act Q5Bounds.tables C.m b _ (act_le Q5Bounds.tables C.m b (σ b))
      by_cases v : J b (σ b) < 8
      · have h := act_gt_input Q5Bounds.tables C.m b _ t.le (v.trans (C.earlier (by decide)))
        omega
      omega
    · have k : 5 ≤ σ b := lt_of_not_ge fun v =>
        big.not_ge ((act_mono Q5Bounds.tables C.m 4 v).trans_eq C.U4K)
      exact False.elim (C.fourth5.not_ge ((act_mono _ _ _ k).trans upper))
    · have k : 4 ≤ σ b := lt_of_not_ge fun v =>
        big.not_ge ((act_mono Q5Bounds.tables C.m 5 v).trans_eq C.V3K)
      exact False.elim (C.V4big.not_ge ((act_mono _ _ _ k).trans upper))
  · exact False.elim (((C.allStrips e hi _).resolve_left big.not_gt).not_ge upper)

theorem preimage_ge {i b n : Nat} (p : J (i ⋆ b) (J i n) ≤ H)
    (h : H < J i 16) : J b n < 16 := by
  rw [act_application] at p
  exact lt_of_not_ge fun e => h.not_ge ((act_mono _ _ _ e).trans p)

theorem fix7 {a : Nat} (l : J a 8 < 16) : 8 ≤ σ a := by
  have c := classify (C.earlier (by decide : 16 ≤ 17)).le ((act_mono Q5Bounds.tables C.m a (show 4 ≤ 8 by decide)).trans_lt l)
  have f := (c.2.2.2.2 l).2.1
  exact le_of_not_gt fun e => f.le.not_gt (act_gt_input Q5Bounds.tables C.m a 7
    (by omega) (C.earlier (by decide)))

theorem fix11 {a : Nat} (l : J a 12 < 16) : 12 ≤ σ a := by
  have c := classify (C.earlier (by decide : 16 ≤ 17)).le ((act_mono Q5Bounds.tables C.m a (show 4 ≤ 12 by decide)).trans_lt l)
  have f := (c.2.2.2.2 ((act_mono _ _ _ (by decide : 8 ≤ 12)).trans_lt l)).2.2 l
  exact le_of_not_gt fun e => f.le.not_gt (act_gt_input Q5Bounds.tables C.m a 11
    (by omega) (C.earlier (by decide)))

theorem Jband {b r k : Nat} (l : j k < r) (h : r < j (k+1))
    (s : σ (1 ⋆ b) = r) : False := by
  rw [signature_mul] at s
  rcases le_or_gt (σ b) k with t|t
  · exact l.not_ge (s.ge.trans (act_mono _ _ _ t))
  · exact h.not_ge ((act_mono _ _ _ t).trans_eq s)


theorem forbid {a b d : Nat} (lo : 1 ≤ a) (hi : a ≤ 32)
    (zone : C.Zone (σ (a ⋆ b)) d) (edge : J (a ⋆ b) (σ (a ⋆ b)) ≤ d)
    (top : d ≤ H) : H < J (a ⋆ b) d := by
  have up : σ (a ⋆ b) ≤ H :=
    (le_act Q5Bounds.tables C.m _ _ (signature_le C.m _)).trans (edge.trans top)
  have pass (l : J 3 5 < σ (a ⋆ b)) (e : 3 ≤ a) :=
    (C.late3 e hi l up).trans_le (act_mono Q5Bounds.tables C.m (a ⋆ b) edge)
  have j16 := act_strict_below_cap Q5Bounds.tables C.m 1 15 16
    (by decide) C.locate.2.2.2
  rcases zone with ⟨s,sd⟩|⟨l,u,sd⟩|⟨l,u,sd⟩|⟨l,u,u',sd⟩
  · have p := C.kTop
    exact (C.obstruct (b:=b) lo hi (by omega) (by omega)).trans_le
      (act_mono Q5Bounds.tables C.m _ sd)
  · by_cases e : 3 ≤ a
    · exact pass l e
    have sa : J a 8 = j 8 ∧ H < J a 16 := by
      rcases (show a = 1 ∨ a = 2 by omega) with rfl|rfl
      · exact ⟨rfl,j16⟩
      · exact ⟨C.b8eq,C.b16Big⟩
    apply lt_of_not_ge
    intro q
    have p := C.fix7 (C.preimage_ge ((act_mono Q5Bounds.tables C.m (a ⋆ b)
      (sa.1.le.trans sd)).trans q) sa.2)
    rw [signature_mul] at u
    exact u.not_ge (((C.strictJ (by decide : 7 < 8) (by decide)).le.trans sa.1.ge).trans
      (act_mono Q5Bounds.tables C.m _ p))
  · by_cases e : 3 ≤ a
    · exact pass ((C.R5.trans (C.strictJ (by decide) (by decide : 10 ≤ 15))).trans l) e
    rcases (show a = 1 ∨ a = 2 by omega) with rfl|rfl
    · exact False.elim (C.Jband l u rfl)
    have lateb : 13 ≤ σ b := by
      rw [signature_mul] at l
      by_contra! t
      exact l.not_ge ((act_mono Q5Bounds.tables C.m 2 (by omega : σ b ≤ 12)).trans C.b12low.le)
    exact (C.b16Big.trans_le (late (C.earlier (by decide : 16 ≤ 17)).le lateb)).trans_le
      (act_mono Q5Bounds.tables C.m _ edge)
  · by_cases e : 3 ≤ a
    · exact pass ((C.R5.trans (C.strictJ (by decide) (by decide : 8 ≤ 15))).trans l) e
    rcases (show a = 1 ∨ a = 2 by omega) with rfl|rfl
    · exact False.elim (C.Jband l u rfl)
    apply lt_of_not_ge
    intro q
    have p := C.fix11 (C.preimage_ge ((act_mono Q5Bounds.tables C.m (2 ⋆ b)
      sd).trans q) C.b16Big)
    rw [signature_mul] at u'
    exact u'.not_ge (act_mono Q5Bounds.tables C.m _ p)
#print axioms forbid

end Chart
end ThreeHuge.Tree
