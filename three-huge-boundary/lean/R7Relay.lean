import PurePivot
import ThirdDiagram

set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace Q5Bounds.Q5.Lower.Third
open FiniteTable Two Two.Small Q5Bounds.FiniteTable.JWindow
variable {F : BinaryFamily} {m n s : Nat}
local notation "f" => act F m
local notation "σ" => signature m
set_option quotPrecheck false
local infixl:70 " ⋆ " => (F m).mul
local infixl:65 " ⊚ " => (F m).comp

theorem sixThroughThree (hm : 17 ≤ m) :
    f 3 6 = f 1 8 ∧ f 4 5 = f 3 8 := by
  have a23 : f 2 3 = 6 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a33 : f 3 3 = 5 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a13 : f 1 3 = 8 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have two : f 2 8 = f 1 8 := by simpa only [a13] using next_small F m 1 3 (by omega) (by decide)
  have three : f 3 6 = f 1 8 := by simpa only [a23,a13,two] using next_small F m 2 3 (by omega) (by decide)
  have four : f 4 5 = f 3 8 := by simpa only [a33,a13] using next_small F m 3 3 (by omega) (by decide)
  exact ⟨three,four⟩

theorem r7cap (live : f 1 16 < m) :
    f 6 (f 3 7) < f 6 (f 3 8) ∧ f 6 (f 3 8) < f 5 10 ∧ f 5 10 < f 1 16 := by
  obtain ⟨_,_,u,v,t,a,b⟩ := top17 live
  have e := u.trans (v.trans (t.trans (a.trans b)))
  have hm : 17 ≤ m := by
    apply Nat.le_of_not_gt
    intro h
    exact live.not_ge ((le_act F m 1 m le_rfl).trans (act_mono F m 1 (by omega)))
  have vk := (commonK (F:=F) hm).2.2
  have k := (act_mono F m 1 (by decide : 4 ≤ 16)).trans_lt live
  have a43 : f 4 3 = 4 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a23 : f 2 3 = 6 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have comp : (5 ⋆ 5) = (4 ⋆ 2) := by
    have h := (F m).mul_distrib 4 1 1
    rw [mul_next_small F m 4 (by omega) (by decide),mul_next_small F m 1 (by omega) (by decide)] at h
    exact h.symm
  have hit : f (5 ⋆ 5) 4 = f 4 6 := by
    rw [comp]
    have h := act_application F m 4 2 3
    rwa [a43,a23] at h
  have top : f (5 ⋆ (1 ⋆ 5)) (f 1 4) = f 5 10 := by
    have g := act_application F m 5 (1 ⋆ 5) 3
    rwa [vk,firstFifth hm] at g
  have g := act_strict_below_cap F m _ _ _ (paylow hm k).1 (top.trans_lt (e.trans live))
  rw [top,(F m).mul_distrib 5 1 5,mul_next_small F m 5 (by omega) (by decide),
      act_application,hit] at g
  have d := (sixThroughThree (F:=F) hm).2
  have low := d.symm.trans_le (act_mono F m 4 (by decide : 5 ≤ 6))
  have r := (act_mono F m 6 low).trans_lt g
  have c := r.trans (e.trans live)
  exact ⟨act_strict_below_cap F m 6 _ _ (act_strict_below_cap F m 3 7 8 (by decide)
    ((le_act F m 6 _ (act_le ..)).trans_lt c)) c,r,e⟩

theorem r7gate (hm : 17 ≤ m) (live : f 6 (f 3 7) < m) :
    PeriodAtLeast32 (F m) ∧ f 1 4 < pivot F m ∧ pivot F m < f 6 (f 1 8) ∧
    f 6 (f 1 8) < m := by
  have z := (sixThroughThree (F:=F) hm).1
  have c : f 6 (f 1 8) < m := (act_mono F m 6
    (z.symm.trans_le (act_mono F m 3 (by decide : 6 ≤ 7)))).trans_lt live
  have k := (act_mono F m 1 (by decide : 4 ≤ 8)).trans_lt
    ((le_act F m 6 _ (act_le ..)).trans_lt c)
  have p : pivot F m < f 6 (f 1 8) := triple_pay hm (paylow hm k).2 c
  refine ⟨(periodAtLeast32_iff F m).mpr ?_,(smaller (by omega)).resolve_right
    (p.trans c).ne,p,c⟩
  intro hz
  change σ (1 ⋆ 16) < m at k
  rw [hz,signature_zero] at k
  exact k.false

theorem shortRise (hm : 17 ≤ m) (k : f 1 4 < m) :
    let D := 7 ⋆ 15
    let L := D ⋆ 1
    f L 0 = 1 ∧ f L 1 = 2 ∧ f 6 2 < f L 2 ∧ f L (f 9 3) < f 6 3 := by
  intro D L
  have a70 : f 7 0 = 3 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a71 : f 7 1 = 4 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a10 : f 1 0 = 1 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a11 : f 1 1 = 2 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a12 : f 1 2 = 4 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a13 : f 1 3 = 8 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a83 : f 8 3 = 4 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a150 : f 15 0 = 4 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a151 : f 15 1 = 5 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a152 : f 15 2 = 6 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a61 : f 6 1 = 3 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a51 : f 5 1 = 3 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a : f 7 (f 7 2) < f 6 3 := (paylow hm k).2
  have p : f 7 3 = f 6 2 := by simpa only [a61,a11] using next_small F m 6 1 (by omega) (by decide)
  have u : f 6 3 = f 5 2 := by simpa only [a51,a11] using next_small F m 5 1 (by omega) (by decide)
  have v : f 5 3 = f 1 4 := (commonK hm).2.2
  have cap : f 6 3 < m := u.trans_lt
    ((act_mono F m 5 (by decide : 2 ≤ 3)).trans_lt (v.trans_lt k))
  have h := ge17 (F:=F) hm
  have yy : f 8 (f 7 2) = f 7 4 := by
    simpa only [a12] using next_small F m 7 2 (by omega) (by decide)
  have y : f 9 4 = f 8 8 := by simpa only [a13,a83] using next_small F m 8 3 (by omega) (by decide)
  have tr (i : Nat) : f D (f 7 i) = f 7 (f 15 i) := act_application ..
  have c3 := tr 0
  have c4 := tr 1
  have ca := tr 2
  rw [a70,a150] at c3
  rw [a71,a151] at c4
  rw [a152] at ca
  have below : f 9 3 ≤ f D 3 := by
    rw [c3,← yy]
    exact (act_mono F m 9 (by decide : 3 ≤ 4)).trans
      (y.trans_le (act_mono F m 8 (by omega : 8 ≤ f 7 2)))
  have six : f 7 6 < f 6 3 :=
    (act_mono F m 7 (by omega : 6 ≤ f 7 2)).trans_lt a
  have grow : f 6 2 < f D 4 := by
    rw [← p,c4]
    exact act_strict_below_cap F m 7 _ _ (by decide)
      ((act_mono F m 7 (by decide : 5 ≤ 6)).trans_lt (six.trans cap))
  have sig : σ D = 3 := by
    unfold D
    rw [signature_mul,signature_from_nine m 15 0 (by omega) (by decide) (by decide),a70]
  have low (i : Nat) (hi : i < 3) := fixes_below_signature F m D i (by omega)
  have move (i : Nat) : f L (f D i) = f D (f 1 i) := act_application ..
  have bound := (act_mono F m L below).trans_eq (move 3)
  rw [a13] at bound
  refine ⟨?_,?_,?_,bound.trans_lt ((act_mono F m D (by omega : 8 ≤ f 7 2)).trans_lt
    (ca.trans_lt six))⟩
  · simpa only [low 0 (by decide),a10,low 1 (by decide)] using move 0
  · simpa only [low 1 (by decide),a11,low 2 (by decide)] using move 1
  · have t := move 2
    rw [low 2 (by decide),a12] at t
    rwa [t]

theorem relayR7 (hm : 17 ≤ m) (live : f 6 (f 3 7) < m) :
    ∃ R, f R 0 = 1 ∧ f R 1 = 2 ∧ pivot F m < f R 2 ∧ f R (f 9 3) < m := by
  obtain ⟨hit,_,lt,_⟩ := r7gate hm live
  obtain ⟨a,b,c,d⟩ := shortRise hm (threshold_unsaturated F m hit)
  let L := (7 ⋆ 15) ⋆ 1
  let D := (6 ⊚ 3) ⋆ 63
  have dh (x : Nat) : f D (f 6 (f 3 x)) = f 6 (f 3 (f 63 x)) := by
    simpa only [D,act_composition] using act_application F m (6 ⊚ 3) 63 x
  have a630 : f 63 0 = 6 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a631 : f 63 1 = 7 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a30 : f 3 0 = 2 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a31 : f 3 1 = 3 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a61 : f 6 1 = 3 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have k : 2 < f 6 2 := by
    have := act_mono F m 6 (by decide : 1 ≤ 2);omega
  have g := dh 0
  have h := dh 1
  rw [a30,a630,(sixThroughThree hm).1] at g
  rw [a31,a631] at h
  have s : σ D = f 6 2 := by
    unfold D
    rw [signature_mul,signature_from_nine m 63 0 (by omega) (by decide) (by decide),act_composition,a30]
  refine ⟨D ⊚ L,?_,?_,?_,?_⟩
  · unfold L
    rw [act_composition,a,fixes_below_signature F m D 1 (by omega)]
  · unfold L
    rw [act_composition,b,fixes_below_signature F m D 2 (by omega)]
  · unfold L
    rw [act_composition]
    exact lt.trans_le (g.symm.trans_le (act_mono F m D c.le))
  · unfold L
    rw [act_composition]
    exact (act_mono F m D d.le).trans_lt (h.trans_lt live)

#print axioms relayR7

end Q5Bounds.Q5.Lower.Third
