import RowSixteen
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace Q5Bounds.FiniteTable.JWindow
open LowProducts A17
variable {F : BinaryFamily} {m a b i k : Nat}
local notation "f" => act F m
local notation "j" => act F m 1
set_option quotPrecheck false
local infixl:70 " ⋆ " => (F m).mul

local notation "T" => ((1 : Nat) ⋆ 2)
local notation "K" => (j 4)
local notation "μ" => (f 7 2)

theorem step3 (hm : 17 ≤ m) : (3 ⋆ 3) = T := by
  have b : 1 ⋆ 1 = 2 := mul_next_small F m 1 (by omega) (by decide)
  have r : 2 ⋆ 1 = 3 := mul_next_small F m 2 (by omega) (by decide)
  have e : T = 2 ⋆ 2 := by
    calc
      _ = 1 ⋆ (1 ⋆ 1) := by rw [b]
      _ = 2 ⋆ 2 := by rw [(F m).mul_distrib,b]
  calc
    _ = 2 ⋆ (1 ⋆ 1) := by rw [(F m).mul_distrib,r]
    _ = T := by rw [b,e]

theorem low14 (hm : 17 ≤ m) :
    congruent m 16 (1 ⋆ 3) 14 ∧ f 14 4 = 16 := by
  refine ⟨?_,aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)⟩
  unfold congruent
  have e : (F 17).mul 1 3 = 65550 :=
    (A17.correct _ A17.verified 1 (by decide) (by decide) 3).trans (by decide +kernel)
  rw [Nat.min_eq_left (by omega : 16 ≤ m)]
  apply residue_agree_lower (r:=17) (b:=65550) _ (by decide : 16 ≤ 17)
  rw [(F m).projection (F 17) (Nat.pow_dvd_pow 2 hm),e]

theorem commonK (hm : 17 ≤ m) :
    f 3 4 = K ∧ f 4 4 = K ∧ f 5 3 = K := by
  have d : j 2 = 4 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have b : f 2 2 = 4 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have r : f 3 2 = 4 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have u : f 4 2 = 3 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have p2 : f 2 4 = K := by simpa only [d] using next_small F m 1 2 (by omega) (by decide)
  have p3 : f 3 4 = K := by simpa only [b,d,p2] using next_small F m 2 2 (by omega) (by decide)
  have p4 : f 4 4 = K := by simpa only [r,d,p3] using next_small F m 3 2 (by omega) (by decide)
  have p5 : f 5 3 = K := by simpa only [u,d,p4] using next_small F m 4 2 (by omega) (by decide)
  exact ⟨p3,p4,p5⟩

/-- Use a different lift of the right factor 1*3 to make the upper
    comparator exactly 16 while preserving all its strict predecessors. -/
theorem transport14 {i : Nat} (hm : 17 ≤ m) (hi : i < 12) :
    congruent m (f i 16) (i ⋆ 14) ((i+1) ⋆ (i ⋆ 3)) := by
  have e := congruent_transport F m (congruent_symm (low14 (F:=F) hm).1) i
  rwa [(F m).mul_distrib,mul_next_small F m i (by omega) hi] at e

theorem descent4 (hm : 17 ≤ m) (live : f 3 16 < m) : f 4 16 < f 3 16 := by
  obtain ⟨x,t,_⟩ := gapSmall (F:=F) hm
  obtain ⟨r,u,v⟩ := commonK (F:=F) hm
  have k : K < f 3 16 := r.symm.trans_lt
    (act_strict_below_cap F m 3 4 16 (by decide) live)
  have l : 3 < K := by have := le_act F m 1 4 (by omega);omega
  have d : f 4 2 = 3 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have c := transport14 (F:=F) (i:=3) hm (by decide)
  rw [step3 hm] at c
  have p : f (4 ⋆ T) 3 = K := by
    have h := act_application F m 4 T 2
    rwa [d,t,u] at h
  have a : f (3 ⋆ 14) 3 = K :=
    (congruent_read F m (congruent_symm c) (p.trans_lt k)).symm.trans p
  have b : f (3 ⋆ 14) K = f 3 16 := by
    have h := act_application F m 3 14 4
    rwa [r,(low14 hm).2] at h
  have top : f ((3 ⋆ 14) ⋆ 5) K = f 3 16 := by
    have h := act_application F m (3 ⋆ 14) 5 3
    rwa [a,v,b] at h
  have bound := (act_strict_below_cap F m ((3 ⋆ 14) ⋆ 5) 3 K l (top.trans_lt live)).trans_eq top
  have h := act_application F m 4 (T ⋆ 1) 2
  rw [x,d,(F m).mul_distrib 4 T 1,mul_next_small F m 4 (by omega) (by decide)] at h
  have q := congruent_read F m (congruent_mul F m c (congruent_refl m _ 5)) bound
  exact (q.trans h).symm.trans_lt bound

theorem seventhThresh (hm : 17 ≤ m) :
    μ ≤ f (4 ⋆ 3) 2 := by
  have p1 : j 1 = 2 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have r : f 6 1 = 3 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have d : f 5 1 = 3 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have p : f 7 3 = f 6 2 := by simpa only [r,p1] using next_small F m 6 1 (by omega) (by decide)
  have q : f 6 3 = f 5 2 := by simpa only [d,p1] using next_small F m 5 1 (by omega) (by decide)
  have u : μ ≤ f 6 2 := (act_mono F m 7 (by decide : 2 ≤ 3)).trans_eq p
  have v : μ ≤ f 5 2 := u.trans ((act_mono F m 6 (by decide : 2 ≤ 3)).trans_eq q)
  have s : signature m 4 = 2 := signature_from_nine m 4 2 (by omega) (by decide) (by decide)
  have b : congruent m μ 6 (4 ⋆ 2) := by
    have he := flatten_step F m (r := μ) (a := 4) (word := 5) (tail := 1) (c := 1)
      (by rw [mul_next_small F m 4 (by omega) (by decide)]; rfl) (by rwa [s])
    simpa only [mul_next_small F m 5 (by omega) (by decide),mul_next_small F m 1 (by omega) (by decide)] using he
  have a : congruent m μ 7 (4 ⋆ 3) := by
    have he := flatten_step F m (c := 1) b (by rwa [s])
    simpa only [mul_next_small F m 6 (by omega) (by decide),mul_next_small F m 2 (by omega) (by decide)] using he
  exact congruent_action_ge F m a le_rfl

theorem descent5 (hm : 17 ≤ m) (live : f 4 16 < m) : f 5 μ < f 4 16 := by
  obtain ⟨_,u,v⟩ := commonK (F:=F) hm
  have k : K < f 4 16 := u.symm.trans_lt (act_strict_below_cap F m 4 4 16 (by decide) live)
  have d : f 5 2 < K :=
    (act_strict_below_cap F m 5 2 3 (by decide) (v.trans_lt (k.trans live))).trans_eq v
  have t : f (4 ⋆ 14) K = f 4 16 := by
    have h := act_application F m 4 14 4
    rwa [u,(low14 hm).2] at h
  have cut := (act_strict_below_cap F m (4 ⋆ 14) _ _ d (t.trans_lt live)).trans_eq t
  have h := congruent_read F m (transport14 (F:=F) (i:=4) hm (by decide)) cut
  rw [act_application] at h
  exact (act_mono F m 5 (seventhThresh hm)).trans_lt (h.symm.trans_lt cut)

#print axioms descent4
#print axioms descent5

end Q5Bounds.FiniteTable.JWindow
