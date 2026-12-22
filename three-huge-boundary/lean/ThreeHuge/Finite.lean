import ThreeHuge.Canonical

/-! A direct tail argument for the length of a terminating left-power orbit.
There is no embedding or large-cardinal assumption in this file. -/
namespace ThreeHuge
open LaverLowerBounds LaverLowerBounds.FiniteTable

universe u
structure Falling (X : Type u) where
  e : X
  mul : X → X → X
  unit : ∀ x, mul e x = x
  zero : ∀ x, mul x e = e
  ld : ∀ x y z, mul x (mul y z) = mul (mul x y) (mul x z)
  wf : WellFounded (fun y x => x ≠ e ∧ ∃ z, y = mul x z)

namespace Falling
variable {X : Type u} (S : Falling X) (g : X)

def orbit : Nat → X
  | 0 => S.e
  | n + 1 => S.mul (orbit n) g

@[simp] theorem orbit_zero : S.orbit g 0 = S.e := rfl
@[simp] theorem orbit_one : S.orbit g 1 = g := S.unit g

theorem returns : ∃ l, 0 < l ∧ S.orbit g l = S.e ∧
    ∀ k, 0 < k → k < l → S.orbit g k ≠ S.e := by
  have reach : ∀ x : X, ∀ n, 0 < n → S.orbit g n = x →
      ∃ l, 0 < l ∧ S.orbit g l = S.e := by
    intro x
    induction x using S.wf.induction with
    | h x ih =>
      intro n hn he
      by_cases hx : x = S.e
      · exact ⟨n, hn, he.trans hx⟩
      · exact ih (S.mul x g) ⟨hx, g, rfl⟩ (n+1) (by omega) (by rw [orbit, he])
  obtain ⟨l, hl, he⟩ := reach g 1 (by decide) (S.orbit_one g)
  induction l using Nat.strongRecOn with
  | ind l ih =>
    by_cases ht : ∃ k, 0 < k ∧ k < l ∧ S.orbit g k = S.e
    · obtain ⟨k, hk, kl, hz⟩ := ht
      exact ih k kl hk hz
    · exact ⟨l, hl, he, fun k hk kl hz => ht ⟨k, hk, kl, hz⟩⟩

private def shift (r i : Nat) : X := if i = 0 then S.e else S.orbit g (r+i)

private theorem shift_in {r n : Nat} (h : S.orbit g (r+n) = S.e)
    {i : Nat} (hi : i < n) : S.shift g r ((i+1)%n) = S.orbit g (r+(i+1)) := by
  by_cases hs : i+1 = n
  · rw [hs, Nat.mod_self, h]; rfl
  rw [Nat.mod_eq_of_lt (by omega : i+1 < n), shift, if_neg (by omega)]

private theorem proper_period {N i p : Nat} (T : FiniteTable N) (hi : 0 < i)
    (hN : i < N) (hp : T.FirstZero i p) : p < N := by
  have below : ∀ b : Nat, 0 < b → b < p → b < T.mul i b := by
    intro b
    induction b with
    | zero => omega
    | succ b ih =>
      intro pos lt
      by_cases h : b = 0
      · have rise := (T.row_grows i (b+1) hN).resolve_left (hp.2.2 _ pos lt)
        omega
      exact Nat.lt_of_le_of_lt (ih (by omega) (by omega))
        (T.firstZero_strict hp (by omega) (Nat.lt_succ_self b) lt)
  rcases Nat.lt_or_ge p N with h|h
  · exact h
  have := below (N-1) (by omega) (by omega)
  have := T.mul_lt i (N-1)
  omega

private theorem multiple_row {m r : Nat} (dr : 2^m ∣ r)
    {i : Nat} (ip : 0 < i) (ib : i < 2^(m+1)) (b : Nat) :
    (tables (m+1)).mul i (r+b) = (tables (m+1)).mul i b := by
  obtain ⟨p, hp⟩ := (tables (m+1)).exists_firstZero i
  obtain ⟨k, hk, eq⟩ := period_is_power_two tables _ _ _ hp
  have hk' : k ≤ m := by
    by_cases heq : k = m+1
    · have h := proper_period (tables (m+1)) ip ib hp
      rw [eq, heq] at h
      omega
    omega
  have d : p ∣ r := by rw [eq]; exact Nat.dvd_trans (Nat.pow_dvd_pow 2 hk') dr
  obtain ⟨q, rfl⟩ := d
  exact (tables (m+1)).periodic_multiple hp.2.1 q b

/-- All nonzero rows of a terminal block of size 2H are determined if H divides
the shift. The right argument is unrestricted. -/
private theorem tail {m r : Nat} (hr : 2^m ∣ r)
    (h : S.orbit g (r + 2^(m+1)) = S.e)
    (i : Nat) (ip : 0 < i) (ib : i < 2^(m+1)) (b : Nat) :
    S.mul (S.orbit g (r+i)) (S.orbit g b) =
      S.shift g r ((tables (m+1)).mul i b) := by
  let T := tables (m+1)
  let n := 2^(m+1)
  suffices aux : ∀ k i, n-i = k → 0 < i → i < n → ∀ b,
      S.mul (S.orbit g (r+i)) (S.orbit g b) = S.shift g r (T.mul i b) from
    aux (n-i) i rfl ip ib b
  intro k
  induction k using Nat.strongRecOn with
  | ind k lower =>
    intro j jk jp jb z
    induction z with
    | zero => rw [orbit_zero, S.zero, T.mul_zero]; rfl
    | succ z iz =>
      rw [orbit, S.ld, iz, T.row_recurrence, ← orbit]
      have inc : (r+j).succ = r+(j+1) := by omega
      rw [inc]
      rcases T.row_grows j z jb with hv | hv
      · rw [hv, T.zero_mul, S.shift_in g h jb]
        exact S.unit _
      · have vb := T.mul_lt j z
        have vp : 0 < T.mul j z := by omega
        have less : n-T.mul j z < k := by change T.mul j z < n at vb; omega
        rw [show S.shift g r (T.mul j z) = S.orbit g (r+T.mul j z) from
                if_neg (by omega),
            lower (n-T.mul j z) less (T.mul j z) rfl vp vb (r+(j+1))]
        exact congrArg (S.shift g r) (multiple_row hr vp vb (j+1))

private theorem row_before {m r : Nat} (hr : 2^m ∣ r)
    (h : S.orbit g (r + 2^(m+1)) = S.e) (b : Nat) :
    S.mul (S.orbit g r) (S.orbit g b) = S.shift g r (b % 2^(m+1)) := by
  let T := tables (m+1)
  have sz := T.positive
  induction b with
  | zero => rw [orbit_zero, S.zero, Nat.zero_mod]; rfl
  | succ b ih =>
    rw [orbit, S.ld, ih, ← orbit]
    let i := b % 2^(m+1)
    have ib : i < 2^(m+1) := Nat.mod_lt _ sz
    have hm : (b+1)%2^(m+1) = (i+1)%2^(m+1) := (Nat.mod_add_mod _ _ _).symm
    rw [hm]
    by_cases iz : i = 0
    · change S.mul (S.shift g r i) _ = _
      rw [S.shift_in g h ib, iz]
      exact S.unit _
    have ip : 0 < i := Nat.pos_of_ne_zero iz
    change S.mul (S.shift g r i) (S.orbit g (r+1)) = _
    rw [shift, if_neg iz, S.tail g hr h i ip ib (r+1), multiple_row hr ip ib, T.mul_one]

theorem length_pow {l : Nat} (hl : 0 < l) (he : S.orbit g l = S.e)
    (first : ∀ k, 0 < k → k < l → S.orbit g k ≠ S.e) :
    ∃ m, l = 2^m := by
  have step : ∀ (m : Nat), 2^m ∣ l → 2^m ≠ l → 2^(m+1) ∣ l := by
    intro m hd hn
    have sz : 2^(m+1) ≤ l := by
      obtain ⟨t, ht⟩ := hd
      have ht2 : 2 ≤ t := by
        cases t with
        | zero => simp at ht; omega
        | succ k => cases k with
          | zero => simp at ht; omega
          | succ => omega
      rw [Nat.pow_succ,ht]
      exact Nat.mul_le_mul_left _ ht2
    let r := l-2^(m+1)
    have eq : r + 2^(m+1) = l := Nat.sub_add_cancel sz
    have dr : 2^m ∣ r := Nat.dvd_sub hd (Nat.pow_dvd_pow _ (by omega))
    have hr := S.row_before g dr (by rw [eq]; exact he) l
    rw [he, S.zero] at hr
    apply Nat.dvd_of_mod_eq_zero
    by_cases hm : l % 2^(m+1) = 0
    · exact hm
    have := Nat.mod_lt l (tables (m+1)).positive
    rw [shift, if_neg hm] at hr
    exact False.elim (first _ (by omega) (by omega) hr.symm)
  apply Classical.byContradiction
  intro h
  have alld : ∀ m, 2^m ∣ l := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => exact step m ih (fun e => h ⟨m,e.symm⟩)
  exact Nat.not_lt_of_le (Nat.le_of_dvd hl (alld l)) (Nat.lt_two_pow_self)

/-- One row suffices for the right nested words. -/
theorem first_row (hg : g ≠ S.e) : ∃ m, ∀ b,
    S.mul g (S.orbit g b) = S.orbit g ((tables m).mul 1 b) := by
  obtain ⟨l,lp,le,lmin⟩ := S.returns g
  obtain ⟨m, rfl⟩ := S.length_pow g lp le lmin
  cases m with
  | zero => exact (hg ((S.orbit_one g).symm.trans le)).elim
  | succ m =>
    have h : S.orbit g (0+2^(m+1)) = S.e := by rwa [Nat.zero_add]
    refine ⟨m+1, fun b => ?_⟩
    have e := S.tail g (Nat.dvd_zero _) h 1 (by decide)
      (by have := Nat.two_pow_pos m; rw [Nat.pow_succ]; omega) b
    rw [Nat.zero_add, S.orbit_one] at e
    rw [e,shift,Nat.zero_add]
    split
    · next h => rw [h,orbit_zero]
    · rfl

end Falling

def rightWord (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => (tables n).mul 1 (rightWord n k)

private theorem base_word : rightWord 4 3 = 0 := by
  let T := tables 4
  change T.mul 1 (T.mul 1 (T.mul 1 1)) = 0
  have v1_1 : T.mul 1 1 = 2 := T.mul_one 1
  have v2_1 : T.mul 2 1 = 3 := T.mul_one 2
  have v3_1 : T.mul 3 1 = 4 := T.mul_one 3
  have v4_1 : T.mul 4 1 = 5 := T.mul_one 4
  have v5_1 : T.mul 5 1 = 6 := T.mul_one 5
  have v6_1 : T.mul 6 1 = 7 := T.mul_one 6
  have v7_1 : T.mul 7 1 = 8 := T.mul_one 7
  have v8_1 : T.mul 8 1 = 9 := T.mul_one 8
  have v9_1 : T.mul 9 1 = 10 := T.mul_one 9
  have v10_1 : T.mul 10 1 = 11 := T.mul_one 10
  have v11_1 : T.mul 11 1 = 12 := T.mul_one 11
  have v12_1 : T.mul 12 1 = 13 := T.mul_one 12
  have v13_1 : T.mul 13 1 = 14 := T.mul_one 13
  have v14_1 : T.mul 14 1 = 15 := T.mul_one 14
  have v15_1 : T.mul 15 1 = 0 := T.mul_one 15
  have v15_0 : T.mul 15 0 = 0 := T.mul_zero 15
  have v15_15 : T.mul 15 15 = 0 := (T.reduce_period v15_1 15).trans v15_0
  have v14_2 : T.mul 14 2 = 0 := by rw [T.row_recurrence 14 1, v14_1, v15_15]
  have v14_0 : T.mul 14 0 = 0 := T.mul_zero 14
  have v14_14 : T.mul 14 14 = 0 := (T.reduce_period v14_2 14).trans v14_0
  have v13_2 : T.mul 13 2 = 0 := by rw [T.row_recurrence 13 1, v13_1, v14_14]
  have v13_13 : T.mul 13 13 = 14 := (T.reduce_period v13_2 13).trans v13_1
  have v12_2 : T.mul 12 2 = 14 := by rw [T.row_recurrence 12 1, v12_1, v13_13]
  have v14_13 : T.mul 14 13 = 15 := (T.reduce_period v14_2 13).trans v14_1
  have v12_3 : T.mul 12 3 = 15 := by rw [T.row_recurrence 12 2, v12_2, v14_13]
  have v15_13 : T.mul 15 13 = 0 := (T.reduce_period v15_1 13).trans v15_0
  have v12_4 : T.mul 12 4 = 0 := by rw [T.row_recurrence 12 3, v12_3, v15_13]
  have v12_0 : T.mul 12 0 = 0 := T.mul_zero 12
  have v12_12 : T.mul 12 12 = 0 := (T.reduce_period v12_4 12).trans v12_0
  have v11_2 : T.mul 11 2 = 0 := by rw [T.row_recurrence 11 1, v11_1, v12_12]
  have v11_11 : T.mul 11 11 = 12 := (T.reduce_period v11_2 11).trans v11_1
  have v10_2 : T.mul 10 2 = 12 := by rw [T.row_recurrence 10 1, v10_1, v11_11]
  have v12_11 : T.mul 12 11 = 15 := (T.reduce_period v12_4 11).trans v12_3
  have v10_3 : T.mul 10 3 = 15 := by rw [T.row_recurrence 10 2, v10_2, v12_11]
  have v15_11 : T.mul 15 11 = 0 := (T.reduce_period v15_1 11).trans v15_0
  have v10_4 : T.mul 10 4 = 0 := by rw [T.row_recurrence 10 3, v10_3, v15_11]
  have v10_10 : T.mul 10 10 = 12 := (T.reduce_period v10_4 10).trans v10_2
  have v9_2 : T.mul 9 2 = 12 := by rw [T.row_recurrence 9 1, v9_1, v10_10]
  have v12_10 : T.mul 12 10 = 14 := (T.reduce_period v12_4 10).trans v12_2
  have v9_3 : T.mul 9 3 = 14 := by rw [T.row_recurrence 9 2, v9_2, v12_10]
  have v14_10 : T.mul 14 10 = 0 := (T.reduce_period v14_2 10).trans v14_0
  have v9_4 : T.mul 9 4 = 0 := by rw [T.row_recurrence 9 3, v9_3, v14_10]
  have v9_9 : T.mul 9 9 = 10 := (T.reduce_period v9_4 9).trans v9_1
  have v8_2 : T.mul 8 2 = 10 := by rw [T.row_recurrence 8 1, v8_1, v9_9]
  have v10_9 : T.mul 10 9 = 11 := (T.reduce_period v10_4 9).trans v10_1
  have v8_3 : T.mul 8 3 = 11 := by rw [T.row_recurrence 8 2, v8_2, v10_9]
  have v11_9 : T.mul 11 9 = 12 := (T.reduce_period v11_2 9).trans v11_1
  have v8_4 : T.mul 8 4 = 12 := by rw [T.row_recurrence 8 3, v8_3, v11_9]
  have v12_9 : T.mul 12 9 = 13 := (T.reduce_period v12_4 9).trans v12_1
  have v8_5 : T.mul 8 5 = 13 := by rw [T.row_recurrence 8 4, v8_4, v12_9]
  have v13_9 : T.mul 13 9 = 14 := (T.reduce_period v13_2 9).trans v13_1
  have v8_6 : T.mul 8 6 = 14 := by rw [T.row_recurrence 8 5, v8_5, v13_9]
  have v14_9 : T.mul 14 9 = 15 := (T.reduce_period v14_2 9).trans v14_1
  have v8_7 : T.mul 8 7 = 15 := by rw [T.row_recurrence 8 6, v8_6, v14_9]
  have v15_9 : T.mul 15 9 = 0 := (T.reduce_period v15_1 9).trans v15_0
  have v8_8 : T.mul 8 8 = 0 := by rw [T.row_recurrence 8 7, v8_7, v15_9]
  have v7_2 : T.mul 7 2 = 0 := by rw [T.row_recurrence 7 1, v7_1, v8_8]
  have v7_7 : T.mul 7 7 = 8 := (T.reduce_period v7_2 7).trans v7_1
  have v6_2 : T.mul 6 2 = 8 := by rw [T.row_recurrence 6 1, v6_1, v7_7]
  have v6_3 : T.mul 6 3 = 15 := by rw [T.row_recurrence 6 2, v6_2, v8_7]
  have v15_7 : T.mul 15 7 = 0 := (T.reduce_period v15_1 7).trans v15_0
  have v6_4 : T.mul 6 4 = 0 := by rw [T.row_recurrence 6 3, v6_3, v15_7]
  have v6_6 : T.mul 6 6 = 8 := (T.reduce_period v6_4 6).trans v6_2
  have v5_2 : T.mul 5 2 = 8 := by rw [T.row_recurrence 5 1, v5_1, v6_6]
  have v5_3 : T.mul 5 3 = 14 := by rw [T.row_recurrence 5 2, v5_2, v8_6]
  have v14_6 : T.mul 14 6 = 0 := (T.reduce_period v14_2 6).trans v14_0
  have v5_4 : T.mul 5 4 = 0 := by rw [T.row_recurrence 5 3, v5_3, v14_6]
  have v5_5 : T.mul 5 5 = 6 := (T.reduce_period v5_4 5).trans v5_1
  have v4_2 : T.mul 4 2 = 6 := by rw [T.row_recurrence 4 1, v4_1, v5_5]
  have v6_5 : T.mul 6 5 = 7 := (T.reduce_period v6_4 5).trans v6_1
  have v4_3 : T.mul 4 3 = 7 := by rw [T.row_recurrence 4 2, v4_2, v6_5]
  have v7_5 : T.mul 7 5 = 8 := (T.reduce_period v7_2 5).trans v7_1
  have v4_4 : T.mul 4 4 = 8 := by rw [T.row_recurrence 4 3, v4_3, v7_5]
  have v3_2 : T.mul 3 2 = 8 := by rw [T.row_recurrence 3 1, v3_1, v4_4]
  have v3_3 : T.mul 3 3 = 12 := by rw [T.row_recurrence 3 2, v3_2, v8_4]
  have v2_2 : T.mul 2 2 = 12 := by rw [T.row_recurrence 2 1, v2_1, v3_3]
  have v1_2 : T.mul 1 2 = 12 := by rw [T.row_recurrence 1 1, v1_1, v2_2]
  have v1_3 : T.mul 1 3 = 14 := by rw [T.row_recurrence 1 2, v1_2, v12_2]
  have v1_4 : T.mul 1 4 = 0 := by rw [T.row_recurrence 1 3, v1_3, v14_2]
  have v1_0 : T.mul 1 0 = 0 := T.mul_zero 1
  have v1_12 : T.mul 1 12 = 0 := (T.reduce_period v1_4 12).trans v1_0
  rw [v1_1, v1_2, v1_12]



theorem word_mod {a b : Nat} (h : a ≤ b) (k : Nat) :
    rightWord b k % (2^a) = rightWord a k % (2^a) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rightWord, rightWord, (tables b).projection (tables a) (Nat.pow_dvd_pow 2 h),
        Nat.mod_eq_of_lt ((tables a).mul_lt _ _)]
    rw [← (tables a).mul_mod_right 1 (rightWord b k), ih, (tables a).mul_mod_right]

theorem word_nonzero {n : Nat} (h : rightWord n 4 ≠ 0) : (tables n).mul 1 16 ≠ 0 := by
  have h3 : rightWord n 3 % 16 = 0 := by
    rcases Nat.le_total 4 n with e|e
    · change rightWord n 3 % (2^4) = 0
      rw [word_mod e, base_word, Nat.zero_mod]
    · have h' := (word_mod e 3).symm
      rw [base_word, Nat.zero_mod,
        Nat.mod_eq_of_lt (show rightWord n 3 < 2^n from (tables n).mul_lt _ _)] at h'
      rw [h',Nat.zero_mod]
  intro hz
  apply h
  rw [rightWord, (tables n).reduce_period hz, h3, (tables n).mul_zero]

theorem exact32 {n : Nat} (h : (tables n).mul 1 16 ≠ 0) :
    ∃ s, s ≤ n ∧ (tables s).FirstZero 1 32 := by
  have aux : ∀ m p, (tables m).FirstZero 1 p → 32 ≤ p →
      ∃ s, s ≤ m ∧ (tables s).FirstZero 1 32 := by
    intro m
    induction m with
    | zero =>
      intro p hp le
      obtain ⟨k,hk,rfl⟩ := period_is_power_two tables _ _ _ hp
      rw [show k = 0 by omega] at le
      contradiction
    | succ m ih =>
      intro p hp ple
      obtain ⟨q,hq⟩ := (tables m).exists_firstZero 1
      by_cases he : 32 ≤ q
      · obtain ⟨s,sm,hz⟩ := ih q hq he
        exact ⟨s, by omega, hz⟩
      obtain ⟨k,_,rfl⟩ := period_is_power_two tables _ _ _ hq
      have k4 : k ≤ 4 := by
        by_cases h5 : 5 ≤ k
        · have := Nat.pow_le_pow_right (by decide : 0 < 2) h5
          omega
        omega
      have := Nat.pow_le_pow_right (by decide : 0 < 2) k4
      have := period_stays_or_doubles (tables (m+1)) (tables m) hp hq
      exact ⟨m+1, Nat.le_refl _, (show p = 32 by omega) ▸ hp⟩
  obtain ⟨p,hp⟩ := (tables n).exists_firstZero 1
  apply aux n p hp
  obtain ⟨k,_,rfl⟩ := period_is_power_two tables _ _ _ hp
  by_cases sm : k ≤ 4
  · exact (h (((tables n).firstZero_iff_mod hp 16).mpr
        (Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 sm)))).elim
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ k)

def Falling.word {X : Type u} (S : Falling X) (g : X) : Nat → X
  | 0 => g
  | k+1 => S.mul g (word S g k)

theorem Falling.transfer {X : Type u} (S : Falling X) (g : X) (hg : g ≠ S.e) :
    ∃ n, ∀ k, S.word g k = S.orbit g (rightWord n k) := by
  obtain ⟨n,h⟩ := S.first_row g hg
  refine ⟨n,fun k => ?_⟩
  induction k with
  | zero => exact (S.orbit_one g).symm
  | succ k ih => rw [word,ih,h,rightWord]

theorem Falling.period32 {X : Type u} (S : Falling X) (g : X) (hg : g ≠ S.e)
    (h : S.word g 4 ≠ S.e) : ∃ s, (tables s).FirstZero 1 32 := by
  obtain ⟨n,ht⟩ := S.transfer g hg
  have h4 : rightWord n 4 ≠ 0 := fun hz => h (by rw [ht,hz,S.orbit_zero])
  obtain ⟨s,_,hs⟩ := exact32 (word_nonzero h4)
  exact ⟨s,hs⟩

end ThreeHuge
