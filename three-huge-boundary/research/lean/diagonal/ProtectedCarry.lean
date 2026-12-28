import SegmentProtection
/-! General inner and outer widths, with the offset aligned to both. -/
set_option autoImplicit false
namespace Gamma11
open LaverLowerBounds LaverLowerBounds.FiniteTable

theorem lift_flat {t M g A : Nat} (gate : Protected t M g A) (cap : M ≤ t)
    (aligned : 2^M ∣ A) (fit : g+1 < 2^M)
    (finish : (tables t).mul A (g+1)=A+(g+1)) :
    (tables (t+1)).mul A (g+1)=A+(g+1) := by
  have sum := (tables t).mul_lt A (g+1)
  rw [finish] at sum
  have start : A ≤ (tables t).mul A 1 := by
    rw [(tables t).mul_one, Nat.mod_eq_of_lt (by omega)]; omega
  have stop : (tables t).mul A (g+1) < A + 2^M := by rw [finish]; omega
  have low (i : Nat) (hi : i≤g+1) : (tables M).mul A i=i := by
    rw [← (tables M).mul_mod_left A,Nat.mod_eq_zero_of_dvd aligned,
      (tables M).zero_mul, Nat.mod_eq_of_lt (by omega)]
  have nz (i : Nat) (lo : 1≤i) (hi : i≤g+1) : (tables M).mul A i ≠ 0 := by
    rw [low i hi]; omega
  refine protect_even gate cap aligned fit sum ?_ _ (by omega) (Nat.le_refl _)
  intro i lo hi
  rw [prefix_in_aligned_interval tables cap aligned start stop nz lo hi,low i hi]

theorem carry_corner {t M N w A D g : Nat} (np : 0<N) (two : 2 ≤ w)
    (wge : M ≤ w) (st : N*w ≤ t) (width : IsDyadic w)
    (aligned : 2^(N*w) ∣ D) (big : 2^(M*w) ∣ D)
    (ab : A < 2^t) (beginRow : A = D+(2^w-2)) (ep : g+1 < 2^N)
    (stopVal : (tables t).mul A (g+1) = D+repeatBits w N (g+1))
    (stretch : StretchHomAt w N) (i : Nat) (ipos : 1 ≤ i) (ibound : i ≤ g) :
    ∃ c : SliceCorners t M A i, c.p+c.w ≤ t ∧ c.w=w := by
  let s := N*w
  let e := g+1
  have pw : 0 < w := by omega
  change 2^s∣D at aligned
  change e<2^N at ep
  change s≤t at st
  change (tables t).mul A e = D+repeatBits w N e at stopVal
  have hi : i+1 ≤ e := Nat.succ_le_succ ibound
  have tailPos : 2 ≤ 2^w := Nat.pow_le_pow_right (by decide : 0 < 2) pw
  have sm : (2^w-2)+1 < 2^s :=
    Nat.lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.le_mul_of_pos_left w np))
  have lowRow (y : Nat) (fit : y ≤ e) : (tables s).mul A y = repeatBits w N y := by
    rw [beginRow, ← (tables s).mul_mod_left, Nat.add_mod, Nat.mod_eq_zero_of_dvd aligned,
      Nat.zero_add, Nat.mod_mod, (tables s).mul_mod_left]
    exact stretch_row pw np stretch y (Nat.lt_of_le_of_lt fit ep)
  have stop : (tables t).mul A e < D+2^s := by
    rw [stopVal]
    exact Nat.add_lt_add_left (repeatBits_lt w N e) D
  have dsmall : D < 2^t := by omega
  have room : D+2^s ≤ 2^t := by
    obtain ⟨j,hj⟩ := aligned
    obtain ⟨k,hk⟩ := Nat.pow_dvd_pow 2 st
    rw [hj,hk] at dsmall ⊢
    simpa only [Nat.mul_succ] using Nat.mul_le_mul_left (2^s) (Nat.succ_le_of_lt (Nat.lt_of_mul_lt_mul_left dsmall))
  have start : D ≤ (tables t).mul A 1 := by rw [(tables t).mul_one, beginRow, Nat.mod_eq_of_lt (by omega)]; omega
  have nz (y : Nat) (yp : 1 ≤ y) (ye : y ≤ e) : (tables s).mul A y ≠ 0 := by
    rw [lowRow y ye]
    exact Nat.ne_of_gt (repeatBits_pos pw yp (Nat.lt_of_le_of_lt ye ep))
  have row (y : Nat) (yp : 1 ≤ y) (ye : y ≤ e) : oldEntry t A y = D+repeatBits w N y :=
    (prefix_in_aligned_interval tables st aligned start stop nz yp ye).trans (congrArg (D+·) (lowRow y ye))
  obtain ⟨B,p,wp,window,divB,prev,next⟩ := repeatBits_carry w N i (Nat.lt_of_le_of_lt hi ep)
  have divD : 2^(p+w) ∣ D := Nat.dvd_trans (Nat.pow_dvd_pow 2 window) aligned
  let c : SliceCorners t M A i := {
    w := w, p := p, background := D+B, offset := D, width := width,
    width_ge := wge, width_two := by omega, aligned := wp, block_dvd := Nat.dvd_add divD divB,
    offset_dvd := big, argument := by rw [beginRow]; omega,
    start := by rw [row i ipos (by omega),prev]; have := Nat.two_pow_pos p; omega,
    finish := by rw [row (i+1) (by omega) hi,next, Nat.add_assoc] }
  exact ⟨c, Nat.le_trans window st, rfl⟩


theorem lift_carry {t M N w A D g : Nat} (law : FiniteBlockLaw)
    (mp : 0<M) (np : 0<N) (two : 2 ≤ w)
    (wge : M ≤ w) (st : N*w ≤ t) (width : IsDyadic w)
    (aligned : 2^(N*w) ∣ D) (big : 2^(M*w) ∣ D)
    (ab : A < 2^t) (beginRow : A = D+(2^w-2)) (ep : g+1 < 2^N)
    (stopVal : (tables t).mul A (g+1) = D+repeatBits w N (g+1))
    (hom : StretchHomAt w N) (read : Reading (2^w-2) M (M*w))
    (short : NativeBound (M*w) w (2^w-2-1)) (protect : Protected t M g A) :
    (tables (t+1)).mul A (g+1) = D+repeatBits w N (g+1) := by
  have boundary : BlockBoundary := finite_block_iff_boundary.mp law
  have ones : OnesRowShift := ones_shift_of_boundary boundary
  have small : A+1 < 2^t := by
    have sm : w ≤ N*w := Nat.le_mul_of_pos_left _ np
    have limit := Nat.pow_le_pow_right (by decide : 0<2) sm
    have floor := Nat.pow_le_pow_right (by decide : 0<2) two
    have left : D < 2^t := by omega
    have pos := Nat.sub_pos_of_lt left
    have gap := Nat.le_of_dvd pos (Nat.dvd_sub (Nat.pow_dvd_pow (2:Nat) st) aligned)
    omega
  have slices (i : Nat) (lo : 1≤i) (hi : i≤g) :
      ∃ c : OldSlice t M A i, Reading (2^c.w-2) M (M*c.w) ∧
        ∀ b, 1≤b → b<2^c.w-2 → (tables (M*c.w)).mul b (2^c.w) = 0 := by
    obtain ⟨c,window,he⟩ := carry_corner np two wge st width aligned big ab beginRow ep stopVal hom i lo hi
    refine ⟨c.toOldSlice ones mp window,?_,?_⟩
    · change Reading (2^c.w-2) M (M*c.w)
      rw [he]; exact read
    · change ∀ b, 1≤b → b<2^c.w-2 → (tables (M*c.w)).mul b (2^c.w) = 0
      rw [he]; intro b bp bl; exact short b bp (by omega)
  have pos (i : Nat) (lo : 1 ≤ i) (hi : i ≤ g) : 1 < oldEntry t A (i + 1) := by
    obtain ⟨c,_,_⟩ := slices i lo hi
    rw [c.finish]
    have hfour : 4 ≤ 2 ^ c.w := Nat.pow_le_pow_right (by decide : 0 < 2) c.width_two
    have hmul := Nat.mul_le_mul_right (2 ^ c.w - 1) (show 1 ≤ 2 ^ c.p from Nat.two_pow_pos _)
    rw [Nat.one_mul] at hmul
    omega
  have first : oldEntry t A 1 = A + 1 :=
    ((tables t).mul_one A).trans (Nat.mod_eq_of_lt small)
  obtain ⟨pp, hp⟩ := (tables t).exists_firstZero A
  have repA (b : Nat) : (tables t).mul A b = oldEntry t A b := rfl
  have interior : g + 1 < pp := by
    apply Nat.lt_of_not_ge
    intro h
    have zero := hp.2.1
    rw [repA] at zero
    by_cases eqone : pp = 1
    · rw [eqone, first] at zero; omega
    · have hpos := hp.1
      have high := pos (pp - 1) (by omega) (by omega)
      rw [show pp - 1 + 1 = pp by omega, zero] at high
      omega
  have base : oldEntry (t + 1) A 1 = oldEntry t A 1 := by
    rw [first, oldEntry, (tables (t + 1)).mul_one, Nat.mod_eq_of_lt (Nat.lt_trans small (Nat.pow_lt_pow_succ (by decide)))]
  have step (i : Nat) (lo : 1 ≤ i) (hi : i < g + 1) :
      (tables (t + 1)).mul (oldEntry t A i) (A + 1) = oldEntry t A (i + 1) := by
    obtain ⟨c, stretch, shortRows⟩ := slices i lo (by omega)
    have op := protect pp hp (by omega) i lo (by omega)
    exact lift_slice boundary ones c stretch shortRows op
  have right := lift_prefix base step (y := g + 1) (by omega) (Nat.le_refl _)
  exact right.trans stopVal


#print axioms lift_flat
#print axioms lift_carry
end Gamma11
