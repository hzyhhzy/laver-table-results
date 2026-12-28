import PowerRow
/-! Passive high bits and the one protected midpoint determine the
entire lift. This part does not use a special arithmetic scale. -/
set_option autoImplicit false
namespace Gamma11
open LaverLowerBounds LaverLowerBounds.FiniteTable
namespace Segments
variable {n L U : Nat} (S : Segments n L U) (two : 2≤n)
include S two

theorem keep {t h k : Nat} (deg : n≤t) (room : t<U) (old : PowerRow n L t)
    (hl : h<L) (p : (tables t).FirstZero (grow n) (2^h))
    (kh : k≤h) (fit : n^k≤t) (y : Nat) (hy : y<2^k) :
    (tables (t+1)).mul (grow n) y=(tables t).mul (grow n) y := by
  induction y with
  | zero => rw [(tables _).mul_zero,(tables _).mul_zero]
  | succ r ih =>
    rw [(tables _).row_recurrence, ih (by omega)]
    by_cases empty : r=0
    · subst r
      have lower := Nat.pow_le_pow_right (by decide : 0<2) two
      have gap := Nat.pow_le_pow_right (by decide : 0<2) deg
      have step := Nat.pow_lt_pow_succ (n:=t) (by decide : 1<2)
      have sm : grow n+1<2^t := by unfold grow; omega
      rw [(tables t).mul_zero,(tables (t+1)).zero_mul,(tables t).mul_one,
        Nat.mod_eq_of_lt (Nat.lt_trans sm step),Nat.mod_eq_of_lt sm]
    · exact S t deg room old h hl p k kh fit r (Nat.pos_of_ne_zero empty) hy

theorem step {t : Nat} (deg : n≤t) (room : t<U) (endRange : t≤n^(L-1))
    (old : PowerRow n L t) : PowerRow n L (t+1) := by
  obtain ⟨h,hMax,endAt,least⟩ := least_bounded_hit (P:=fun i => t≤n^i) (L-1) endRange
  have hp : 0<h := by
    by_cases eq : h=0
    · rw [eq,Nat.pow_zero] at endAt; omega
    · omega
  have hPrev : h-1+1=h := Nat.sub_add_cancel hp
  have previous : n^(h-1)<t := Nat.lt_of_not_ge (least (h-1) (by omega))
  have p := old.period two (k:=h-1) (by omega) previous (by rwa [hPrev])
  obtain ⟨v,vt,ev⟩ := period_is_power_two tables t _ _ p
  have ht := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (Nat.le_of_eq ev)
  have hl : h<L := by omega
  have kr : h-1≤t := by omega
  have np : 0<n := by omega
  have full : (tables t).FirstZero (grow n) (2^h) := hPrev ▸ p
  rcases Nat.eq_or_lt_of_le endAt with edge|interior
  · have middle := Nat.pow_lt_pow_right (by decide : 1<2) (show h-1<h by omega)
    have same := S.keep two deg room old hl full (Nat.le_refl h)
      (Nat.le_of_eq edge.symm) (2^(h-1)) middle
    have nz := full.2.2 (2^(h-1)) (Nat.two_pow_pos _) middle
    have half : 0<(tables (t+1)).mul (grow n) (2^(h-1)) ∧
        (tables (t+1)).mul (grow n) (2^(h-1))<2^t := by
      rw [same]; exact ⟨Nat.pos_of_ne_zero nz,(tables t).mul_lt ..⟩
    have up := doubled_period_lift tables kr p half
    rw [hPrev] at up
    exact PowerRow.up np old up hl (Nat.le_of_eq edge.symm)
      (Nat.lt_of_le_of_lt endAt (Nat.pow_lt_pow_succ two))
  · have zero := geometric_row_zero tables (t+1) n h two (by omega) interior
    have lifts := stable_period_lift tables kr p (hPrev.symm ▸ zero) (by
      intro j small
      have same := S.keep two deg room old hl full (k:=h-1) (by omega)
        (Nat.le_of_lt previous) j small
      rw [same]; exact (tables t).mul_lt ..)
    apply PowerRow.up np old lifts (by omega) (Nat.le_of_lt previous)
    rwa [hPrev]

theorem propagate (lp : 0<L) (final : U≤n^(L-1)+1) {t : Nat}
    (base : n≤t) (endAt : t≤U) : PowerRow n L t := by
  induction t with
  | zero => omega
  | succ t ih =>
    rcases Nat.eq_or_lt_of_le base with e|more
    · rw [←e]; exact PowerRow.initial two lp
    · exact S.step two (by omega) endAt (by omega) (ih (by omega) (by omega))

end Segments
#print axioms Segments.propagate
end Gamma11
