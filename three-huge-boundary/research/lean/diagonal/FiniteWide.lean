import ThirteenPair
/-! Finite form of the small- and wide-critical bounds. -/
set_option autoImplicit false
set_option exponentiation.threshold 2048
namespace Gamma11
open LaverLowerBounds LaverLowerBounds.FiniteTable

theorem run_moves_to_edge (F : BinaryFamily) {s b : Nat} (sb : s<b) :
    act F (b+1) (2^b-2^s) s = b := by
  apply act_of_lower_entry F (Nat.le_refl _)
  rw [gap_prefix F sb _ (Nat.two_pow_pos _) (Nat.le_refl _),
    Nat.sub_add_cancel (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt sb))]

theorem native16_data : SixteenRowData := sixteen_data_from_blocks finite_blocks

theorem fourteen_at_target : act tables (targetIndex+1) 14 4=16 :=
  fourteen_four.at_le (by rw [targetIndex_eq]; decide)

theorem thirteen_two_at_target : act tables (targetIndex+1) 13 2=16 :=
  thirteen_two.at_le (by rw [targetIndex_eq]; decide)

theorem thirteen_four_target_bound : act tables (targetIndex+1) 13 4≤256 :=
  Nat.le_of_eq (thirteen_four.at_le (by rw [targetIndex_eq];decide))

theorem full_small_critical_bound
    {r a : Nat} (lower : 4≤r) (upper : r<16) (crit : signature (targetIndex+1) a=r)
    (jump : 256 ≤ act tables (targetIndex+1) a r) : act tables (targetIndex+1) a 256=targetIndex+1 := by
  have read := thirteen_four_target_bound
  have cap : 256 ≤ targetIndex := Nat.pow_le_pow_right (by decide : 0<2) (by decide : 8≤2048)
  apply critical_four_to_fifteen (by omega) (by decide) (fourteen_at_target) _ r a lower upper crit jump
  intro z zc zj
  exact critical_four_actor tables (by decide) (by omega) cap targetIndex_eq read zc zj

/-- Keep the degree symbolic in the finite calculation. In particular this
    proof does not materialize the cardinality of the target table. -/
def AdditionPrefix16 (d : Nat) : Prop :=
  ∀ e : Nat, e<2^d → signature d e=16 → 256≤act tables d e 16 →
    ∀ i, i<65520 → (tables d).mul e (i+1)=e+(i+1)

private theorem addition_from_small {d : Nat} (room : 256≤d) (scale : d-1≤256^256)
    (four : act tables d 14 4=16) (small : ∀ {r a}, 4≤r → r<16 →
      signature d a=r → 256≤act tables d a r → act tables d a 256=d) : AdditionPrefix16 d :=
  fun _ fit crit jump => full_sixteen_prefix room scale four
    (fun _ => small (Nat.le_refl 4) (by decide : 4<16)) fit crit jump

private theorem addition_at_run {d : Nat} (room : 257≤d) (additions : AdditionPrefix16 d) :
    entry d (2^256-2^16) 65520 = 2^256-16 := by
  let v := 2^256-2^16
  have fit : v<2^d := Nat.lt_of_lt_of_le (show v<2^256 by decide)
    (Nat.pow_le_pow_right (by decide) (by omega : 256≤d))
  have sig : signature d v=16 := dyadic_tail_signature d 256 16 (by decide) (by omega)
  have hit := run_moves_to_edge tables (by decide : 16<256)
  have pr := act_at_smaller_degree tables room v 16
  change act tables (256+1) v 16=256 at hit
  have jump : 256≤act tables d v 16 := Nat.le_trans (Nat.le_of_eq (hit.symm.trans pr)) (Nat.min_le_right ..)
  have h := additions v fit sig jump 65519 (by decide)
  rw [← canonical_mul]
  exact h.trans (by decide)

theorem appendix_B3 : AdditionPrefix16 (targetIndex+1) := by
  have cap : 256 ≤ targetIndex := Nat.pow_le_pow_right (by decide : 0<2) (by decide : 8≤2048)
  exact addition_from_small (Nat.le_trans cap (Nat.le_succ _))
    (by rw [Nat.add_sub_cancel,targetIndex_eq]; exact Nat.le_refl _)
    (fourteen_at_target) (@full_small_critical_bound)

theorem appendix_B3_endpoint :
    entry (targetIndex+1) (2^256-2^16) 65520 = 2^256-16 := by
  have cap : 256 ≤ targetIndex := Nat.pow_le_pow_right (by decide : 0<2) (by decide : 8≤2048)
  exact addition_at_run (Nat.succ_le_succ cap) (appendix_B3)

def MovedBelow256 (m : Nat) : Prop := ∀ r e, 16≤r → r<256 → signature m e=r →
  256≤act tables m e r → act tables m e 256=m

private theorem at_arbitrary_degree {t : Nat} (scale : t=256^256) (stretch : SixteenRowData)
    (prefixes : AdditionPrefix16 (t+1)) (four : act tables (t+1) 14 4=16)
    (thirteen : act tables (t+1) 13 4≤256) (source : entry (t+1) 13 3=65534) :
    MovedBelow256 (t+1) := by
  let d := t+1
  have room : 272≤d := by dsimp [d]; rw [scale]; decide
  have roomN : 256≤d := by omega
  have pr := (tables d).projection (tables 256) (Nat.pow_dvd_pow 2 roomN) 13 3
  have sourceN : (tables 256).mul 13 3=65534 := by
    rw [← pr,canonical_mul,source]
  apply critical_sixteen_to_255 room stretch four
  intro a sig jump
  let e := a%2^d
  have fit : e<2^d := Nat.mod_lt a (Nat.two_pow_pos _)
  have actEq (i : Nat) : act tables d e i=act tables d a i :=
    congrArg (signature d) ((tables d).mul_mod_left a (2^i))
  have es : signature d e=16 := (signature_mod_eq (Nat.mod_mod a (2^d))).trans sig
  have ej : 256≤act tables d e 16 := (actEq 16).symm ▸ jump
  have addM := prefixes e fit es ej 65519 (by decide)
  exact (actEq 256).symm.trans (critical_sixteen scale stretch sourceN thirteen fit es ej addM)

theorem appendix_C2 :
    MovedBelow256 (targetIndex+1) :=
  at_arbitrary_degree targetIndex_eq native16_data (appendix_B3)
    (fourteen_at_target) (thirteen_four_target_bound) (two_target_constants).2

#print axioms appendix_C2

private theorem wide_from_small {t : Nat} (scale : t=256^256) (hom : SixteenRowData)
    (four : act tables (t+1) 14 4=16) (two : act tables (t+1) 13 2=16) (src : act tables (t+1) 13 4≤256)
    (small : ∀ {r a}, 4≤r → r<16 → signature (t+1) a=r → 256≤act tables (t+1) a r → act tables (t+1) a 256=t+1)
    (wide : MovedBelow256 (t+1)) : WidePeriodEstimates t := by
  apply periods_from_equality_case (by rw [scale]; decide)
  intro a lo hi vis
  exact visible_wide scale hom four two src (fun r row minR maxR sig first => by
    by_cases h : r<16
    · exact small minR h sig first
    · exact wide r row (by omega) maxR sig first) lo hi vis

theorem appendix_E :
    WidePeriodEstimates targetIndex := by
  exact wide_from_small targetIndex_eq native16_data (fourteen_at_target) (thirteen_two_at_target)
    (thirteen_four_target_bound)
    (@full_small_critical_bound) (appendix_C2)

#print axioms appendix_E
end Gamma11
