import BackwardCompression
import ProtectedCarry
import LocalPeriodTarget

/-! The native bounds at width four, proved from low rows and
the elementary exponential inequality. -/
set_option autoImplicit false
namespace Gamma11
open LaverLowerBounds LaverLowerBounds.FiniteTable

theorem finite_blocks : FiniteBlockLaw := finite_block_of_restore Backward.finite_restoration

theorem across_one {d : Nat} (a i : Nat) :
    act tables d a (act tables d 1 i) = act tables d (a+1) (act tables d a i) := by
  have h := act_application tables d a 1 i
  rw [(tables d).mul_one] at h
  unfold act at h ⊢
  rw [(tables d).mul_mod_left] at h; exact h.symm

theorem across_two {d : Nat} (nine : 9≤d) (a : Nat) :
    act tables d a 2 = act tables d (a+1) (act tables d a 1) := by
  have h := across_one (d:=d) a 1
  rwa [act_from_low tables d 1 1 _ 2 nine (LowProducts.v1_2 _) (by decide) (by decide)] at h

theorem across_four {d : Nat} (nine : 9≤d) (a : Nat) :
    act tables d a 4 = act tables d (a+1) (act tables d a 2) := by
  have h := across_one (d:=d) a 2
  rwa [act_from_low tables d 1 2 _ 4 nine (LowProducts.v1_4 _) (by decide) (by decide)] at h

theorem cap_mono {m a i j : Nat} (e : act tables m a i=m) (ij : i≤j) :
    act tables m a j=m :=
  Nat.le_antisymm (act_le ..) (Nat.le_trans (Nat.le_of_eq e.symm) (act_mono tables m a ij))

theorem native_four : NativeBound 256 4 13 := by
  let f := act tables 256
  have nine : 9≤256 := by decide
  have step (a : Nat) : f a 2=f (a+1) (f a 1) := across_two nine a
  have next (a : Nat) : f a 4=f (a+1) (f a 2) := across_four nine a
  have v11 : f 11 1=4 := act_from_low tables 256 11 1 _ 4 nine (LowProducts.v11_2 _) (by decide) (by decide)
  have v10 : f 10 1=2 := act_from_low tables 256 10 1 _ 2 nine (LowProducts.v10_2 _) (by decide) (by decide)
  have v9 : f 9 1=2 := act_from_low tables 256 9 1 _ 2 nine (LowProducts.v9_2 _) (by decide) (by decide)
  have v7 : f 7 1=4 := act_from_low tables 256 7 1 _ 4 nine (LowProducts.v7_2 _) (by decide) (by decide)
  have v6 : f 6 1=3 := act_from_low tables 256 6 1 _ 3 nine (LowProducts.v6_2 _) (by decide) (by decide)
  have v5 : f 5 1=3 := act_from_low tables 256 5 1 _ 3 nine (LowProducts.v5_2 _) (by decide) (by decide)
  have v12 : f 12 2=4 := act_from_low tables 256 12 2 _ 4 nine (LowProducts.v12_4 _) (by decide) (by decide)
  have v8 : f 8 2=2 := act_from_low tables 256 8 2 _ 2 nine (LowProducts.v8_4 _) (by decide) (by decide)
  have v4 : f 4 2=3 := act_from_low tables 256 4 2 _ 3 nine (LowProducts.v4_4 _) (by decide) (by decide)
  have v3 : f 3 2=4 := act_from_low tables 256 3 2 _ 4 nine (LowProducts.v3_4 _) (by decide) (by decide)
  have v2 : f 2 2=4 := act_from_low tables 256 2 2 _ 4 nine (LowProducts.v2_4 _) (by decide) (by decide)
  have v1 : f 1 2=4 := act_from_low tables 256 1 2 _ 4 nine (LowProducts.v1_4 _) (by decide) (by decide)
  have c13 : f 13 4=256 := cap_of_zero (geometric_row_zero tables 256 4 4 (by decide) (by decide) (by decide))
  have c12 : f 12 4=256 := by rw [next,v12]; exact c13
  have b11 : f 11 2=256 := by rw [step,v11]; exact c12
  have b10 : f 10 2=256 := by rw [step,v10]; exact b11
  have b9 : f 9 2=256 := by rw [step,v9]; exact b10
  have c8 : f 8 4=256 := by rw [next,v8]; exact b9
  have b7 : f 7 2=256 := by rw [step,v7]; exact c8
  have b6 : f 6 2=256 := by rw [step,v6]; exact cap_mono b7 (by decide : 2≤3)
  have b5 : f 5 2=256 := by rw [step,v5]; exact cap_mono b6 (by decide : 2≤3)
  have c4 : f 4 4=256 := by rw [next,v4]; exact cap_mono b5 (by decide : 2≤3)
  have c3 : f 3 4=256 := by rw [next,v3]; exact c4
  have c2 : f 2 4=256 := by rw [next,v2]; exact c3
  have c1 : f 1 4=256 := by rw [next,v1]; exact c2
  intro a lo hi
  apply zero_of_act
  change f a 4=256
  have cases13 : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 ∨ a=10 ∨ a=11 ∨ a=12 ∨ a=13 := by omega
  rcases cases13 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact c1
  · exact c2
  · exact c3
  · exact c4
  · exact cap_mono b5 (by decide : 2≤4)
  · exact cap_mono b6 (by decide : 2≤4)
  · exact cap_mono b7 (by decide : 2≤4)
  · exact c8
  · exact cap_mono b9 (by decide : 2≤4)
  · exact cap_mono b10 (by decide : 2≤4)
  · exact cap_mono b11 (by decide : 2≤4)
  · exact c12
  · exact c13

theorem four_stretch : StretchHomAt 4 4 :=
  native_stretch_hom finite_blocks ⟨2,rfl⟩ (by decide) (double_width_bridges finite_blocks 1 17 (by decide)) (by decide)

theorem fourteen_four : Reading 14 4 16 := special_last_image finite_blocks 1

theorem thirteen_two : Reading 13 2 16 := by
  apply reading_of_visible (by decide : 16<17)
  rw [across_two (by decide),act_from_low tables 17 13 1 _ 4 (by decide)
    (LowProducts.v13_2 _) (by decide) (by decide)]
  exact fourteen_four.at_le (by decide)

#print axioms thirteen_two
#print axioms native_four
end Gamma11
