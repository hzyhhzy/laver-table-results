import Almost.Star

noncomputable section
open Cardinal Set
open scoped Classical
set_option linter.unusedSectionVars false
namespace ThreeHuge.Almost.Tower
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]

open Tree Seed Seed.Obj
variable {V : Seed O} (T : Tower V)

open Point

def drop (b a : Point V) := a ≠ zero V ∧ ∃ y, b = T.star a y

variable {a : V.Raw}

theorem bottom_acc (h : a ∈ low (V.j V.s)) : Acc T.drop (.old a (good_up h)) := by
  induction a using (desc_wf V).induction with
  | h a ih =>
    constructor
    rintro b ⟨ne,y,rfl⟩
    have n : a ≠ V.base := fun e => ne ((Point.old.injEq _ _ _ _).mpr e)
    have r : (label a).d < V.j V.s := (T.wideOk.sound _ _ h n).fits.dt
    have l := (j_mono V (T.pick a).property.2).le
    have k := mul_low h (monotone_low (T.proj_mem (T.pick a) y) l)
    rw [star,if_neg n,if_pos r]
    exact ih _ ⟨n,T.proj (T.pick a) y,rfl⟩ k

theorem lower_acc : Acc T.drop (.lower) := by
  constructor
  rintro b ⟨_,y,rfl⟩
  exact T.bottom_acc (T.image_mem (T.mid_mem y))

theorem boundary_acc (y : Point V) : Acc T.drop (lastCut V y) := by
  cases y with
  | old a h => exact T.bottom_acc (clip_low h (V.j V.s))
  | lower => exact T.lower_acc
  | gen => exact T.lower_acc

theorem old_acc (h : a ∈ low ⊤) : Acc T.drop (.old a h) := by
  induction a using (desc_wf V).induction with
  | h a ih =>
    constructor
    rintro b ⟨ne,y,rfl⟩
    have n : a ≠ V.base := fun e => ne ((Point.old.injEq _ _ _ _).mpr e)
    rw [star,if_neg n]
    split
    · exact ih _ ⟨n,T.proj (T.pick a) y,rfl⟩ (mul_low h (T.proj_good _ _))
    · exact T.boundary_acc y

theorem falling : WellFounded T.drop := by
  constructor
  intro x
  cases x with
  | old a h => exact T.old_acc h
  | lower => exact T.lower_acc
  | gen =>
    constructor
    rintro b ⟨_,y,rfl⟩
    exact T.old_acc (good_up (T.image_mem (T.high_mem y)))

end ThreeHuge.Almost.Tower
