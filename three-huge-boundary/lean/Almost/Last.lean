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

variable {a : V.Raw}

/- The last projection of a regular old actor is again a regular actor.
It cannot become the left unit, because it still moves its critical point. -/
include T in
theorem lower_stays (h : a ∈ low ⊤) (n : a ≠ V.base)
    (d : (label a).d < V.j V.s) :
    clipAt (V.j V.s) a ≠ V.base ∧ (label (clipAt (V.j V.s) a)).d ≤ (label a).d := by
  have t : V.j V.s < (⊤ : V.Ord) := j_mono V T.endpt.lt
  have u := T.wideOk.sound (⊤ : V.Ord) a h n
  have c := u.fits.cd.trans_lt d
  have v := u.view _ t
  refine ⟨v.on c,le_of_not_gt ?_⟩
  intro l
  exact (lt_irrefl _) (((v.dom c _).mp l).1)

theorem last_old (h : a ∈ low ⊤) (n : a ≠ V.base)
    (d : (label a).d < V.j V.s) (y : Point V) :
    lastCut V (T.star (.old a h) y) = T.star (lastCut V (.old a h)) (lastCut V y) := by
  obtain ⟨n',e⟩ := T.lower_stays h n d
  have u := T.picks a d
  have h' := clip_low h (V.j V.s)
  rw [star,if_neg n,if_pos d,lastCut,lastCut,star,if_neg n',if_pos (e.trans_lt d)]
  apply (Point.old.injEq _ _ _ _).mpr
  rw [clip_mul h (T.proj_mem _ _),T.proj_last,Seed.clip_eq
    (monotone_low (T.proj_mem (T.pick a) y) (j_mono V (T.pick a).property.2).le)]
  exact T.steady (good_up h') n' (i:=T.pick a) (j:=T.pick (clipAt (V.j V.s) a))
    (e.trans u) (T.picks _ (e.trans_lt d)) y

theorem mid_last (y : Point V) : T.midPart (lastCut V y) = T.midPart y := by
  rw [midPart,T.proj_last]; rfl

theorem mid_from_high (y : Point V) :
    clipAt (V.j V.s) (T.image (T.highPart y)) = T.image (T.midPart y) := by
  rw [T.image_cut (T.high_mem y),T.bar_s]
  rfl

theorem last_star (x y : Point V) :
    lastCut V (T.star x y) = T.star (lastCut V x) (lastCut V y) := by
  cases x with
  | old a h =>
    by_cases n : a = V.base
    · subst a
      change lastCut V (T.star (zero V) y) = T.star (lastCut V (zero V)) (lastCut V y)
      rw [T.zero_star,last_zero,T.zero_star]
    by_cases d : (label a).d < V.j V.s
    · exact T.last_old h n d y
    have u : lastCut V (.old a h) = zero V :=
      (Point.old.injEq _ _ _ _).mpr (T.rigid_clip h n (not_lt.mp d) le_rfl)
    rw [u,T.zero_star,star,if_neg n,if_neg d,last_idem]
  | lower =>
    apply (Point.old.injEq _ _ _ _).mpr
    rw [T.mid_last,Seed.clip_eq (T.image_mem (T.mid_mem y))]
  | gen =>
    apply (Point.old.injEq _ _ _ _).mpr
    rw [T.mid_last,T.mid_from_high]

theorem star_ld (x y z : Point V) :
    T.star x (T.star y z) = T.star (T.star x y) (T.star x z) := by
  cases x with
  | old a h =>
    by_cases n : a = V.base
    · subst a
      change T.star (zero V) _ = T.star (T.star (zero V) _) (T.star (zero V) _)
      rw [T.zero_star,T.zero_star,T.zero_star]
    by_cases d : (label a).d < V.j V.s
    · have row : ∀ b, T.star (.old a h) b =
          .old (mul a (T.proj (T.pick a) b)) (mul_low h (T.proj_good _ _)) := by
          intro b; rw [star,if_neg n,if_pos d]
      rw [row,row,row,T.star_old]
      apply (Point.old.injEq _ _ _ _).mpr
      rw [T.proj_star]
      exact distributive h (T.proj_mem _ _) (T.proj_mem _ _)
    · have e : ∀ b, T.star (.old a h) b = lastCut V b := by
        intro b; rw [star,if_neg n,if_neg d]
      rw [e,e,e,T.last_star]
  | lower =>
    have row : ∀ b, T.star lower b = .old (T.image (T.midPart b))
        (good_up (T.image_mem (T.mid_mem _))) := fun _ => rfl
    rw [row,row,row,T.star_old]
    apply (Point.old.injEq _ _ _ _).mpr
    rw [T.mid_star,T.image_op (T.mid_mem y) (T.mid_mem z)]
  | gen =>
    have row : ∀ b, T.star gen b = .old (T.image (T.highPart b))
        (good_up (T.image_mem (T.high_mem _))) := fun _ => rfl
    rw [row,row,row,T.star_old]
    apply (Point.old.injEq _ _ _ _).mpr
    rw [T.high_star,T.image_op (T.high_mem y) (T.high_mem z)]

end ThreeHuge.Almost.Tower
