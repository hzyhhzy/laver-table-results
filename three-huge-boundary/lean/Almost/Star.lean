import Almost.Rigid
import Almost.Point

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

def star : Point V → Point V → Point V
  | .old a h, y =>
      if a = V.base then y else if (label a).d < V.j V.s then
        .old (mul a (T.proj (T.pick a) y)) (mul_low h (T.proj_good _ _))
      else lastCut V y
  | .lower, y => .old (T.image (T.midPart y)) (good_up (T.image_mem (T.mid_mem _)))
  | .gen, y => .old (T.image (T.highPart y)) (good_up (T.image_mem (T.high_mem _)))

theorem zero_star (y : Point V) : T.star (zero V) y = y := by
  rw [zero,star,if_pos rfl]

theorem star_old {a b : V.Raw} (h : a ∈ low ⊤) (k : b ∈ low ⊤) :
    T.star (.old a h) (.old b k) = .old (mul a b) (mul_low h k) := by
  rw [star]
  split
  · rename_i e
    exact (Point.old.injEq _ _ _ _).mpr (by rw [e,left_base])
  · rename_i n
    split
    · rename_i e
      exact (Point.old.injEq _ _ _ _).mpr (op_reduce h n k (T.picks _ e))
    · rename_i e
      exact (Point.old.injEq _ _ _ _).mpr (T.rigid_mul h n (not_lt.mp e) k).symm

theorem star_zero (y : Point V) : T.star y (zero V) = zero V := by
  have g : T.highPart (zero V) = V.base := T.proj_zero _
  have b : T.midPart (zero V) = V.base := by rw [midPart,T.proj_zero,clip_base]
  cases y with
  | old a h =>
    rw [zero,T.star_old]
    exact (Point.old.injEq _ _ _ _).mpr (right_base h)
  | lower =>
    exact (Point.old.injEq _ _ _ _).mpr ((congrArg T.image b).trans T.image_unit)
  | gen =>
    exact (Point.old.injEq _ _ _ _).mpr ((congrArg T.image g).trans T.image_unit)

theorem steady {a : V.Raw} (h : a ∈ low ⊤) (n : a ≠ V.base)
    {i j : T.Band} (e : (label a).d ≤ V.j i.val) (d : (label a).d ≤ V.j j.val)
    (y : Point V) :
    mul a (T.proj i y) = mul a (T.proj j y) := by
  rcases le_total i.val j.val with l|l
  · rw [← T.proj_le l y]
    exact op_reduce h n (T.proj_mem _ _) e
  · rw [← T.proj_le l y]
    exact (op_reduce h n (T.proj_mem _ _) d).symm

theorem proj_old {a : V.Raw} (ha : a ∈ low ⊤) (na : a ≠ V.base)
    (la : (label a).d < V.j V.s) (i : T.Band) (y : Point V) :
    clipAt (V.j i.val) (mul a (T.proj (T.pick a) y)) =
      mul (clipAt (V.j i.val) a) (T.proj i y) := by
  rcases le_total i.val (T.pick a).val with e|e
  · rw [clip_mul ha (T.proj_mem _ _),T.proj_le e]
  have k := (T.picks a la).trans ((j_mono V).monotone e)
  rw [T.steady ha na (i:=T.pick a) (j:=i) (T.picks _ la) k y,
    clip_mul ha (T.proj_mem _ _),Seed.clip_eq (T.proj_mem _ _)]

theorem proj_star (i : T.Band) (x y : Point V) :
    T.proj i (T.star x y) = mul (T.proj i x) (T.proj i y) := by
  cases x with
  | old a h =>
    rw [star]
    by_cases n : a = V.base
    · rw [if_pos n,proj,n,clip_base,left_base]
    rw [if_neg n]
    split
    · rename_i d
      exact T.proj_old h n d i y
    · rename_i d
      rw [T.proj_last,show T.proj i (.old a h) = V.base from
        T.rigid_clip h n (not_lt.mp d) (j_mono V i.property.2).le,left_base]
  | lower =>
    exact (T.image_cut (T.mid_mem y) i.val).trans
      ((congrArg T.image (T.second_low i y).symm).trans
        ((T.actor_ok i).full (T.proj_mem _ _)).symm)
  | gen =>
    exact (T.image_cut (T.high_mem y) i.val).trans
      ((congrArg T.image (T.first_low i y).symm).trans
        ((T.actor_ok i).full (T.proj_mem _ _)).symm)

theorem high_star (x y : Point V) :
    T.highPart (T.star x y) = mul (T.highPart x) (T.highPart y) := T.proj_star _ _ _

theorem mid_star (x y : Point V) :
    T.midPart (T.star x y) = mul (T.midPart x) (T.midPart y) := by
  rw [midPart,T.proj_star,clip_mul (T.proj_mem _ _) (T.proj_mem _ _)]
  rfl

end ThreeHuge.Almost.Tower
