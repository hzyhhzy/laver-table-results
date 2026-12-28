import YarnI3.WideRows
import YarnI3.ManyGeometry

/-! One model, one row system, and all positive standard segment widths up to its prescribed height. -/
namespace YarnI3
open F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.B LTF.B.Fm
open LaverReflection (N T Z)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 9800
variable {X Y U : Type} {r : X → X → Prop} {s : Y → Y → Prop} {t : U → U → Prop}

open YarnI3.Dyadic Scene Label Concrete SortOf
open LTF.A.Model (S le lt add lt_succ_self le_refl le_add_left le_add_right add_succ succ_add
  add_zero zero_add lt_of_le_of_lt lt_of_lt_of_le le_of_lt le_trans zero_le lt_succ zero_lt_succ
  succ_lt_succ lt_irrefl lt_trans lt_trichotomy)
open scoped F1PA.Sets.World LTF.HUGE.Finite
attribute [local instance] World.pa
namespace ArrayRows.Model
variable {H : Periods} (M : Model H) {n m : Nat}
variable {a b i j k : M.arith.X} {f g h : NumArg (names H)}

def many_scheme (n : Nat) (l : n ≤ M.extra) : Interval.Scheme (M.numbers (n+5)) := by
  have e := M.many_read l
  let p := M.rank_pair (by omega : n+2 ≤ M.extra+2)
  let r0 := M.band_rank (show 0 ≤ n+4 by omega)
  let r1 := M.band_rank (show 1 ≤ n+4 by omega)
  let s := M.band_rank (show n+1 ≤ n+4 by omega)
  refine {
    base := M.bandV (n+4) 0
    src := M.wV (n+2)
    dst := M.wW (n+2)
    a := M.band (n+4) 0
    b := M.band (n+4) 1
    c := M.wθ (n+2)
    second := M.band (n+4) 2
    κ := M.κ (n+5)
    part := M.belowSet (n+5)
    row := M.largeRow n l
    table := e.choose
    baseRank := r0.2
    sourceRank := p.2.1
    la := r0.1
    lb := r1.1
    lc := p.1
    ab := M.band_next (by omega)
    bc := M.band_under (by omega)
    target := ⟨M.pilot.pure _,_,p.2.2.1,p.2.2.2.1⟩
    low := M.band_low _
    asc := fun i => M.critical_order _ (lt_succ_self i)
    rank := M.low_level _
    frame := M.low_frame _
    read := e.choose_spec
    elem := fun i o => M.wElem (by omega) (M.protected_row (M.offset_gt i o) _)
    jump := fun i o => ⟨M.w_on_band (by omega : n+1 ≤ M.extra+1) _ (by omega),
      M.w_on_band (by omega : n+1 ≤ M.extra+1) _ (by omega)⟩
    exit := M.many_exit l
    fixed := fun i o _ t => M.w_fix_low (by omega) (M.offset_gt i o) t
    move := fun i o t q => M.w_bump (by omega) (le_add_right ..) (M.offset_bound i q)
    square := ?_
    application := M.many_application l
  }
  intro i o x y z u v d
  have k := s.2.below (M.pilot.pure _) s.1.1 (M.band_below (by omega : 0 < n+1) (by omega)) r0.2
  exact M.many_square l i o x y z u v (k _ d)

def many_caps (l : n ≤ M.extra) (h : m ≤ n+1) :
    Interval.Caps (M.many_scheme n l) m := by
  refine ⟨M.band (n+4),rfl,?_,?_,?_⟩
  · intro t p x q
    have e := M.rank_pair (by omega : n+2 ≤ M.extra+2)
    exact e.2.1.contains (M.pilot.pure _) e.1.1.1 _
      (e.1.1.1 _ (M.band_under (Nat.le_trans p h)) _ q)
  · intro i o t p
    exact M.w_on_band (by omega : n+1 ≤ M.extra+1) _ (Nat.le_trans p h)
  intro i o t p x y z u v q
  have k := M.band_rank (show n+1 ≤ n+4 by omega)
  exact M.many_square l i o x y z u v (k.2.contains (M.pilot.pure _) k.1.1.1 _
    (k.1.1.1 _ (M.band_below (by omega : t < n+1) (by omega)) _ q))

theorem many_segments (l : n ≤ M.extra) (p : 0 < m) (h : m ≤ n+1) :
    HasSeg (M.R (n+5)) (M.bar (n+5) (LTF.A.Model.num m)) :=
  (M.many_caps l h).segment p

end ArrayRows.Model

end
end YarnI3
