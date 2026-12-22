import Almost.Actor

noncomputable section
open Cardinal Set
open scoped Classical
set_option linter.unusedSectionVars false
namespace ThreeHuge.Almost.Tower
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]

open Tree Seed Seed.Obj
variable {V : Seed O} (T : Tower V)

/-- Both of the new points have the same image at every proper level.
At the last ordinary point only the first new point remains. -/
inductive Point (V : Seed O) where
  | old (a : V.Raw) (good : a ∈ low ⊤)
  | lower
  | gen

open Point

abbrev Band := ↥(Ico T.n V.s)
def start : T.Band := ⟨T.n,le_rfl,T.ns⟩
def actor (i : T.Band) : V.Raw := (T.exists_actor i.property.1 i.property.2).choose
theorem actor_ok (i : T.Band) : T.Actor i.val (T.actor i) :=
  (T.exists_actor i.property.1 i.property.2).choose_spec

def proj (i : T.Band) : Point V → V.Raw
  | .old a _ => clipAt (V.j i.val) a
  | .lower => T.actor i
  | .gen => T.actor i

def lastCut (V : Seed O) : Point V → Point V
  | .old a h => .old (clipAt (V.j V.s) a) (good_up (clip_low h _))
  | .lower => .lower
  | .gen => .lower

def zero (V : Seed O) : Point V := .old V.base (base_low _)

theorem proj_mem (i : T.Band) (y : Point V) : T.proj i y ∈ low (V.j i.val) := by
  cases y with
  | old a h => exact clip_low h _
  | lower => exact (T.actor_ok _).mem
  | gen => exact (T.actor_ok _).mem

theorem proj_good (i : T.Band) (y : Point V) : T.proj i y ∈ low ⊤ :=
  good_up (T.proj_mem i y)

theorem proj_le {i k : T.Band} (h : i.val ≤ k.val) (y : Point V) :
    clipAt (V.j i.val) (T.proj k y) = T.proj i y := by
  have e := ((T.actor_ok k).project k.property.2 i.property.1 h).unique (T.actor_ok i)
  cases y with
  | old a u => exact clip_clip u ((j_mono V).monotone h)
  | lower => exact e
  | gen => exact e

theorem proj_zero (i : T.Band) : T.proj i (zero V) = V.base := clip_base _

theorem proj_last (i : T.Band) (y : Point V) : T.proj i (lastCut V y) = T.proj i y := by
  cases y with
  | old a h => exact clip_clip h (j_mono V i.property.2).le
  | lower => rfl
  | gen => rfl

theorem last_idem (V : Seed O) (y : Point V) : lastCut V (lastCut V y) = lastCut V y := by
  cases y with
  | old a h =>
    simp only [lastCut]
    exact Point.old.injEq _ _ _ _ |>.mpr (clip_clip h le_rfl)
  | lower => rfl
  | gen => rfl

theorem last_zero (V : Seed O) : lastCut V (zero V) = zero V := by
  exact (Point.old.injEq _ _ _ _).mpr (clip_base _)

def midPart (y : Point V) : V.Raw := clipAt (V.j T.m) (T.proj T.start y)
def highPart (y : Point V) : V.Raw := T.proj T.start y

theorem mid_mem (y : Point V) : T.midPart y ∈ T.slice.V V.s := by
  apply (T.slice_at T.endpt.lt).mpr
  rw [T.bar_s]
  exact clip_low (T.proj_mem _ _) _

theorem high_mem (y : Point V) : T.highPart y ∈ T.slice.V ⊤ :=
  T.slice_last.mpr (T.proj_mem _ _)

theorem first_low (i : T.Band) (y : Point V) :
    clipAt (T.bar i.val) (T.proj i y) = clipAt (T.bar i.val) (T.highPart y) := by
  have h : T.bar i.val ≤ V.j T.start.val := (T.before_n i.property.2).le
  exact (clip_clip (T.proj_mem i y) h).symm.trans
    (congrArg (clipAt (T.bar i.val)) (T.proj_le (i:=T.start) (k:=i) i.property.1 y))

theorem second_low (i : T.Band) (y : Point V) :
    clipAt (T.bar i.val) (T.proj i y) = clipAt (T.bar i.val) (T.midPart y) :=
  (T.first_low i y).trans (clip_clip (T.proj_mem T.start y) (T.lt_m i.property.2).le).symm

/-- Every nonexceptional old row reads some proper constant cut. -/
def pick (a : V.Raw) : T.Band :=
  if h : (label a).d < V.j V.s then
    let e := V.continuous h
    ⟨max T.n e.choose,le_max_left _ _,max_lt T.ns e.choose_spec.1⟩
  else T.start

theorem picks (a : V.Raw) (h : (label a).d < V.j V.s) :
    (label a).d ≤ V.j (T.pick a).val := by
  rw [pick,dif_pos h]
  exact (V.continuous h).choose_spec.2.le.trans ((j_mono V).monotone (le_max_right _ _))

end ThreeHuge.Almost.Tower
