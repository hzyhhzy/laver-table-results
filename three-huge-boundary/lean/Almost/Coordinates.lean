import Almost.Tower
import Almost.Native

noncomputable section
open Cardinal Set
open scoped Classical
set_option linter.unusedSectionVars false
namespace ThreeHuge.Almost.Tower
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]

open Tree Seed Seed.Obj
variable {V : Seed O} (T : Tower V)


/-- The coordinate immediately above m. The last genuine position in the
copy of the ground line is j m, hence its exclusive bound is j n. -/
def n : O := wellFounded_lt.min (Ioi T.m) ⟨V.s,T.ms⟩
theorem mn : T.m < T.n := wellFounded_lt.min_mem (Ioi T.m) ⟨V.s,T.ms⟩
theorem nn {i : O} (h : T.m < i) : T.n ≤ i :=
  WellFounded.min_le wellFounded_lt (show i ∈ Ioi T.m from h)
theorem ns : T.n < V.s := by
  obtain ⟨b,bs,h⟩ := V.big.next T.ms
  exact (T.nn h).trans_lt bs

variable {i t : O} {a : V.Ord}

theorem below_top (h : i < ⊤) : T.bar i ≤ V.j T.m :=
  (T.mono.monotone (T.endpt.max _ h)).trans_eq T.bar_s

theorem window (h : a < V.j T.n) : a ≤ V.j T.m := by
  exact le_iff.mpr (V.U.mono₂ (lt_j.mp h) (V.j_spec T.m) fun x l e =>
    (le_of_not_gt fun y => l.not_ge (T.nn y)).trans_eq e.symm)

theorem findBar (h : a < V.j T.n) : ∃ i, i < ⊤ ∧ T.bar i = a := by
  rcases (T.window h).eq_or_lt with e|e
  · exact ⟨_,T.endpt.lt,T.bar_s.trans e.symm⟩
  obtain ⟨i,hi,v⟩ := T.through e
  exact ⟨i,hi.trans T.endpt.lt,v⟩

def unbar : V.Ord → O := Function.invFun T.bar
theorem back (i : O) : T.unbar (T.bar i) = i :=
  Function.leftInverse_invFun T.mono.injective i
theorem forward (h : a < V.j T.n) : T.bar (T.unbar a) = a := by
  obtain ⟨i,_,rfl⟩ := T.findBar h
  rw [T.back]
theorem down_top : T.unbar ⊤ = ⊤ := (congrArg T.unbar T.bar_top.symm).trans (T.back _)

/-- Stage heights count actual levels, whereas bar maps the final saturation
symbol to the saturation symbol of the direct limit. -/
def stage (i : O) : V.Ord := if i = ⊤ then V.j T.n else T.bar i
theorem top_stage : T.stage ⊤ = V.j T.n := if_pos rfl
theorem at_stage (h : i < ⊤) : T.stage i = T.bar i := if_neg h.ne
theorem stages : T.bar i < T.stage t ↔ i < t := by
  rcases (le_top : t ≤ ⊤).eq_or_lt with rfl|h
  · rw [T.top_stage]
    refine ⟨fun u => lt_of_le_of_ne le_top (fun e => ?_),
      fun e => (T.below_top e).trans_lt (j_mono V T.mn)⟩
    rw [e,T.bar_top] at u
    exact not_top_lt u
  · rw [T.at_stage h,T.mono.lt_iff_lt]
theorem stage_mono : StrictMono T.stage := by
  intro a b e
  rw [T.at_stage (e.trans_le le_top)]
  exact T.stages.mpr e
theorem stage_le (i : O) : T.stage i ≤ T.bar i := by
  rcases (le_top : i ≤ ⊤).eq_or_lt with h|h
  · rw [h,T.bar_top]; exact le_top
  · exact (T.at_stage h).le
theorem under (h : a < T.stage t) : ∃ i, i < t ∧ T.bar i = a := by
  obtain ⟨i,_,rfl⟩ := T.findBar
    (h.trans_le ((T.stage_mono.monotone le_top).trans_eq T.top_stage))
  exact ⟨i,T.stages.mp h,rfl⟩

theorem ge : T.bar i ≤ V.j i := by
  induction i using (wellFounded_lt (α:=O)).induction with
  | h i ih =>
    apply le_of_not_gt
    intro e
    rcases (le_top : i ≤ ⊤).eq_or_lt with rfl|lt
    · rw [T.bar_top] at e
      exact (lt_irrefl (⊤ : V.Ord)) e
    obtain ⟨j,hj,eq⟩ := T.under (e.trans_eq (T.at_stage lt).symm)
    exact (j_mono V hj).not_ge (eq.ge.trans (ih j hj))

theorem small_below (h : i < V.s) : width (T.bar i) < width V.s := by
  have b (x : Iio (T.bar i)) : T.bar (T.unbar x.val) = x.val :=
    T.forward (x.property.trans ((T.lt_m h).trans (j_mono V T.mn)))
  let f : Iio (T.bar i) → Iio i := fun x => ⟨T.unbar x.val,
    T.mono.lt_iff_lt.mp ((b x).trans_lt x.property)⟩
  have inj : Function.Injective f := fun x y e =>
    Subtype.ext ((b x).symm.trans ((congrArg T.bar (congrArg Subtype.val e)).trans (b y)))
  exact (mk_le_of_injective inj).trans_lt (V.big.init _ h)

end ThreeHuge.Almost.Tower
