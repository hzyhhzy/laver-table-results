import Almost.Order
import ThreeHuge.Order
import ThreeHuge.Size

noncomputable section
open Cardinal Set
open scoped Classical
set_option linter.unusedSectionVars false
namespace ThreeHuge.Almost
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]

open Seed Seed.Obj Tree

/-- The catch condition ensures there are no hidden points between the
standard part of the limit and the image of the third base cardinal m. -/
structure Tower (V : Seed O) where
  k : O
  l : O
  m : O
  kl : k < l
  lm : l < m
  ms : m < V.s
  endpt : Last V.s
  initial : Initial k
  mid : Large m
  complete : ∀ d, d < k → ∀ P : Set O → Iio d → Prop, Based V.s P →
    (∀ i, V.many fun x => P x i) → V.many (fun x => ∀ i, P x i)
  first : V.many fun x => HasType (x ∩ Iio l) k
  second : V.many fun x => HasType (x ∩ Iio m) l
  size : ∀ i, i < V.s → V.many fun x => ∃ t, t < m ∧ HasType (x ∩ Iio i) t
  reach : ∀ f : Set O → O, Based V.s f → (∀ x, f x < m) →
    ∃ i, i < V.s ∧ V.many (fun x => ∃ t, f x < t ∧ HasType (x ∩ Iio i) t)

namespace Tower
variable {V : Seed O} (T : Tower V)

def height (A : Set O) : O := Classical.epsilon (HasType A)
theorem height_eq {A : Set O} {i : O} (h : HasType A i) : height A = i :=
  HasType.unique (Classical.epsilon_spec (show ∃ z, HasType A z from ⟨_,h⟩)) h

/-- `bar` reads ambient coordinates as elements of the direct limit.
The saturation value is preserved.  Actual heights use `stage` below. -/
def bar (i : O) : V.Ord :=
  if h : i < V.s then V.roll _ ((Based.section_at h).comp height)
  else if i = V.s then V.j T.m else ⊤

theorem bar_spec {i : O} (hi : i < V.s) :
    V.many (fun x => (T.bar i).atx x = height (x ∩ Iio i)) := by
  rw [bar,dif_pos hi]
  exact V.mk_spec _ ((Based.section_at hi).comp height)

theorem bar_type {i : O} (hi : i < V.s) :
    V.many (fun x => HasType (x ∩ Iio i) ((T.bar i).atx x)) := by
  refine V.U.mono₂ (T.bar_spec hi) (T.size _ hi) ?_
  rintro x e ⟨t,_,h⟩
  rwa [e,height_eq h]

theorem bar_s : T.bar V.s = V.j T.m := by
  rw [bar,dif_neg (lt_irrefl _),if_pos rfl]

theorem bar_top : T.bar ⊤ = ⊤ := by
  rw [bar,dif_neg (not_top_lt : ¬(⊤ : O) < V.s),if_neg T.endpt.lt.ne']

theorem lt_m {i : O} (hi : i < V.s) : T.bar i < V.j T.m := by
  refine lt_j.mpr (V.U.mono₂ (T.bar_type hi) (T.size i hi) ?_)
  rintro x w ⟨t,lt,h⟩
  exact (w.unique h).trans_lt lt

theorem mono : StrictMono T.bar := by
  intro i d e
  have hi := T.endpt.max _ (e.trans_le le_top)
  rcases lt_or_ge d V.s with hd|hd
  · refine lt_iff.mpr (V.U.mono₃ (V.fine _ (e.trans hd)) (T.bar_type hd)
      (T.bar_type (e.trans hd)) ?_)
    rintro x h ⟨q⟩ t
    let y : ↥(x ∩ Iio d) := ⟨i,h,e⟩
    have f := HasType.restrict q y
    change HasType (x ∩ Iio d ∩ Iio i) _ at f
    rw [inter_assoc,inter_eq_self_of_subset_right (Iio_subset_Iio e.le)] at f
    exact (t.unique f).trans_lt (q.symm y).property
  rcases hd.eq_or_lt with he|he
  · subst d
    rw [T.bar_s]; exact T.lt_m e
  have dt : d = ⊤ := le_antisymm le_top (le_of_not_gt (fun l => he.not_ge (T.endpt.max _ l)))
  rw [dt,T.bar_top]
  have ms : V.j T.m < (⊤ : V.Ord) := (j_mono V) (T.ms.trans T.endpt.lt)
  rcases hi.eq_or_lt with h|h
  · rwa [h,T.bar_s]
  · exact (T.lt_m h).trans ms

theorem before {d : O} (hd : d < V.s) {a : V.Ord} (h : a < T.bar d) :
    ∃ i, i < d ∧ T.bar i = a := by
  -- Clip the higher part before choosing the argument.
  let Q := fun x i => i ∈ x ∩ Iio d ∧ height ((x ∩ Iio d) ∩ Iio i) = a.atx x
  have ex : V.many (fun x => ∃ i, Q x i) := by
    refine V.U.mono₂ (T.bar_type hd) (lt_iff.mp h) ?_
    rintro x ⟨q⟩ e
    let i : Iio ((T.bar d).atx x) := ⟨a.atx x,e⟩
    exact ⟨(q i).val,(q i).property,
      (height_eq (HasType.restrict q (q i))).trans (congrArg Subtype.val (q.symm_apply_apply i))⟩
  have b : Based V.s Q := (Based.section_at hd).combine a.based
    (fun z t i => i ∈ z ∧ height (z ∩ Iio i) = t)
  let f := fun x => Classical.epsilon (Q x)
  have bf : Based V.s f := b.comp fun q => Classical.epsilon q
  have ef : V.many (fun x => Q x (f x)) := V.U.mono ex fun _ p => Classical.epsilon_spec p
  obtain ⟨i,hi,r⟩ := V.fixed bf hd (V.U.mono ef fun _ p => p.1)
  refine ⟨i,hi,Obj.ext (V.U.mono₃ (T.bar_spec (hi.trans hd)) ef r ?_)⟩
  intro x w e q
  rw [q] at e
  have y := e.2
  rw [inter_assoc,inter_eq_self_of_subset_right (Iio_subset_Iio hi.le)] at y
  exact w.trans y

theorem through {a : V.Ord} (h : a < V.j T.m) :
    ∃ i, i < V.s ∧ T.bar i = a := by
  have lo : ⊥ < T.m := (bot_le.trans_lt T.kl).trans T.lm
  let f := fun x => if a.atx x < T.m then a.atx x else ⊥
  have e : ∀ x, f x < T.m := by
    intro x
    unfold f
    split
    · assumption
    · exact lo
  have bf : Based V.s f := a.based.comp (fun i => if i < T.m then i else ⊥)
  obtain ⟨d,hd,w⟩ := T.reach f bf e
  have g : a < T.bar d := by
    refine lt_iff.mpr (V.U.mono₃ (lt_j.mp h) (T.bar_type hd) w ?_)
    rintro x p q ⟨t,r,y⟩
    unfold f at r
    rw [if_pos p] at r
    exact r.trans_eq (y.unique q)
  obtain ⟨i,hi,r⟩ := T.before hd g
  exact ⟨i,hi.trans hd,r⟩

theorem fixed {d : O} (hd : d < T.k) : T.bar d = V.j d := by
  have ds := ((hd.trans T.kl).trans T.lm).trans T.ms
  have all := T.complete d hd (fun x i => i.val ∈ x)
    (Based.family V.big (V.big.init _ ds) (fun i =>
      ⟨d,ds,fun x => propext (show i.val ∈ x ∩ Iio d ↔ i.val ∈ x from
        ⟨fun h => h.1,fun h => ⟨h,i.property⟩⟩)⟩))
    (fun i => V.fine _ (i.property.trans ds))
  refine eq_j.mpr (V.U.mono₂ (T.bar_type ds) all ?_)
  intro x p q
  have e : x ∩ Iio d = Iio d :=
    inter_eq_self_of_subset_right (fun i h => q ⟨i,h⟩)
  rw [e] at p
  exact p.unique ⟨OrderIso.refl _⟩

theorem bar_l : T.bar T.l = V.j T.k :=
  eq_j.mpr (V.U.mono₂ (T.bar_type (T.lm.trans T.ms)) T.first fun _ a b => a.unique b)

theorem bar_m : T.bar T.m = V.j T.l :=
  eq_j.mpr (V.U.mono₂ (T.bar_type T.ms) T.second fun _ a b => a.unique b)

end Tower
end ThreeHuge.Almost
