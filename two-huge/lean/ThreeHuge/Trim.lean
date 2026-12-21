import ThreeHuge.Size

noncomputable section
open Cardinal
open scoped Classical
set_option linter.unusedSectionVars false
namespace ThreeHuge
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]

def clip (z i : O) := if i < z then i else ⊤

theorem clip_lt {z i : O} (h : i < z) : clip z i = i := if_pos h
theorem clip_ge {z i : O} (h : z ≤ i) : clip z i = ⊤ := if_neg h.not_gt
theorem clip_top (i : O) : clip ⊤ i = i := by
  rcases lt_or_ge i ⊤ with h|h
  · exact clip_lt h
  · exact (clip_ge h).trans (top_unique h).symm

theorem clip_eq {z t : O} (h : z ≤ t) (i : O) : clip z (clip t i) = clip z i := by
  rcases lt_or_ge i t with e|e
  · rw [clip_lt e]
  · rw [clip_ge e,clip_ge le_top,clip_ge (h.trans e)]

namespace Face.Fits
variable {p : Face O} (hp : p.Fits ⊤) {i z y : O}

include hp in
theorem rightEnd (z : O) : {i | z ≤ p.f i}.Nonempty :=
  ⟨p.d,by change z ≤ p.f p.d; rw [hp.stop _ le_rfl]; exact le_top⟩

def edge (hp : p.Fits ⊤) (z : O) : O := wellFounded_lt.min _ (hp.rightEnd z)

theorem edge_le (hp : p.Fits ⊤) (e : z ≤ p.f i) : hp.edge z ≤ i :=
  WellFounded.min_le wellFounded_lt (show i ∈ {j | z ≤ p.f j} from e)

theorem edge_spec (hp : p.Fits ⊤) (z : O) : z ≤ p.f (hp.edge z) :=
  wellFounded_lt.min_mem {i | z ≤ p.f i} (hp.rightEnd z)

theorem edge_dom (hp : p.Fits ⊤) (z : O) : hp.edge z ≤ p.d :=
  hp.edge_le (by rw [hp.stop _ le_rfl]; exact le_top)

theorem edge_lt (hp : p.Fits ⊤) : i < hp.edge z ↔ p.f i < z := by
  constructor
  · exact fun h => lt_of_not_ge fun e => h.not_ge (hp.edge_le e)
  · intro h
    have hd : i < p.d := by
      apply lt_of_not_ge
      intro e; rw [hp.stop i e] at h; exact not_top_lt h
    rcases lt_trichotomy i (hp.edge z) with e|e|e
    · exact e
    · exact (h.not_ge (by rw [e]; exact hp.edge_spec _)).elim
    exact ((hp.edge_spec z).not_gt ((hp.mono _ _ e hd).trans h)).elim

theorem edge_above (hp : p.Fits ⊤) (hz : p.c ≤ z) : p.c ≤ hp.edge z := by
  apply le_of_not_gt
  intro e
  have h := hp.edge_spec z
  rw [hp.fixed _ e] at h
  exact e.not_ge (hz.trans h)

theorem edge_below (hp : p.Fits ⊤) (hz : p.c < z) : hp.edge z < z := by
  rcases le_or_gt z p.d with e|e
  · obtain ⟨i,hi,he⟩ := hp.crosses z hz e
    exact (hp.edge_le he).trans_lt hi
  · exact (hp.edge_dom z).trans_lt e

def trim (hp : p.Fits ⊤) (z : O) : Face O := ⟨hp.edge z,p.c,fun i => clip z (p.f i)⟩

theorem trim_fits (hp : p.Fits ⊤) (hz : p.c < z) : (hp.trim z).Fits z := by
  refine ⟨hp.edge_above hz.le,hp.edge_below hz,?_,?_,?_,?_,?_⟩
  · intro i hi
    have h := hp.edge_lt.mp hi
    exact (clip_lt h).trans_lt h
  · intro i hi
    exact clip_ge (le_of_not_gt fun h => hi.not_gt (hp.edge_lt.mpr h))
  · intro i hi
    change clip z (p.f i) = i
    rw [hp.fixed i hi,clip_lt (hi.trans hz)]
  · intro i j hij hj
    change clip z (p.f i) < clip z (p.f j)
    rw [clip_lt (hp.edge_lt.mp (hij.trans hj)),clip_lt (hp.edge_lt.mp hj)]
    exact hp.mono i j hij (hj.trans_le (hp.edge_dom _))
  · intro y hy e
    obtain ⟨i,hi,he⟩ := hp.crosses y hy (e.trans (hp.edge_dom _))
    exact ⟨i,hi,he.trans_eq (clip_lt (hp.edge_lt.mp (hi.trans_le e))).symm⟩

theorem trim_top (hp : p.Fits ⊤) : hp.trim ⊤ = p := by
  refine Tree.face_ext (le_antisymm (hp.edge_dom _) (le_of_not_gt ?_)) rfl (fun i => clip_top _)
  intro h
  exact (hp.edge_spec _).not_gt (hp.into _ h)

theorem id_le (hp : p.Fits ⊤) (i : O) : i ≤ p.f i := by
  induction i using (show WellFounded ((· < ·) : O → O → Prop) from wellFounded_lt).induction with
  | h i ih =>
    rcases lt_or_ge i p.d with e|e
    · exact le_of_not_gt fun l => (hp.mono _ _ l e).not_ge (ih _ l)
    · rw [hp.stop i e]; exact le_top

end Face.Fits

namespace Tree
variable {a : Tree O} {z i : O}
theorem Good.crit_clip (ha : Good a) (z : O) : (cut z a).crit = clip z a.crit := by
  rcases lt_or_ge a.crit z with h|h
  · rw [ha.cut_crit h,clip_lt h]
  · rw [ha.cut_eq.mpr h,unit_crit,clip_ge h]

theorem Good.act_clip (ha : Good a) (hi : i < z) : (cut z a).act i = clip z (a.act i) := by
  rcases lt_or_ge a.crit z with hz|hz
  · rcases lt_or_ge (a.act i) z with h|h
    · have d : i < a.dom := by
        apply lt_of_not_ge
        intro e; rw [ha.stop e] at h; exact not_top_lt h
      exact ((ha.view z).act hz _ (((ha.view z).dom hz i).mpr ⟨d,h⟩)).trans (clip_lt h).symm
    · have d : (cut z a).dom ≤ i :=
        le_of_not_gt fun l => h.not_gt ((((ha.view z).dom hz i).mp l).2)
      exact ((ha.trunc z).stop d).trans (clip_ge h).symm
  · rw [ha.cut_eq.mpr hz,unit_act]
    by_cases ne : a = E
    · rw [ne,unit_act,clip_lt hi]
    have eq : a.act i = i := (ha.check ne).fits.fixed i (hi.trans_le hz)
    rw [eq,clip_lt hi]

end Tree
end ThreeHuge
