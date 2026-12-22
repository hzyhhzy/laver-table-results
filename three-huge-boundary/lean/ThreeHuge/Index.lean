import ThreeHuge.Subset

noncomputable section
open Cardinal
open scoped Classical
set_option linter.unusedSectionVars false
namespace ThreeHuge
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]

open Set
namespace Face

def Live (j : Face O) (i : O) := i < j.d ∨ i = ⊤

namespace Fits
variable {j : Face O} (h : j.Fits ⊤) {i k : O}

theorem incl (h : j.Fits ⊤) : Monotone j.f := by
  intro i k e
  rcases lt_or_ge k j.d with hk|hk
  · rcases e.eq_or_lt with l|l
    · exact le_of_eq (congrArg _ l)
    exact (h.mono i k l hk).le
  rw [h.stop _ hk]; exact le_top

theorem lt_iff (h : j.Fits ⊤) (hk : k ≤ j.d) : j.f i < j.f k ↔ i < k := by
  refine ⟨fun e => lt_of_not_ge fun l => e.not_ge (h.incl l),?_⟩
  intro e
  rcases hk.eq_or_lt with l|l
  · rw [h.stop k l.ge]; exact h.into i (e.trans_le hk)
  exact h.mono _ _ e l

theorem le_iff (h : j.Fits ⊤) (hi : i ≤ j.d) : j.f i ≤ j.f k ↔ i ≤ k := by
  rw [← not_lt,← not_lt,h.lt_iff hi]

theorem pre (h : j.Fits ⊤) {t : O} (ht : t ≤ j.d) (hi : i ∈ range j.f)
    (hl : i < j.f t) : ∃ z, z < t ∧ j.f z = i := by
  obtain ⟨z,rfl⟩ := hi
  exact ⟨z,(h.lt_iff ht).mp hl,rfl⟩

theorem index (h : j.Fits ⊤) (hi : i ∈ range j.f) : ∃ z, z ≤ j.d ∧ j.f z = i := by
  obtain ⟨z,rfl⟩ := hi
  rcases le_or_gt z j.d with e|e
  · exact ⟨z,e,rfl⟩
  · exact ⟨j.d,le_rfl,(h.stop _ le_rfl).trans (h.stop _ e.le).symm⟩

theorem inj (h : j.Fits ⊤) (hi : j.Live i) (hk : j.Live k) (he : j.f i = j.f k) : i = k := by
  rcases hi with hi|rfl <;> rcases hk with hk|rfl
  · exact le_antisymm ((h.le_iff hi.le).mp he.le) ((h.le_iff hk.le).mp he.ge)
  · exact ((h.into _ hi).ne (he.trans (h.stop _ le_top))).elim
  · exact ((h.into _ hk).ne (he.symm.trans (h.stop _ le_top))).elim
  · rfl

def down (h : j.Fits ⊤) (i : O) := if i = ⊤ then ⊤ else h.edge i

theorem narrow (h : j.Fits ⊤) {i : O} (hi : i ∈ range j.f) : j.Live (h.down i) := by
  rw [down]
  split
  · exact Or.inr rfl
  · next e =>
    obtain ⟨x,rfl⟩ := hi
    have hx : x < j.d := lt_of_not_ge fun m => e (h.stop x m)
    exact Or.inl ((h.edge_le le_rfl).trans_lt hx)

theorem up_down (h : j.Fits ⊤) (hi : i ∈ range j.f) : j.f (h.down i) = i := by
  rw [down]
  split
  · next e => exact (h.stop _ le_top).trans e.symm
  · obtain ⟨x,rfl⟩ := hi
    exact le_antisymm (h.incl (h.edge_le le_rfl)) (h.edge_spec _)

theorem down_up (h : j.Fits ⊤) (hi : j.Live i) : h.down (j.f i) = i :=
  h.inj (h.narrow (mem_range_self i)) hi (h.up_down (mem_range_self i))

end Fits

/-- Agreement of the root coordinates, including the saturation sentinel.
The height of a level uses ≤ d, while a live stored coordinate is < d or ⊤. -/
structure Across (j p q : Face O) : Prop where
  dom : q.d = j.f p.d
  crit : q.c = j.f p.c
  act : ∀ i, q.f (j.f i) = j.f (p.f i)
  liveD : j.Live p.d
  liveC : j.Live p.c
  live : ∀ i, j.Live i → j.Live (p.f i)

variable {j p q b : Face O}

theorem Across.forward (v : Across j p q) {i : O} (hi : i ∈ range j.f) : q.f i ∈ range j.f := by
  obtain ⟨k,rfl⟩ := hi
  exact ⟨p.f k,(v.act _).symm⟩

/-- Reindex a face whose coordinates are in the selection. -/
def pull (h : j.Fits ⊤) (q : Face O) : Face O :=
  ⟨h.down q.d,h.down q.c,fun i => h.down (q.f (j.f i))⟩

theorem pulled (h : j.Fits ⊤) (hd : q.d ∈ range j.f) (hc : q.c ∈ range j.f)
    (hf : ∀ i ∈ range j.f, q.f i ∈ range j.f) : Across j (pull h q) q := by
  exact ⟨(h.up_down hd).symm,(h.up_down hc).symm,
    fun i => (h.up_down (hf _ (mem_range_self i))).symm,
    h.narrow hd,h.narrow hc,fun i _ => h.narrow (hf _ (mem_range_self i))⟩

/-- Extend by arbitrary values away from the selection. -/
def push (h : j.Fits ⊤) (p : Face O) : Face O :=
  ⟨j.f p.d,j.f p.c,fun i => j.f (p.f (h.down i))⟩

theorem pushed (h : j.Fits ⊤) {t : O} (ht : t ≤ j.d) (v : p.Fits t) :
    Across j p (push h p) := by
  have hd := v.dt.trans_le ht
  refine ⟨rfl,rfl,?_,.inl hd,.inl (v.cd.trans_lt hd),?_⟩
  · intro i
    change j.f (p.f (h.down (j.f i))) = _
    rcases lt_or_ge i j.d with e|e
    · rw [h.down_up (.inl e)]
    · rw [h.stop _ e,show h.down ⊤ = ⊤ from if_pos rfl,
        v.stop _ le_top,v.stop i (hd.le.trans e)]
  · intro i _
    rcases lt_or_ge i p.d with e|e
    · exact .inl ((v.into i e).trans_le ht)
    exact .inr (v.stop _ e)

theorem Across.one (j : Face O) (h : j.Fits ⊤) : Across j Face.one Face.one :=
  ⟨(h.stop _ le_top).symm,(h.stop _ le_top).symm,fun _ => rfl,
    .inr rfl,.inr rfl,fun _ e => e⟩

theorem Across.unique (h : j.Fits ⊤) (v : Across j p q) (w : Across j b q)
    (hp : p.d < j.d) (hb : b.d < j.d) (fp : p.Fits j.d) (fb : b.Fits j.d) : p = b := by
  have hd := h.inj v.liveD w.liveD (v.dom.symm.trans w.dom)
  refine Tree.face_ext hd (h.inj v.liveC w.liveC (v.crit.symm.trans w.crit)) ?_
  intro i
  rcases lt_or_ge i j.d with e|e
  · exact h.inj (v.live _ (.inl e)) (w.live _ (.inl e)) ((v.act i).symm.trans (w.act i))
  exact (fp.stop i (hp.le.trans e)).trans (fb.stop i (hb.le.trans e)).symm

end Face
end ThreeHuge
