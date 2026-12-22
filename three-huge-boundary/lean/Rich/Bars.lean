import Rich.Transfer

noncomputable section
open Cardinal Set
open scoped Classical
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ThreeHuge.Tree
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]
variable {a b : Tree O} {x z t : O}

variable {y : O}
theorem Good.strict (ha : Good a) (e : x < y) (u : a.act y < ⊤) : a.act x < a.act y := by
  by_cases h : a = E
  · simpa [h]
  exact (ha.check h).fits.mono _ _ e ((ha.live_iff _).mp u)
theorem Good.mon (ha : Good a) (e : x ≤ y) : a.act x ≤ a.act y := by
  rcases e.eq_or_lt with rfl|l
  · exact le_rfl
  rcases lt_or_eq_of_le (le_top : a.act y ≤ ⊤) with u|u
  · exact (ha.strict l u).le
  exact le_top.trans_eq u.symm

theorem Good.pull (ha : Good a) (e : a.act x < a.act y) : x < y :=
  lt_of_not_ge fun r => e.not_ge (ha.mon r)

theorem Good.up (ha : Good a) (e : a.crit ≤ x) (lx : x < ⊤) : x < a.act x := by
  by_contra! h
  have eq := (ha.rise x).antisymm h
  have ne : a ≠ E := fun q => (e.trans_lt lx).ne (by rw [q,unit_crit])
  have d := (ha.live_iff _).mp (eq.symm.trans_lt lx)
  have ht := (ha.check ne).fits
  let A := {y | x < y}
  have hn : A.Nonempty := ⟨a.dom,d⟩
  let z := wellFounded_lt.min A hn
  have l : x < z := wellFounded_lt.min_mem A hn
  have g : z ≤ a.dom := WellFounded.min_le wellFounded_lt (show a.dom ∈ A from d)
  obtain ⟨i,hi,k⟩ := ht.crosses _ (e.trans_lt l) g
  have r : i ≤ x := le_of_not_gt fun q => hi.not_ge
    (WellFounded.min_le wellFounded_lt (show i ∈ A from q))
  exact l.not_ge (k.trans ((ha.mon r).trans h))

private theorem bounds (a : Tree O) (x : O) : {z | ∀ i, i < x → a.act i ≤ z}.Nonempty :=
  ⟨⊤,fun _ _ => le_top⟩
def bar (a : Tree O) (x : O) : O := wellFounded_lt.min _ (bounds a x)

theorem bar_sup (a : Tree O) (x : O) : SupAt a x (bar a x) := by
  refine ⟨wellFounded_lt.min_mem _ (bounds a x),?_⟩
  intro w l
  by_contra! hn
  exact l.not_ge (WellFounded.min_le wellFounded_lt
    (show w ∈ {z | ∀ i, i < x → a.act i ≤ z} from hn))

theorem bar_le (h : ∀ i, i < x → a.act i ≤ z) : bar a x ≤ z :=
  WellFounded.min_le wellFounded_lt (show z ∈ {z | ∀ i, i < x → a.act i ≤ z} from h)

theorem SupAt.eq (h : SupAt a x z) : bar a x = z := by
  apply le_antisymm (bar_le h.bound)
  refine le_of_not_gt fun e => ?_
  obtain ⟨i,hi,l⟩ := h.cofinal _ e
  exact l.not_ge ((bar_sup a x).bound i hi)

theorem Good.bar_le_act (ha : Good a) (x : O) : bar a x ≤ a.act x :=
  bar_le fun _ e => ha.mon e.le

theorem bar_mono (a : Tree O) (e : x ≤ y) : bar a x ≤ bar a y :=
  bar_le fun _ h => (bar_sup a y).bound _ (h.trans_le e)

theorem bar_eq (h : ∀ i, i < x → a.act i = b.act i) : bar a x = bar b x :=
  (show SupAt a x (bar b x) from by
    constructor
    · intro i hi; rw [h _ hi];exact (bar_sup b x).bound i hi
    · intro w hw
      obtain ⟨i,hi,r⟩ := (bar_sup b x).cofinal _ hw
      exact ⟨i,hi,r.trans_eq (h i hi).symm⟩).eq

theorem Rich.lub (ra : Rich a) (ha : Good a) (hb : Good b)
    (i : a.act x < ⊤) (h : a.act (bar b x) < ⊤) :
    bar (a.op b) (a.act x) = a.act (bar b x) :=
  (ra.transfer ha hb _ ((ha.live_iff _).mp i) _ ((ha.live_iff _).mp h) (bar_sup b x)).eq

/-- The application square is pointwise below the original actor. -/
theorem Rich.square (ra : Rich a) (ha : Good a) (x : O) :
    (a.op a).act x ≤ a.act x := by
  rcases lt_or_eq_of_le (le_top : a.act x ≤ ⊤) with u|e
  · rcases (ha.rise x).eq_or_lt with eq|l
    · have v := ha.op_act ha x
      rw [← eq] at v
      exact v.le
    let A := {i | x < a.act i}
    have ne : A.Nonempty := ⟨x,l⟩
    let i := wellFounded_lt.min A ne
    have e : x < a.act i := wellFounded_lt.min_mem A ne
    have v : i ≤ x := WellFounded.min_le wellFounded_lt (show x ∈ A from l)
    have w : bar a i ≤ x := bar_le fun y hy => le_of_not_gt fun k =>
      hy.not_ge (WellFounded.min_le wellFounded_lt (show y ∈ A from k))
    have f := (ha.mon v).trans_lt u
    have b := ha.mon w
    exact ((bar_sup (a.op a) _).bound _ e).trans ((ra.lub ha ha f (b.trans_lt u)).trans_le b)
  exact le_top.trans_eq e.symm

def Limit (x : O) : Prop := ∀ i, i < x → ∃ w, i < w ∧ w < x

theorem Rich.limit (ra : Rich a) (ha : Good a) (live : a.act a.crit < ⊤) :
    Limit a.crit := by
  intro i hi
  by_contra! h
  have eq : SupAt E a.crit i :=
    ⟨fun w hw => le_of_not_gt fun v => hw.not_ge (h w v),fun _ l => ⟨i,hi,l⟩⟩
  have v := ra.transfer ha unit_good _ ((ha.live_iff _).mp live) _
    (hi.trans ((ha.live_iff _).mp live)) eq
  rw [ha.op_unit,ha.fix_below hi] at v
  exact hi.not_ge (v.bound a.crit (ha.up le_rfl ((ha.rise a.crit).trans_lt live)))

theorem Good.lt_bar (ha : Good a) (l : Limit x) (e : y < x) (u : a.act x < ⊤) :
    a.act y < bar a x := by
  obtain ⟨w,l,h⟩ := l _ e
  exact (ha.strict l ((ha.mon h.le).trans_lt u)).trans_le ((bar_sup a x).bound w h)

theorem Good.bars (ha : Good a) (hb : Good b) (l : Limit x)
    (u : a.act x < ⊤) (v : b.act x < ⊤) :
    bar (a.op b) (bar a x) = bar a (bar b x) := by
  apply le_antisymm
  · apply bar_le
    intro w hw
    obtain ⟨i,hi,e⟩ := (bar_sup a x).cofinal w hw
    apply ((ha.prod hb).mon e.le).trans
    rw [ha.op_act hb]
    exact (bar_sup _ _).bound _ (hb.lt_bar l hi v)
  · apply bar_le
    intro w hw
    obtain ⟨i,hi,e⟩ := (bar_sup b x).cofinal w hw
    apply (ha.mon e.le).trans
    rw [← ha.op_act hb]
    exact (bar_sup _ _).bound _ (ha.lt_bar l hi u)

/-- An actual critical point that can still move is never obtained as a
continuous limit of a shorter source by another good actor. -/
theorem Rich.break_at (ra : Rich a) (ha : Good a) (hb : Good b)
    (live : a.act a.crit < ⊤) (eq : b.act x = a.crit) (moved : x < a.crit) :
    bar b x < a.crit := by
  have k := (ha.rise _).trans_lt live
  have u := (ha.mon ((hb.bar_le_act x).trans_eq eq)).trans_lt live
  have h := ra.lub ha hb ((ha.mon moved.le).trans_lt live) u
  have e : bar (a.op b) x = bar b x := by
    apply bar_eq
    intro i hi
    have r := ha.op_act hb i
    rw [ha.fix_below (hi.trans moved),ha.fix_below ((hb.strict hi (eq.trans_lt k)).trans_eq eq)] at r
    exact r
  rw [ha.fix_below moved,e] at h
  exact lt_of_not_ge fun q =>
    (ha.up q ((ha.rise _).trans_lt u)).ne h

end ThreeHuge.Tree
