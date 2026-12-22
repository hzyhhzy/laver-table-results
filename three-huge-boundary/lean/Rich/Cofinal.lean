import Rich.Bars

noncomputable section
open Cardinal Set
open scoped Classical
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ThreeHuge.Tree
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]
variable {a b : Tree O} {x z t : O}

theorem Limit.image (v : Limit x) (ha : Good a) (u : a.act x < ⊤) :
    Limit (bar a x) := by
  intro i hi
  obtain ⟨j,hj,l⟩ := (bar_sup a x).cofinal _ hi
  exact ⟨a.act j,l,ha.lt_bar v hj u⟩

theorem Limit.map (v : Limit x) (ra : Rich a) (ha : Good a) (u : a.act x < ⊤) :
    Limit (a.act x) := by
  have s : SupAt E x x := ⟨fun _ h => h.le,fun w h => by
    obtain ⟨z,l,hz⟩ := v w h;exact ⟨z,hz,l⟩⟩
  have r := ra.transfer ha unit_good _ ((ha.live_iff _).mp u) _ ((ha.live_iff _).mp u) s
  rw [ha.op_unit] at r
  intro i hi
  obtain ⟨z,hz,k⟩ := r.cofinal _ hi
  exact ⟨z,k,hz⟩

theorem bar_comp {c : Tree O} (ha : Good a) (hb : Good b) (l : Limit x)
    (ub : b.act x < ⊤) (eq : ∀ i, i < x → c.act i = a.act (b.act i)) :
    bar c x = bar a (bar b x) := by
  apply le_antisymm
  · apply bar_le
    intro i hi
    rw [eq _ hi]
    exact (bar_sup a _).bound _ (hb.lt_bar l hi ub)
  · apply bar_le
    intro w hw
    obtain ⟨i,hi,k⟩ := (bar_sup b _).cofinal _ hw
    exact (ha.mon k.le).trans ((eq _ hi).symm.trans_le ((bar_sup c x).bound i hi))

theorem Rich.gap (ra : Rich a) (ha : Good a) (rb : Rich b) (hb : Good b)
    (h : x = b.crit) (moved : x < a.act x) (u : a.act (b.act x) < ⊤) :
    bar a x < a.act x := by
  have e := ha.op_crit hb
  rw [← h] at e
  rw [←e] at moved ⊢
  apply (ra.prod ha rb hb).break_at (ha.prod hb) ha _ e.symm moved
  rwa [e,ha.op_act hb]

theorem Good.liveUnder (ha : Good a) (v : a.act x < ⊤) : x < ⊤ := (ha.rise x).trans_lt v

end ThreeHuge.Tree
