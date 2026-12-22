import Almost.Profile

noncomputable section
open Cardinal Set
open scoped Classical
set_option linter.unusedSectionVars false
namespace ThreeHuge.Almost.Tower
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]

open Tree Seed Seed.Obj
variable {V : Seed O} (T : Tower V)

def J (t : O) : Face V.Ord :=
  ⟨T.bar t,T.bar T.k,fun a => if a < T.bar t then V.j (T.unbar a) else ⊤⟩

variable {t : O}
theorem ju {i : O} (h : i < t) : (T.J t).f (T.bar i) = V.j i := by
  change (if T.bar i < T.bar t then V.j (T.unbar (T.bar i)) else ⊤) = _
  rw [if_pos (T.mono h),T.back]

theorem joff {a : V.Ord} (h : T.bar t ≤ a) : (T.J t).f a = ⊤ := if_neg h.not_gt

theorem fit_j (ht : T.n ≤ t) (ts : t < V.s) : (T.J t).Fits ⊤ := by
  have mt := T.mn.trans_le ht
  have lt := T.lm.trans mt
  have kt := T.kl.trans lt
  have kb := T.mono kt
  have te := T.mono (ts.trans T.endpt.lt)
  refine ⟨kb.le,te.trans_eq T.bar_top,?_,fun _ h => T.joff h,?_,?_,?_⟩
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := T.before ts hi
    rw [T.ju hx]
    exact (j_mono V) ((hx.trans ts).trans T.endpt.lt)
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := T.before (kt.trans ts) hi
    exact (T.ju (hx.trans kt)).trans (T.fixed hx).symm
  · intro i j hi hj
    obtain ⟨y,hy,rfl⟩ := T.before ts hj
    obtain ⟨x,hx,rfl⟩ := T.before (hy.trans ts) hi
    rw [T.ju hy,T.ju (hx.trans hy)]
    exact (j_mono V) hx
  · intro z h zt
    rcases le_or_gt z (T.bar T.l) with a|a
    · exact ⟨T.bar T.k,h,a.trans_eq (T.bar_l.trans (T.ju kt).symm)⟩
    rcases le_or_gt z (T.bar T.m) with b|b
    · exact ⟨T.bar T.l,a,b.trans_eq (T.bar_m.trans (T.ju lt).symm)⟩
    exact ⟨T.bar T.m,b,(zt.trans (T.mono ts).le).trans_eq (T.bar_s.trans (T.ju mt).symm)⟩

theorem j_cut (ts : t < V.s) (a : V.Ord) :
    a < T.bar t ↔ (T.J t).f a < V.j t := by
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := T.before ts h
    rw [T.ju hi]; exact j_mono V hi
  · intro h
    by_contra! e
    rw [T.joff e] at h
    exact not_top_lt h

theorem j_lower (ts : t < V.s) {z : O} (zt : z ≤ t) (a : V.Ord) :
    a < T.bar z ↔ (T.J t).f a < V.j z := by
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := T.before (zt.trans_lt ts) h
    rw [T.ju (hi.trans_le zt)]; exact j_mono V hi
  · intro h
    have e := (T.j_cut ts a).mpr (h.trans_le ((j_mono V).monotone zt))
    obtain ⟨i,hi,rfl⟩ := T.before ts e
    rw [T.ju hi] at h
    exact T.mono ((j_mono V).lt_iff_lt.mp h)

theorem inside (ht : T.n ≤ t) (ts : t < V.s) :
    ∃ p : V.Obj (Face O), profile p = T.J t :=
  encode_face (q:=T.J t) (T.small_below ts) (T.fit_j ht ts).stop

theorem before_n {t : O} (ts : t < V.s) : T.bar t < V.j T.n :=
  (T.lt_m ts).trans (j_mono V T.mn)

theorem below_J {t : O} (ht : T.n ≤ t) : T.bar T.k < V.j t :=
  (T.mono (T.kl.trans T.lm)).trans_le
    (T.bar_m.trans_le ((j_mono V).monotone ((T.lm.trans T.mn).le.trans ht)))

end ThreeHuge.Almost.Tower
