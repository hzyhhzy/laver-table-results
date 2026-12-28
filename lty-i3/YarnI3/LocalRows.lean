import YarnI3.Conjugation

/-! Algebra of local endomorphisms, including the case in which the
critical position reaches the new cap. -/
namespace YarnI3.Scene
open YarnI3.Dyadic F1PA F1PA.Machine F1PA.Machine.Ray LTF.HUGE.Finite
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8500
variable {H : Periods} {W : Scene H} {i j k l : W.Ix} {x y : Nat}

abbrev Local (W : Scene H) (i : W.Ix) := W.Route i i

namespace Route
variable (D : W.Route i j) (E : W.Route j k) (F : W.Route k l)
  (L M : W.Local i)

theorem ext {D D' : W.Route i j} (h : D.arrow.row = D'.arrow.row) : D = D' := by
  have e := Dir.ext (D := D.arrow) (E := D'.arrow) h
  cases D
  cases D'
  congr

theorem assoc : (D.thenDo E).thenDo F = D.thenDo (E.thenDo F) :=
  ext (congrArg Dir.row (D.arrow.assoc E.arrow F.arrow W.total))

@[simp] theorem id_first : (refl i).thenDo D = D :=
  ext (congrArg Dir.row (D.arrow.identity_left W.total))

@[simp] theorem id_last : D.thenDo (refl j) = D :=
  ext (congrArg Dir.row D.arrow.identity_right)

theorem nondecreasing (p : D.go x < W.cap j) : x ≤ D.go x := by
  have u : x < W.cap j :=
    Nat.lt_of_le_of_lt ((yarn H).push_ge _ _ _) (D.arrow.go_low W.total p)
  exact pa_le.mp (expansive D.arrow.raw.vt (pa_le.mpr (Nat.le_of_lt u)))

def raise : W.Local j := row j (D.arrow.applyRow L.arrow.row L.arrow.valid)
  (D.arrow.applied_valid L.arrow.valid)

theorem exchange : L.thenDo D = D.thenDo (D.raise L) :=
  ext (congrArg Dir.row (D.arrow.after_local L.arrow.valid))

theorem raise_chain : (D.thenDo E).raise L = E.raise (D.raise L) :=
  ext (D.arrow.apply_compose E.arrow W.total L.arrow.valid)

theorem raise_go (x : Nat) : (D.raise L).go (D.go x) = D.go (L.go x) := by
  rw [← chain,← D.exchange,chain]

theorem as_row : L = row i L.arrow.row L.arrow.valid := ext rfl

theorem as_act (x : Nat) : L.go x = act (W.cap i) L.arrow.row x :=
  (congrArg (fun Q : W.Local i => Q.go x) L.as_row).trans (at_row L.arrow.valid _)

theorem local_total : L.arrow.raw.total = L.arrow.row := by
  change comp (size (W.cap i)) L.arrow.row (Trail (W.cap i) _ _) = _
  rw [trail_refl,unitR L.arrow.valid]

theorem raised_row :
    (L.raise M).arrow.row = star (size (W.cap i)) L.arrow.row M.arrow.row := by
  change star (size (W.cap i)) L.arrow.raw.total (recode (W.cap i) M.arrow.valid) = _
  rw [local_total,(recode_spec _ M.arrow.valid).unique (Residue.start M.arrow.valid)]

theorem local_comp :
    (L.thenDo M).arrow.row = comp (size (W.cap i)) M.arrow.row L.arrow.row := by
  change comp (size (W.cap i)) M.arrow.row
    (star _ (Trail (W.cap i) _ _) (recode (W.cap i) L.arrow.valid)) = _
  rw [trail_refl,(recode_spec _ L.arrow.valid).unique (Residue.start L.arrow.valid),
    top L.arrow.valid]

theorem raise_id : (refl i).raise L = L := by
  apply ext
  rw [raised_row]
  exact top L.arrow.valid

theorem congr_raise {x y} {p : Valid (size (W.cap i)) x} {q : Valid (size (W.cap i)) y}
    (h : x = y) : D.arrow.applyRow x p = D.arrow.applyRow y q := by
  subst y
  rfl

theorem distribute : D.raise (L.raise M) = (D.raise L).raise (D.raise M) := by
  apply ext
  rw [raised_row]
  have e := D.arrow.distribute W.total L.arrow.valid M.arrow.valid
  exact (D.congr_raise (p := (L.raise M).arrow.valid) (q := legal L.arrow.valid M.arrow.valid)
    (L.raised_row M)).trans e

theorem raise_comp : D.raise (L.thenDo M) = (D.raise L).thenDo (D.raise M) := by
  apply ext
  rw [local_comp]
  have e := D.arrow.distribute_comp W.total M.arrow.valid L.arrow.valid
  exact (D.congr_raise (p := (L.thenDo M).arrow.valid) (q := cvalid M.arrow.valid L.arrow.valid)
    (L.local_comp M)).trans e

def crit := height L.arrow.row
theorem crit_le : L.crit ≤ W.cap i := pa_le.mp (bound L.arrow.valid)

theorem low (l : x < L.crit) : L.go x = x := (L.as_act x).trans (fixed L.arrow.valid l)

theorem fixes_iff (l : x ≤ W.cap i) : L.Fixes x ↔ x ≤ L.crit := by
  constructor
  · intro f
    apply Nat.le_of_not_lt
    intro q
    have m := f _ q
    rw [as_act] at m
    exact Nat.lt_irrefl _ ((fixed_iff L.arrow.valid (Nat.lt_of_lt_of_le q l)).mp m)
  exact fun g _ p => L.low (Nat.lt_of_lt_of_le p g)

theorem lift_crit : (D.raise L).crit = D.go L.crit := by
  change height (star _ D.arrow.raw.total (recode (W.cap j) L.arrow.valid)) = _
  have h := recode_spec (W.cap j) L.arrow.valid
  rw [crit_app D.arrow.raw.vt h.1]
  rcases Nat.lt_or_ge L.crit (W.cap j) with t|t
  · have live : height (recode (W.cap j) L.arrow.valid) < W.cap j := by
      apply Nat.lt_of_not_ge
      intro no
      exact Nat.not_le_of_lt t (pa_le.mp ((res_height h (pa_le.mpr (Nat.le_refl _))).mpr
        (pa_le.mpr no)))
    rw [← res_height_eq h live]
    rfl
  have c := recode_critical L.arrow.valid (pa_le.mpr t) (pa_le.mpr (Nat.le_refl (W.cap j)))
  rw [sink_above D.arrow.raw.vt (pa_le.mp c)]
  exact (sink_above D.arrow.raw.vt t).symm

theorem transport_fix (f : L.Fixes x) (l : x ≤ W.cap i) : (D.raise L).Fixes (D.go x) := by
  apply ((D.raise L).fixes_iff (D.arrow.go_limit _)).mpr
  rw [D.lift_crit]
  exact D.mono ((L.fixes_iff l).mp f)

theorem fixed_self (p : L.go x ≤ x) (q : x < W.cap i) : L.Fixes x := by
  have e := Nat.le_antisymm p (L.nondecreasing (Nat.lt_of_le_of_lt p q))
  rw [L.as_act] at e
  exact (L.fixes_iff (Nat.le_of_lt q)).mpr (Nat.le_of_lt ((fixed_iff L.arrow.valid q).mp e))

end Route
end
end YarnI3.Scene
