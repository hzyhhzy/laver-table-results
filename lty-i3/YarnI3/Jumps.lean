import YarnI3.Limit

/-!
Arbitrary jumps characterize well-foundedness. This is stronger than termination
of the deterministic run with the next stage always exactly one higher.
-/
namespace YarnI3.Tower
variable (T : Tower)

/-- A jump followed by a single subtraction. The equation precludes truncation at zero. -/
def Jump (q p : Coord) : Prop :=
  p.1 < q.1 ∧ T.push p.1 q.1 p.2 = q.2 + 1

theorem jump_lt {q p : Coord} (h : T.Jump q p) :
    T.lt (T.pt q.1 q.2) (T.pt p.1 p.2) := by
  rw [T.stage_eq (Nat.le_of_lt h.1) p.2,h.2]
  exact (T.at_lt _).mpr (Nat.lt_succ_self _)

theorem jumps_wf (wf : WellFounded T.lt) : WellFounded T.Jump :=
  wf_pull wf (fun p : Coord => T.pt p.1 p.2) (fun h => T.jump_lt h)

theorem jump_covers {a : T.Point} {i b : Nat} (h : T.lt a (T.pt i b)) :
    ∃ q, T.Jump q (i,b) ∧ (a = T.pt q.1 q.2 ∨ T.lt a (T.pt q.1 q.2)) := by
  obtain ⟨j,y,rfl⟩ := T.repr a
  let t := max (i+1) j
  have p : i < t := Nat.le_max_left _ _
  have k : j ≤ t := Nat.le_max_right _ _
  have l : T.push j t y < T.push i t b := Before.atStage h k (Nat.le_of_lt p)
  refine ⟨(t,T.push i t b - 1),⟨p,?_⟩,?_⟩
  · change T.push i t b = T.push i t b - 1 + 1
    omega
  · rw [T.stage_eq k y]
    exact (Nat.eq_or_lt_of_le (show T.push j t y ≤ T.push i t b - 1 by omega)).imp
      (congrArg (T.pt t)) (T.at_lt t).mpr

theorem wf_iff_jumps : WellFounded T.lt ↔ WellFounded T.Jump := by
  refine ⟨T.jumps_wf, fun wf => ?_⟩
  have acc (p : Coord) : Acc T.lt (T.pt p.1 p.2) := by
    induction p using wf.induction with
    | h p ih =>
      constructor
      intro a l
      obtain ⟨q,k,e|e⟩ := T.jump_covers l
      · exact e.symm ▸ ih q k
      exact (ih q k).inv e
  constructor
  intro a
  obtain ⟨i,b,rfl⟩ := T.repr a
  exact acc (i,b)

theorem wf_iff_no_run : WellFounded T.lt ↔
    ∀ p : Nat → Coord, (∀ i, T.Jump (p (i+1)) (p i)) → False :=
  T.wf_iff_jumps.trans ⟨no_infinite, wf_by_chains⟩

/-- A reading by compatible sequences in a well-order (e.g. actual critical points).
No hypothesis about order comparisons between different stages is needed. -/
structure Reading (B : WO) where
  γ : Nat → Nat → B.α
  increasing : ∀ i {x y}, x < y → B.rel (γ i x) (γ i y)
  coherent : ∀ i b, γ i b = γ (i+1) (T.row i b)

namespace Reading
variable {T} {B : WO} (R : T.Reading B)

theorem push_eq {i t} (k : i ≤ t) (x) : R.γ i x = R.γ t (T.push i t x) := by
  induction k with
  | refl => rw [push_refl]
  | step l ih => rw [T.push_step l]; exact ih.trans (R.coherent _ _)

def read : T.Point → B.α :=
  Quotient.lift (fun x : Coord => R.γ x.1 x.2) (by
    rintro x y ⟨t,h,k,e⟩
    unfold val at e
    exact (R.push_eq h x.2).trans ((congrArg (R.γ t) e).trans (R.push_eq k y.2).symm))

theorem read_lt {x y : T.Point} (l : T.lt x y) : B.rel (R.read x) (R.read y) := by
  induction x,y using Quotient.inductionOn₂ with
  | _ p q =>
    obtain ⟨t,h,k,e⟩ := l
    change B.rel (R.γ p.1 p.2) (R.γ q.1 q.2)
    rw [R.push_eq h,R.push_eq k]
    exact R.increasing _ e

include R in
theorem wf : WellFounded T.lt := wf_pull B.wf R.read (fun l => R.read_lt l)

def embed : WO.Emb (T.order R.wf) B := ⟨R.read, fun l => R.read_lt l⟩

end Reading

/-- A different ordinal reading is allowed at each cutoff, as in a scheme
of segment axioms. -/
structure SegmentReading (i b : Nat) (B : WO) where
  γ : ∀ t, i ≤ t → ∀ x, x < T.push i t b → B.α
  increasing : ∀ t h x y hx hy, x < y → B.rel (γ t h x hx) (γ t h y hy)
  coherent : ∀ t h x hx hy, γ t h x hx = γ (t+1) (Nat.le.step h) (T.row t x) hy

namespace SegmentReading
variable {T} {i b : Nat} {B : WO} (R : T.SegmentReading i b B)

theorem keep {s t} (g : i ≤ s) (k : s ≤ t) {x} (p : x < T.push i s b) :
    T.push s t x < T.push i t b := by
  rw [← T.push_comp g k]
  exact T.push_strict _ _ p

theorem push_eq {s t} (g : i ≤ s) (k : s ≤ t) {x} (p : x < T.push i s b) :
    R.γ s g x p = R.γ t (Nat.le_trans g k) (T.push s t x) (keep g k p) := by
  have eq {t x y} (ht : i ≤ t) (e : x = y) (px : x < T.push i t b) (py : y < T.push i t b) :
      R.γ t ht x px = R.γ t ht y py := by subst y; rfl
  induction k with
  | refl => exact eq g (T.push_refl _ _).symm _ _
  | step k ih =>
    have l := T.push_step k x
    have h := keep g (Nat.le.step k) p
    have u := h
    rw [l] at u
    exact ih.trans ((R.coherent _ _ _ _ u).trans (eq _ l.symm _ _))

include R in
theorem acc_below : Acc T.lt (T.pt i b) := by
  have aux (v : B.α) : ∀ t (k : i ≤ t) x (p : x < T.push i t b),
      R.γ t k x p = v → Acc T.lt (T.pt t x) := by
    induction v using B.wf.induction with
    | h v ih =>
      rintro t k x p rfl
      constructor
      intro a l
      obtain ⟨j,y,rfl⟩ := T.repr a
      let s := max t j
      have ts : t ≤ s := Nat.le_max_left _ _
      have js : j ≤ s := Nat.le_max_right _ _
      have cmp : T.push j s y < T.push t s x := Before.atStage l js ts
      have z := keep k ts p
      have u := Nat.lt_trans cmp z
      rw [T.stage_eq js y]
      refine ih (R.γ s (Nat.le_trans k ts) _ u) ?_ _ _ _ _ rfl
      rw [R.push_eq k ts p]
      exact R.increasing _ _ _ _ _ _ cmp
  constructor
  intro a l
  obtain ⟨j,y,rfl⟩ := T.repr a
  let s := max i j
  have is_ : i ≤ s := Nat.le_max_left _ _
  have js : j ≤ s := Nat.le_max_right _ _
  have p : T.push j s y < T.push i s b := Before.atStage l js is_
  rw [T.stage_eq js y]
  exact aux _ _ is_ _ p rfl

end SegmentReading

theorem wf_of_segments (i : Nat) (supply : ∀ b, ∃ (d : Nat) (B : WO),
    b ≤ d ∧ Nonempty (T.SegmentReading i d B)) : WellFounded T.lt := by
  constructor
  intro a
  obtain ⟨b,l⟩ := T.cofinal i a
  obtain ⟨d,B,k,⟨r⟩⟩ := supply b
  rcases Nat.eq_or_lt_of_le k with rfl | g
  · exact r.acc_below.inv l
  exact r.acc_below.inv (T.linear.trans l ((T.at_lt _).mpr g))

end YarnI3.Tower
