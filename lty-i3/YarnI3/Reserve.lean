import YarnI3.Jumps

/-!
A finite, adaptive test for a uniform ordinal bound.

At time t a reader inspects pairs f(j), f(j+1) for j ≤ d(t).
It can request a later stage large enough for all their certificates.
Before the jump, reserve d(t)+1 predecessors in the *source* stage.
This differs from the one-unit loss of the fixed program in F1Segments.
The descent in the simulated order is extended only as far as requested.
-/
namespace YarnI3
namespace Tower

structure Budget (T : Tower) where
  floor : Nat → Nat
  depth : Nat → Nat
  affordable : ∀ t, depth t + 1 ≤ floor t + 1
  arbitrarilyLate : ∀ t n, ∃ v, t < v ∧ n ≤ depth v
  aligned : ∀ t, T.row t (floor t) = floor (t+1)

namespace Budget
variable {T : Tower} (P : T.Budget)

def cost (t : Nat) := P.depth t + 1

/-- The decrement is paid before applying the transition maps. -/
def next (t b v : Nat) := T.push t v (b - P.cost t)

theorem enabled {t b} (l : P.floor t < b) : 0 < P.cost t ∧ P.cost t ≤ b :=
  ⟨Nat.zero_lt_succ _,Nat.le_trans (P.affordable t) l⟩

theorem lower {t b v} (h : P.floor t < b) (k : t ≤ v) :
    T.lt (T.pt v (P.next t b v)) (T.pt t b) := by
  unfold next
  rw [← T.stage_eq k]
  have o := P.enabled h
  exact (T.at_lt t).mpr (by omega)

theorem transport {t v} (l : t ≤ v) : T.push t v (P.floor t) = P.floor v := by
  induction l with
  | refl => rw [push_refl]
  | step l ih => rw [T.push_step l,ih,P.aligned]

theorem cap (t b v) : P.next t b v + P.cost t ≤ T.push t v (b + (P.cost t - b)) := by
  apply T.push_gap
  omega

theorem loss {t b} (v) (h : P.floor t < b) : P.next t b v + P.cost t ≤ T.push t v b :=
  T.push_gap _ _ (Nat.le_of_eq (Nat.sub_add_cancel (P.enabled h).2))

/-- The slack for the protected coordinate comes from the source column,
not from assuming growth in a particular target table. -/
theorem protected_prefix {t b v u} (l : t ≤ v) (hu : P.floor t ≤ u)
    (room : u + P.cost t < b) :
    P.floor v ≤ T.push t v u ∧ T.push t v u < P.next t b v := by
  constructor
  · rw [← P.transport l]
    exact T.push_mono _ _ hu
  exact T.push_strict _ _ (by omega)

theorem retained {t b v u} (l : t ≤ v) (hu : P.floor t ≤ u)
    (room : u + P.cost t < b) : P.floor v < P.next t b v :=
  let p := P.protected_prefix l hu room
  Nat.lt_of_le_of_lt p.1 p.2

/-- A certificate bound may depend arbitrarily on the index and the two entries.
Only the finite requested prefix can influence legality of a jump. -/
def Legal {X : Type} (need : Nat → X → X → Nat) (f : Nat → X) (t v : Nat) :=
  t < v ∧ P.depth t < P.depth v ∧ ∀ i, i ≤ P.depth t → need i (f i) (f (i+1)) ≤ P.depth v

theorem choose_later {X : Type} (need : Nat → X → X → Nat) (f : Nat → X) (t : Nat) :
    ∃ v, P.Legal need f t v := by
  have bound (n : Nat) : ∃ m, ∀ i, i ≤ n → need i (f i) (f (i+1)) ≤ m := by
    induction n with
    | zero =>
      refine ⟨need 0 (f 0) (f 1), fun i h => ?_⟩
      rw [show i = 0 by omega]; exact Nat.le_refl _
    | succ n ih =>
      obtain ⟨m,hm⟩ := ih
      refine ⟨max m (need (n+1) (f (n+1)) (f (n+2))),fun i l => ?_⟩
      rcases Nat.eq_or_lt_of_le l with rfl|k
      · exact Nat.le_max_right _ _
      exact Nat.le_trans (hm i (Nat.le_of_lt_succ k)) (Nat.le_max_left _ _)
  obtain ⟨m,hm⟩ := bound (P.depth t)
  obtain ⟨v,l,g⟩ := P.arbitrarilyLate t (max (P.depth t + 1) m)
  exact ⟨v,l,by omega,fun i h => Nat.le_trans (hm _ h) (by omega)⟩

/-- A trace is finite. The function carries the finite prefix already read,
and its values beyond the last read position are irrelevant. -/
inductive Trace {X : Type} (r : X → X → Prop) (need : Nat → X → X → Nat)
    (s b₀ : Nat) : Nat → Nat → Nat → (Nat → X) → Prop where
  | start (f) : Trace r need s b₀ s b₀ 0 f
  | extend {t b n f g v}
      (prev : Trace r need s b₀ t b n f)
      (live : P.floor t < b)
      (agree : ∀ j, j ≤ n → f j = g j)
      (good : ∀ j, j ≤ P.depth t → r (g (j+1)) (g j))
      (advance : P.Legal need g t v) :
      Trace r need s b₀ v (P.next t b v) (P.cost t) g

variable {P} {X : Type} {r : X → X → Prop} {need : Nat → X → X → Nat}
  {s b₀ t b n : Nat} {f : Nat → X}

theorem Trace.info (p : P.Trace r need s b₀ t b n f) :
    n ≤ P.depth t ∧ ∀ i, i < n → r (f (i+1)) (f i) := by
  cases p with
  | start => exact ⟨Nat.zero_le _,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | extend _ _ _ g q => exact ⟨q.2.1,fun i l => g i (Nat.le_of_lt_succ l)⟩

theorem Trace.start_le (p : P.Trace r need s b₀ t b n f) : s ≤ t := by
  induction p with
  | start => exact Nat.le_refl _
  | extend _ _ _ _ q ih => exact Nat.le_trans ih (Nat.le_of_lt q.1)

theorem Trace.bound (p : P.Trace r need s b₀ t b n f) : b ≤ T.push s t b₀ := by
  induction p with
  | start => rw [push_refl]; exact Nat.le_refl _
  | extend pre _ _ _ q ih =>
    rw [← T.push_comp pre.start_le (Nat.le_of_lt q.1)]
    exact T.push_mono _ _ (Nat.le_trans (Nat.sub_le ..) ih)

variable (P)
def Terminal (r : X → X → Prop) (need : Nat → X → X → Nat) (s b₀ : Nat) : Prop :=
  ∃ t b n f, P.Trace r need s b₀ t b n f ∧ b ≤ P.floor t

/-- Simulation at a point pays for an arbitrary finite block of actual
predecessors. Previous values, including the joining entry, are untouched. -/
theorem pay (wf : WellFounded T.lt) {D : WO} {t b n : Nat}
    {f : Nat → D.α} (good : ∀ i, i < n → D.rel (f (i+1)) (f i))
    (rank : WO.Fits (T.order wf) D (T.pt t b) (f n)) (d : Nat) (h : d ≤ b) :
    ∃ g : Nat → D.α, (∀ j, j ≤ n → f j = g j) ∧
      (∀ j, j < n+d → D.rel (g (j+1)) (g j)) ∧
      WO.Fits (T.order wf) D (T.pt t (b-d)) (g (n+d)) := by
  induction d with
  | zero => exact ⟨f,fun _ _ => rfl,good,rank⟩
  | succ d ih =>
    obtain ⟨g,eq,l,rk⟩ := ih (by omega)
    obtain ⟨y,k,o⟩ := @WO.Fits.down (T.order wf) D _ (T.pt t (b-(d+1))) _ rk ((T.at_lt t).mpr (show b-(d+1) < b-d by omega))
    let g' := fun j => if j ≤ n+d then g j else y
    have low j (hj : j ≤ n+d) : g' j = g j := ite_eq_left hj
    have hit : g' (n+d+1) = y := ite_eq_right (by omega)
    refine ⟨g',fun j p => (eq j p).trans (low j (by omega)).symm,?_,?_⟩
    · intro j hj
      rcases Nat.eq_or_lt_of_le (show j ≤ n+d by omega) with e|e
      · subst j; rw [hit,low _ (Nat.le_refl _)]; exact k
      rw [low _ e,low _ (Nat.le_of_lt e)]
      exact l j e
    · rw [← Nat.add_assoc,hit]
      exact o

theorem force_terminal (wf : WellFounded T.lt) (D : WO) (req : Nat → D.α → D.α → Nat)
    {s b₀ t b n : Nat} {f : Nat → D.α}
    (tr : P.Trace D.rel req s b₀ t b n f)
    (rank : WO.Fits (T.order wf) D (T.pt t b) (f n)) :
    P.Terminal D.rel req s b₀ := by
  suffices ∀ a : T.Point, ∀ t b n f, P.Trace D.rel req s b₀ t b n f →
      WO.Fits (T.order wf) D a (f n) → a = T.pt t b → P.Terminal D.rel req s b₀ from
    this _ t b n f tr rank rfl
  intro a
  induction a using wf.induction with
  | h a ih =>
    rintro t b n f tr rank rfl
    rcases Nat.lt_or_ge (P.floor t) b with l|l
    · have inf := tr.info
      let d := P.cost t - n
      have hn : n + d = P.cost t := by unfold d cost; have := inf.1; omega
      obtain ⟨g,eq,desc,rg⟩ := pay wf inf.2 rank d (Nat.le_trans (Nat.sub_le ..) (P.enabled l).2)
      rw [hn] at desc rg
      obtain ⟨v,k⟩ := P.choose_later req g t
      have step := tr.extend l eq (fun j h => desc j (Nat.lt_succ_of_le h)) k
      have low := P.lower l (Nat.le_of_lt k.1)
      apply ih _ low v _ _ g step _ rfl
      unfold next
      rw [← T.stage_eq (Nat.le_of_lt k.1)]
      have q : b - P.cost t ≤ b - d := Nat.sub_le_sub_left (Nat.sub_le _ _) _
      rcases Nat.eq_or_lt_of_le q with eq'|lt'
      · rw [eq']; exact rg
      obtain ⟨u,p,k'⟩ := @WO.Fits.down (T.order wf) D _ (T.pt t (b-P.cost t)) _ rg ((T.at_lt t).mpr lt')
      exact k'.up p
    exact ⟨t,b,n,f,tr,l⟩

theorem bound_of_exclusion (wf : WellFounded T.lt) (D : WO) (req : Nat → D.α → D.α → Nat)
    (s b₀ : Nat) (no : ¬ P.Terminal D.rel req s b₀) :
    D ≤ (T.order wf).cut (T.pt s b₀) := by
  apply WO.le_iff.mpr
  intro x
  have bad : ¬ WO.Fits (T.order wf) D (T.pt s b₀) x :=
    fun h => no (P.force_terminal wf D req (.start (fun _ => x)) h)
  obtain ⟨y,l,k⟩ := WO.Fits.compare _ _ bad
  have z : WO.Fits (T.order wf) ((T.order wf).cut (T.pt s b₀)) y ⟨y,l⟩ := by
    clear k
    generalize T.pt s b₀ = a at l ⊢
    induction y using (T.order wf).wf.induction with
    | h y ih =>
      apply WO.Fits.step
      intro u g
      exact ⟨⟨u,T.linear.trans g l⟩,g,ih u g _⟩
  exact ⟨_, k.trans z⟩

end Budget
end YarnI3.Tower
