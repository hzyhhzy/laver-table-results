import YarnI3.Supremum

/-! Direct limit over the natural numbers. All stage numbers are zero-based.
    The value of a stage map is used before any subtraction. -/
namespace YarnI3

structure Tower where
  row : Nat → Nat → Nat
  strict : ∀ i {a b}, a < b → row i a < row i b

abbrev Coord := Nat × Nat
namespace Tower
variable (T : Tower)

def push (i : Nat) : Nat → Nat → Nat
  | 0, b => b
  | t+1, b => if i ≤ t then T.row t (push i t b) else b

theorem push_id {i t b : Nat} (l : t ≤ i) : T.push i t b = b := by
  cases t with
  | zero => rfl
  | succ t => rw [push,ite_eq_right (by omega)]

theorem push_refl (i b) : T.push i i b = b := T.push_id (Nat.le_refl _)

theorem push_step {i t : Nat} (h : i ≤ t) (b : Nat) :
    T.push i (t+1) b = T.row t (T.push i t b) := by rw [push,ite_eq_left h]

theorem push_one (i b) : T.push i (i+1) b = T.row i b := by
  rw [T.push_step (Nat.le_refl _),push_refl]

theorem push_comp {i j t : Nat} (p : i ≤ j) (q : j ≤ t) (b : Nat) :
    T.push j t (T.push i j b) = T.push i t b := by
  induction q with
  | refl => rw [push_refl]
  | step q ih =>
    rw [T.push_step q,ih,T.push_step (Nat.le_trans p q)]

theorem push_strict (i t : Nat) {x y} (p : x < y) : T.push i t x < T.push i t y := by
  induction t with
  | zero => exact p
  | succ t ih =>
    rw [push,push]
    split
    · exact T.strict t ih
    exact p

theorem push_mono (i t : Nat) {x y} (l : x ≤ y) : T.push i t x ≤ T.push i t y := by
  rcases Nat.eq_or_lt_of_le l with rfl | l
  · exact Nat.le_refl _
  exact Nat.le_of_lt (T.push_strict i t l)

theorem push_gap (i t : Nat) {x y d} (l : x + d ≤ y) : T.push i t x + d ≤ T.push i t y := by
  induction d generalizing y with
  | zero => exact T.push_mono i t l
  | succ d ih =>
    have p := ih (Nat.le_refl (x+d))
    exact Nat.lt_of_le_of_lt p (T.push_strict i t (show x+d < y from l))

theorem push_ge (i t b) : b ≤ T.push i t b := by
  have p := T.push_gap i t (Nat.le_refl (0+b))
  rw [Nat.zero_add] at p
  omega

theorem push_lt_iff (i t : Nat) {x y} : T.push i t x < T.push i t y ↔ x < y :=
  ⟨fun l => Nat.lt_of_not_ge fun h => Nat.not_le_of_lt l (T.push_mono i t h), T.push_strict i t⟩

theorem push_eq_iff (i t : Nat) {x y} : T.push i t x = T.push i t y ↔ x = y := by
  refine ⟨fun e => ?_, congrArg _⟩
  rcases Nat.lt_trichotomy x y with l|l|l
  · exact (Nat.ne_of_lt (T.push_strict i t l) e).elim
  · exact l
  exact (Nat.ne_of_lt (T.push_strict i t l) e.symm).elim

def val (p : Coord) (t : Nat) := T.push p.1 t p.2

def Same (x y : Coord) : Prop :=
  ∃ t, x.1 ≤ t ∧ y.1 ≤ t ∧ T.val x t = T.val y t

def Before (x y : Coord) : Prop :=
  ∃ t, x.1 ≤ t ∧ y.1 ≤ t ∧ T.val x t < T.val y t

variable {T} {x y z w : Coord}

theorem Same.atStage (h : T.Same x y) {t} (l : x.1 ≤ t) (r : y.1 ≤ t) :
    T.val x t = T.val y t := by
  obtain ⟨s,p,q,e⟩ := h
  apply (T.push_eq_iff t (max s t)).mp
  unfold val at *
  rw [T.push_comp l (by omega),T.push_comp r (by omega),
    ← T.push_comp p (Nat.le_max_left s t),← T.push_comp q (Nat.le_max_left s t),e]

theorem Before.atStage (h : T.Before x y) {t} (l : x.1 ≤ t) (r : y.1 ≤ t) :
    T.val x t < T.val y t := by
  obtain ⟨s,p,q,e⟩ := h
  apply (T.push_lt_iff t (max s t)).mp
  unfold val at *
  rw [T.push_comp l (by omega),T.push_comp r (by omega),
    ← T.push_comp p (Nat.le_max_left s t),← T.push_comp q (Nat.le_max_left s t)]
  exact T.push_strict _ _ e

theorem Same.symm (e : T.Same x y) : T.Same y x := by
  obtain ⟨s,p,q,k⟩ := e
  exact ⟨s,q,p,k.symm⟩

theorem Same.trans (e : T.Same x y) (d : T.Same y z) : T.Same x z := by
  let t := max x.1 (max y.1 z.1)
  exact ⟨t,by omega,by omega,(e.atStage (by omega) (by omega)).trans
    (d.atStage (by omega) (by omega))⟩

theorem Before.congr (h : T.Before x y) (p : T.Same x z) (q : T.Same y w) : T.Before z w := by
  let t := max (max x.1 y.1) (max z.1 w.1)
  refine ⟨t,by omega,by omega,?_⟩
  rw [← p.atStage (by omega) (by omega),← q.atStage (by omega) (by omega)]
  exact h.atStage (by omega) (by omega)

theorem Before.trans (g : T.Before x y) (h : T.Before y z) : T.Before x z := by
  let t := max x.1 (max y.1 z.1)
  exact ⟨t,by omega,by omega,Nat.lt_trans (g.atStage (by omega) (by omega))
    (h.atStage (by omega) (by omega))⟩

variable (T)

def eqv : Setoid Coord where
  r := T.Same
  iseqv := ⟨fun p => ⟨p.1,Nat.le_refl _,Nat.le_refl _,rfl⟩,
    fun h => h.symm, fun a b => a.trans b⟩

abbrev Point := Quotient T.eqv
def pt (i b : Nat) : T.Point := Quotient.mk T.eqv (i,b)

def lt (a b : T.Point) : Prop :=
  Quotient.lift₂ T.Before
    (fun _ _ _ _ p q => propext ⟨fun h => h.congr p q,
      fun h => h.congr (Same.symm p) (Same.symm q)⟩) a b

theorem linear : Linear T.lt := by
  constructor
  · intro a
    induction a using Quotient.inductionOn with
    | _ x =>
      intro h
      exact Nat.lt_irrefl _ (Before.atStage h (Nat.le_refl _) (Nat.le_refl _))
  · intro a b c
    induction a,b,c using Quotient.inductionOn₃ with
    | _ x y z => exact fun g h => Before.trans g h
  · intro a b
    induction a,b using Quotient.inductionOn₂ with
    | _ x y =>
      let t := max x.1 y.1
      rcases Nat.lt_trichotomy (T.val x t) (T.val y t) with l|l|l
      · exact .inl ⟨t,by omega,by omega,l⟩
      · exact .inr (.inl (Quotient.sound (show T.Same x y from ⟨t,by omega,by omega,l⟩)))
      exact .inr (.inr ⟨t,by omega,by omega,l⟩)

theorem repr (a : T.Point) : ∃ i b, a = T.pt i b := by
  induction a using Quotient.inductionOn with
  | _ p => exact ⟨p.1,p.2,rfl⟩

theorem stage_eq {i j : Nat} (h : i ≤ j) (b : Nat) :
    T.pt i b = T.pt j (T.push i j b) := by
  apply Quotient.sound
  exact ⟨j,h,Nat.le_refl _,(T.push_refl j _).symm⟩

theorem step_eq (i b) : T.pt i b = T.pt (i+1) (T.row i b) := by
  simpa only [push_one] using T.stage_eq (Nat.le_succ i) b

theorem at_lt (i : Nat) {a b} : T.lt (T.pt i a) (T.pt i b) ↔ a < b := by
  constructor
  · intro h
    have k : T.push i i a < T.push i i b := Before.atStage h (Nat.le_refl i) (Nat.le_refl i)
    simpa only [push_refl] using k
  intro h
  exact ⟨i,Nat.le_refl _,Nat.le_refl _,T.push_strict i i h⟩

theorem at_eq (i : Nat) {a b} : T.pt i a = T.pt i b ↔ a = b := by
  refine ⟨fun e => ?_,congrArg _⟩
  have h : T.push i i a = T.push i i b :=
    Same.atStage (Quotient.exact e) (Nat.le_refl i) (Nat.le_refl i)
  exact (T.push_eq_iff _ _).mp h

theorem cofinal (i : Nat) (a : T.Point) : ∃ b, T.lt a (T.pt i b) := by
  obtain ⟨j,x,rfl⟩ := T.repr a
  let t := max i j
  let y := T.push j t x
  refine ⟨y+1, t,by omega,by omega,?_⟩
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self y) (T.push_ge i t _)

def order (wf : WellFounded T.lt) : WO := ⟨T.Point,T.lt,T.linear,wf⟩

/-- The fixed stage in this criterion is arbitrary. -/
theorem strict_iff {I : Type} (D : I → WO) (wf : WellFounded T.lt) (i : Nat) :
    WO.typeOf (WO.sup D) < WO.typeOf (T.order wf) ↔
      ∃ b, ∀ p, D p ≤ (T.order wf).cut (T.pt i b) := by
  rw [WO.type_lt, WO.sup_lt_iff]
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨b,k⟩ := T.cofinal i x
    exact ⟨b,fun p => WO.le_trans (h p)
      ⟨⟨fun a => ⟨a.val,T.linear.trans a.property k⟩,fun m => m⟩⟩⟩
  exact fun ⟨b,h⟩ => ⟨_,h⟩

end Tower
end YarnI3
