import ZCount

/-! Henkin chain and truth by finite decisions. -/
set_option autoImplicit false
namespace Zerm
open Room

theorem Book.stream {α} (B : Book α) (z : α) : ∃ f : Nat → α, ∀ x, ∃ n, f n = x := by
  classical
  let cond (n : Nat) (x : α) := ∃ i j, pairCode i j = n ∧ (B.page i)[j]? = some x
  refine ⟨fun n => if h : ∃ x,cond n x then Classical.choose h else z,?_⟩
  intro x
  obtain ⟨i,e⟩ := B.full x
  obtain ⟨j,s⟩ := List.mem_iff_getElem?.mp (e i (Nat.le_refl _))
  have c : ∃ y, cond (pairCode i j) y := ⟨x,i,j,rfl,s⟩
  refine ⟨pairCode i j,?_⟩
  simp only [dif_pos c]
  obtain ⟨k,l,r,t⟩ := Classical.choose_spec c
  obtain ⟨rfl,rfl⟩ := codeUnique r
  exact Option.some.inj (t.symm.trans s)

inductive Job where
  | decide (a : Syn)
  | fill (i : Nat) (a : Syn)
  | above (i j : Nat)
  | compute (c : Calc)
  | ind (i j : Nat)

def Job.book : Book Job :=
  open Book in
  (((syn.orB (nat.both syn)).orB ((nat.both nat).orB (nat.both nat))).orB calcB).via
    (fun
      | .inl (.inl (.inl a)) => .decide a
      | .inl (.inl (.inr (i,a))) => .fill i a
      | .inl (.inr (.inl (i,j))) => .above i j
      | .inl (.inr (.inr (i,j))) => .ind i j
      | .inr c => .compute c)
    (by
      intro x
      cases x with
      | decide a => exact ⟨.inl (.inl (.inl a)),rfl⟩
      | fill i a => exact ⟨.inl (.inl (.inr (i,a))),rfl⟩
      | above i j => exact ⟨.inl (.inr (.inl (i,j))),rfl⟩
      | ind i j => exact ⟨.inl (.inr (.inr (i,j))),rfl⟩
      | compute c => exact ⟨.inr c,rfl⟩)

def Job.met : Job → Room → Prop
  | .decide a => Decisions a
  | .fill i a => Filled i a
  | .above i j => AboveBoth i j
  | .compute c => Computed c
  | .ind i j => InductiveCase i j

theorem Job.dense (c : Job) : Dense c.met := by
  cases c with
  | decide a => exact decideDense a
  | fill i a => exact fillDense i a
  | above i j => exact joinDense i j
  | compute c => exact computeDense c
  | ind i j => exact indDense i j

structure Road where
  stage : Nat → Room
  goes : ∀ {i j}, i ≤ j → stage i ≼ᵣ stage j
  bars : ∀ i, (stage i).Bars
  meets : ∀ c : Job, ∃ i, c.met (stage i)

theorem roadExists (u : ∀ x, ∃ m, StableRows.Above x m) : Nonempty Road := by
  obtain ⟨B,b⟩ := Room.seed u
  obtain ⟨f,all⟩ := Job.book.stream (.ind 0 0)
  let F : Nat → Room := Nat.rec B (fun i S => Classical.choose ((f i).dense S))
  have grows (i : Nat) : F i ≼ᵣ F (i+1) ∧ (f i).met (F (i+1)) :=
    Classical.choose_spec ((f i).dense (F i))
  have g {i j} (h : i ≤ j) : F i ≼ᵣ F j := by
    induction h with
    | refl => exact Room.same _
    | step _ ih => exact ih.trans (grows _).1
  refine ⟨⟨F,g,fun i => b.later (g (Nat.zero_le i)),?_⟩⟩
  intro c
  obtain ⟨i,rfl⟩ := all c
  exact ⟨i+1,(grows i).2⟩

def Ev (P : Nat → Prop) := ∃ i, ∀ j, i ≤ j → P j

namespace Ev
variable {P Q : Nat → Prop}

theorem all (h : ∀ i, P i) : Ev P := ⟨0,fun i _ => h i⟩
theorem choose (h : Ev P) : ∃ i, P i := by
  obtain ⟨i,a⟩ := h;exact ⟨i,a i (Nat.le_refl _)⟩
theorem lift (h : Ev P) (f : ∀ i, P i → Q i) : Ev Q := by
  obtain ⟨i,a⟩ := h;exact ⟨i,fun j e => f j (a j e)⟩
theorem both (h : Ev P) (g : Ev Q) : Ev (fun i => P i ∧ Q i) := by
  obtain ⟨i,a⟩ := h
  obtain ⟨j,b⟩ := g
  exact ⟨max i j,fun k e => ⟨a k (by omega),b k (by omega)⟩⟩
theorem elim {A : Prop} (h : Ev P) (f : ∀ i, P i → A) : A := by
  obtain ⟨i,a⟩ := h.choose;exact f i a
end Ev

namespace Road
variable (R : Road) {a b : Syn}

def Win (a : Syn) : Prop := ∃ i, (R.stage i).Says a

theorem later (h : R.Win a) : Ev fun i => (R.stage i).Says a := by
  obtain ⟨i,g⟩ := h;exact ⟨i,fun _ e => g.up (R.goes e)⟩

theorem no (h : R.Win a) (k : R.Win a.flip) : False :=
  ((R.later h).both (R.later k)).elim fun _ g => impossible g.1 g.2

theorem flip (a : Syn) : R.Win a.flip ↔ ¬R.Win a := by
  refine ⟨fun k h => R.no h k,?_⟩
  intro h
  obtain ⟨i,k⟩ := R.meets (.decide a)
  exact ⟨i,(Or.resolve_left (show Decisions a _ from k) (fun c => h ⟨i,c.1⟩)).1⟩

theorem both (a b : Syn) : R.Win (a.both b) ↔ R.Win a ∧ R.Win b := by
  obtain ⟨i,d⟩ := R.meets (.decide (a.both b))
  change Decisions (a.both b) _ at d
  rcases d with d|d
  · exact ⟨fun _ => ⟨⟨i,d.2.1⟩,⟨i,d.2.2⟩⟩,fun _ => ⟨i,d.1⟩⟩
  refine ⟨fun h => (R.no h ⟨i,d.1⟩).elim,?_⟩
  rintro ⟨u,v⟩
  exact False.elim (Or.elim d.2 (fun h => R.no u ⟨i,h⟩) (fun h => R.no v ⟨i,h⟩))

theorem some (a : Syn) : R.Win a.some ↔ ∃ i, R.Win (a.rename (plug i)) := by
  obtain ⟨i,d⟩ := R.meets (.decide a.some)
  change Decisions a.some _ at d
  rcases d with d|d
  · obtain ⟨u,j,v⟩ := d
    exact ⟨fun _ => ⟨j,i,v⟩,fun _ => ⟨i,u⟩⟩
  refine ⟨fun h => (R.no h ⟨i,d.1⟩).elim,?_⟩
  rintro ⟨j,q⟩
  exact ((R.later (a:=a.some.flip) ⟨i,d.1⟩).both (R.later q)).elim
    fun _ h => (someNo h.1 j h.2).elim

theorem stable (r : Rel) (i j : Nat) :
    Ev fun n => R.Win (.rel r i j) ↔ plain r ((R.stage n).label i) ((R.stage n).label j) := by
  by_cases h : R.Win (.rel r i j)
  · exact (R.later h).lift fun n c => ⟨fun _ => c.2 _ _ _ (R.stage n).recorded.1,fun _ => h⟩
  exact (R.later ((R.flip _).mpr h)).lift fun n c =>
    ⟨fun g => (h g).elim,fun g => False.elim (c.2 _ _ _ (R.stage n).recorded.1 g)⟩

theorem rel (r : Rel) (i j : Nat) : R.Win (.rel r i j) ↔
    Ev (fun n => plain r ((R.stage n).label i) ((R.stage n).label j)) :=
  ⟨fun h => (R.stable r i j).lift fun _ s => s.mp h,
   fun h => ((R.stable r i j).both h).elim fun _ s => s.1.mpr s.2⟩
end Road
end Zerm
