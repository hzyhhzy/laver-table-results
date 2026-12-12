import ZCells

/-! Raw objects, their bounded-rank argument codes, and the actual space of
    valid labels. Raw names need no positivity assumptions on a recursive type. -/
set_option autoImplicit false
namespace Zerm
open LaverCPS LaverCPS.InnerInduction
variable {w : Frame}

abbrev Func (w : Frame) (A : Type) := w.s.M → Bool → A → SeqN → Prop
def Arg (w : Frame) : Nat → Type
  | 0 => Empty
  | n+1 => Sum (Arg w n) (Cell × Nat × Nat × Func w (Arg w n))

structure Raw (w : Frame) where
  n : Nat
  cell : Cell
  num : Nat
  supp : Nat
  rd : Func w (Arg w n)

namespace Raw
def enc (x : Raw w) : ∀ n, Arg w n → Prop
  | 0, _ => False
  | n+1, .inl u => enc x n u
  | n+1, .inr u => x = ⟨n,u.1,u.2.1,u.2.2.1,u.2.2.2⟩

theorem enc_unique {x y : Raw w} {n : Nat} {a : Arg w n}
    (hx : enc x n a) (hy : enc y n a) : x = y := by
  induction n with
  | zero => exact False.elim hx
  | succ n ih =>
    change Sum _ _ at a
    cases a with
    | inl v => exact ih hx hy
    | inr v => exact Eq.trans hx (Eq.symm hy)

theorem enc_exists (x : Raw w) (n : Nat) (h : x.n < n) : ∃ a, enc x n a := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with e|lt
    · subst n
      exact ⟨Sum.inr (x.cell,x.num,x.supp,x.rd),rfl⟩
    · obtain ⟨a,ea⟩ := ih lt
      exact ⟨Sum.inl a,ea⟩

def go (j : w.s.M) (x : Raw w) : Raw w where
  n := x.n
  cell := shift j x.cell
  num := x.num
  supp := if x.cell.isEmpty then x.supp else w.s.pt j x.supp
  rd k := x.rd (w.s.mul k j)

@[simp] theorem n_go (j : w.s.M) (x : Raw w) : (go j x).n = x.n := rfl
@[simp] theorem cell_go (j : w.s.M) (x : Raw w) : (go j x).cell = shift j x.cell := rfl
@[simp] theorem num_go (j : w.s.M) (x : Raw w) : (go j x).num = x.num := rfl
theorem bound (j : w.s.M) (x : Raw w) : (go j x).supp ≤ w.s.pt j x.supp := by
  simp only [go]
  split
  · exact ptInfl j _
  · exact Nat.le_refl _

@[simp] theorem go_e (x : Raw w) : go w.s.e x = x := by
  simp only [go,shift_id,System.pt_e,ite_self,System.mul_e]

theorem go_mul (j k : w.s.M) (x : Raw w) : go (w.s.mul j k) x = go j (go k x) := by
  have h : (shift k x.cell).isEmpty = x.cell.isEmpty := by
    cases x.cell <;> rfl
  simp only [go,shift_comp,h,System.pt_mul,System.assoc]
  split <;> rfl

def read (x : Raw w) (b : Bool) (y : Raw w) (t : SeqN) : Prop :=
  (Under y.cell x.cell ∧ ∃ a, enc y x.n a ∧ x.rd w.s.e b a t) ∨
  (¬ Under y.cell x.cell ∧ b = false)

def Sub (x y : Raw w) : Prop := x.cell = y.cell ∧ x.num = y.num ∧
  ∀ j b z t, (go j x).read b z t → (go j y).read b z t
theorem sub_refl (x : Raw w) : Sub x x := ⟨rfl,rfl,fun _ _ _ _ h => h⟩
theorem Sub.act {x y : Raw w} (h : Sub x y) (j : w.s.M) : Sub (go j x) (go j y) :=
  ⟨congrArg (shift j) h.1,h.2.1,fun k b z t => by rw [← go_mul,← go_mul]; exact h.2.2 _ _ _ _⟩

def nat (w : Frame) (i : Nat) : Raw w := ⟨0,[],i,w.e i,fun _ _ _ _ => False⟩
@[simp] theorem go_nat (j : w.s.M) (i : Nat) : go j (nat w i) = nat w i := rfl

structure Laws (x : Raw w) (a : Raw w → Prop) : Prop where
  rank : x.n = x.cell.length
  basic : x.cell = [] → x = nat w x.num
  cap : Cap x.cell x.supp
  base : w.e x.num ≤ x.supp
  lock : ∀ j, Fix w.s j (x.supp+1) → go j x = x
  inRange : ∀ b y t, Under y.cell x.cell → x.read b y t → a y
  up : ∀ b y, a y → ∀ t u, Before t u 3 → t 3 ≤ u 3 → x.read b y t → x.read b y u
  mono : ∀ b y z, a y → a z → Sub y z → ∀ t, x.read b y t → x.read b z t
  cov : ∀ j b y, a y → ∀ t, x.read b y t → (go j x).read b (go j y) (onSeq j t)
  back : ∀ j, Stops j x.cell → ∀ b y, a y → ∀ t, (go j x).read b y t → x.read b y t

def Valid (x : Raw w) : Prop :=
  ∀ j, Laws (go j x) (fun y => ∃ _h : y.n < x.n, Valid y)
termination_by x.n

theorem valid_iff (x : Raw w) :
    Valid x ↔ ∀ j, Laws (go j x) (fun y => y.n < x.n ∧ Valid y) := by
  conv => lhs; rw [Valid]
  simp only [exists_prop]

theorem Valid.act {x : Raw w} (h : Valid x) (j : w.s.M) : Valid (go j x) := by
  rw [valid_iff]
  intro k
  rw [← go_mul,n_go]
  exact (valid_iff x).mp h _

theorem Valid.laws {x : Raw w} (h : Valid x) :
    Laws x (fun y => y.n < x.n ∧ Valid y) := by
  have v := (valid_iff x).mp h w.s.e
  rwa [go_e] at v

theorem nat_valid (w : Frame) (i : Nat) : Valid (nat w i) := by
  rw [valid_iff]
  intro j
  rw [go_nat]
  refine ⟨rfl,fun _ => rfl,by simp [Cap,nat],Nat.le_refl _,fun _ _ => rfl,?_,?_,?_,?_,?_⟩
  · intro b y t h;have := h.1;simp [nat] at this
  · intro b y h; exact False.elim (Nat.not_lt_zero _ h.1)
  · intro b y z h; exact False.elim (Nat.not_lt_zero _ h.1)
  · intro j b y h; exact False.elim (Nat.not_lt_zero _ h.1)
  · intro j s b y h; exact False.elim (Nat.not_lt_zero _ h.1)
end Raw

abbrev Obj (w : Frame) := {x : Raw w // x.Valid}
def point (w : Frame) (i : Nat) : Obj w := ⟨Raw.nat w i,Raw.nat_valid w i⟩
def send (j : w.s.M) (x : Obj w) : Obj w := ⟨x.val.go j,x.property.act j⟩
@[simp] theorem send_point (j : w.s.M) (i : Nat) : send j (point w i) = point w i := rfl
@[simp] theorem send_id (x : Obj w) : send w.s.e x = x := Subtype.ext (Raw.go_e x.val)
theorem send_mul (j k : w.s.M) (x : Obj w) :
    send (w.s.mul j k) x = send j (send k x) := Subtype.ext (Raw.go_mul j k _)

abbrev Lab : Dom := fun w => {
  Obj := Obj w
  supp := fun x => x.val.supp
  go := send
  unit := send_id
  comp := send_mul
  bound := fun j x => x.val.bound j
  fix := fun j _ x h hx => Subtype.ext (x.property.laws.lock j
    (fun i hi => h i (Nat.lt_of_lt_of_le hi hx))) }

def cell (x : Obj w) := x.val.cell
def coord (x : Obj w) := x.val.num
def size (x : Obj w) := x.val.supp
def Read (x : Obj w) (b : Bool) (y : Obj w) (t : SeqN) := x.val.read b y.val t
def LEq (x y : Obj w) := x.val.Sub y.val

@[simp] theorem cell_send (j : w.s.M) (x : Obj w) : cell (send j x) = shift j (cell x) := rfl
@[simp] theorem coord_send (j : w.s.M) (x : Obj w) : coord (send j x) = coord x := rfl
@[simp] theorem cell_point (w : Frame) (i : Nat) : cell (point w i) = [] := rfl
@[simp] theorem coord_point (w : Frame) (i : Nat) : coord (point w i) = i := rfl
@[simp] theorem size_point (w : Frame) (i : Nat) : size (point w i) = w.e i := rfl
theorem point_of_empty (x : Obj w) (h : cell x = []) : x = point w (coord x) :=
  Subtype.ext (x.property.laws.basic h)
theorem num_le (x : Obj w) : w.e (coord x) ≤ size x := x.property.laws.base
theorem cap_le (x : Obj w) : Cap (cell x) (size x) := x.property.laws.cap
theorem sBound (j : w.s.M) (x : Obj w) : size (send j x) ≤ w.s.pt j (size x) := x.val.bound j
theorem sFix (j : w.s.M) (x : Obj w) {c} (h : Fix w.s j c) (l : size x < c) :
    send j x = x := (Lab w).fix j c x h l

variable {x y z : Obj w} {b : Bool} {t u : SeqN}
theorem LEq.refl (x : Obj w) : LEq x x := x.val.sub_refl
theorem LEq.act (h : LEq x y) (j : w.s.M) : LEq (send j x) (send j y) := Raw.Sub.act h j
theorem LEq.cellEq (h : LEq x y) : cell x = cell y := h.1
theorem LEq.coordEq (h : LEq x y) : coord x = coord y := h.2.1
theorem LEq.read (l : LEq x y) (h : Read x b z t) : Read y b z t := by
  have e := l.2.2 w.s.e b z.val t
  rw [Raw.go_e,Raw.go_e] at e
  exact e h

theorem rankLT (h : Under (cell y) (cell x)) : y.val.n < x.val.n := by
  rw [x.property.laws.rank,y.property.laws.rank];exact h.1
theorem outRead (h : ¬Under (cell y) (cell x)) : Read x b y t ↔ b = false := by
  change ¬Under y.val.cell x.val.cell at h
  simp [Read,Raw.read,h]

theorem Read.up (h : Read x b y t) (a : Before t u 3) (l : t 3 ≤ u 3) : Read x b y u := by
  by_cases e : Under (cell y) (cell x)
  · exact x.property.laws.up _ _ ⟨rankLT e,y.property⟩ _ _ a l h
  · exact (outRead e).mpr ((outRead e).mp h)

theorem Read.mono (h : Read x b y t) (l : LEq y z) : Read x b z t := by
  by_cases e : Under (cell y) (cell x)
  · have e' : Under (cell z) (cell x) := l.cellEq ▸ e
    exact x.property.laws.mono _ _ _ ⟨rankLT e,y.property⟩ ⟨rankLT e',z.property⟩ l _ h
  · exact (outRead (x:=x) (y:=z) (by rwa [←l.cellEq])).mpr ((outRead e).mp h)

theorem Read.cov (h : Read x b y t) (j : w.s.M) : Read (send j x) b (send j y) (onSeq j t) := by
  by_cases e : Under (cell y) (cell x)
  · exact x.property.laws.cov _ _ _ ⟨rankLT e,y.property⟩ _ h
  · exact (outRead (x:=send j x) (y:=send j y) (fun f => e (under_reflect j f))).mpr ((outRead e).mp h)

theorem Read.back {j : w.s.M} (h : Read (send j x) b y t) (l : Stops j (cell x)) :
    Read x b y t := by
  by_cases e : Under (cell y) (cell x)
  · exact x.property.laws.back j l _ _ ⟨rankLT e,y.property⟩ _ h
  · exact (outRead e).mpr ((outRead (x:=send j x) (fun f => e (l.keep.mp f))).mp h)

theorem rollback {j : w.s.M} (st : Stops j (cell x)) (eq : shift j (cell x) = cell x) :
    LEq (send j x) x := by
  refine ⟨eq,rfl,?_⟩
  intro k b y t h
  change ((x.val.go j).go k).read _ _ _ at h
  rw [← Raw.go_mul,←w.s.square,Raw.go_mul] at h
  let X := send k x
  let h' := w.s.app k j
  have hk : Stops h' (cell X) := st.square k
  change (X.val.go h').read b y t at h
  change X.val.read b y t
  by_cases e : Under y.cell (cell X)
  · have ok := (X.property.act h').laws.inRange _ _ _ (hk.keep.mpr e) h
    exact X.property.laws.back _ hk b y ok _ h
  · have f : ¬ Under y.cell (X.val.go h').cell := fun q => e (hk.keep.mp q)
    exact .inr ⟨e,(h.resolve_left fun q => f q.1).2⟩

theorem rollUnder {c : Cell} {j : w.s.M} (st : Stops j c) (e : Under (cell x) c) :
    LEq (send j x) x := by
  apply rollback _ (st.fix_lower e)
  intro a l he
  cases c with
  | nil => have := e.1;simp at this
  | cons b c =>
    have h : a ∈ cell x := by rw [he];simp
    exact fun i hi => st b c rfl _ (Nat.lt_trans (Nat.lt_of_lt_of_le hi
      (Slice.le_hi a ⟨0,by decide⟩)) ((e.2 a h).2 b c rfl))
end Zerm
