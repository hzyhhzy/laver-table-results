import Coherence
/-! Finite marker lists. The order requires strict rank increase, inclusion,
    and separation of every lower marker from the new head. -/
set_option autoImplicit false
namespace Zerm
open LaverCPS LaverCPS.InnerInduction
abbrev Mark := Slice 9
abbrev Cell := List Mark
variable {s : System} {w : Frame} {c d : Cell} {a b : Mark} {j : s.M}

def shift (j : s.M) (c : Cell) : Cell := c.map (mv j)
@[simp] theorem shift_nil (j : s.M) : shift j [] = [] := rfl
@[simp] theorem shift_cons (j : s.M) (a : Mark) (l : Cell) :
    shift j (a::l) = mv j a :: shift j l := rfl

@[simp] theorem shift_id (s : System) (c : Cell) : shift s.e c = c := by
  induction c <;> simp_all
theorem shift_comp (j k : s.M) (c : Cell) :
    shift (s.mul j k) c = shift j (shift k c) := by
  induction c <;> simp_all only [shift_nil,shift_cons,mv_mul]
@[simp] theorem shift_len (j : s.M) (c : Cell) : (shift j c).length = c.length :=
  List.length_map _
theorem reflect (j : s.M) {u v} (h : s.pt j u < s.pt j v) : u < v :=
  Nat.lt_of_not_ge (fun ge => Nat.not_le_of_lt h (ptMono j ge))

theorem mv_inj (j : s.M) (h : mv j a = mv j b) : a = b := by
  apply Slice.ext
  intro i
  have e : s.pt j (a.val i) = s.pt j (b.val i) := congrArg (fun x => Slice.val x i) h
  exact Nat.le_antisymm
    (Nat.le_of_not_gt fun f => (Nat.ne_of_lt (s.strict j f)) e.symm)
    (Nat.le_of_not_gt fun f => (Nat.ne_of_lt (s.strict j f)) e)

theorem shift_inj (j : s.M) (h : shift j c = shift j d) : c = d := by
  induction c generalizing d with
  | nil => cases d <;> simp_all
  | cons a l ih =>
    cases d with
    | nil => simp at h
    | cons b r =>
      obtain ⟨e,f⟩ := List.cons.inj h
      rw [mv_inj j e,ih f]

theorem shifted (j : s.M) (h : a ∈ shift j c) : ∃ b ∈ c, mv j b = a :=
  List.mem_map.mp h
theorem in_shift (j : s.M) (h : a ∈ c) : mv j a ∈ shift j c :=
  List.mem_map.mpr ⟨_,h,rfl⟩
theorem from_shift (j : s.M) (h : mv j a ∈ shift j c) : a ∈ c := by
  obtain ⟨b,p,q⟩ := shifted j h
  rwa [←mv_inj j q]

def Under (c d : Cell) : Prop :=
  c.length < d.length ∧ ∀ a ∈ c, a ∈ d ∧ ∀ b l, d = b::l → a.hi < b.lo
def Stops (j : s.M) (c : Cell) : Prop :=
  ∀ a l, c = a::l → Fix s j a.lo
def Cap (c : Cell) (z : Nat) := ∀ a ∈ c, a.hi ≤ z

theorem Under.act (u : Under c d) (j : s.M) : Under (shift j c) (shift j d) := by
  refine ⟨by simpa using u.1,?_⟩
  intro a h
  obtain ⟨b,k,rfl⟩ := shifted _ h
  refine ⟨in_shift j (u.2 b k).1,?_⟩
  cases d with
  | nil => simp
  | cons z l =>
    intro g m e
    have f : mv j z = g := (List.cons.inj e).1
    rw [←f]
    exact s.strict j ((u.2 b k).2 _ _ rfl)

theorem under_reflect (j : s.M) (u : Under (shift j c) (shift j d)) : Under c d := by
  refine ⟨by simpa using u.1,?_⟩
  intro a h
  have v := u.2 _ (in_shift j h)
  refine ⟨from_shift j v.1,?_⟩
  rintro b l rfl
  exact reflect j (v.2 _ _ rfl)

theorem Under.trans {e : Cell} (u : Under c d) (v : Under d e) : Under c e :=
  ⟨Nat.lt_trans u.1 v.1,fun a h => v.2 _ (u.2 a h).1⟩

theorem shift_fixed (j : s.M) (e : ∀ a ∈ c, Fix s j (a.hi+1)) :
    shift j c = c := by
  induction c with
  | nil => rfl
  | cons a c ih =>
    rw [shift_cons, mv_fix _ _ (e a (by simp)), ih (fun b h => e b (by simp [h]))]

theorem Stops.fix_lower (st : Stops j d) (u : Under c d) : shift j c = c := by
  cases d with
  | nil => have := u.1; simp at this
  | cons b l =>
    apply shift_fixed
    intro a h i hi
    exact st b l rfl _ (Nat.lt_of_lt_of_le hi ((u.2 _ h).2 _ _ rfl))

theorem Stops.keep (st : Stops j d) : Under c (shift j d) ↔ Under c d := by
  constructor
  · intro h
    cases d with
    | nil => have := h.1; simp at this
    | cons b l =>
      have e : shift j c = c := by
        apply shift_fixed
        intro a ha i hi
        obtain ⟨v,hv,rfl⟩ := shifted j (h.2 _ ha).1
        have lt : v.hi < b.lo := reflect j ((h.2 _ ha).2 _ _ rfl)
        have eq : s.pt j v.hi = v.hi := st _ _ rfl _ lt
        change i < s.pt j v.hi + 1 at hi
        rw [eq] at hi
        exact st _ _ rfl _ (Nat.lt_of_lt_of_le hi lt)
      exact under_reflect j (by rw [e];exact h)
  · intro h
    have a := h.act j
    rwa [st.fix_lower h] at a

theorem Stops.square (st : Stops j c) (k : s.M) : Stops (s.app k j) (shift k c) := by
  cases c with
  | nil => simp [Stops]
  | cons a l =>
    intro b v e
    rw [←(List.cons.inj e).1]
    exact s.transport k j a.lo (st _ _ rfl)

theorem Stops.compose {k : s.M} (hj : Stops j c) (hk : Stops k (shift j c)) :
    Stops (s.mul k j) c := by
  rintro a l rfl i hi
  have h := hj a l rfl _ hi
  rw [s.pt_mul,h]
  exact hk (mv j a) (shift j l) rfl _ (Nat.lt_of_lt_of_le hi (ptInfl j _))

def Live (w : Frame) (a : Mark) (t : SeqN) : Prop :=
  a.hi < t 0 ∧ ∃ q : w.s.M, Fix w.s q a.lo ∧
    (∀ i, w.s.pt q (a.val i) = t i.val) ∧ w.s.pt q (t 9) ≤ t 10
def Active (w : Frame) (c : Cell) (t : SeqN) : Prop := ∀ a ∈ c, Live w a t
variable {t u : SeqN}

theorem Active.lower (e : Active w d t) (h : Under c d) : Active w c t :=
  fun a ha => e a (h.2 _ ha).1

theorem Live.cov (j : w.s.M) (l : Live w a t) : Live w (mv j a) (onSeq j t) := by
  obtain ⟨f,q,hq,eq,p⟩ := l
  refine ⟨w.s.strict j f,w.s.app j q,w.s.transport j q _ hq,?_,?_⟩
  · intro i
    change w.s.pt _ (w.s.pt j _) = w.s.pt j _
    rw [← w.s.pt_mul,w.s.square,w.s.pt_mul,eq]
  · change w.s.pt _ (w.s.pt j _) ≤ w.s.pt j _
    rw [← w.s.pt_mul,w.s.square,w.s.pt_mul]
    exact ptMono j p

theorem Active.cov (j : w.s.M) (e : Active w c t) :
    Active w (shift j c) (onSeq j t) := by
  intro a h
  obtain ⟨b,k,rfl⟩ := shifted _ h
  exact (e b k).cov j

theorem Active.more (e : Active w c t) (h : Before t u 10) (m : t 10 ≤ u 10) :
    Active w c u := by
  intro a ha
  obtain ⟨l,q,k,p,s⟩ := e a ha
  refine ⟨by rwa [←h 0 (by decide)],q,k,
    fun i => (p i).trans (h _ i.isLt),?_⟩
  rw [← h 9 (by decide)]
  exact Nat.le_trans s m

theorem Active.pass (e : Active w c t) (he : w.edge t u) (big : 10 ≤ w.h) :
    Active w c u := by
  obtain ⟨q,hq,b,f⟩ := (w.hop _ _ he).2 10 (by decide) big
  have v := e.cov q
  rw [shift_fixed q (fun a h i hi => hq i (Nat.lt_of_lt_of_le hi (e a h).1))] at v
  exact v.more b (Nat.le_trans (Nat.le_of_lt (w.s.strict q ((w.hop _ _ he).1 _ big)))
    (f 0 (by decide)))

theorem join (ec : Active w c t) (ed : Active w d t) (he : w.edge t u)
    (ht : w.useCol t) (big : 10 ≤ w.h) :
    ∃ f, Under c f ∧ Under d f ∧ Active w f u := by
  let a : Mark := ⟨fun i => t i.val,fun i k h => w.asc _ ht _ _ h (by omega)⟩
  refine ⟨a :: (c++d),⟨by simp;omega,?_⟩,⟨by simp;omega,?_⟩,?_⟩
  · intro m hm
    refine ⟨by simp [hm],?_⟩
    intro b l e
    rw [← (List.cons.inj e).1]
    exact (ec _ hm).1
  · intro m hm
    refine ⟨by simp [hm],?_⟩
    intro b l e
    rw [← (List.cons.inj e).1]
    exact (ed _ hm).1
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | h
    · obtain ⟨q,hq,p,f⟩ := (w.hop _ _ he).2 10 (by decide) big
      exact ⟨(w.hop _ _ he).1 9 (by omega),q,hq,fun i => p _ i.isLt,f 9 (by decide)⟩
    · rcases List.mem_append.mp h with k|k
      · exact ec.pass he big b k
      · exact ed.pass he big b k
end Zerm
