import ZBundle

/-! The first nine coordinates of an anchor, plus one for rejection,
    suffice to store the two covariant legality tests at rank zero.
    The final low guard reads positions 0,1,2 at every depth. -/
set_option autoImplicit false
namespace Zerm
open LaverCPS LaverCPS.InnerInduction

def active : Ty Lab where
  r := 10
  ok := .inr (by decide)
  holds w x t := Active w (cell x) t
  reg w := ⟨fun _ _ j h => h.cov j,fun _ _ _ e l h => h.more e l⟩
def atom (b : Bool) : Ty (Lab ⋄ Lab) where
  r := 3
  ok := .inr (by decide)
  holds _ p t := Read p.1 b p.2 t
  reg _ := ⟨fun _ _ j h => h.cov j,fun _ _ _ e l h => h.up e l⟩
def inside : Ty (Lab ⋄ Lab) where
  r := 0
  ok := .inl rfl
  holds _ p _ := Under (cell p.2) (cell p.1)
  reg _ := ⟨fun _ _ j h => h.act j,fun _ _ _ _ _ h => h⟩

def scope (g : Ty Lab) := inside ⊓ₜ g.sub (snd Lab Lab)
def exclusion (g : Ty Lab) := (scope g ⊓ₜ (atom true ⊓ₜ atom false)).bind
def decision (g : Ty Lab) := (scope g ⊓ₜ (¬ₜ atom true ⊓ₜ ¬ₜ atom false)).bind
def probe (g : Ty Lab) (b : Bool) : Ty Lab :=
  if b then ¬ₜ (exclusion g) else decision g

theorem ranks {g : Ty Lab} (h : g.r ≤ 2) :
    (exclusion g).r = 5 ∧ (decision g).r = 7 ∧ ∀ b, (probe g b).r = 7 := by
  have p : (exclusion g).r = 5 := by
    change max (max 0 g.r) (max 3 3)+2 = 5;omega
  have q : (decision g).r = 7 := by
    change max (max 0 g.r) (max 5 5)+2 = 7;omega
  refine ⟨p,q,?_⟩
  intro b
  cases b
  · exact q
  · change (exclusion g).r+2 = 7
    rw [p]

def stream (a : Mark) : SeqN := fun i => a.val ⟨i%10, Nat.mod_lt i (by decide)⟩
theorem stream_short (a : Mark) {i : Nat} (h : i ≤ 9) :
    stream a i = a.val ⟨i,Nat.lt_succ_of_le h⟩ := by
  exact congrArg a.val (Fin.ext (Nat.mod_eq_of_lt (Nat.lt_succ_of_le h)))

def Saved (w : Frame) (g : Ty Lab) (b : Bool) (x : Obj w) (z : Nat) :=
  (cell x = [] ∧ b = false) ∨
  ∃ a l, cell x = a::l ∧ ∃ j : w.s.M, Fix w.s j a.lo ∧ w.s.pt j a.hi < z ∧
    (probe g b).holds w x (onSeq j (stream a))

def save (g : Ty Lab) (b : Bool) : Ty Lab where
  r := 0
  ok := .inl rfl
  holds w x t := Saved w g b x (t 0)
  reg w := by
    constructor
    · intro x t k h
      change Saved w g b (send k x) _
      rcases h with ⟨e,f⟩|⟨a,l,he,j,hj,jb,p⟩
      · exact .inl ⟨by rw [cell_send,e,shift_nil],f⟩
      · refine .inr ⟨mv k a,shift k l,by rw [cell_send,he];rfl,
          w.s.app k j,w.s.transport k j a.lo hj,?_,?_⟩
        · change w.s.pt _ (w.s.pt k a.hi) < w.s.pt k (t 0)
          rw [←w.s.pt_mul,w.s.square,w.s.pt_mul]; exact w.s.strict k jb
        · have eq : onSeq (w.s.app k j) (stream (mv k a)) = onSeq k (onSeq j (stream a)) := by
            funext i
            change w.s.pt _ (w.s.pt k (stream a i)) = w.s.pt k (w.s.pt j (stream a i))
            rw [←w.s.pt_mul,w.s.square,w.s.pt_mul]
          rw [eq]
          exact ((probe g b).reg w).cov _ _ k p
    · intro x t u _ e h
      rcases h with v|⟨a,l,he,j,hj,jb,p⟩
      · exact .inl v
      · exact .inr ⟨a,l,he,j,hj,Nat.lt_of_lt_of_le jb e,p⟩

def short (g : Ty Lab) : Ty Lab := ¬ₜ save g true ⊓ₜ save g false
theorem short_r (g : Ty Lab) : (short g).r = 2 := rfl

def approximation : Nat → Ty Lab
  | 0 => Ty.top Lab
  | i+1 => short (approximation i)
theorem approx_le (i : Nat) : (approximation i).r ≤ 2 := by
  cases i <;> exact Nat.le_of_ble_eq_true rfl

variable {w : Frame} {g f : Ty Lab} {x : Obj w} {n : Nat}
def Agree (w : Frame) (g f : Ty Lab) (n : Nat) :=
  ∀ (x : Obj w), (cell x).length < n → ∀ t, g.holds w x t ↔ f.holds w x t

theorem probe_eq (h : Agree w g f n) (r : g.r ≤ 2) (s : f.r ≤ 2)
    (e : (cell x).length ≤ n) (b : Bool) (t : SeqN) :
    (probe g b).holds w x t ↔ (probe f b).holds w x t := by
  have sc (u y : Obj w) (v : SeqN) (hu : (cell u).length ≤ n) :
      (scope g).holds w (u,y) v ↔ (scope f).holds w (u,y) v := by
    exact ⟨fun a => ⟨a.1,(h y (Nat.lt_of_lt_of_le a.1.1 hu) v).mp a.2⟩,
      fun a => ⟨a.1,(h y (Nat.lt_of_lt_of_le a.1.1 hu) v).mpr a.2⟩⟩
  have same (A : Ty (Lab ⋄ Lab)) (u : Obj w) (v : SeqN)
      (hu : (cell u).length ≤ n) (ra : 2 ≤ A.r) :
      ((scope g ⊓ₜ A).bind.holds w u v ↔ (scope f ⊓ₜ A).bind.holds w u v) := by
    have rank : (scope g ⊓ₜ A).r = (scope f ⊓ₜ A).r := by
      change max (max 0 g.r) A.r = max (max 0 f.r) A.r
      omega
    constructor
    · intro d j y hy a
      rw [←rank]
      exact d j y hy ⟨(sc (send j u) y _ (by simpa using hu)).mpr a.1,a.2⟩
    · intro d j y hy a
      rw [rank]
      exact d j y hy ⟨(sc (send j u) y _ (by simpa using hu)).mp a.1,a.2⟩
  cases b
  · exact same _ x t e (by decide)
  · have k := same (atom true ⊓ₜ atom false)
    change (¬ₜ exclusion g).holds w x t ↔ (¬ₜ exclusion f).holds w x t
    constructor
    · intro d j a
      rw [(ranks s).1,← (ranks r).1]
      exact d j ((k (send j x) _ (by simpa using e) (by decide)).mpr a)
    · intro d j a
      rw [(ranks r).1,← (ranks s).1]
      exact d j ((k (send j x) _ (by simpa using e) (by decide)).mp a)

theorem short_eq (h : Agree w g f n) (r : g.r ≤ 2) (s : f.r ≤ 2)
    (e : (cell x).length ≤ n) (t : SeqN) :
    (short g).holds w x t ↔ (short f).holds w x t := by
  have k (y : Obj w) (d : (cell y).length ≤ n) (b z) :
      Saved w g b y z ↔ Saved w f b y z := by
    simp only [Saved,probe_eq h r s d]
  exact ⟨fun a => ⟨fun j y => a.1 j ((k (send j x) (by simpa using e) _ _).mpr y),
      (k x e _ _).mp a.2⟩,fun a => ⟨fun j y =>
      a.1 j ((k (send j x) (by simpa using e) _ _).mp y),(k x e _ _).mpr a.2⟩⟩

theorem stable (w : Frame) (n : Nat) {i k : Nat} (a : n ≤ i) (b : n ≤ k) :
    Agree w (approximation i) (approximation k) n := by
  induction n generalizing i k with
  | zero => exact fun _ u => False.elim (Nat.not_lt_zero _ u)
  | succ n ih =>
    cases i with
    | zero => omega
    | succ i =>
      cases k with
      | zero => omega
      | succ k =>
        exact fun _ e => short_eq (ih (Nat.le_of_succ_le_succ a)
          (Nat.le_of_succ_le_succ b)) (approx_le _) (approx_le _) (Nat.le_of_lt_succ e)

def low : Ty Lab where
  r := 2
  ok := .inr (by decide)
  holds w x := (approximation ((cell x).length+1)).holds w x
  reg w := by
    constructor
    · intro x t j h
      change (approximation ((cell (send j x)).length+1)).holds w (send j x) _
      rw [cell_send,shift_len]
      exact ((approximation _).reg w).cov _ _ j h
    · intro x t u e a h
      exact ((approximation ((cell x).length+1)).reg w).more _ _ _ e a h

theorem low_eq (x : Obj w) (t : SeqN) :
    low.holds w x t ↔ (short low).holds w x t := by
  have h : Agree w (approximation (cell x).length) low (cell x).length := by
    intro y l u
    exact stable w ((cell y).length+1) l (Nat.le_refl _) y (Nat.lt_succ_self _) u
  exact short_eq h (approx_le _) (Nat.le_refl _) (Nat.le_refl _) t

def guardTy := active ⊓ₜ low
theorem guardPt (w : Frame) (i : Nat) (t : SeqN) : guardTy.holds w (point w i) t := by
  refine ⟨?_, (low_eq _ _).mpr ⟨?_,.inl ⟨rfl,rfl⟩⟩⟩
  · intro a h; exact False.elim (List.not_mem_nil h)
  · intro j h
    change Saved w low true (send j (point w i)) _ at h
    rcases h with ⟨_,e⟩|⟨a,l,e,_⟩
    · cases e
    · simp at e
#print axioms low_eq
end Zerm
