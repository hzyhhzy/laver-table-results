import YarnI3.Compression

/-! Finite induction with arbitrary auxiliary parameters. The
compression lemma absorbs the raised last coordinate of the
predecessor rejection, including its action on the parameters. -/
namespace YarnI3.Scene.Test
open YarnI3.Dyadic F1PA.Machine LTF.HUGE.Finite
noncomputable section
set_option maxHeartbeats 2000000
variable {H : Periods} {W : Scene H} {i : W.Ix} {P : Params W}
  {r n h : Nat} {U V : Nat → Nat} {x : P.α}

abbrev Numeric (P : Params W) := P.prod (Params.number W)

variable (T : Test (Numeric P) r)

/-- No later violation of the induction step where both indices are present. -/
def secure : Test P (r+2) where
  holds := fun i U x => ∀ {j} (D : W.Route i j) V, Step D (r+2) U V →
    ∀ m : Nat, m+1 ≤ W.d j → T.holds j V (P.move D (U 0) (V 0) x,m) →
      ¬ T.reject.holds j V (P.move D (U 0) (V 0) x,m+1)
  transfer := by
    intro i j D U V x a s g k E Z t m b y z
    rw [P.compose a s.slot t.slot] at y z
    exact g _ _ (s.comp t) m b y z

theorem back (e : Ray.Edge (W.cap i) h U V) (l : r+2 ≤ h) (d : n+1 ≤ W.d i)
    (g : P.ok i (U 0) x) (rule : T.secure.holds i U x)
    (no : T.reject.holds i U (x,n+1)) :
    T.reject.holds i V (P.stretch i (U 0) (V 0) x,n) := by
  apply T.compress_reject e (by omega) (x := (x,n)) ⟨g,Nat.le_trans (Nat.le_succ n) d⟩
  intro j E low hit
  have p := low _ (Nat.lt_of_le_of_lt (below e.left l) e.gap)
  have s := Step.arrive (lower e.left l) p
  exact rule E _ s n (Nat.le_trans d E.depth) hit
    (T.reject.transfer (x := (x,n+1)) ⟨g,d⟩ (s.short (Nat.le_succ _)) no)

theorem descend (l : r+2 ≤ h) (d : n ≤ W.d i)
    (g : P.ok i (U 0) x) (base : T.holds i U (x,(0:Nat))) (rule : T.secure.holds i U x)
    (no : T.reject.holds i U (x,n)) (a : Ray.Column (W.cap i) h U)
    (C : Nat → Nat → Nat) (first : ∀ k, k < n → Ray.Edge (W.cap i) h U (C k))
    (next : ∀ k m, k < m → m < n → Ray.Edge (W.cap i) h (C k) (C m)) : False := by
  induction n generalizing U x C with
  | zero =>
    exact T.conflict (lower a (show r+1 ≤ h by omega)) (x := (x,(0:Nat)))
      ⟨g,Nat.zero_le _⟩ base no
  | succ n ih =>
    have e := first 0 (Nat.zero_lt_succ _)
    have m := Slot.extend (Nat.le_of_lt
      (Nat.lt_of_le_of_lt (below e.left (Nat.zero_le _)) e.gap)) (inside e.right (Nat.zero_le _))
    have firstBase := T.pass e (by omega) (x := (x,(0:Nat))) ⟨g,Nat.zero_le _⟩ base
    have nextRule : T.secure.holds i (C 0) (P.stretch i (U 0) (C 0 0) x) := T.secure.pass e l g rule
    have last : T.reject.holds i (C 0) (P.stretch i (U 0) (C 0 0) x,n) := T.back e l d g rule no
    exact ih (Nat.le_trans (Nat.le_succ _) d) (P.valid g m)
      firstBase
      nextRule last e.right (fun j => C (j+1))
      (fun _ b => next _ _ (Nat.zero_lt_succ _) (Nat.succ_lt_succ b))
      (fun _ _ a b => next _ _ (Nat.succ_lt_succ a) (Nat.succ_lt_succ b))

theorem induction (high : r+3 ≤ W.h) (used : W.Used i U) (d : n ≤ W.d i)
    (g : P.ok i (U 0) x) (base : T.holds i U (x,(0:Nat))) (rule : T.secure.holds i U x)
    (no : T.reject.holds i U (x,n)) : False := by
  let k := W.h-1
  have e : W.h = k+1 := by unfold k; omega
  have p := W.starts i
  change Usable H W.h _ _ U at used
  change n ≤ digit W.h (W.stage i).t at d
  rw [e] at used p d high
  obtain ⟨C,b,t,_⟩ := used.shorter (n := n) W.total p (Nat.le_trans d (Nat.le_succ _))
  exact T.descend (h := k) (by omega) (by
    change n ≤ digit W.h (W.stage i).t
    rwa [e]) g base rule no (lower used.column (Nat.le_succ _)) C b t

end
end YarnI3.Scene.Test
