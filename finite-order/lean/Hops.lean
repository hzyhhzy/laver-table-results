import Forcing
set_option autoImplicit false
namespace LaverCPS
open InnerInduction
variable {s : System} {d h : Nat} {t u v : SeqN}

theorem square (j q : s.M) (x : Nat) :
    s.pt (s.app j q) (s.pt j x) = s.pt j (s.pt q x) := by
  rw [←s.pt_mul, s.square, s.pt_mul]

def Asc (h : Nat) (t : SeqN) := ∀ i j, i < j → j ≤ h → t i < t j
theorem Asc.le (a : Asc h t) {i j} (l : i ≤ j) (b : j ≤ h) : t i ≤ t j := by
  rcases Nat.eq_or_lt_of_le l with rfl|lt
  · exact Nat.le_refl _
  exact Nat.le_of_lt (a i j lt b)

theorem InnerInduction.Hop.trunc (e : Hop s h t u) (l : d ≤ h) : Hop s d t u :=
  ⟨fun _ hi => e.1 _ (Nat.le_trans hi l),fun k hk b => e.2 k hk (Nat.le_trans b l)⟩

theorem InnerInduction.Hop.map (e : Hop s h t u) (j : s.M) :
    Hop s h (onSeq j t) (onSeq j u) := by
  refine ⟨fun i hi => s.strict j (e.1 i hi),?_⟩
  intro k hk b
  obtain ⟨q,hq,eq,lo⟩ := e.2 k hk b
  refine ⟨s.app j q,s.transport j q _ hq,fun i hi => ?_,?_⟩
  · exact (square j q _).trans (congrArg (s.pt j) (eq i hi))
  · intro i hi
    exact Nat.le_trans (Nat.le_of_eq (square j q _)) (ptMono j (lo i hi))

theorem InnerInduction.Hop.trans (a : Hop s h t u) (b : Hop s h u v) : Hop s h t v := by
  refine ⟨fun i hi => Nat.lt_trans (a.1 i hi) (b.1 _ (Nat.zero_le _)),?_⟩
  intro k hk l
  obtain ⟨p,hp,ep,lp⟩ := a.2 k hk l
  obtain ⟨q,hq,eq,lq⟩ := b.2 k hk l
  have fix (i) (hi : i ≤ h) := hq _ (a.1 i hi)
  refine ⟨s.app q p,?_,?_,?_⟩
  · have m := s.transport q p (t 0) hp
    rw [fix 0 (Nat.zero_le _)] at m
    exact m
  · intro i hi
    change s.pt (s.app q p) (t i) = _
    rw [←fix i (by omega), square]
    exact (congrArg (s.pt q) (ep _ hi)).trans (eq _ hi)
  · intro i hi
    have ei : s.pt q (u i) = v i := eq _ hi
    rw [←ei,square]
    exact Nat.le_trans (ptMono q (Nat.le_trans (lp _ hi) (Nat.le_of_lt (b.1 _ l))))
      (lq 0 (by omega))

theorem InnerInduction.Hop.replace (a : Hop s h t u)
    (eq : ∀ i, i ≤ h → t i = v i) : Hop s h v u := by
  refine ⟨fun i hi => by rw [←eq i hi];exact a.1 i hi,?_⟩
  intro k hk l
  obtain ⟨p,hp,e,b⟩ := a.2 k hk l
  refine ⟨p,by rw [←eq 0 (Nat.zero_le _)];exact hp,fun i hi => ?_,b⟩
  change s.pt p (v i) = _
  rw [←eq i (by omega)]
  exact e _ hi

def restrict (s : System) (c : Nat) : System where
  M := { j : s.M // Fix s j c }
  e := ⟨s.e,fun i _ => s.pt_e i⟩
  mul j q := ⟨s.mul j.val q.val,by
    intro i hi; rw [s.pt_mul,q.property i hi,j.property i hi]⟩
  app j q := ⟨s.app j.val q.val, fun i hi =>
    s.transport j.val q.val c q.property i (Nat.lt_of_lt_of_le hi (ptInfl j.val _))⟩
  pt j := s.pt j.val
  mul_e _ := Subtype.ext (s.mul_e _)
  e_mul _ := Subtype.ext (s.e_mul _)
  assoc _ _ _ := Subtype.ext (s.assoc ..)
  pt_e := s.pt_e
  pt_mul _ _ := s.pt_mul _ _
  strict _ := s.strict _
  square _ _ := Subtype.ext (s.square ..)
  transport _ _ := s.transport _ _

theorem InnerInduction.Hop.restrict (a : Hop s h t u) {c} (hc : c ≤ t 0) :
    Hop (LaverCPS.restrict s c) h t u := by
  refine ⟨a.1,?_⟩
  intro k hk l
  obtain ⟨p,hp,e,b⟩ := a.2 k hk l
  exact ⟨⟨p,fun i hi => hp i (Nat.lt_of_lt_of_le hi hc)⟩,hp,e,b⟩

def powM (j : s.M) : Nat → s.M
  | 0 => s.e
  | i+1 => s.mul j (powM j i)

def orbit (j : s.M) : SeqN := fun i => s.pt (powM j i) 0
theorem orb0 (j : s.M) : orbit j 0 = 0 := s.pt_e _
theorem orbS (j : s.M) (i) : orbit j (i+1) = s.pt j (orbit j i) := s.pt_mul ..
theorem orbAdd (j : s.M) (i m) : orbit j (i+m) = s.pt (powM j m) (orbit j i) := by
  induction m with
  | zero => exact (s.pt_e _).symm
  | succ m ih => rw [←Nat.add_assoc,orbS,ih,powM,s.pt_mul]
theorem orbAsc {j : s.M} (j0 : 0 < s.pt j 0) {a b : Nat} (l : a < b) :
    orbit j a < orbit j b := by
  have adj (n) : orbit j n < orbit j (n+1) := by
    induction n with
    | zero => rw [orbS,orb0];exact j0
    | succ n ih => rw [orbS,orbS]; exact s.strict j ih
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases h : a = b
    · subst b;exact adj a
    exact Nat.lt_trans (ih (by omega)) (adj b)

def bump (j : s.M) (i : Nat) := s.app (powM j i) j
theorem bumpFix (j : s.M) (i : Nat) : Fix s (bump j i) (orbit j i) :=
  s.transport _ _ 0 (by omega)
theorem bumpAct (j : s.M) {i k} (h : i ≤ k) :
    s.pt (bump j i) (orbit j k) = orbit j (k+1) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm i m,orbAdd,bump,square,←orbS,←orbAdd,show m+1+i=m+i+1 by omega]
theorem fixedPow {q : s.M} {x : Nat} (e : s.pt q x = x) (n) :
    s.pt (powM q n) x = x := by
  induction n with
  | zero => exact s.pt_e _
  | succ n ih => rw [powM,s.pt_mul,ih,e]
theorem bumpPow (j : s.M) {i k} (h : i ≤ k) (n) :
    s.pt (powM (bump j i) n) (orbit j k) = orbit j (k+n) := by
  induction n with
  | zero => exact s.pt_e _
  | succ n ih => rw [powM,s.pt_mul,ih,bumpAct j (by omega : i ≤ k+n),Nat.add_assoc]
end LaverCPS
