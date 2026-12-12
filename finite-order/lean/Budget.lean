import Columns
set_option autoImplicit false
namespace LaverCPS
open InnerInduction
variable {s : System} {j : s.M} {d n : Nat} {t : SeqN}

def Ends (j : s.M) (d n x : Nat) :=
  ∃ U : Trail s d n (orbit j), U.y n d = x

theorem gridEnds (j0 : 0 < s.pt j 0) {d H} (le : d ≤ H) (n) :
    Ends j d n (grid j H n d) :=
  ⟨⟨grid j H,grid0 j H,fun i _ k l a b => gridAsc j0 H i k l a (Nat.le_trans b le),
    fun i _ => (gridStep j0 H i).trunc le⟩,rfl⟩

theorem costEx (j0 : 0 < s.pt j 0) (d n) :
    ∃ x, Ends j d n x ∧ ∀ z, Ends j d n z → x ≤ z :=
  hasLeast ⟨_,gridEnds j0 (Nat.le_refl d) n⟩

noncomputable def cost (j0 : 0 < s.pt j 0) (d n : Nat) :=
  Classical.choose (costEx j0 d n)
theorem cheap (j0 : 0 < s.pt j 0) {x} (u : Ends j d n x) : cost j0 d n ≤ x :=
  (Classical.choose_spec (costEx j0 d n)).2 _ u
theorem optimum (j0 : 0 < s.pt j 0) (d n) : Ends j d n (cost j0 d n) :=
  (Classical.choose_spec (costEx j0 d n)).1
theorem rising (j0 : 0 < s.pt j 0) (d n) : cost j0 d n < cost j0 d (n+1) := by
  obtain ⟨U,e⟩ := optimum j0 d (n+1)
  rw [←e]
  exact Nat.lt_of_le_of_lt (cheap j0 ⟨U.cut,rfl⟩) (Nat.lt_of_lt_of_le
    ((U.hop n (Nat.lt_succ_self _)).1 d (Nat.le_refl _))
    ((U.asc _ (Nat.le_refl _)).le (Nat.zero_le _) (Nat.le_refl _)))

def Col (j : s.M) (d : Nat) (t : SeqN) := Asc (d+1) t ∧ Hop s (d+1) (orbit j) t

theorem compress (j0 : 0 < s.pt j 0) (hd : 1 ≤ d) (ht : Col j d t)
    (hn : cost j0 d n < t 0) : ∃ U : Trail s d n t, U.y n d ≤ t (d+1) := by
  obtain ⟨q,_,eq,l⟩ := ht.2.2 (d+1) (by omega) (Nat.le_refl _)
  obtain ⟨U,e⟩ := optimum j0 d n
  have h : ∀ i, i ≤ d → s.pt q (orbit j i) = t i := fun i hi => eq i (by omega)
  refine ⟨U.lift q h,?_⟩
  cases n with
  | zero => exact Nat.le_of_lt (ht.1 _ _ (Nat.lt_succ_self _) (Nat.le_refl _))
  | succ k =>
    rw [←e] at hn
    exact Nat.le_trans (Nat.le_of_lt (s.strict q hn)) (l 0 (by omega))

theorem Trail.starts {B : SeqN} (U : Trail s d n B) {i} (hi : i ≤ n) :
    B 0 ≤ U.y i 0 := by
  induction i with
  | zero => rw [U.start]; exact Nat.le_refl _
  | succ i ih =>
    exact Nat.le_trans (ih (by omega)) (Nat.le_of_lt ((U.hop i hi).1 _ (Nat.zero_le _)))

theorem smallPath (j0 : 0 < s.pt j 0) (hd : 1 ≤ d) (ht : Col j d t)
    (hn : cost j0 d n < t 0) (r : Nat) (hr : r+4 < d+1) :
    ∃ Y : Nat → SeqN, Y 0 = t ∧
      (∀ i, i < n → Hop (restrict s (orbit j (d+1)+1)) (r+4) (Y i) (Y (i+1))) ∧
        Y n (r+2) ≤ t (d+1) := by
  obtain ⟨U,le⟩ := compress j0 hd ht hn
  refine ⟨U.y,U.start,?_,Nat.le_trans
    ((U.asc _ (Nat.le_refl _)).le (by omega) (Nat.le_refl _)) le⟩
  exact fun i hi => ((U.hop i hi).trunc (by omega : r+4 ≤ d)).restrict
    (Nat.le_trans (ht.2.1 _ (Nat.le_refl _)) (U.starts (Nat.le_of_lt hi)))

theorem colAct (j0 : 0 < s.pt j 0) (ht : Col j d t) (m : (restrict s (orbit j (d+1)+1)).M) :
    Col j d (onSeq m t) := by
  refine ⟨fun _ _ a b => s.strict m.val (ht.1 _ _ a b),?_⟩
  apply (ht.2.map m.val).replace
  intro i hi
  refine m.property _ (Nat.lt_succ_of_le ?_)
  rcases Nat.eq_or_lt_of_le hi with rfl|l
  · exact Nat.le_refl _
  exact Nat.le_of_lt (orbAsc j0 l)

noncomputable def frame (j0 : 0 < s.pt j 0) (hd : 1 ≤ d) (z : Nat) : Frame where
  s := restrict s (orbit j (d+1)+1)
  h := d+1
  e := cost j0 d
  inc i := Nat.le_of_lt (rising j0 d i)
  low := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => exact Nat.lt_of_le_of_lt ih (rising j0 d k)
  C a := z < a
  up _ _ h l := Nat.lt_of_lt_of_le l h
  useCol := Col j d
  asc _ h := h.1
  edge t u := orbit j (d+1) < t 0 ∧ Hop s (d+1) t u
  hop _ _ a := a.2.restrict a.1
  colMap m _ h := colAct j0 h m
  edgeMap m _ _ a := ⟨Nat.lt_of_lt_of_le a.1 (ptInfl m.val _),a.2.map m.val⟩
  zero t ht := by
    have c := cheap j0 (gridEnds j0 (Nat.le_refl d) 0)
    rw [grid0] at c
    exact Nat.lt_of_le_of_lt c (ht.2.1 _ (by omega))
  succ k t ht l := by
    obtain ⟨U,le⟩ := compress j0 hd ht l
    have a : Asc d (orbit j) := fun _ _ h _ => orbAsc j0 h
    exact Nat.le_trans (cheap j0 ⟨U.push a (ht.2.trunc (by omega)),rfl⟩) le
  small _ ht _ hn := smallPath j0 hd ht hn

end LaverCPS
