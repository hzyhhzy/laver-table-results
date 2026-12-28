import F1Segments.Tape

/-! Pairing code, finite arrays of digits and the arithmetical tape condition. -/
namespace F1.Tape

def pair (a b : Nat) := 2^a * (2*b+1)
def tag (k : Nat) (l : List Nat) := pair k (l.foldr pair 0)
def encode : Cell → Nat
  | .look d a b c => tag 0 [d,a,b,c]
  | .power d i a => tag 1 [d,i,a]
  | .query i b z c => tag 2 [i,b,z,c]
  | .skip i b z => tag 3 [i,b,z]
  | .halt i b => tag 4 [i,b]

theorem pair_inj {a b c d} : pair a b = pair c d ↔ a = c ∧ b = d := by
  constructor
  · unfold pair
    induction a generalizing c with
    | zero =>
      cases c with
      | zero => simp; omega
      | succ c => rw [Nat.pow_zero,Nat.one_mul,Nat.pow_succ, Nat.mul_comm (2^c) 2,Nat.mul_assoc]; omega
    | succ a ih =>
      cases c with
      | zero => rw [Nat.pow_zero,Nat.one_mul,Nat.pow_succ, Nat.mul_comm (2^a) 2,Nat.mul_assoc]; omega
      | succ c =>
        rw [Nat.pow_succ,Nat.pow_succ, Nat.mul_comm (2^a) 2,Nat.mul_comm (2^c) 2,
          Nat.mul_assoc,Nat.mul_assoc]
        intro h
        have g := ih (c := c) (by omega)
        omega
  · rintro ⟨rfl,rfl⟩; rfl

theorem encode_inj {c d} : encode c = encode d ↔ c = d := by
  cases c <;> cases d <;> simp [encode,tag,pair_inj]

def read (B c i v : Nat) : Prop :=
  v < B ∧ ∃ q, q < c+1 ∧ ∃ r, r < B^i ∧ c = r + B^i * (v + B*q)

theorem read_iff {B c i v : Nat} (p : 0 < B) :
    read B c i v ↔ c / B^i % B = v := by
  constructor
  · rintro ⟨h,q,_,r,s,e⟩
    rw [e,Nat.add_mul_div_left _ _ (Nat.pow_pos p),Nat.div_eq_of_lt s,
      Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
  · rintro rfl
    refine ⟨Nat.mod_lt _ p,c / B^i / B,Nat.lt_succ_of_le
      (Nat.le_trans (Nat.div_le_self _ _) (Nat.div_le_self _ _)),c % B^i,
      Nat.mod_lt _ (Nat.pow_pos p),?_⟩
    rw [Nat.mod_add_div,Nat.mod_add_div]

theorem read_unique {B c i v w} (h : read B c i v) (g : read B c i w) : v = w := by
  have p : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le _) h.1
  exact ((read_iff p).mp h).symm.trans ((read_iff p).mp g)

def push (B c l v : Nat) := c + B^l * v

theorem push_top {B c l v} (small : c < B^l) (h : v < B) :
    read B (push B c l v) l v :=
  ⟨h,0,by omega,c,small,by simp [push]⟩

theorem push_bound {B c l v} (small : c < B^l) (h : v < B) :
    push B c l v < B^(l+1) := by
  have a := Nat.mul_le_mul_left (B^l) h
  change B^l * (v+1) ≤ _ at a
  rw [Nat.mul_succ] at a
  unfold push
  rw [Nat.pow_succ]; omega

theorem push_old {B c l v i w} (p : 0 < B) (lt : i < l) (h : read B c i w) :
    read B (push B c l v) i w := by
  obtain ⟨n,e⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ l from lt)
  rw [read_iff p] at h ⊢
  unfold push
  rw [e,Nat.pow_add,Nat.pow_succ,Nat.mul_assoc,Nat.mul_assoc,
    Nat.add_mul_div_left _ _ (Nat.pow_pos p),Nat.add_mul_mod_self_left,h]

def seen (B c i : Nat) (a : Cell) := ∃ j, j < i ∧ read B c j (encode a)
def lines (B c l : Nat) := ∀ i, i < l → ∃ a, read B c i (encode a) ∧ step (seen B c i) a
def packed (a : Cell) := ∃ B l c, 1 < B ∧ c < B^l ∧
  (∃ i, i < l ∧ i+1 = l ∧ read B c i (encode a)) ∧ lines B c l

theorem from_lines {B c l} (h : lines B c l) {i} (p : i < l)
    {a} (q : read B c i (encode a)) : Certified a := by
  obtain ⟨x,r,s⟩ := h i p
  cases encode_inj.mp (read_unique r q)
  apply introduce
  apply mono s
  rintro y ⟨j,t,u⟩
  exact from_lines h (Nat.lt_trans t p) u
termination_by i

theorem choose_base (l : List Cell) : ∃ B, 1 < B ∧ ∀ a ∈ l, encode a < B := by
  induction l with
  | nil => exact ⟨2,by decide,by simp⟩
  | cons a l ih =>
    obtain ⟨B,p,g⟩ := ih
    refine ⟨B+encode a,by omega,?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl|h
    · omega
    · have := g b h; omega

theorem to_lines {l} (h : Valid l) {B : Nat} (p : 1 < B) (g : ∀ a ∈ l, encode a < B) :
    ∃ c, c < B^l.length ∧ lines B c l.length ∧ (∀ a ∈ l, seen B c l.length a) ∧
    (∀ a d, l = a::d → read B c d.length (encode a)) := by
  induction h with
  | nil => exact ⟨0,by simp,by simp [lines],by simp,by simp⟩
  | @cons a l h s ih =>
    obtain ⟨c,q,r,t,_⟩ := ih (fun x w => g x (.tail _ w))
    have k := g a (.head _)
    have b := push_top q k
    have f : ∀ i x, i < l.length → read B c i x → read B (push B c l.length (encode a)) i x :=
      fun _ _ u v => push_old (by omega) u v
    refine ⟨_,push_bound q k,?_,?_,?_⟩
    · intro i hi
      rw [List.length_cons] at hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with u|rfl
      · obtain ⟨x,v,w⟩ := r i u
        refine ⟨x,f _ _ u v,mono w ?_⟩
        rintro y ⟨j,z,e⟩
        exact ⟨j,z,f _ _ (Nat.lt_trans z u) e⟩
      · refine ⟨a,b,mono s ?_⟩
        rintro y e
        obtain ⟨j,u,v⟩ := t y e
        exact ⟨j,u,f _ _ u v⟩
    · intro x hx
      rw [List.length_cons]
      rcases List.mem_cons.mp hx with rfl|e
      · exact ⟨_,Nat.lt_succ_self _,b⟩
      · obtain ⟨j,u,v⟩ := t x e
        exact ⟨j,by omega,f _ _ u v⟩
    · intro x d e
      cases e; exact b

theorem packed_iff (a : Cell) : packed a ↔ Certified a := by
  constructor
  · rintro ⟨_,_,_,_,_,⟨_,p,_,q⟩,h⟩
    exact from_lines h p q
  · rintro ⟨l,h⟩
    obtain ⟨B,p,g⟩ := choose_base (a::l)
    obtain ⟨c,q,r,_,t⟩ := to_lines h p g
    exact ⟨B,_,c,p,q,⟨l.length,Nat.lt_succ_self _,rfl,t _ _ rfl⟩,r⟩

theorem packed_halt (i x) : packed (.halt i x) ↔ ∃ v, Run i x v :=
  (packed_iff _).trans (certified_iff _ _)

end F1.Tape
