import F1Segments.Restart

/-! Numerical meaning of the five record types of the termination formula.
Rows are stored in reverse, so a premise is always in the tail. -/
namespace F1.Tape

inductive Cell where
  | look (d a b c : Nat)
  | power (d i a : Nat)
  | query (i b z c : Nat)
  | skip (i b z : Nat)
  | halt (i b : Nat)
deriving DecidableEq, Repr

def step (P : Cell → Prop) : Cell → Prop
  | .look d a b c => 0 < a ∧ a ≤ d ∧ 0 < b ∧ b ≤ d ∧ 0 < c ∧ c ≤ d ∧
    ((a = d ∧ c = b) ∨ (a < d ∧
       ((b = 1 ∧ c = a+1) ∨ ∃ y t, 0 < y ∧ b = y+1 ∧ P (.look d a y t) ∧ P (.look d t (a+1) c))))
  | .power d i a => (i = 0 ∧ a = 1) ∨ ∃ j t, i = j+1 ∧ P (.power d j t) ∧ P (.look d 1 t a)
  | .query i b z c => b ≤ z ∧ ∃ a, P (.power (2^z) i a) ∧ P (.look (2^z) a (2^b) c)
  | .skip i b z => z = b ∨ ∃ t, z = t+1 ∧ P (.skip i b t) ∧ P (.query i b t (2^t))
  | .halt i b => b = 0 ∨ (0 < b ∧ ∃ z c y, P (.skip i b z) ∧ P (.query i b z c) ∧
      c < 2^z ∧ z = y+2 ∧ P (.halt (i+1) y))

theorem mono {P Q : Cell → Prop} {c} (h : step P c)
    (f : ∀ x, P x → Q x) : step Q c := by
  cases c <;> simp only [step] at *
  · obtain ⟨p,q,r,s,t,u,v⟩ := h
    refine ⟨p,q,r,s,t,u,v.imp_right (fun w => ⟨w.1,w.2.imp_right ?_⟩)⟩
    rintro ⟨y,a,b,d,e,g⟩; exact ⟨y,a,b,d,f _ e,f _ g⟩
  · apply h.imp_right; rintro ⟨j,t,a,b,d⟩; exact ⟨j,t,a,f _ b,f _ d⟩
  · obtain ⟨p,a,q,r⟩ := h; exact ⟨p,a,f _ q,f _ r⟩
  · apply h.imp_right; rintro ⟨t,a,b,d⟩; exact ⟨t,a,f _ b,f _ d⟩
  · apply h.imp_right; rintro ⟨a,z,b,y,p,q,r,s,t⟩; exact ⟨a,z,b,y,f _ p,f _ q,r,s,f _ t⟩

inductive Valid : List Cell → Prop
  | nil : Valid []
  | cons {c l} : Valid l → step (· ∈ l) c → Valid (c :: l)

def Certified (c : Cell) := ∃ l : List Cell, Valid (c :: l)

theorem Valid.append {l r} (hl : Valid l) (hr : Valid r) : Valid (l ++ r) := by
  induction hl with
  | nil => exact hr
  | cons _ h ih => exact .cons ih (mono h (fun _ p => List.mem_append_left _ p))

theorem merge {cs : List Cell} (g : ∀ x ∈ cs, Certified x) :
    ∃ l, Valid l ∧ ∀ x ∈ cs, x ∈ l := by
  induction cs with
  | nil => exact ⟨[],.nil,by simp⟩
  | cons c cs ih =>
    obtain ⟨l,hl⟩ := g c (by simp)
    obtain ⟨r,hr,w⟩ := ih (fun x h => g x (by simp [h]))
    refine ⟨_,hl.append hr,?_⟩
    simp only [List.mem_cons,List.mem_append]
    rintro x (rfl|h)
    · exact .inl (.inl rfl)
    · exact .inr (w _ h)

theorem introduce {c} (h : step Certified c) : Certified c := by
  suffices ∃ cs : List Cell, (∀ x ∈ cs, Certified x) ∧ step (· ∈ cs) c by
    obtain ⟨_,g,s⟩ := this
    obtain ⟨l,v,w⟩ := merge g
    exact ⟨l,.cons v (mono s w)⟩
  cases c <;> simp only [step] at *
  · obtain ⟨p,q,r,s,t,u,h⟩ := h
    rcases h with h|⟨w,h|⟨y,a,b,d,e,g⟩⟩
    · exact ⟨[],by simp,p,q,r,s,t,u,.inl h⟩
    · exact ⟨[],by simp,p,q,r,s,t,u,.inr ⟨w,.inl h⟩⟩
    · exact ⟨[_,_], by simpa only [List.forall_mem_cons,List.not_mem_nil,false_implies,
        implies_true, and_true] using And.intro e g,p,q,r,s,t,u,.inr ⟨w,.inr ⟨y,a,b,d,by simp,by simp⟩⟩⟩
  · rcases h with h|⟨j,t,a,b,d⟩
    · exact ⟨[],by simp,.inl h⟩
    · refine ⟨[_,_],?_,.inr ⟨j,t,a,.head _,.tail _ (.head _)⟩⟩
      simp [b,d]
  · obtain ⟨p,a,q,r⟩ := h
    refine ⟨[_,_],?_,p,a,.head _,.tail _ (.head _)⟩
    simp [q,r]
  · rcases h with h|⟨t,a,b,d⟩
    · exact ⟨[],by simp,.inl h⟩
    · refine ⟨[_,_],?_,.inr ⟨t,a,.head _,.tail _ (.head _)⟩⟩
      simp [b,d]
  · rcases h with h|⟨a,z,b,y,p,q,r,s,t⟩
    · exact ⟨[],by simp,.inl h⟩
    · refine ⟨[_,_,_],?_,.inr ⟨a,z,b,y,.head _,.tail _ (.head _),r,s,.tail _ (.tail _ (.head _))⟩⟩
      simp [p,q,t]

def iter (d : Nat) : Nat → Nat
  | 0 => 1
  | i+1 => table d 1 (iter d i)

theorem iter_row (z i) : iter (2^z) i = row z i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [iter,row,ih]

def result (i b z) := table (2^z) (row z i) (2^b)

def meaning : Cell → Prop
  | .look d a b c => c = table d a b
  | .power d i a => a = iter d i
  | .query i b z c => b ≤ z ∧ c = result i b z
  | .skip i b z => b ≤ z ∧ ∀ t, b ≤ t → t < z → hit i b t = false
  | .halt i b => ∃ v, Run i b v

theorem local_sound {c : Cell} (h : step meaning c) : meaning c := by
  cases c <;> simp only [step,meaning] at *
  · obtain ⟨p,q,r,s,t,u,h⟩ := h
    rcases h with ⟨rfl,rfl⟩|⟨w,⟨rfl,rfl⟩|⟨y,a,b,rfl,rfl,rfl⟩⟩
    · exact table_top.symm
    · exact (table_one w).symm
    · exact (table_succ w b s).symm
  · rcases h with ⟨rfl,rfl⟩|⟨j,t,rfl,rfl,rfl⟩ <;> rfl
  · obtain ⟨p,a,rfl,rfl⟩ := h; exact ⟨p,by rw [iter_row]; rfl⟩
  · rcases h with rfl|⟨t,rfl,⟨p,q⟩,_,e⟩
    · exact ⟨by omega,by intros; omega⟩
    · refine ⟨by omega,?_⟩
      intro u l k
      by_cases a : u = t
      · subst u; unfold result at e; simp [hit,e.symm]
      · exact q u l (by omega)
  · rcases h with rfl|⟨p,z,c,y,⟨q,r⟩,⟨_,rfl⟩,s,rfl,v,w⟩
    · exact ⟨_,.done _⟩
    · refine ⟨v,.step p (z := y+2) ⟨q,?_,r⟩ w⟩
      exact bne_iff_ne.mpr (Nat.ne_of_lt s)

theorem valid_sound {l} (w : Valid l) : ∀ c ∈ l, meaning c := by
  induction w with
  | nil => simp
  | cons _ h ih =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl|e
    · exact local_sound (mono h ih)
    · exact ih _ e

theorem sound {c} (h : Certified c) : meaning c := by
  obtain ⟨l,v⟩ := h
  exact valid_sound v _ (.head _)

theorem certify_table {d a b : Nat} (p : 0 < a) (q : a ≤ d) (r : 0 < b) (s : b ≤ d) :
    Certified (.look d a b (table d a b)) := by
  have t := table_bound q r s
  apply introduce
  refine ⟨p,q,r,s,t.1,t.2.1,?_⟩
  rcases Nat.lt_or_eq_of_le q with h|rfl
  · refine .inr ⟨h,?_⟩
    cases b with
    | zero => omega
    | succ y =>
      by_cases u : y = 0
      · subst y; exact .inl ⟨rfl,table_one h⟩
      have pos : 0 < y := by omega
      have a' := table_bound q pos (Nat.le_of_lt s)
      have gt := a'.2.2 h
      refine .inr ⟨y,table d a y,pos,rfl,certify_table p q pos (by omega),?_⟩
      rw [table_succ h pos s]
      exact certify_table a'.1 a'.2.1 (by omega) h
  · exact .inl ⟨rfl,table_top⟩
termination_by (d-a,b)
decreasing_by all_goals decreasing_tactic

theorem certify_row (z i) : Certified (.power (2^z) i (row z i)) := by
  induction i with
  | zero => exact introduce (.inl ⟨rfl,rfl⟩)
  | succ i ih =>
    obtain ⟨p,q⟩ := row_bound z i
    exact introduce (.inr ⟨i,_,rfl,ih,certify_table (by decide) (Nat.two_pow_pos _) p q⟩)

theorem certify_query (i) {b z} (h : b ≤ z) : Certified (.query i b z (result i b z)) :=
  introduce ⟨h,_,certify_row z i,certify_table (row_bound z i).1 (row_bound z i).2
    (Nat.two_pow_pos _) (Nat.pow_le_pow_right (by decide) h)⟩

theorem certify_skip {i b z} (p : b ≤ z) (h : ∀ t, b ≤ t → t < z → hit i b t = false) :
    Certified (.skip i b z) := by
  induction z with
  | zero => exact introduce (.inl (by omega))
  | succ z ih =>
    rcases Nat.lt_or_eq_of_le p with l|e
    · have l : b ≤ z := by omega
      have e := h z l (by omega)
      have r := certify_query i (show b ≤ z from l)
      have f : result i b z = 2^z := by simpa [result,hit] using e
      rw [f] at r
      exact introduce (.inr ⟨z,rfl,ih l (fun t a b => h t a (by omega)),r⟩)
    · exact introduce (.inl e.symm)

theorem complete {i b v} (h : Run i b v) : Certified (.halt i b) := by
  induction h with
  | done => exact introduce (.inl rfl)
  | @step i b z out p q _ ih =>
    have eq := Finite.hit_gt q.1 q.2.1
    have neq : result i b z ≠ 2^z := bne_iff_ne.mp q.2.1
    have bound : result i b z ≤ 2^z :=
      (table_bound (row_bound z i).2 (Nat.two_pow_pos _)
        (Nat.pow_le_pow_right (by decide) q.1)).2.1
    exact introduce (.inr ⟨p,z,_,z-2,certify_skip q.1 q.2.2,
      certify_query i q.1, Nat.lt_of_le_of_ne bound neq,by omega,ih⟩)

theorem certified_iff (i b) : Certified (.halt i b) ↔ ∃ v, Run i b v :=
  ⟨sound,fun ⟨_,h⟩ => complete h⟩

theorem total_iff : Total ↔ ∀ x, Certified (.halt 0 x) := by
  simp only [Total,Value,certified_iff]

end F1.Tape
