import ProofLength.ShortAction

/-! The retained tail, with its explicit (symbolic) number of steps. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace LaverLowerBounds.FiniteTable.ProofSize

variable {F : BinaryFamily} {m : Nat}

inductive Triples (F : BinaryFamily) (m : Nat) : Nat → Nat → Nat → Prop
  | nil {a} : a < m → Triples F m 0 a a
  | cons {n a b c} (P : Nat) : act F m P 0 = 1 → act F m P 1 = a →
      act F m P a = b → 1 < a → a < b →
      Triples F m n b c → Triples F m (n+1) a c

theorem Triples.endpoints {n a b : Nat} (t : Triples F m n a b) : a ≤ b ∧ b < m := by
  induction t with
  | nil h => exact ⟨Nat.le_refl _,h⟩
  | cons _ _ _ _ _ hab _ ih => exact ⟨Nat.le_trans (Nat.le_of_lt hab) ih.1,ih.2⟩

theorem Triples.append {n k a b c : Nat} (t : Triples F m n a b)
    (s : Triples F m k b c) : Triples F m (n+k) a c := by
  induction t with
  | nil _ => simpa using s
  | cons P h0 h1 h2 lo hab _ ih =>
      simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using
        Triples.cons P h0 h1 h2 lo hab (ih s)

theorem Triples.map {n a b : Nat} (t : Triples F m n a b) (R : Nat)
    (r0 : act F m R 0 = 0) (r1 : act F m R 1 = 1) (bm : act F m R b < m) :
    Triples F m n (act F m R a) (act F m R b) := by
  induction t with
  | nil _ => exact .nil bm
  | @cons n a b c P p0 p1 p2 lo ab t ih =>
    have bm' := Nat.lt_of_le_of_lt (act_mono F m R t.endpoints.1) bm
    refine .cons ((F m).mul R P) ?_ ?_ ?_ ?_ (act_strict_below_cap F m R a b ab bm') (ih bm)
    · have h := act_application F m R P 0
      rwa [r0,p0,r1] at h
    · have h := act_application F m R P 1
      rwa [r1,p1] at h
    · rw [act_application,p2]
    · have h := le_act F m R a (Nat.le_trans (Nat.le_of_lt ab)
        (Nat.le_of_lt (Nat.lt_of_le_of_lt t.endpoints.1 t.endpoints.2)))
      omega

theorem enlarge {a b c t n : Nat} (l : Lined F m a n b c)
    (tr : Triples F m t a b) (lo : 1 < a) :
    Triples F m (t * 2^n) a c := by
  induction l generalizing t with
  | nil _ => simpa using tr
  | @cons n b d c P ps pa pb bd tail ih =>
    have dm := Nat.lt_of_le_of_lt tail.endpoints.1 tail.endpoints.2
    have u := tr.map P (fixes_below_signature F m P 0 (by omega))
      (fixes_below_signature F m P 1 (by omega)) (by omega)
    rw [pa,pb] at u
    have tot := ih (tr.append u)
    rw [Nat.pow_succ,←Nat.mul_assoc,Nat.mul_two,←Nat.add_mul]
    exact tot

/-- Track the extra part instead of discarding the initial line. -/
theorem growTail {a b c t k r : Nat}
    (base : Lined F m 0 t 1 a) (added : Lined F m 0 k a b)
    (higher : Lined F m 1 r b c) :
    ∃ u, Lined F m 0 u a c ∧ t + u = (t+k) * 2^r := by
  induction higher generalizing k with
  | nil _ => exact ⟨_,added,by simp⟩
  | @cons n b d c P ps p1 pb bd tail ih =>
    have dm := Nat.lt_of_le_of_lt tail.endpoints.1 tail.endpoints.2
    have mapped := (base.append added).map P (by omega)
    have p0 := fixes_below_signature F m P 0 (by omega)
    rw [p0,p1,pb] at mapped
    obtain ⟨u,w,eq⟩ := ih (added.append mapped)
    refine ⟨u,w,?_⟩
    rw [eq, Nat.pow_succ, ←Nat.mul_assoc, Nat.mul_two, ←Nat.add_mul]
    congr 1; omega

def iterLine (n t : Nat) : Nat :=
  match n with
  | 0 => t
  | r+1 => iterLine r (t * 2^t)

theorem useTriples {a b c t k n : Nat}
    (tr : Triples F m n b c) (base : Lined F m 0 t 1 a) (added : Lined F m 0 k a b) :
    ∃ u, Lined F m 0 u a c ∧ t+u = iterLine n (t+k) := by
  induction tr generalizing k with
  | nil _ => exact ⟨k,added,rfl⟩
  | @cons n b d c P p0 p1 pb lo bd tail ih =>
    have dm := Nat.lt_of_le_of_lt tail.endpoints.1 tail.endpoints.2
    have mapped := (base.append added).map P (by omega)
    rw [p0,p1,pb] at mapped
    obtain ⟨u,w,eq⟩ := growTail base added mapped
    obtain ⟨v,q,tot⟩ := ih w
    refine ⟨v,q,?_⟩
    rw [iterLine,tot,eq]

theorem eight (F : BinaryFamily) (m : Nat) (h9 : 9 ≤ m) (am : act F m 7 2 < m) :
    Lined F m 0 8 1 (act F m 7 2) := by
  have d := getBase F m h9
  have line : Lined F m 0 2 1 4 := by
    exact .cons 1 (signature_from_nine m 1 0 h9 (by decide) (by decide))
      (act_from_low F m 1 0 2 1 h9 (LowProducts.v1_1 (F 9)) (by decide) (by decide))
      (act_from_low F m 1 1 12 2 h9 (LowProducts.v1_2 (F 9)) (by decide) (by decide)) (by decide)
      (.cons 3 (signature_from_nine m 3 0 h9 (by decide) (by decide))
        (act_from_low F m 3 0 4 2 h9 (LowProducts.v3_1 (F 9)) (by decide) (by decide))
        (act_from_low F m 3 2 464 4 h9 (LowProducts.v3_4 (F 9)) (by decide) (by decide)) (by decide)
        (.nil (by omega)))
  have rhs := line.map 13 (by rw [d.b4]; exact am)
  rw [d.b0,d.b1,d.b4] at rhs
  exact line.multiply rhs (by decide)

theorem bridgeLine (w : Bridge F m) :
    ∃ u, Lined F m w.a u w.u (rho F m) ∧ 8+u = iterLine 256 8 := by
  have ad := w.ad
  have db := w.db
  have bc := w.bc
  have cu := w.cu
  have ur := w.ur
  have rm := w.rm
  have lo := w.lo
  have h9 : 9 ≤ m := by omega
  have line : Lined F m 0 8 1 w.a := by
    rw [w.ga]; exact eight F m h9 (by rw [←w.ga];omega)
  have upper := line.map w.H (by rw [w.ha'];omega)
  rw [w.h0',w.h1',w.ha'] at upper
  have triple : Triples F m 1 w.a w.b :=
    .cons w.g w.g0 w.g1 w.ga' (by omega) (by omega) (.nil (by omega))
  have tr : Triples F m 256 w.a w.c := enlarge upper triple (by omega)
  obtain ⟨u,tail,eq⟩ := useTriples tr line (.nil (by omega))
  have final := tail.map w.K (by rw [w.kc];exact rm)
  rw [w.k0,w.ka,w.kc] at final
  exact ⟨u,final,eq⟩

#print axioms bridgeLine
end LaverLowerBounds.FiniteTable.ProofSize
