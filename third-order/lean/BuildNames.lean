import Evaluation

set_option autoImplicit false
namespace LaverCPS
open InnerInduction
variable {P X Y : Dom} {d : Nat}

def slice (w : Frame) (t : SeqN) (ht : w.useCol t) (d : Nat) (hd : d ≤ w.h) :
    Slice d :=
  ⟨fun i => t i.val,fun _ k h => w.asc t ht _ _ h (Nat.le_trans (Nat.le_of_lt_succ k.isLt) hd)⟩

def prolong (o : Slice d) : SeqN := fun n => o.val ⟨min n d,by omega⟩
theorem prolong_eq (o : Slice d) (i : Fin (d+1)) :
    prolong o i.val = o.val i :=
  congrArg o.val (Fin.ext (Nat.min_eq_left (Nat.le_of_lt_succ i.isLt)))

def Signs.side (A : Signs P) (b : Bool) : Ty P := if b then A.a else A.b
def depth (A : Signs P) := max A.a.r A.b.r + 2
theorem side_le (A : Signs P) (b : Bool) : (A.side b).r + 2 ≤ depth A := by
  unfold Signs.side depth
  split <;> omega

def body (w : Frame) (A : Signs (P ⋄ X)) : Formula (P w) (El X w) (depth A) :=
  fun b p x o => (A.side b).holds w (p,x) (prolong o)

theorem body_cov (w : Frame) (A : Signs (P ⋄ X)) :
    Cov (P w) (body w A) (X w).go := fun b _ _ _ j h => ((A.side b).reg w).cov _ _ j h

theorem body_eq {w : Frame} {A : Signs (P ⋄ X)} {t : SeqN}
    (p : El P w) (x : El X w) (b : Bool) {o : Slice (depth A)}
    (eq : ∀ i, o.val i = t i.val) :
    body w A b p x o ↔ (A.side b).holds w (p,x) t := by
  have l := side_le A b
  have ee (i : Nat) (hi : i ≤ (A.side b).r) : prolong o i = t i :=
    (prolong_eq o ⟨i,by omega⟩).trans (eq _)
  exact ⟨(A.side b).same ee,(A.side b).same fun i hi => (ee i hi).symm⟩

theorem makeK {w : Frame} {A : Signs (P ⋄ X)} {t : SeqN}
    (p : El P w) (x : El X w) (b : Bool) {o : Slice (depth A)}
    (eq : ∀ i, o.val i = t i.val)
    (h : (¬ₜ (A.side b)).holds w (p,x) t) :
    K (P w) (X w).go w.C (body w A) b p x o
      ⟨(A.side b).r+2, Nat.lt_succ_of_le (side_le A b)⟩ := by
  intro j hj
  rw [eq]
  apply h j
  exact (body_eq (A := A) (w := w) (t := onSeq j t) ((P w).go j p) ((X w).go j x)
    b (o := mv j o) (fun i => congrArg (w.s.pt j) (eq i))).mp hj

def dropY (P X Y : Dom) : Map (P ⋄ Y ⋄ X) (P ⋄ X) := (fst P Y).lift X

/-- Both conversions at once, including every future reading of the name. -/
def Creates (A : Signs (P ⋄ X)) (L : Signs (P ⋄ Y ⋄ X)) :=
  ∀ (w : Frame) (o : Slice (depth A)) (p : El P w), (P w).supp p < o.lo →
    ∃ y : El Y w, (Y w).supp y ≤ o.hi ∧
    ∀ (j q : w.s.M) (t : SeqN) (x : El X w) (b : Bool),
      let u := mv j o
      let a := (P w).go j p
      let z := (Y w).go j y
      Fix w.s q u.lo → (∀ i, (mv q u).val i = t i.val) → Av X w x t →
      (∀ v : SeqN, (mv q u).hi < v 0 → (A.side b).holds w (a,x) t →
        (L.side b).holds w ((a,z),x) v) ∧
      ((L.side b).holds w ((a,z),x) t → (¬ₜ (A.side b)).holds w (a,x) t →
        w.C (w.s.pt q (t 0)))

theorem createsSet (A : Signs (P ⋄ N)) : Creates A (setPair P) := by
  intro w o p hp
  let D := body w A
  let y : SetName w.s := ⟨formSet (P w) D p o,set_valid D (body_cov w A) _ _ hp⟩
  refine ⟨y,Nat.le_refl _,?_⟩
  intro j q t x b u a z hq he hx
  have hpa : (P w).supp a < u.lo := Nat.lt_of_le_of_lt ((P w).bound ..) (w.s.strict j hp)
  have eqz : (show SetName w.s from z).val = formSet (P w) D a u := formSet_shift D p o j
  have read (v : SeqN) : ((setPair P).side b).holds w ((a,z),x) v ↔
      (formSet (P w) D a u).rd w.s.e b x (v 0) := by
    rw [←eqz]; cases b <;> rfl
  have ht : (mv q u).lo = t 0 := he ⟨0,by omega⟩
  constructor
  · intro v hv ha
    exact (read v).mpr (set_pack D a u hpa q hq b x _ hv ((body_eq a x b he).mpr ha))
  · intro hl hk
    have hr := (read t).mp hl
    rw [← ht] at hr ⊢
    exact set_unpack D (body_cov w A) a u hpa q hq b x _ w.up hr (makeK a x b he hk)

theorem createsFam (A : Signs (P ⋄ S))
    (inc : ∀ w, Increasing (P w) (body w A)) : Creates A (famPair P) := by
  intro w o p hp
  let D := body w A
  let y : FamName w.s := ⟨formFam (P w) D p o,family_valid D (body_cov w A) (inc w) _ _ hp⟩
  refine ⟨y,Nat.le_refl _,?_⟩
  intro j q t x b u a z hq he hx
  have hpa : (P w).supp a < u.lo := Nat.lt_of_le_of_lt ((P w).bound ..) (w.s.strict j hp)
  have eqz : (show FamName w.s from z).val = formFam (P w) D a u := formFam_shift D p o j
  have read (v : SeqN) : ((famPair P).side b).holds w ((a,z),x) v ↔
      (formFam (P w) D a u).rd w.s.e b x (v 0) := by
    rw [←eqz]; cases b <;> rfl
  have ht : (mv q u).lo = t 0 := he ⟨0,by omega⟩
  constructor
  · intro v hv ha
    exact (read v).mpr (family_pack D a u q hq b x _ hv ((body_eq a x b he).mpr ha))
  · intro hl hk
    have hr := (read t).mp hl
    change (S w).supp x < t 0 at hx
    rw [← ht] at hr hx ⊢
    exact family_unpack D (body_cov w A) (inc w) a u hpa q hq b x hx _ w.up hr (makeK a x b he hk)
end LaverCPS
