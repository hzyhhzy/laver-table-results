import Coherence

/-! Formula evidence stored with a prefix-aligned path. The depth of the
    defining formula is independent of the rank used to read a name. -/
set_option autoImplicit false
namespace LaverCPS
open InnerInduction
variable {P : Dom} {X : Stage} {w : Frame} {d : Nat}

def slice (w : Frame) (t : SeqN) (ht : w.useCol t) (d : Nat) (hd : d ≤ w.h) :
    Slice d :=
  ⟨fun i => t i.val,fun _ k h => w.asc t ht _ _ h (Nat.le_trans (Nat.le_of_lt_succ k.isLt) hd)⟩


def Matches (o : Slice d) (j : w.s.M) (t : SeqN) :=
  ∀ i : Fin (d+1), w.s.pt j (o.val i) = t i.val

/-- O is a slice of the birth column. The argument x is supplied directly,
    even when it was obtained later than O. -/
def form (A : Signs (P ⋄ X.P)) (n : Nat) (p : El P w) (o : Slice d) : Name X w :=
  ⟨o.hi, fun j b x t =>
    ∃ (m : w.s.M) (Y : Path w n),
      Matches (w:=w) (mv j o) m (Y.y 0) ∧
      Before (Y.y 0) t (X.g.r+1) ∧
      Y.y n w.h < t (X.g.r+1) ∧
      (A.side b).holds w ((P w).go m ((P w).go j p),x) (Y.y 0)⟩

theorem form_shift (A : Signs (P ⋄ X.P)) (n : Nat) (p : El P w) (o : Slice d) (j) :
    shift j (form (X:=X) A n p o) = form (X:=X) A n ((P w).go j p) (mv j o) := by
  refine Name.ext rfl ?_
  intro k
  change (form (X:=X) A n p o).rd (w.s.mul k j) = _
  simp only [form, Space.comp, mv_mul]

theorem form_valid {A : Signs (P ⋄ X.P)} (inc : Increasing X A)
    (n : Nat) (p : El P w) (o : Slice d) (hp : (P w).supp p < o.lo) :
    Valid (form (X:=X) A n p o) := by
  constructor
  · intro j h hf
    rw [form_shift] at hf ⊢
    change Fix w.s h ((mv j o).hi+1) at hf
    have hs : (P w).supp ((P w).go j p) < (mv j o).lo :=
      Nat.lt_of_le_of_lt ((P w).bound ..) (w.s.strict j hp)
    have hs' := Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt hs) ((mv j o).le_hi _))
    rw [form_shift,mv_fix h _ hf,Space.fix _ _ _ _ hf hs']
  · rintro j b x t v eq le ⟨m,Y,he,hb,hl,a⟩
    exact ⟨m,Y,he,fun i hi => (hb i hi).trans (eq i hi),Nat.lt_of_lt_of_le hl le,a⟩
  · rintro j b x y t le ⟨m,Y,he,hb,hl,a⟩
    exact ⟨m,Y,he,hb,hl,inc b w _ _ _ _ le a⟩
  · rintro j h b x t ⟨m,Y,he,hb,hl,a⟩
    refine ⟨w.s.app h m,Y.lift h,?_,prefix_eq hb (Nat.le_refl _),w.s.strict h hl,?_⟩
    · intro i
      change w.s.pt (w.s.app h m) (w.s.pt (w.s.mul h j) (o.val i)) = _
      rw [w.s.pt_mul, ←w.s.pt_mul, w.s.square, w.s.pt_mul]
      exact congrArg (w.s.pt h) (he i)
    · rw [Space.comp _ h j, ←Space.comp, w.s.square, Space.comp]
      exact ((A.side b).reg w).cov _ _ h a
  · rintro j h b x t ⟨m,Y,he,hb,hl,a⟩
    refine ⟨w.s.mul m h,Y,?_,hb,hl,?_⟩
    · intro i
      specialize he i
      change w.s.pt m (w.s.pt (w.s.mul h j) (o.val i)) = _ at he
      rw [w.s.pt_mul] at he
      rw [w.s.pt_mul]
      exact he
    · rw [Space.comp _ h j] at a
      rw [Space.comp _ m h]
      exact a

end LaverCPS
