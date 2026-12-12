import ZCompare
/-! Bounded-prefix storage for a formula over arbitrary labels. The
    additional fixed interval in an existential witness is essential. -/
set_option autoImplicit false
namespace Zerm
open LaverCPS LaverCPS.InnerInduction
variable {P : Dom} {w : Frame} {d n : Nat} {A : Signs (P ⋄ Lab)}
  {p : El P w} {o : Slice d} {t v : SeqN} {q : w.s.M} {c : Cell}
  {x : Obj w} {b : Bool}

def record (A : Signs (P ⋄ Lab)) (n : Nat) (p : El P w) (o : Slice d) (c : Cell)
    (b : Bool) (x : Obj w) (t : SeqN) :=
  ∃ (m : w.s.M) (Y : Path w n), Stops m c ∧ Matches (w:=w) o m (Y.y 0) ∧
    Before (Y.y 0) t 3 ∧ Y.y n w.h < t 3 ∧
    (A.side b).holds w ((P w).go m p,x) (Y.y 0)

def name (inc : Varies A) (n : Nat) (p : El P w) (o : Slice d) (c : Cell)
    (hp : (P w).supp p < o.lo) (ne : c ≠ []) (hc : Cap c o.hi)
    (hz : w.e 0 ≤ o.hi) : Bundle w where
  c := c
  s := o.hi
  nonempty := ne
  cap := hc
  base := hz
  rd j := record A n ((P w).go j p) (mv j o) (shift j c)
  fix := by
    intro j h f k
    have hf : Fix w.s h ((mv j o).hi+1) := f
    have ps : (P w).supp ((P w).go j p) < (mv j o).lo :=
      Nat.lt_of_le_of_lt ((P w).bound ..) (w.s.strict j hp)
    have pl := Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt ps) ((mv j o).le_hi _))
    have sh : shift h (shift j c) = shift j c := by
      apply shift_fixed
      intro a ha i hi
      obtain ⟨b,hb,rfl⟩ := shifted j ha
      exact f _ (Nat.lt_of_lt_of_le hi (Nat.succ_le_succ (ptMono j (hc _ hb))))
    simp only [Space.comp, mv_mul,shift_comp,mv_fix h _ hf, Space.fix _ _ _ _ f pl, sh]
  up := by
    rintro j b y t v eq le ⟨m,Y,f,he,hb,hl,a⟩
    exact ⟨m,Y,f,he,fun i hi => (hb i hi).trans (eq i hi),Nat.lt_of_lt_of_le hl le,a⟩
  mono := by
    rintro j b y z le t ⟨m,Y,f,he,hb,hl,a⟩
    exact ⟨m,Y,f,he,hb,hl,inc b w _ _ _ _ le a⟩
  push := by
    rintro j h b y t ⟨m,Y,f,he,hb,hl,a⟩
    rw [shift_comp]
    refine ⟨w.s.app h m,Y.lift h,f.square h,?_,prefix_eq hb (Nat.le_refl _),w.s.strict h hl,?_⟩
    · intro i
      change w.s.pt (w.s.app h m) (w.s.pt (w.s.mul h j) (o.val i)) = _
      rw [w.s.pt_mul, ←w.s.pt_mul, w.s.square, w.s.pt_mul]
      exact congrArg (w.s.pt h) (he i)
    · rw [Space.comp _ h j, ←Space.comp, w.s.square, Space.comp]
      exact ((A.side b).reg w).cov _ _ h a
  back := by
    rintro j h hf b y t ⟨m,Y,f,he,hb,hl,a⟩
    rw [shift_comp] at f
    refine ⟨w.s.mul m h,Y,hf.compose f,?_,hb,hl,?_⟩
    · intro i
      specialize he i
      change w.s.pt m (w.s.pt (w.s.mul h j) (o.val i)) = _ at he
      rw [w.s.pt_mul] at he
      rw [w.s.pt_mul]
      exact he
    · rw [Space.comp _ h j] at a
      rw [Space.comp _ m h]
      exact a

theorem stopAt {j : w.s.M} {l} (h : Fix w.s j l) (a : ∀ A ∈ c, A.hi < l) :
    Stops j c := by
  rintro A L rfl i hi
  exact h _ (Nat.lt_trans (Nat.lt_of_lt_of_le hi (A.le_hi ⟨0,by decide⟩))
    (a A (by simp)))

theorem write (hp : (P w).supp p < o.lo) (cp : ∀ a ∈ c, a.hi < o.lo)
    (hq : Fix w.s q o.lo) (eq : Matches (w:=w) o q t)
    (h : w.s.M) (hf : Fix w.s h (t 0)) (hb : Before (onSeq h t) v 3)
    (hl : w.s.pt h (v 0) ≤ v 3)
    (Y : Path w n) (st : Y.y 0 = t) (endlt : Y.y n w.h < v 0)
    (hx : Av Lab w x t) (ha : (A.side b).holds w (p,x) t) :
    record A n p o c b x v := by
  have lt : o.lo ≤ t 0 := by
    have he : w.s.pt q o.lo = t 0 := eq ⟨0,by omega⟩
    exact Nat.le_trans (ptInfl q o.lo) (Nat.le_of_eq he)
  have hm : Fix w.s (w.s.mul h q) o.lo := by
    intro i hi
    rw [w.s.pt_mul,hq _ hi,hf _ (Nat.lt_of_lt_of_le hi lt)]
  refine ⟨w.s.mul h q,Y.lift h,stopAt hm cp,?_,?_,Nat.lt_of_lt_of_le (w.s.strict h endlt) hl,?_⟩
  · intro i
    change _ = w.s.pt h (Y.y 0 i.val)
    rw [w.s.pt_mul,eq,st]
  · rw [show (Y.lift h).y 0 = onSeq h t by rw [←st];rfl]
    exact hb
  · rw [Space.comp,Space.fix _ _ _ _ hq hp,Space.fix _ _ _ _ hf (Nat.lt_of_lt_of_le hp lt)]
    have a := ((A.side b).reg w).cov (p,x) t h ha
    change (A.side b).holds w ((P w).go h p,send h x) _ at a
    rw [Space.fix _ _ _ _ hf (Nat.lt_of_lt_of_le hp lt),sFix h x hf hx] at a
    change (A.side b).holds w (p,x) (onSeq h (Y.y 0))
    rw [st]
    exact a
end Zerm
