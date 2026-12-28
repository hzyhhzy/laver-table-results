import YarnChoice.Masters
import LTF.B.Code

/-! External countable case. Classical choice here is in the Lean
metatheory. The ground-model density and projection lemmas do not
require an object-theory choice principle. This is separate from the
arithmetically definable construction for a nonstandard stage system. -/
namespace YarnChoice
open LTF.CHOICE LTF.CHOICE.Lift
noncomputable section

namespace Enumerated
variable {P : Type} (A : Order P) (D : Nat → P → Prop)

def Hits (n : Nat) (p q : P) :=
  A.le q p ∧ ((∃ r, A.le r p ∧ D n r) → D n q)

theorem pick (n : Nat) (p : P) : ∃ q, Hits A D n p q := by
  by_cases a : ∃ q, A.le q p ∧ D n q
  · obtain ⟨q,l,g⟩ := a
    exact ⟨q,l,fun _ => g⟩
  exact ⟨p,A.refl _,fun g => (a g).elim⟩

variable (p : P)

def run : Nat → P
  | 0 => p
  | n+1 => Classical.choose (pick A D n (run n))

theorem step (n : Nat) : Hits A D n (run A D p n) (run A D p (n+1)) :=
  Classical.choose_spec (pick A D n _)

theorem later {i j : Nat} (l : i ≤ j) : A.le (run A D p j) (run A D p i) := by
  induction l with
  | refl => exact A.refl _
  | @step n _ ih => exact A.trans (step A D p n).1 ih

def filter (q : P) := ∃ i, A.le (run A D p i) q

theorem start : filter A D p p := ⟨0,A.refl _⟩

theorem base : Filter A (filter A D p) := by
  refine ⟨⟨p,start ..⟩,?_,?_⟩
  · rintro x y l ⟨n,h⟩
    exact ⟨n,A.trans h l⟩
  rintro x y ⟨i,h⟩ ⟨j,g⟩
  exact ⟨_,⟨max i j,A.refl _⟩,A.trans (later A D p (Nat.le_max_left ..)) h,
    A.trans (later A D p (Nat.le_max_right ..)) g⟩

theorem generic : Generic A D (filter A D p) := by
  refine ⟨base ..,?_⟩
  intro i q a d
  obtain ⟨u,_,l,k⟩ := (base A D p).meet a (show filter A D p (run A D p i) from ⟨i,A.refl _⟩)
  obtain ⟨v,h,b⟩ := d _ l
  exact ⟨_,⟨i+1,A.refl _⟩,(step A D p i).2 ⟨v,A.trans h k,b⟩⟩

end Enumerated

namespace Stages.Masters
open Levels.Admissible
open LTF.B (cons hd tl)
variable {U : Stages} (M : U.Masters) (read : ∀ i, Nat → U.C i)
  (D : ∀ i, Nat → U.C i → Prop)

def req (t i j : Nat) : M.valid.Node → Prop :=
  if t = 0 then Reaches i
  else if t = 1 then M.valid.Pull i (fun p => (U.Q i).le p (read i j))
  else M.valid.Pull i (D i j)

def requests (n : Nat) : M.valid.Node → Prop :=
  M.req read D (hd n) (hd (tl n)) (tl (tl n))

theorem covers (onto : ∀ i p, ∃ n, read i n = p) :
    Covers (L := U.levels) D (M.requests read D) := by
  constructor
  · intro i
    exact ⟨cons 0 (cons i 0),by simp only [requests, LTF.B.hd_cons, LTF.B.tl_cons]; rfl⟩
  · intro i p
    obtain ⟨k,rfl⟩ := onto i p
    exact ⟨cons 1 (cons i k),by simp only [requests, LTF.B.hd_cons, LTF.B.tl_cons]; rfl⟩
  intro i k
  exact ⟨cons 2 (cons i k),by simp only [requests, LTF.B.hd_cons, LTF.B.tl_cons]; rfl⟩

/-- For any enumerated families there is one sequence satisfying all
stage demands simultaneously. The seed can be any admissible node. -/
theorem simultaneous (onto : ∀ i p, ∃ n, read i n = p) (p : M.valid.Node) :
    ∃ G, G p ∧ (∀ i, Generic (U.Q i) (D i) (M.At G i)) ∧
    (∀ i, (U.link i).project (M.At G (i+1)) = M.At G i) ∧
    ∀ i x, M.At G i x → M.At G (i+1) (M.move i x) :=
  ⟨_,Enumerated.start _ _ p,M.family (Enumerated.generic _ _ p) (M.covers read D onto)⟩

end Stages.Masters
end
end YarnChoice
