import F1PA.Quantifiers

/-! From the name convention (two alternating slots and one test slot)
to the translation convention (fresh slots at each recursive call).
Start by transporting the empty and successor predicates. -/
namespace F1PA.ZF
open LTF.A.Model
open LTF.B.FromTape.Source
open Formula
noncomputable section
set_option maxHeartbeats 1100000
variable {M : Type} [Ops M] {k : Kind} {x y i j u v p q r t z : M}
local infixr:40 " ⇒ " => Formula.imp

def stepBody (t j i : M) :=
  iffS (member t i) (orS (member t j) (equal t j))
def onlyAt (k : Kind) (i p : M) := ∀ x, i ≠ x → Fresh k x p
variable [IsPA M]

theorem different (h : lt i j) : i ≠ j := fun e => lt_irrefl _ (e ▸ h : lt j j)
theorem small_big (h : lt i (num 2)) (g : le (num 2) z) : i ≠ z :=
  different (lt_of_lt_of_le h g)
theorem big_step (g : le (num 2) z) : le (num 2) (S z) :=
  le_trans g (le_of_lt (lt_succ_self z))
theorem diff_step (g : le (num 2) z) : num 2 ≠ S z :=
  different (lt_of_le_of_lt g (lt_succ_self z))

theorem only_empty (k : Kind) (i t : M) : onlyAt k i (allS t (negS (member t i))) := by
  intro x h
  by_cases e : t = x
  · subst x; exact bound _ _ _
  exact ((Fresh.mem e h).neg).all _

theorem fresh_succ (a : j ≠ x) (b : i ≠ x) : Fresh k x (allS t (stepBody t j i)) := by
  by_cases e : t = x
  · subst x; exact bound _ _ _
  have l := Fresh.mem (k:=k) e b
  have g := (Fresh.mem (k:=k) e a).neg.imp (Fresh.eq e a)
  exact ((l.imp g).both (g.imp l)).all _

theorem only_succ (h : onlyAt k j p) (i t : M) :
    onlyAt k i (exS j (andS p (allS t (stepBody t j i)))) := by
  intro x d
  by_cases e : j = x
  · subst x; exact Fresh.binder _ _ _
  exact ((h x e).both (fresh_succ e d)).ex j

def blank (k : Kind) (i t : M) : Formula M k :=
  ⟨_,(formed_mem k t i).neg.all t⟩
def cell (k : Kind) (t j i : M) : Formula M k :=
  let l := formed_mem k t i
  let g := (formed_mem k t j).neg.imp (formed_equal k t j)
  ⟨stepBody t j i,(l.imp g).and (g.imp l)⟩
def nextAt (k : Kind) (j i t : M) := all t (cell k t j i)

theorem cell_sub {w : M} (a : Change x y t w) (b : Change x y j v) (c : Change x y i u) :
    Subrow k x y (stepBody t j i) (stepBody w v u) := by
  have l := Subrow.mem (k:=k) a c
  have g := (Subrow.mem (k:=k) a b).neg.imp (Subrow.eq a b)
  exact (l.imp g).both (g.imp l)

theorem move_zero (k : Kind) (h : lt i (num 2)) (g : le (num 2) z) :
    Pr (blank k i (num 2) ⇒ eqn k i z ⇒ blank k z (S z)) := by
  let b := fun a => (⟨_,(formed_mem k (S z) a).neg⟩ : Formula M k)
  have inst0 := inst (a:=⟨_,(formed_mem k (num 2) i).neg⟩) (b:=b i)
    (x:=num 2) (y:=S z) (Subrow.mem (.inl ⟨rfl,rfl⟩) (.inr ⟨different h,rfl⟩)).neg
  have st : Pr (blank k i (num 2) ⇒ blank k i (S z)) :=
    bind (a:=blank k i (num 2)) (b:=b i) inst0 (only_empty _ _ _ _ (small_big h (big_step g)))
  have second := move (a:=blank k i (S z)) (b:=blank k z (S z)) (x:=i) (y:=z)
    ((Subrow.mem (.inr ⟨(small_big h (big_step g)).symm,rfl⟩) (.inl ⟨rfl,rfl⟩)).neg.all
      (small_big h (big_step g)).symm (different (lt_succ_self z)).symm)
  exact Local.close (Local.chain (.known st) (.known (swap second)))

theorem move_next (k : Kind) (a : lt i (num 2)) (b : lt j (num 2))
    (ne : i ≠ j) (g : le (num 2) z) :
    Pr (nextAt k j i (num 2) ⇒ eqn k i z ⇒ eqn k j (S z) ⇒ nextAt k (S z) z (S (S z))) := by
  let t := S (S z)
  have it : i ≠ t := small_big a (big_step (big_step g))
  have jt : j ≠ t := small_big b (big_step (big_step g))
  have su := different (lt_succ_self z)
  have st : S z ≠ t := different (lt_succ_self _)
  have zt : z ≠ t := different (lt_trans (lt_succ_self z) (lt_succ_self _))
  have l : Pr (nextAt k j i (num 2) ⇒ nextAt k j i t) :=
    bind (a:=nextAt k j i (num 2)) (b:=cell k t j i)
      (inst (a:=cell k (num 2) j i) (b:=cell k t j i) (x:=num 2) (y:=t)
        (cell_sub (.inl ⟨rfl,rfl⟩) (.inr ⟨different b,rfl⟩) (.inr ⟨different a,rfl⟩)))
      (fresh_succ jt it)
  have m := move (a:=nextAt k j i t) (b:=nextAt k j z t) (x:=i) (y:=z)
    ((cell_sub (.inr ⟨it.symm,rfl⟩) (.inr ⟨ne.symm,rfl⟩) (.inl ⟨rfl,rfl⟩)).all it.symm zt.symm)
  have n := move (a:=nextAt k j z t) (b:=nextAt k (S z) z t) (x:=j) (y:=S z)
    ((cell_sub (.inr ⟨jt.symm,rfl⟩) (.inl ⟨rfl,rfl⟩)
      (.inr ⟨(small_big b g).symm,rfl⟩)).all jt.symm st.symm)
  apply Local.close
  apply Local.discharge
  apply Local.discharge
  exact .mp (.known (swap n)) (.mp (.mp (.known m) (.first _ _))
    (.mp (.known l) ((Local.first _ _).add _)))

end
end F1PA.ZF
