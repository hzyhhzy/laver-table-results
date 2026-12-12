import Model
/-! Familiar presentations allow numerical terms on the left of ∈ and
    primitive equality at all sorts. The same models satisfy comprehension
    and induction for the syntax with these conventions, using actual
    equality on each carrier. -/
set_option autoImplicit false
namespace ZOmega
open FiniteTypes (Lev V Ctx wk)
open FiniteTypes.Lev
variable {g : Ctx} {k : Lev}

inductive Formula : Ctx → Type where
  | test {g : Ctx} (a : Test g) : Formula g
  | eq {g : Ctx} {k : Lev} (x y : V g k) : Formula g
  | mem {g : Ctx} {k : Lev} (A : V g (pwr k)) (x : V g k) : Formula g
  | contains {g : Ctx} (A : V g (pwr n)) (t : Tm g) : Formula g
  | neg {g : Ctx} (a : Formula g) : Formula g
  | conj {g : Ctx} (a b : Formula g) : Formula g
  | ex {g : Ctx} (k : Lev) (a : Formula (k::g)) : Formula g

def Formula.sat (S : Model) : {g : Ctx} → Formula g → S.Env g → Prop
  | _,.test t,e => S.test e t
  | _,.eq x y,e => e x = e y
  | _,@Formula.mem _ k A x,e => S.mem k (e A) (e x)
  | _,.contains A t,e => S.mem n (e A) (S.val e t)
  | _,.neg a,e => ¬ sat S a e
  | _,.conj a b,e => sat S a e ∧ sat S b e
  | _,.ex k a,e => ∃ x : S.D k, sat S a (S.push e x)

def Formula.elim : {g : Ctx} → Formula g → Form g
  | _,.test t => .ar t
  | _,@Formula.eq _ n x y => eqF x y
  | _,@Formula.eq _ (pwr _) x y => same x y
  | _,.mem A x => .mem A x
  | _,.contains A t =>
    .ex n (.conj (.ar (.eq (.v .z) (t.ren (wk n)))) (.mem (.s A) .z))
  | _,.neg a => .neg a.elim
  | _,.conj a b => .conj a.elim b.elim
  | _,.ex k a => .ex k a.elim

namespace Model
variable {S : Model} (h : S.Axioms)
include h
theorem expressible (a : Formula g) (e : S.Env g) :
    S.sat a.elim e ↔ a.sat S e := by
  induction a with
  | test | mem => rfl
  | @eq g i x y =>
    cases i with
    | n => rfl
    | pwr i =>
      change S.sat (same x y) e ↔ e x = e y
      simp only [same,S.sat_all,S.sat_iff]
      constructor
      · exact h.extensionality i _ _
      intro q z
      change S.mem i (e x) z ↔ S.mem i (e y) z
      rw [q]
  | contains A t =>
    simp only [Formula.elim,Formula.sat,sat,test,val,val_ren]
    change (∃ x, x = S.val e t ∧ S.mem n (e A) x) ↔ _
    simp
  | neg _ ih => simp only [Formula.elim,Formula.sat,sat,ih]
  | conj _ _ u v => simp only [Formula.elim,Formula.sat,sat,u,v]
  | ex k a ih => simp only [Formula.elim,Formula.sat,sat,ih]

theorem fullComprehension (a : Formula (k::g)) (e : S.Env g) :
    ∃ Y, ∀ x, S.mem k Y x ↔ a.sat S (S.push e x) := by
  obtain ⟨Y,u⟩ := h.comprehension a.elim e
  exact ⟨Y,fun x => (u x).trans (expressible h a _)⟩

theorem fullInduction (a : Formula (n::g)) (e : S.Env g)
    (z : a.sat S (S.push e S.zero))
    (step : ∀ x, a.sat S (S.push e x) → a.sat S (S.push e (S.suc x))) :
    ∀ x, a.sat S (S.push e x) :=
  fun x => (expressible h a _).mp <| h.induction a.elim e ((expressible h a _).mpr z)
    (fun i u => (expressible h a _).mpr (step i ((expressible h a _).mp u))) x

#print axioms fullComprehension
#print axioms fullInduction
end Model
end ZOmega
