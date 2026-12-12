import NumericalModel

/-! A model of ordinary arithmetic at all finite orders together with
    the negation of uniform unboundedness of first-row periods. -/
set_option autoImplicit false
namespace ZOmega.Henkin
open FiniteTypes (Lev V VN Ren Ctx wk lift plug keepArg)
open FiniteTypes.Lev
variable {g : Ctx} {i : Nat}

abbrev SubsetVar (g : Ctx) := V g (pwr n)
def badBase (y : SubsetVar g) : Form g :=
  .ex n (.conj (zeroF .z) (.neg (.mem (.s y) .z)))
def failure (y : SubsetVar g) (x z : VN g) : Form g :=
  .conj (succF x z) (.conj (.mem y x) (.neg (.mem y z)))
def badStep (y : SubsetVar g) : Form g :=
  .ex n (.ex n (failure (.s (.s y)) (.s .z) .z))

/-- A counterexample has either a bad base case or a bad step. -/
theorem stepRule (y : SubsetVar g) (x : VN g) :
    Refute [(.mem y x : Form g).neg,(badBase y).neg,(badStep y).neg] := by
  apply Refute.induction (.mem (.s y) .z) x List.mem_cons_self
  · let u : SubsetVar (n::g) := .s y
    apply Refute.useAt (a:=.conj (zeroF .z) (.neg (.mem (.s u) .z))) .z
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    apply Refute.branch (a:=zeroF .z) (b:=(Form.mem u .z).neg) List.mem_cons_self
    · exact .clash (zeroF .z)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) List.mem_cons_self
    exact .clash (Form.mem u .z).neg
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      List.mem_cons_self
  · let u : SubsetVar (n::n::g) := .s (.s y)
    apply Refute.useAt (a:=.ex n (failure (.s (.s u)) (.s .z) .z)) (.s .z)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
    apply Refute.useAt (a:=failure (.s u) (.s (.s .z)) .z) .z List.mem_cons_self
    apply Refute.branch (a:=succF (.s .z) .z)
      (b:=.conj (.mem u (.s .z)) (.neg (.mem u .z))) List.mem_cons_self
    · exact .clash (succF (.s .z) .z)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        List.mem_cons_self
    apply Refute.branch (a:=.mem u (.s .z)) (b:=(Form.mem u .z).neg) List.mem_cons_self
    · exact .clash (Form.mem u (.s .z))
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
        List.mem_cons_self
    exact .clash (Form.mem u .z).neg
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
      List.mem_cons_self

theorem setInduction (Y : M.D (pwr n)) (z : M.mem n Y M.zero)
    (s : ∀ x, M.mem n Y x → M.mem n Y (M.suc x)) (x : M.D n) : M.mem n Y x := by
  obtain ⟨i,y,v,rfl,rfl⟩ := two Y x
  have base : ¬ Yes (badBase y) := by
    intro h
    obtain ⟨b,hb,f⟩ := (truthAt _).mpr h
    change b = M.zero at hb
    subst b
    exact f z
  have step : ¬ Yes (badStep y) := by
    intro h
    obtain ⟨b,c,hc,hb,f⟩ := (truthAt _).mpr h
    change c = M.suc b at hc
    subst c
    exact f (s b hb)
  apply Classical.byContradiction
  intro hy
  have no : ¬Yes (.mem y v) := fun h => hy ((mem_token y v).mpr h)
  exact agrees (add ((inv _).mpr no) (add ((inv _).mpr base)
    (add ((inv _).mpr step) noneYes))) (stepRule y v)

theorem satisfies : M.Axioms where
  toArithmetic := arithmetic
  inhabited := inhabited
  extensionality _ _ _ := ext
  comprehension := allSets
  induction := by
    intro g a e z s x
    obtain ⟨Y,h⟩ := allSets a e
    exact (h _).mp (setInduction Y ((h _).mpr z)
      (fun y u => (h _).mpr (s y ((h _).mp u))) x)

theorem bounded : ¬ M.sat LT.unbounded M.empty := by
  have rootAssertion : Yes (i:=0) LT.unbounded.neg := here List.mem_cons_self
  have h := (truthAt _).mpr rootAssertion
  have e : @env 0 = @Model.empty M := by funext i v;cases v
  rwa [e] at h

end ZOmega.Henkin

namespace ZOmega

/-- This statement mentions only ordinary many-sorted truth, the arithmetic
    operations, induction, extensionality and comprehension. -/
theorem countermodel :
    ∃ M : Model, M.Axioms ∧ ¬ M.sat LT.unbounded M.empty :=
  ⟨Henkin.M,Henkin.satisfies,Henkin.bounded⟩

#print axioms countermodel
end ZOmega
