import Calculus
import FirstRow
/-! Main theorem. The target contains only arithmetic terms and number
    quantifiers. The proof system, including the entire hierarchy of comprehension rules,
    is in Calculus.lean. -/
set_option autoImplicit false
namespace ZOmega
open FiniteTypes (Lev VN Ctx wk)
open FiniteTypes.Lev
open Tm
namespace LT
variable {g : Ctx}

def one : Tm g := .succ .zero
def two : Tm g := .succ one
def size (m : VN g) := bin .pow two (v m)
def cell (d t a b : Tm g) :=
  let i := bin .add (bin .mul (bin .mod a d) d) (bin .mod b d)
  bin .mod (bin .div t (bin .pow d i)) d

def someLt (d : Tm g) (a : Form (n::g)) : Form g :=
  .ex n (.conj (.ar (.lt (.v .z) (d.ren (wk n)))) a)
def allLt (d : Tm g) (a : Form (n::g)) : Form g :=
  .neg (someLt d a.neg)

def codeBound : Tm [n,n] :=
  let d := size .z
  bin .pow d (bin .mul d d)

/-- Entries on column 1 are successors, with wrap-around. -/
def successor : Form [n,n,n] :=
  allLt (size (.s .z)) (
    let d := size (.s (.s .z))
    .ar (.eq (cell d (.v (.s .z)) (.v .z) one) (.bin .mod (.succ (.v .z)) d)))

/-- The variable order under these binders is c,b,a,t,m,x. -/
def distributive : Form [n,n,n] :=
  allLt (size (.s .z)) (allLt (size (.s (.s .z))) (allLt (size (.s (.s (.s .z)))) (
    let op := cell (size (.s (.s (.s (.s .z))))) (.v (.s (.s (.s .z))))
    let a := v (.s (.s .z))
    let b := v (.s .z)
    let c := v .z
    .ar (.eq (op a (op b c)) (op (op a b) (op a c))))))

/-- No zero in columns 1 through x of row 1. -/
def long : Form [n,n,n] :=
  allLt (.v (.s (.s .z))) (.ar (.ne
    (cell (size (.s (.s .z))) (.v (.s .z)) one (.succ (.v .z))) .zero))

def test : Form [n,n] :=
  someLt codeBound (.conj successor (.conj distributive long))

/-- For every x some binary Laver table has first-row period greater than x. -/
def unbounded : Form [] := .all n (.ex n test)

theorem compilation : compile unbounded = FiniteTypes.FirstRow.unbounded := rfl

theorem meaning : FiniteTypes.Reduces (compile test)
    (fun e => StableRows.Above (e (.s .z)) (e .z)) :=
  FiniteTypes.FirstRow.identified

/-- Alongside the proof transformation, verify the ordinary meaning of the
    sentence in the standard model, including the outer two quantifiers. -/
theorem test_iff (e : FiniteTypes.Env [n,n]) :
    FiniteTypes.truth (compile test) e ↔ StableRows.Above (e (.s .z)) (e .z) := by
  let p : FiniteTypes.Numeric [n,n] := fun v => StableRows.Above (v (.s .z)) (v .z)
  have nil : FiniteTypes.models [] e := fun _ i => nomatch i
  constructor
  · intro t
    apply Classical.byContradiction
    intro h
    have w : FiniteTypes.Open [compile test,(FiniteTypes.Form.ar p).neg] :=
      fun d => FiniteTypes.standard d e ((nil.add (a:=(FiniteTypes.Form.ar p).neg) h).add t)
    obtain ⟨_,u,v⟩ := ((meaning w).1 List.mem_cons_self).values
    exact v p (by simp) (u p List.mem_cons_self)
  · intro h
    apply Classical.byContradiction
    intro t
    have w : FiniteTypes.Open [(compile test).neg,FiniteTypes.Form.ar p] :=
      fun d => FiniteTypes.standard d e ((nil.add (a:=FiniteTypes.Form.ar p) h).add (a:=(compile test).neg) t)
    obtain ⟨_,u,_⟩ := ((meaning w).2 List.mem_cons_self).values
    exact u (fun z => ¬p z) List.mem_cons_self (u p (by simp))

def empty : FiniteTypes.Env [] := fun i => nomatch i
theorem standard_meaning :
    FiniteTypes.truth (compile unbounded) empty ↔
      ∀ x : Nat, ∃ m : Nat, ∃ T : LaverLowerBounds.FiniteTable (2^m),
        ∀ p, 0 < p → (∀ b, T.mul 1 (p+b) = T.mul 1 b) → x < p := by
  constructor
  · intro h x
    apply Classical.byContradiction
    intro bad
    apply h
    refine ⟨x,?_⟩
    rintro ⟨m,v⟩
    exact bad ⟨m,(test_iff _).mp v⟩
  · rintro h ⟨x,u⟩
    obtain ⟨m,t⟩ := h x
    exact u ⟨m,(test_iff _).mpr t⟩

end LT

theorem firstRow_unprovable : ¬ Proves LT.unbounded := by
  intro d
  have u := extend d
  rw [LT.compilation] at u
  exact FiniteTypes.FirstRow.not_derivable u

#print axioms LT.standard_meaning
#print axioms firstRow_unprovable
end ZOmega
