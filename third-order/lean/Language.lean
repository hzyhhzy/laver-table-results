import Extensional
/-! Finitary, extensional third-order arithmetic with an explicit first-order
    language. The only common syntax with the upper calculus is its indices. -/
set_option autoImplicit false
namespace Z3
open Third (Sort3 V VN Ren Ctx wk lift plug keepArg)
open Third.Sort3
variable {g h : Ctx} {k i : Sort3}

inductive Op where
  | add | sub | mul | pow | div | mod

def Op.run : Op → Nat → Nat → Nat
  | .add => Nat.add
  | .sub => Nat.sub
  | .mul => Nat.mul
  | .pow => Nat.pow
  | .div => Nat.div
  | .mod => Nat.mod

inductive Tm (g : Ctx) where
  | v (i : VN g)
  | zero
  | succ (a : Tm g)
  | bin (o : Op) (a b : Tm g)

def Tm.ren (ρ : Ren g h) : Tm g → Tm h
  | .v i => .v (ρ i)
  | .zero => .zero
  | .succ a => .succ (a.ren ρ)
  | .bin o a b => .bin o (a.ren ρ) (b.ren ρ)

def Tm.val (e : VN g → Nat) : Tm g → Nat
  | .v i => e i
  | .zero => 0
  | .succ a => a.val e + 1
  | .bin o a b => o.run (a.val e) (b.val e)
theorem Tm.ren_val (t : Tm g) (ρ : Ren g h) (e : VN h → Nat) :
    (t.ren ρ).val e = t.val (fun i => e (ρ i)) := by
  induction t <;> simp_all only [Tm.ren,Tm.val]

inductive Test (g : Ctx) where
  | eq (x y : Tm g)
  | ne (x y : Tm g)
  | lt (x y : Tm g)
def Test.ren (ρ : Ren g h) : Test g → Test h
  | .eq x y => .eq (x.ren ρ) (y.ren ρ)
  | .ne x y => .ne (x.ren ρ) (y.ren ρ)
  | .lt x y => .lt (x.ren ρ) (y.ren ρ)
def Test.val : Test g → Third.Numeric g
  | .eq x y,e => x.val e = y.val e
  | .ne x y,e => x.val e ≠ y.val e
  | .lt x y,e => x.val e < y.val e

inductive Form : Ctx → Type where
  | ar {g : Ctx} (a : Test g) : Form g
  | mem {g : Ctx} (x : V g r) (i : VN g) : Form g
  | has {g : Ctx} (f : V g Sort3.f) (x : V g r) : Form g
  | neg {g : Ctx} (u : Form g) : Form g
  | conj {g : Ctx} (u v : Form g) : Form g
  | ex {g : Ctx} (k : Sort3) (u : Form (k::g)) : Form g

namespace Form
def ren : {g h : Ctx} → Ren g h → Form g → Form h
  | _, _, ρ, .ar a => .ar (a.ren ρ)
  | _, _, ρ, .mem x i => .mem (ρ x) (ρ i)
  | _, _, ρ, .has y x => .has (ρ y) (ρ x)
  | _, _, ρ, .neg u => .neg (ren ρ u)
  | _, _, ρ, .conj a b => .conj (ren ρ a) (ren ρ b)
  | _, _, ρ, .ex k u => .ex k (ren (lift k ρ) u)
def up (k : Sort3) (a : Form g) := a.ren (wk k)
def atV (a : Form (k::g)) (x : V g k) := a.ren (plug x)
def all (k : Sort3) (a : Form (k::g)) : Form g := .neg (.ex k (.neg a))
def imp (a b : Form g) : Form g := .neg (.conj a (.neg b))
def iffF (a b : Form g) : Form g := .conj (imp a b) (imp b a)
end Form

abbrev Hyps (g : Ctx) := List (Form g)
def more (k : Sort3) (Γ : Hyps g) : Hyps (k::g) := Γ.map (Form.up k)

def zeroF (x : VN g) : Form g := .ar (.eq (.v x) .zero)
def succF (x y : VN g) : Form g := .ar (.eq (.v y) (.succ (.v x)))
def eqF (x y : VN g) : Form g := .ar (.eq (.v x) (.v y))
def same (x y : V g r) : Form g :=
  .all n (.iffF (.mem (.s x) .z) (.mem (.s y) .z))
def setDef (a : Form (n::g)) : Form (r::g) :=
  .all n (.iffF (.mem (.s .z) .z) (a.ren (keepArg n r)))
def famDef (a : Form (r::g)) : Form (f::g) :=
  .all r (.iffF (.has (.s .z) .z) (a.ren (keepArg r f)))


def compile : {g : Ctx} → Form g → Third.Form g
  | _, .ar a => .ar a.val
  | _, .mem x i => .mem x i
  | _, .has y x => .has y x
  | _, .neg a => .neg (compile a)
  | _, .conj a b => .conj (compile a) (compile b)
  | _, .ex k a => .ex k (compile a)

theorem rename (a : Form g) (ρ : Ren g h) :
    compile (a.ren ρ) = (compile a).ren ρ := by
  induction a generalizing h with
  | ar a => rw [Form.ren,compile,compile,Third.Form.ren]
            apply congrArg Third.Form.ar
            funext e
            cases a <;> simp only [Test.ren,Test.val,Tm.ren_val]
  | mem | has => rfl
  | neg a ih => rw [Form.ren,compile,ih,compile,Third.Form.ren]
  | conj a b u v => rw [Form.ren,compile,u,v,compile,Third.Form.ren]
  | ex k a ih => rw [Form.ren,compile,ih,compile,Third.Form.ren]

theorem compile_more (Γ : Hyps g) (k) :
    (more k Γ).map compile = Third.more k (Γ.map compile) := by
  simp only [more,Third.more,List.map_map,Function.comp_def,Form.up,Third.Form.up,rename]

end Z3
