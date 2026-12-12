import Language

/-! Ordinary many-sorted semantics. Formulas quantify over the entire
    corresponding carrier. Comprehension and induction use arbitrary formulas
    with parameters. No reference to derivability is made in these axioms. -/
set_option autoImplicit false
namespace ZOmega
open FiniteTypes (Lev V VN Ren Ctx wk lift plug keepArg)
open FiniteTypes.Lev

structure Model where
  D : Lev → Type
  zero : D n
  suc : D n → D n
  op : Op → D n → D n → D n
  mem : ∀ k : Lev, D (pwr k) → D k → Prop

namespace Model
variable {g h : Ctx} {k : Lev} (M : Model)
abbrev Env (g : Ctx) := ∀ {i}, V g i → M.D i
def empty : M.Env [] := fun x => nomatch x

def push (e : M.Env g) (x : M.D k) : M.Env (k::g)
  | _,.z => x
  | _,.s v => e v

def val (e : M.Env g) : Tm g → M.D n
  | .v i => e i
  | .zero => M.zero
  | .succ x => M.suc (val e x)
  | .bin o x y => M.op o (val e x) (val e y)

def test (e : M.Env g) : Test g → Prop
  | .eq x y => M.val e x = M.val e y
  | .ne x y => M.val e x ≠ M.val e y
  | .lt x y => M.op .sub (M.val e y) (M.val e x) ≠ M.zero

def sat : {g : Ctx} → Form g → M.Env g → Prop
  | _,.ar a,e => M.test e a
  | _,@Form.mem _ k y x,e => M.mem k (e y) (e x)
  | _,.neg a,e => ¬ sat a e
  | _,.conj a b,e => sat a e ∧ sat b e
  | _,.ex k a,e => ∃ x : M.D k, sat a (M.push e x)

theorem val_ren (t : Tm g) (ρ : Ren g h) (e : M.Env h) :
    M.val e (t.ren ρ) = M.val (fun v => e (ρ v)) t := by
  induction t <;> simp_all only [val,Tm.ren]

theorem sat_ren (a : Form g) (ρ : Ren g h) (e : M.Env h) :
    M.sat (a.ren ρ) e ↔ M.sat a (fun v => e (ρ v)) := by
  induction a generalizing h with
  | ar a => cases a <;> simp only [Form.ren,sat,Test.ren,test,val_ren]
  | mem => rfl
  | neg _ ih => simp only [Form.ren,sat,ih]
  | conj _ _ ih jh => simp only [Form.ren,sat,ih,jh]
  | @ex g k a ih =>
    simp only [Form.ren,sat,ih]
    apply exists_congr
    intro x
    have eq : (fun {i} (v : V (k::g) i) => M.push e x (lift k ρ v)) =
        @push g k M (fun v => e (ρ v)) x := by
      funext i v;cases v <;> rfl
    rw [eq]

theorem sat_at (a : Form (k::g)) (x : V g k) (e : M.Env g) :
    M.sat (a.atV x) e ↔ M.sat a (M.push e (e x)) := by
  rw [Form.atV,sat_ren]
  have eq : (fun {i} (v : V (k::g) i) => e (plug x v)) = @push g k M e (e x) := by
    funext i v; cases v <;> rfl
  rw [eq]

theorem sat_keep (a : Form (k::g)) {i} (e : M.Env g) (x : M.D k) (y : M.D i) :
    M.sat (a.ren (keepArg k i)) (M.push (M.push e y) x) ↔ M.sat a (M.push e x) := by
  rw [sat_ren]
  have eq : (fun {l} (v : V (k::g) l) => M.push (M.push e y) x (keepArg k i v)) =
      @push g k M e x := by funext i v; cases v <;> rfl
  rw [eq]

theorem sat_all (a : Form (k::g)) (e : M.Env g) :
    M.sat (.all k a) e ↔ ∀ x, M.sat a (M.push e x) := by
  simp [Form.all,sat]

theorem sat_iff (a b : Form g) (e : M.Env g) :
    M.sat (a.iffF b) e ↔ (M.sat a e ↔ M.sat b e) := by
  simp only [Form.iffF,Form.imp,sat]
  exact ⟨fun h => ⟨fun l => Classical.byContradiction (fun v => h.1 ⟨l,v⟩),
    fun l => Classical.byContradiction (fun v => h.2 ⟨l,v⟩)⟩,
    fun h => ⟨fun z => z.2 (h.mp z.1),fun z => z.2 (h.mpr z.1)⟩⟩

theorem sat_def (a : Form (k::g)) (e : M.Env g) (Y : M.D (pwr k)) :
    M.sat (setDef a) (M.push e Y) ↔
      ∀ x, M.mem k Y x ↔ M.sat a (M.push e x) := by
  simp only [setDef,sat_all,sat_iff,sat_keep]
  rfl

/-- Axioms on the numerical domain, which is allowed to be nonstandard. -/
structure Arithmetic : Prop where
  nonzero : ∀ x, M.suc x ≠ M.zero
  injective : ∀ x y, M.suc x = M.suc y → x = y
  addZ : ∀ x, M.op .add x M.zero = x
  addS : ∀ x y, M.op .add x (M.suc y) = M.suc (M.op .add x y)
  mulZ : ∀ x, M.op .mul x M.zero = M.zero
  mulS : ∀ x y, M.op .mul x (M.suc y) = M.op .add (M.op .mul x y) x
  powZ : ∀ x, M.op .pow x M.zero = M.suc M.zero
  powS : ∀ x y, M.op .pow x (M.suc y) = M.op .mul (M.op .pow x y) x
  subZ : ∀ x, M.op .sub x M.zero = x
  zSub : ∀ x, M.op .sub M.zero x = M.zero
  subS : ∀ x y, M.op .sub (M.suc x) (M.suc y) = M.op .sub x y
  divZ : ∀ x, M.op .div x M.zero = M.zero
  modZ : ∀ x, M.op .mod x M.zero = x
  division : ∀ x y, M.op .add (M.op .mod x y) (M.op .mul y (M.op .div x y)) = x
  remainder : ∀ x y, M.op .sub (M.op .mod x (M.suc y)) y = M.zero

structure Axioms : Prop extends M.Arithmetic where
  inhabited : ∀ k, Nonempty (M.D k)
  extensionality : ∀ k (x y : M.D (pwr k)), (∀ z, M.mem k x z ↔ M.mem k y z) → x = y
  comprehension : ∀ {g k} (a : Form (k::g)) (e : M.Env g),
    ∃ Y : M.D (pwr k), ∀ x, M.mem k Y x ↔ M.sat a (M.push e x)
  induction : ∀ {g} (a : Form (n::g)) (e : M.Env g),
    M.sat a (M.push e M.zero) →
    (∀ x, M.sat a (M.push e x) → M.sat a (M.push e (M.suc x))) →
    ∀ x, M.sat a (M.push e x)

end Model
end ZOmega
