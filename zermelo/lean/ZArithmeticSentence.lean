import ZTerm
/-! The unboundedness sentence itself in the pure set language. The
    existing finite-order library supplies the arithmetic syntax only. -/
set_option autoImplicit false
namespace Zerm
open ZOmega
open FiniteTypes (VN Ctx)

inductive First : {g : Ctx} → Form g → Prop where
  | ar {g} (t : Test g) : First (.ar t)
  | neg {g} {a : Form g} : First a → First a.neg
  | conj {g} {a b : Form g} : First a → First b → First (a.conj b)
  | ex {g} {a : Form (.n::g)} : First a → First (.ex .n a)

theorem first_bounded {g} {a : Form g} (h : Bounded a) : First a := by
  induction h with
  | ar t => exact .ar _
  | neg _ ih => exact .neg ih
  | conj _ _ l r => exact .conj l r
  | quant _ _ ih => exact .ex (.conj (.ar _) ih)

theorem first_U : First LT.unbounded :=
  .neg (.ex (.neg (.ex (first_bounded LT.bTest))))

namespace SF
def more {α : Type} {g : Ctx} (v : VN g → α) : VN (.n::g) → Option α
  | .z => none
  | .s i => some (v i)

/-- The translation is used with a proof of First. In particular no
    placeholder for a non-arithmetic constructor is ever reached. -/
def arith : {g : Ctx} → {α : Type} → (VN g → α) → Form g → SF α
  | _,_,v,.ar t => testF v t
  | _,_,v,.neg a => neg (arith v a)
  | _,_,v,.conj a b => conj (arith v a) (arith v b)
  | _,_,v,.ex .n a => exN (arith (more v) a)
  | _,_,_,.ex (.pwr _) _ | _,_,_,.mem .. => bot

def noNames : VN [] → Empty := fun i => nomatch i
/-- For every natural x there is an order m with first-row period > x. -/
def unbounded : SF Empty := arith noNames LT.unbounded
end SF

/-- Universally closed truths of bounded arithmetic, relativized to
    the internally defined naturals. -/
def OnlyNat (g : Ctx) := ∀ {k}, FiniteTypes.V g k → k = .n
theorem all_numbers (n : Nat) : OnlyNat (List.replicate n .n) := by
  induction n with
  | zero => intro k x;cases x
  | succ n h =>
    rw [List.replicate_succ]
    intro k x
    cases x with
    | z => rfl
    | s i => exact h i

def World.TruePiOne (W : World) :=
  ∀ {g : Ctx} {a : Form g}, OnlyNat g → Bounded a → (∀ e, standardModel.sat a e) →
    ∀ s : VN g → W.D, (∀ i, W.Natural (s i)) → W.sat (SF.arith id a) s

namespace Deck
variable (A : Deck) {g : FiniteTypes.Ctx} {α : Type}

theorem translate {a : Form g} (k : First a) {e : A.M.Env g} {v : VN g → α} {s : α → A.Set}
    (h : A.Assigns e v s) : A.world.sat (SF.arith v a) s ↔ A.M.sat a e := by
  induction k generalizing α with
  | ar t => exact A.testF t h
  | neg _ ih => exact not_congr (ih h)
  | conj _ _ l r => exact and_congr (l h) (r h)
  | @ex g a _ ih =>
    rw [SF.arith,A.exN_iff,Model.sat]
    refine exists_congr fun x => ih (e:=A.M.push e x) (s:=bind s (A.nat x)) (v:=SF.more v) ?_
    rintro (_|i)
    · rfl
    · exact h i

theorem pure_pi : A.world.TruePiOne := by
  intro g a c b pos s h
  have n (i) : ∃ x, s i = A.nat x := (A.natural _).mp (h i)
  let e : A.M.Env g := fun {k} => match k with
    | .n => fun i => Classical.choose (n i)
    | .pwr i => fun z => nomatch c z
  exact (A.translate (first_bounded b) (e:=e) (s:=s) (v:=id)
    (fun i => Classical.choose_spec (n i))).mpr (A.pi b pos e)

theorem closed {a : Form []} (p : First a) :
    A.world.trueS (SF.arith SF.noNames a) ↔ A.M.sat a A.M.empty :=
  A.translate p (e:=A.M.empty) (s:=_root_.Empty.elim) (v:=SF.noNames) (fun i => nomatch i)

theorem noU : ¬A.world.trueS SF.unbounded :=
  fun h => A.barred ((A.closed first_U).mp h)
end Deck
end Zerm
