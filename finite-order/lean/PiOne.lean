import Countermodel

/-! The countermodel can be chosen to satisfy all true universal closures of
    bounded arithmetic formulas. In particular it does not omit the tables. -/
set_option autoImplicit false

namespace FiniteTypes
variable {g : Ctx} {Γ : Hyps g}
theorem Close.extend (h : Close Γ) : Refute Γ := by
  induction h with
  | clash a i j => exact .clash a i j
  | cut a _ _ l r => exact .cut a l r
  | thin e _ u => exact .thin e u
  | dn i _ h => exact .dn i h
  | pair i _ h => exact .pair i h
  | branch i _ _ p q => exact .branch i p q
  | fresh i _ u => exact .fresh i u
  | useAt x i _ h => exact .useAt x i h
  | nonempty k _ h => exact .nonempty k h
  | arithmetic h => exact .arithmetic h
  | number b a t _ h => exact .number b a t h
  | replace a x y i j _ h => exact .replace a x y i j h
  | zero _ h => exact .zero h
  | succ x _ h => exact .succ x h
  | pred x _ h => exact .pred x h
  | induction a x i _ _ u v => exact .induction a x i u v
  | collect a _ u => exact .collect a u

def realize (v : VN g → Nat) : Env g
  | .n, x => v x
  | .pwr _, _ => fun _ => False

theorem Reduces.read {a : Form g} {p : Numeric g} (d : Reduces a p)
    (v : VN g → Nat) (h : truth a (realize v)) : p v := by
  apply Classical.byContradiction
  intro l
  have nil : models [] (realize v) := fun _ i => nomatch i
  have s : Open [a,(Form.ar p).neg] :=
    fun k => standard k _ ((nil.add (a:=(Form.ar p).neg) l).add h)
  obtain ⟨_,u,w⟩ := ((d s).1 List.mem_cons_self).values
  exact w p (by simp) (u p List.mem_cons_self)
end FiniteTypes

namespace ZOmega
open FiniteTypes (Lev VN V Ctx Ren wk)
open FiniteTypes.Lev
variable {g : Ctx}

def standardModel : Model where
  D := FiniteTypes.Val
  zero := (0:Nat)
  suc := Nat.succ
  op := Op.run
  mem _ y x := y x

namespace StdTruth
open FiniteTypes (truth Env)
theorem term (e : standardModel.Env g) (x : Tm g) :
    standardModel.val e x = x.val (fun v => e v) := by
  induction x with
  | v | zero => rfl
  | succ x h => rw [Model.val,h];rfl
  | bin o x y h k => rw [Model.val,h,k];rfl

theorem atom (e : standardModel.Env g) (t : Test g) : standardModel.test e t ↔ t.val (fun v => e v) := by
  cases t with
  | eq x y => rw [Model.test,term,term];rfl
  | ne x y => rw [Model.test,term,term];rfl
  | lt x y =>
    rw [Model.test,term,term]
    change _ - _ ≠ (0:Nat) ↔ _ < _
    omega

theorem formula (a : Form g) (e : standardModel.Env g) :
    standardModel.sat a e ↔ truth (compile a) e := by
  induction a with
  | ar t => exact atom e t
  | mem => rfl
  | neg _ h => rw [Model.sat,h];rfl
  | conj _ _ u v => rw [Model.sat,u,v];rfl
  | ex k b h =>
    change (∃ x : standardModel.D k, standardModel.sat b (standardModel.push e x)) ↔
      ∃ x : FiniteTypes.Val k, truth (compile b) (FiniteTypes.push e x)
    exact exists_congr fun x => h (FiniteTypes.push e x)
end StdTruth

/-- The bounded fragment of ordinary arithmetic with exponentiation. -/
inductive Bounded : {g : Ctx} → Form g → Prop where
  | ar {g : Ctx} (t : Test g) : Bounded (.ar t)
  | neg {g : Ctx} {a : Form g} : Bounded a → Bounded a.neg
  | conj {g : Ctx} {a b : Form g} : Bounded a → Bounded b → Bounded (a.conj b)
  | quant {g : Ctx} (d : Tm g) {a : Form (n::g)} : Bounded a → Bounded (LT.someLt d a)

theorem Bounded.allLt (d : Tm g) {a : Form (n::g)} (h : Bounded a) :
    Bounded (LT.allLt d a) := .neg (.quant d (.neg h))

theorem Bounded.imp {a b : Form g} (h : Bounded a) (u : Bounded b) :
    Bounded (a.imp b) := .neg (.conj h (.neg u))

theorem Bounded.reduces {a : Form g} (h : Bounded a) :
    ∃ p, FiniteTypes.Reduces (compile a) p := by
  induction h with
  | ar t => exact ⟨_,FiniteTypes.atom _⟩
  | neg _ ih =>
    obtain ⟨_,u⟩ := ih
    exact ⟨_,u.not⟩
  | conj _ _ ih jh =>
    obtain ⟨_,u⟩ := ih
    obtain ⟨_,v⟩ := jh
    exact ⟨_,u.and v⟩
  | @quant g d a _ ih =>
    obtain ⟨_,u⟩ := ih
    have eq : compile (LT.someLt d a) =
        FiniteTypes.someLt (fun v => d.val v) (compile a) := by
      unfold LT.someLt FiniteTypes.someLt
      have key : (Test.lt (Tm.v .z) (d.ren (wk n))).val =
          fun e => e .z < d.val (FiniteTypes.tail e) := by
        funext e
        rw [Test.val,Tm.val,Tm.ren_val]
        rfl
      simp only [compile,key]
    rw [eq]
    exact ⟨_,u.someLt (d:=fun v => d.val v) (limit d) (lim_val d)⟩

def Model.TruePiOne (S : Model) :=
  ∀ {g : Ctx} {a : Form g}, Bounded a →
    (∀ e, standardModel.sat a e) → ∀ e, S.sat a e

namespace Henkin

theorem possible {a : Form g} (e : M.Env g) (h : M.sat a e) :
    FiniteTypes.Open [compile a] := by
  obtain ⟨i,ρ,he⟩ := represent e
  rw [←he] at h
  have ok := coherent (add ((truth a ρ).mp h) noneYes)
  intro d
  have q := d.extend.reindex ρ
  simp only [List.map_cons,List.map_nil,←rename] at q
  exact ok q

theorem truePiOne : M.TruePiOne := by
  intro g a b t e
  apply Classical.byContradiction
  intro l
  have w := possible (a:=a.neg) e l
  obtain ⟨p,d⟩ := b.reduces
  obtain ⟨v,h,_⟩ := ((d w).2 List.mem_cons_self).values
  exact h _ List.mem_cons_self (d.read v ((StdTruth.formula _ _).mp (t _)))

end Henkin

theorem countermodel_with_truePiOne :
    ∃ M : Model, M.Axioms ∧ M.TruePiOne ∧ ¬ M.sat LT.unbounded M.empty :=
  ⟨Henkin.M,Henkin.satisfies,Henkin.truePiOne,Henkin.bounded⟩

#print axioms countermodel_with_truePiOne
end ZOmega
