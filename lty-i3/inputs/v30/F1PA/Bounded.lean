import F1PA.Positive

/-! A *specific*, closed Σ₁ code. Its only unbounded witness is a common
strict upper bound on the existential choices in the proof of termination.
The numerical value of the Gödel code is never expanded. -/
namespace F1PA
open Laver.Arith LaverReflection
noncomputable section
variable {n m : Nat}

inductive Matrix : Nat → Type
  | eq {n : Nat} (a b : Term n) : Matrix n
  | lt {n : Nat} (a b : Term n) : Matrix n
  | both {n : Nat} (p q : Matrix n) : Matrix n
  | either {n : Nat} (p q : Matrix n) : Matrix n
  | some {n : Nat} (t : Term n) (p : Matrix (n+1)) : Matrix n
  | every {n : Nat} (t : Term n) (p : Matrix (n+1)) : Matrix n

namespace Matrix
def form : {n : Nat} → Matrix n → Form n
  | _,.eq a b => .eq a b
  | _,.lt a b => .lt a b
  | _,.both p q => .and (form p) (form q)
  | _,.either p q => .imp (.neg (form p)) (form q)
  | _,.some t p => .ex (.and (.lt (.var 0) t.lift) (form p))
  | _,.every t p => .all (.imp (.lt (.var 0) t.lift) (form p))

def numeral : Nat → T
  | 0 => zeroCode
  | a+1 => succCode (numeral a)

def term : Term n → T
  | .num k => numeral k
  | .var i => node 0 (N i.val) (N 0)
  | .add x y => node 3 (term x) (term y)
  | .mul x y => node 4 (term x) (term y)
  | .pow x y => node 5 (term x) (term y)

/-- Disjunction is coded as (p → false) → q, as in the object formulas. -/
def encode : {n : Nat} → Matrix n → T
  | _,.eq a b => node 6 (term a) (term b)
  | _,.lt a b => node 7 (term a) (term b)
  | _,.both p q => node 9 (encode p) (encode q)
  | _,.either p q => node 8 (node 8 (encode p) (node 10 (N 0) (N 0))) (encode q)
  | _,.some t p => node 12 (term t) (encode p)
  | _,.every t p => node 11 (term t) (encode p)

def quote1 (p : Matrix 2) : Term 0 := cons (N 1) p.encode 0

end Matrix

namespace Positive
def bound : {n m : Nat} → Positive n → Sub n m → Term m → Matrix m
  | _,_,.eq a b,s,_ => .eq (a.sub s) (b.sub s)
  | _,_,.lt a b,s,_ => .lt (a.sub s) (b.sub s)
  | _,_,.both p q,s,w => .both (bound p s w) (bound q s w)
  | _,_,.either p q,s,w => .either (bound p s w) (bound q s w)
  | _,_,.ex p,s,w => .some w (bound p s.up w.lift)
  | _,_,.every t p,s,w => .every (t.sub s) (bound p s.up w.lift)
end Positive

namespace ProofTools
variable {p q r s : Form n} {Γ : Context n}

theorem any (h : Proof [] p) : Proof Γ p :=
  .weak h (fun _ w => (List.not_mem_nil w).elim)

theorem reflImp (p : Form n) : Proof [] (p.imp p) := .intro (firstHyp _ _)

theorem contra (h : Proof [] (p.imp q)) : Proof [] (q.neg.imp p.neg) :=
  .intro (.negI (.mp (any h) (firstHyp [q.neg] p)) (addHyp (firstHyp [] q.neg) p))

theorem either (a : Proof [] (p.imp q)) (b : Proof [] (r.imp s)) :
    Proof [] ((p.neg.imp r).imp (q.neg.imp s)) :=
  .intro (.intro (.mp (any b) (.mp (addHyp (firstHyp [] (p.neg.imp r)) _)
    (.mp (any (contra a)) (firstHyp _ _)))))

theorem both (a : Proof [] (p.imp q)) (b : Proof [] (r.imp s)) :
    Proof [] ((p.and r).imp (q.and s)) :=
  .intro (.pair (.mp (any a) (.fst (firstHyp _ _))) (.mp (any b) (.snd (firstHyp _ _))))

theorem forget {p q r : Form (n+1)} (a : Proof [] (p.imp q)) :
    Proof [] ((Form.ex (r.and p)).imp (Form.ex q)) :=
  .intro (.exE (firstHyp _ _) (acceptHere (.mp (any a) (.snd (firstHyp _ _)))))

theorem every {p q r : Form (n+1)} (a : Proof [] (p.imp q)) :
    Proof [] ((Form.all (r.imp p)).imp (Form.all (r.imp q))) :=
  .intro (.gen (compose (.fresh (firstHyp [] (.all (r.imp p)))) (any a)))

end ProofTools

theorem Positive.weaken (p : Positive n) (s : Sub n m) (w : Term m) :
    Proof [] (((p.bound s w).form).imp (p.formula.sub s)) := by
  induction p generalizing m with
  | eq | lt => exact ProofTools.reflImp _
  | both _ _ a b => exact ProofTools.both (a _ _) (b _ _)
  | either _ _ a b => exact ProofTools.either (a _ _) (b _ _)
  | ex _ a => exact ProofTools.forget (a s.up w.lift)
  | every t p a =>
    change Proof [] ((Form.all _).imp (Form.all (.imp (.lt (.var 0) (t.lift.sub s.up)) _)))
    rw [lift_sub]
    exact ProofTools.every (a s.up w.lift)

def calculationMatrix := Positive.program.bound (Sub.shift 1) (.var 0)
def calculationCode := Matrix.quote1 calculationMatrix
def certificate : Form 1 := .ex calculationMatrix.form

/-- The actual PA proof that one witness for the bounded computation
matrix yields halting. The converse below is only needed semantically. -/
theorem forget_bound : Proof [] (certificate.imp Halt) := by
  have h : Proof [] (calculationMatrix.form.imp Halt.lift) := by
    unfold calculationMatrix
    have g := Positive.weaken Positive.program (Sub.shift 1) (.var 0)
    rw [Positive.program_exact] at g; exact g
  exact .intro (.exE (firstHyp _ _) (.mp (ProofTools.any h) (firstHyp _ _)))

def generated : Prop := Proof [] (specialize2 (verified .seg) calculationCode.lift args)
def decoded : Prop := Proof [] ((specialize2 Eval calculationCode.lift args).imp certificate)

def concreteRun (g : generated) (d : decoded) : RunCode where
  code := calculationCode.lift
  closedCode := ⟨calculationCode,rfl⟩
  generate := g
  decode := compose d forget_bound

theorem reduced (e : Refute .cone) (t : PA ProofTranslation) (g : generated) (d : decoded) :
    PA (Form.iff Tot (RF .seg)) := assemble e t (concreteRun g d)

end
end F1PA
