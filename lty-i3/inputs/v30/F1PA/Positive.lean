import F1PA.Main

/-! Reify the actual program formula. Existential quantifiers are positive.
Every universal quantifier has a bound independent of its new variable. -/
namespace F1PA
open Laver.Arith
noncomputable section

inductive Positive : Nat → Type
  | eq {n} (a b : Term n) : Positive n
  | lt {n} (a b : Term n) : Positive n
  | both {n} (p q : Positive n) : Positive n
  | either {n} (p q : Positive n) : Positive n
  | ex {n} (p : Positive (n+1)) : Positive n
  | every {n} (t : Term n) (p : Positive (n+1)) : Positive n

namespace Positive
def formula : {n : Nat} → Positive n → Form n
  | _,.eq a b => .eq a b
  | _,.lt a b => .lt a b
  | _,.both p q => .and (formula p) (formula q)
  | _,.either p q => .imp (.neg (formula p)) (formula q)
  | _,.ex p => .ex (formula p)
  | _,.every t p => .all (.imp (.lt (.var 0) t.lift) (formula p))

/-- This parser is only a producer. It has a default case. Its actual
output on Halt is checked by definitional equality below. -/
def parse : {n : Nat} → Form n → Positive n
  | _,.eq a b => .eq a b
  | _,.lt a b => .lt a b
  | _,.neg (.imp p (.neg q)) => .both (parse p) (parse q)
  | _,.imp (.neg p) q => .either (parse p) (parse q)
  | _,.neg (.all (.neg p)) => .ex (parse p)
  | _,.all (.imp (.lt _ t) p) => .every (t.sub (Sub.plug (.num 0))) (parse p)
  | _,_ => .lt (.num 0) (.num 0)

def program : Positive 1 := parse Halt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem program_exact : program.formula = Halt := by rfl

end Positive
end
end F1PA
