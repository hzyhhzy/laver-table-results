import F1PA.HuBase

/-! The target of the 35-page verification manuscript, §24.2.
This module defines the actual PA sentences. No conclusion is postulated.
The base syntax, arithmetic translation, proof tape and ZF formulas are
the independent interface of Rogerhu12/laver-reflection. -/
namespace F1PA
open Laver.Arith LaverReflection
noncomputable section

local infixr:65 " +ₐ " => plus
local infixr:75 " ^ₐ " => power
local infix:50 " ≐ " => eqn
local infix:50 " ≺ₐ " => less
local infixr:40 " ⋏ " => both
local infixr:35 " ⋎ " => eitherF
local infixr:30 " ⟹ " => arr

/-- Tape tags 0–4 certify lookup, right power, single query, a rejected
interval [b,z), and termination from the state (i,b). Use representatives
1,...,d. The time variable i starts at zero. -/
def lookRule : Rule := fun H r => row₄ r 0 fun d a b c =>
  N 0 ≺ₐ a ⋏ a ≺ₐ inc d ⋏ N 0 ≺ₐ b ⋏ b ≺ₐ inc d ⋏ N 0 ≺ₐ c ⋏ c ≺ₐ inc d ⋏
  ((a ≐ d ⋏ c ≐ b) ⋎ (a ≺ₐ d ⋏
    ((b ≐ N 1 ⋏ c ≐ inc a) ⋎ (two fun y t =>
      N 0 ≺ₐ y ⋏ b ≐ inc y ⋏ H 0 [d,a,y,t] ⋏ H 0 [d,t,inc a,c]))))

def powerRule : Rule := fun H r => row₃ r 1 fun d i a =>
  (i ≐ N 0 ⋏ a ≐ N 1) ⋎ (two fun j t =>
    i ≐ inc j ⋏ H 1 [d,j,t] ⋏ H 0 [d,N 1,t,a])

def queryRule : Rule := fun H r => row₄ r 2 fun i b z c =>
  let d := N 2 ^ₐ z
  b ≺ₐ inc z ⋏ someF fun a => H 1 [d,i,a] ⋏ H 0 [d,a,N 2 ^ₐ b,c]

def skipRule : Rule := fun H r => row₃ r 3 fun i b z =>
  z ≐ b ⋎ (someF fun t => z ≐ inc t ⋏ H 3 [i,b,t] ⋏ H 2 [i,b,t,N 2 ^ₐ t])

def haltRule : Rule := fun H r => row₂ r 4 fun i b =>
  b ≐ N 0 ⋎ (N 0 ≺ₐ b ⋏ three fun z c y =>
    H 3 [i,b,z] ⋏ H 2 [i,b,z,c] ⋏ c ≺ₐ (N 2 ^ₐ z) ⋏
    z ≐ y +ₐ N 2 ⋏ H 4 [inc i,y])

def f1Rule : Rule := fun H r =>
  lookRule H r ⋎ powerRule H r ⋎ queryRule H r ⋎ skipRule H r ⋎ haltRule H r

def halts (x : T) : F := trace f1Rule 4 [N 0,x]
def Tot : Form 0 := (each halts) 0

local infix:50 " ≡ₛ " => eqZ
local infix:50 " ∈ₛ " => memZ
local infixr:40 " ∧ₛ " => joinZ andS
local infixr:35 " ∨ₛ " => joinZ orS
local infixr:30 " →ₛ " => joinZ impS
local infix:25 " ↔ₛ " => joinZ iffS

/-- f is the restriction of g to the set D. -/
def restricted (g D f : T) : Z :=
  functionOn f D ∧ₛ (all₂ fun x y => atZ f x y →ₛ atZ g x y)

/-- Equality to the union of *set images* of the restrictions. -/
def applied (l j g h : T) : Z :=
  allZ fun p => p ∈ₛ h ↔ₛ (inSet l fun a => ex₃ fun D f u =>
    level a D ∧ₛ restricted g D f ∧ₛ atZ j f u ∧ₛ p ∈ₛ u)

def orbit (w l j κ : T) : Z :=
  maps κ w l ∧ₛ
  (ex₂ fun o a => emptyZ o ∧ₛ atZ κ o a ∧ₛ ordinal a ∧ₛ notZ (atZ j a a) ∧ₛ
    onSet a fun b => atZ j b b) ∧ₛ
  (onSet w fun i => ex₃ fun k x y =>
    succZ i k ∧ₛ atZ κ i x ∧ₛ atZ κ k y ∧ₛ atZ j x y) ∧ₛ
  (onSet l fun a => inSet w fun n => exZ fun b => atZ κ n b ∧ₛ a ∈ₛ b)

def powers (w l V j J : T) : Z :=
  functionOn J w ∧ₛ (exZ fun o => emptyZ o ∧ₛ atZ J o j) ∧ₛ
  (onSet w fun i => ex₃ fun k f g =>
    succZ i k ∧ₛ atZ J i f ∧ₛ atZ J k g ∧ₛ elementary f V V ∧ₛ applied l j f g)

def core (w l V j κ J : T) : Z :=
  omegaZ w ∧ₛ limitZ l ∧ₛ w ∈ₛ l ∧ₛ level l V ∧ₛ elementary j V V ∧ₛ
    orbit w l j κ ∧ₛ powers w l V j J

def boundAt (κ i m b : T) := exZ fun n => addZ i m n ∧ₛ atZ κ n b

def descending (m w l κ J ξ : T) : Z :=
  maps ξ w l ∧ₛ (onSet w fun i => ex₃ fun k x y => ex₃ fun f b u =>
    succZ i k ∧ₛ atZ ξ i x ∧ₛ atZ ξ k y ∧ₛ atZ J i f ∧ₛ boundAt κ i m b ∧ₛ
    x ∈ₛ b ∧ₛ atZ f x u ∧ₛ y ∈ₛ u)

def coneAt (m w κ J : T) : Z :=
  ex₃ fun θ W d =>
    limitZ θ ∧ₛ level θ W ∧ₛ functionOn d w ∧ₛ
    (onSet w fun i => ex₃ fun k f b => ex₃ fun U g h =>
      succZ i k ∧ₛ atZ J i f ∧ₛ boundAt κ i m b ∧ₛ level b U ∧ₛ
      atZ d i g ∧ₛ atZ d k h ∧ₛ elementary g U W ∧ₛ
      (onSet U fun x => ex₂ fun y z => atZ f x y ∧ₛ atZ h y z ∧ₛ atZ g x z))

inductive Kind | seg | cone

def extra (mode : Kind) (m : T) : Z :=
  natZ m ∧ₛ notZ (emptyZ m) ∧ₛ
  (ex₃ fun w l V => ex₃ fun j κ J =>
    core w l V j κ J ∧ₛ
    match mode with
    | .seg => notZ (exZ fun ξ => descending m w l κ J ξ)
    | .cone => coneAt m w κ J)

/-- One external positive numeral per axiom. All other proof rows are Hu's. -/
def numeralScheme (mode : Kind) (H : Prior) (q : T) : F :=
  two fun m a => N 0 ≺ₐ m ⋏ H 4 [m,N 0,a] ⋏ q ≐ exS (N 0) (andS a (extra mode (N 0) (N 1)))

def derivationRow (mode : Kind) : Rule := fun H r => someF fun q =>
  let proved := fun p => H 5 [p]
  r ≐ tag 5 [q] ⋏ (someF fun h => H 0 [q,h]) ⋏
    (logical H q ⋎ zfAxiom H q ⋎ numeralScheme mode H q ⋎
      (someF fun p => proved p ⋏ proved (impS p q)) ⋎
      (two fun x p => proved p ⋏ q ≐ allS x p))

def rules (mode : Kind) : Rule := fun H r =>
  wfRule H r ⋎ absentRule H r ⋎ replaceRule H r ⋎ closureRule H r ⋎
    numeralRule H r ⋎ derivationRow mode H r

def proves (mode : Kind) (d q : T) : F := tape (rules mode) d (tag 5 [q])

/-- The untransformed substitution certificate has slots b,a,u. -/
def Instance : Form 3 := instanceGraph (slot 0) (slot 1) (slot 2) 3
def Legal : Form 2 := .ex Instance

theorem legal_eq : Legal = formSigma (slot 0) (slot 1) 2 := rfl

/-- A translation only mentions u and q. Insert those slots in b,a,d,u,q. -/
def Translation : Form 2 := translate (slot 0) (slot 1) 2
def keepTwo : Sub 2 5 := fun i => .var ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩
def Translated : Form 5 := Translation.sub keepTwo
/-- Only q and d occur in the arithmetized proof relation. -/
def Prf (mode : Kind) : Form 2 := proves mode (slot 1) (slot 0) 2
def qd : Sub 2 5 := Fin.cases (.var 2) (fun _ => .var 0)
def Document (mode : Kind) : Form 5 := (Prf mode).sub qd
def Body (mode : Kind) : Form 4 := .ex (Translated.and (Document mode))
/-- Insert d below u, keeping the formula code and parameter list in scope. -/
def Check (mode : Kind) : Form 3 :=
  .ex (.and (Instance.sub (Sub.shift 2).up) (Body mode))

def Eval : Form 2 := trace evalRule 3 [slot 0,slot 1] 2
def Answer : Form 2 := Legal.and Eval
def Accepted (mode : Kind) : Form 2 := Legal.and (Form.ex (Check mode))
def RF (mode : Kind) : Form 0 :=
  .all (.all (.all (.imp (.and Legal.lift (Check mode)) Answer.lift)))

/-- The target is a proposition, not a certificate of its own derivability. -/
def Target : Prop := PA (Form.iff Tot (RF .seg))

end
end F1PA
