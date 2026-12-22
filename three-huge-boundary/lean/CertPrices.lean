import CertSyntax

/-! # A priori cost of writing the translated numerical sentence

The estimate includes expansion of von Neumann addition, multiplication
and the numerical domain, and the unary indices of all bound variables.
It counts the statement alone using exactly the size metric for proofs.
-/
set_option autoImplicit false
namespace Q5Bounds.Cert
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open LaverWA0 SetArithmetic Q5.Lower
open WholenessProof (lang)
open private LaverWA0.SetArithmetic.ex LaverWA0.SetArithmetic.conj
  LaverWA0.SetArithmetic.neg LaverWA0.SetArithmetic.Slots.up from Q5Bounds.Theory.Arithmetic
open private LaverWA0.WholenessProof.onTuple LaverWA0.WholenessProof.wk
  LaverWA0.WholenessProof.top LaverWA0.WholenessProof.mem from Q5Bounds.Theory.WholenessProof

def weight : {n : Nat} → HF.Formula n → Nat
  | _, .imp p q => weight p + weight q + 1
  | _, .all p => weight p + 1
  | _, .eq .. | _, .mem .. | _, .bot => 1

def nodes {B F : SortContext sig} : Formula sig B F → Nat
  | .equal a b => a.size + b.size + 1
  | .neg p | .existsE _ p | .forallE _ p => nodes p + 1
  | .imp p q | .conj p q | .disj p q => nodes p + nodes q + 1
  | .iff p q => 2 * (nodes p + nodes q) + 1
  | .truth | .falsum | .rel .. => 1

variable {n m : Nat} {B F : SortContext sig}

theorem weight_rename (f : Fin n → Fin m) (p : HF.Formula n) :
    weight (rename f p) = weight p := by
  induction p generalizing m with
  | bot | eq | mem => rfl
  | imp p q i j => rw [rename,weight,i,j,weight]
  | all p i => rw [rename,weight,i,weight]

local notation "S₀" => ArithmeticPath.canonical

private theorem zer : weight (S₀).zero ≤ 8000 := by decide +kernel
private theorem sc : weight (S₀).succ ≤ 8000 := by decide +kernel
private theorem ad : weight (S₀).add ≤ 8000 := by decide +kernel
private theorem ml : weight (S₀).mul ≤ 8000 := by decide +kernel
private theorem dom : weight (S₀).domain ≤ 8000 := by decide +kernel

private theorem graph_price (s : Slots B F n) (z : Fin n) (t : FirstOrder.Term sig B F N) :
    weight (graph S₀ s z t) ≤ t.size * 8192 := by
  have e₀ := zer
  have e₁ := sc
  have e₂ := ad
  have e₃ := ml
  induction n,s,z,t using SetArithmetic.graph.induct <;>
    rw [graph] <;>
    simp only [LaverWA0.SetArithmetic.ex,LaverWA0.SetArithmetic.conj,
      LaverWA0.SetArithmetic.neg,weight,weight_rename,Term.size,Arguments.size] <;>
    omega

theorem reading_price (s : Slots B F n) (p : Formula sig B F) :
    weight (SetArithmetic.formula S₀ s p) ≤ nodes p * 8192 := by
  have h := dom
  induction s,p using SetArithmetic.formula.induct
  case case5 B F n s a b =>
    have u := graph_price (LaverWA0.SetArithmetic.Slots.up s) 0 a
    have v := graph_price (LaverWA0.SetArithmetic.Slots.up s) 0 b
    rw [SetArithmetic.formula]
    simp only [LaverWA0.SetArithmetic.ex,LaverWA0.SetArithmetic.conj,
      LaverWA0.SetArithmetic.neg,weight,nodes]
    omega
  all_goals
    rw [SetArithmetic.formula]
    simp only [LaverWA0.SetArithmetic.ex,LaverWA0.SetArithmetic.conj,
      LaverWA0.SetArithmetic.neg,weight,weight_rename,nodes]
    omega

private theorem tuple_price {n : Nat} {C : SortContext lang}
    (p : HF.Formula n) (s : Fin n → FirstOrder.Term lang C [] ())
    (L : Nat) (small : ∀ i, ∃ j, s i = .bvar j ∧ j.index < n)
    (room : n + weight p ≤ L) :
    formulaSize (LaverWA0.WholenessProof.onTuple p s) ≤ weight p * (2*L + 5) := by
  induction p generalizing C with
  | bot => rw [weight,LaverWA0.WholenessProof.onTuple,formulaSize]; omega
  | eq i j =>
    obtain ⟨x,hx,mx⟩ := small i
    obtain ⟨y,hy,my⟩ := small j
    rw [weight,LaverWA0.WholenessProof.onTuple,formulaSize,hx,hy,termSize,termSize]
    omega
  | mem i j =>
    obtain ⟨x,hx,mx⟩ := small i
    obtain ⟨y,hy,my⟩ := small j
    rw [weight,LaverWA0.WholenessProof.onTuple,LaverWA0.WholenessProof.mem,
       formulaSize,argsSize,argsSize,argsSize,hx,hy,termSize,termSize]
    omega
  | imp p q ih jh =>
    rw [weight] at room
    have a := ih s small (by omega)
    have b := jh s small (by omega)
    rw [weight,LaverWA0.WholenessProof.onTuple,formulaSize,Nat.add_mul,Nat.add_mul]
    omega
  | @all k p ih =>
    let t : Fin (k+1) → FirstOrder.Term lang (()::C) [] () := Fin.cases (LaverWA0.WholenessProof.top (B:=C))
      (LaverWA0.WholenessProof.wk ∘ s)
    have e : ∀ i : Fin (k+1), ∃ j, t i = .bvar j ∧ j.index < k+1 := by
      intro i
      cases i using Fin.cases with
      | zero => exact ⟨.here,rfl,Nat.zero_lt_succ _⟩
      | succ i =>
        obtain ⟨j,eq,lt⟩ := small i
        change ∃ j', LaverWA0.WholenessProof.wk (s i) = .bvar j' ∧ _
        rw [eq]
        exact ⟨.there j,rfl,Nat.succ_lt_succ lt⟩
    rw [weight] at room
    have u := ih t e (by omega)
    rw [weight,LaverWA0.WholenessProof.onTuple,formulaSize,Nat.add_mul]
    change formulaSize (LaverWA0.WholenessProof.onTuple p t) + 1 ≤ _
    omega

def cost (p : Matrix) := formulaSize (RawEndpoint.translation (.existsE N p))

theorem price (p : Matrix) (h : nodes (.existsE N p) < 65536) : cost p < 2^64 := by
  let a := SetArithmetic.sentence S₀ (.existsE N p)
  have w : weight a ≤ nodes (.existsE N p)*8192 := by
    unfold a SetArithmetic.sentence
    apply reading_price
  have b := tuple_price (C:=[]) a Fin.elim0 (65536*8192)
    (fun i => i.elim0) (by omega)
  change formulaSize (LaverWA0.WholenessProof.onTuple a Fin.elim0) < 2^64
  omega

#print axioms price
end Q5Bounds.Cert
