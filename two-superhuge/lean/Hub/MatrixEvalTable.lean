import Hub.LogicCost
import Mathlib.Logic.Godel.GodelBetaFunction
import Hub.Meter
import Q5Bounds.Q5.Lower.ProofCode

-- BEGIN Q5Bounds.Q5.Lower.MatrixEvalTable
section



/-! Representing a finite table by a single congruence test. -/
namespace Q5Bounds.Q5.Lower.MatrixEval
open Coding

def address (k p a b : Nat) := pair k (pair p (pair a b))
def entry (s : List Nat) (k : Nat) : Rows := fun p a b => address k p a b ∈ s

theorem finite_code (s : List Nat) : ∃ l d m, ∀ k, rows l d m k = entry s k := by
  let l := s.sum + 1
  let xs := List.ofFn (fun i : Fin l => if i.val ∈ s then 1 else 0)
  let n := Nat.unbeta xs
  let d := n.unpair.1
  let m := n.unpair.2
  have pos : 0 < m := by
    unfold m n Nat.unbeta
    rw [Nat.unpair_pair]
    exact Nat.factorial_pos _
  have hβ (i : Nat) (lt : i < l) :
      d % (m * (i+1) + 1) = if i ∈ s then 1 else 0 := by
    let j : Fin xs.length := ⟨i,by simpa only [xs,List.length_ofFn] using lt⟩
    have h := Nat.beta_unbeta_coe xs j
    change d % ((i+1) * m + 1) = xs[j] at h
    rw [Nat.mul_comm m,h]
    change xs[i]'(j.isLt) = _
    exact List.getElem_ofFn (f := fun i : Fin l => if i.val ∈ s then 1 else 0) j.isLt
  have aux (L : List Nat) (i : Nat) (h : i ∈ L) : i ≤ L.sum := by
    induction L with
    | nil => contradiction
    | cons x L ih =>
      rcases List.mem_cons.mp h with rfl | h
      · exact Nat.le_add_right ..
      · exact (ih h).trans (Nat.le_add_left ..)
  have bound (i : Nat) (h : i ∈ s) : i < l := Nat.lt_succ_of_le (aux s i h)
  refine ⟨l,d,m,?_⟩
  intro k
  funext p a b
  apply propext
  let r := address k p a b
  change (r < l ∧ ∃ q, d = q * (m * (r+1) + 1) + 1) ↔ r ∈ s
  constructor
  · rintro ⟨lt,q,e⟩
    have rem := hβ r lt
    have gt : 1 < m * (r+1) + 1 := Nat.succ_lt_succ (Nat.mul_pos pos (Nat.succ_pos _))
    rw [e,Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt gt] at rem
    split at rem
    · assumption
    · exact (Nat.one_ne_zero rem).elim
  · intro h
    have rem := hβ r (bound _ h)
    rw [if_pos h] at rem
    refine ⟨bound _ h,d / (m * (r+1) + 1),?_⟩
    exact ((Nat.div_add_mod d (m * (r+1)+1)).symm.trans
      (congrArg₂ Nat.add (Nat.mul_comm ..) rem))

namespace Table

set_option maxHeartbeats 1400000 in
theorem from_valid (ρ : Nat → Nat) {l d m : Nat}
    (ok : Valid (rows l d m 0) (rows l d m 1)) :
    testTerms.eval (context ρ l d m) ∧ testFormulas.eval (context ρ l d m) := by
  simp (config := { decide := true }) only [testTerms,testFormulas,t,f,tm,atom,connective,
    allChildren,someChild,binder,context,unary,two,under,out,both,x,y,a,b,u,v,yes,z,
    row_eval,plus,times,one,op,binary,exCode,allCode,ltCode,bvar,succ,zero,app,equal,quant,
    P.eval,E.eval,Op.eval,pair_eval,num_eval,extend,if_true,if_false]
  exact ⟨⟨ok.here,ok.there,ok.zero,ok.succ,ok.add,ok.mul⟩,ok.top,ok.bot,ok.eq,ok.lt,ok.neg,
    ok.and,ok.or,ok.imp,ok.iff,ok.ex,ok.all⟩

theorem from_list (ρ : Nat → Nat) {s : List Nat} (ok : Valid (entry s 0) (entry s 1))
    (hit : entry s 1 (ρ 1) (pair (ρ 0) 0) 1) : accept.eval ρ := by
  obtain ⟨l,d,m,h⟩ := finite_code s
  rw [← h 0,← h 1] at ok
  rw [← h 1] at hit
  have valid := from_valid ρ ok
  exact ⟨l,d,m,valid.1,valid.2,hit⟩

end Table

end Q5Bounds.Q5.Lower.MatrixEval
end
-- END Q5Bounds.Q5.Lower.MatrixEvalTable

-- BEGIN Q5Bounds.Q5.Lower.MatrixEvalBuild
section


/-! Finite tables can be extended by a locally justified row, and
tables for the two arguments of a connective can be combined by union. -/
namespace Q5Bounds.Q5.Lower.MatrixEval
open Coding

namespace Build
def tm (x a b : Nat) := address 0 x a b
def fm (x a b : Nat) := address 1 x a b

inductive Step (s : List Nat) : Nat → Prop where
  | here {x a : Nat} : Step s (tm (bvar 0) (pair x a) x)
  | there {i x a b : Nat} : tm (bvar i) a b ∈ s → Step s (tm (bvar (i+1)) (pair x a) b)
  | zero {a} : Step s (tm (zero Nat) a 0)
  | succ {x a u} : tm x a u ∈ s → Step s (tm (succ x) a (u+1))
  | add {x y a u v} : tm x a u ∈ s → tm y a v ∈ s → Step s (tm (binary 2 x y) a (u+v))
  | mul {x y a u v} : tm x a u ∈ s → tm y a v ∈ s → Step s (tm (binary 3 x y) a (u*v))
  | top {a} : Step s (fm (pair 1 0) a 1)
  | bot {a} : Step s (fm (pair 0 0) a 0)
  | eq {x y a u v b} : tm x a u ∈ s → tm y a v ∈ s → (b = 1 ↔ u = v) → Step s (fm (equal x y) a b)
  | lt {x y a u v b} : tm x (pair 0 a) u ∈ s → tm y (pair 0 a) v ∈ s →
    (b = 1 ↔ u < v) → Step s (fm (ltCode x y) a b)
  | neg {x a u b} : fm x a u ∈ s → (b = 1 ↔ ¬u = 1) → Step s (fm (pair 4 x) a b)
  | and {x y a u v b} : fm x a u ∈ s → fm y a v ∈ s →
    (b = 1 ↔ u = 1 ∧ v = 1) → Step s (fm (op 5 x y) a b)
  | or {x y a u v b} : fm x a u ∈ s → fm y a v ∈ s →
    (b = 1 ↔ u = 1 ∨ v = 1) → Step s (fm (op 6 x y) a b)
  | imp {x y a u v b} : fm x a u ∈ s → fm y a v ∈ s →
    (b = 1 ↔ (u = 1 → v = 1)) → Step s (fm (op 7 x y) a b)
  | iff {x y a u v b} : fm x a u ∈ s → fm y a v ∈ s →
    (b = 1 ↔ (u = 1 ↔ v = 1)) → Step s (fm (op 8 x y) a b)
  | ex {t p a b w} : tm t (pair 0 (pair 0 a)) w ∈ s →
    (b = 1 → ∃ i, i < w ∧ fm p (pair i a) 1 ∈ s) →
    (¬ b = 1 → ∀ i, i < w → fm p (pair i a) 0 ∈ s) → Step s (fm (exCode t p) a b)
  | all {t p a b w} : tm t (pair 0 (pair 0 a)) w ∈ s →
    (b = 1 → ∀ i, i < w → fm p (pair i a) 1 ∈ s) →
    (¬ b = 1 → ∃ i, i < w ∧ fm p (pair i a) 0 ∈ s) → Step s (fm (allCode t p) a b)

def Good (s : List Nat) := ∀ r ∈ s, Step s r
def Can (r : Nat) := ∃ s, Good s ∧ r ∈ s
variable {s t : List Nat} {r x y : Nat}

theorem Step.mono (sub : s ⊆ t) (h : Step s r) : Step t r := by
  cases h with
  | here => exact .here
  | there p => exact .there (sub p)
  | zero => exact .zero
  | succ p => exact .succ (sub p)
  | add p q => exact .add (sub p) (sub q)
  | mul p q => exact .mul (sub p) (sub q)
  | top => exact .top
  | bot => exact .bot
  | eq p q e => exact .eq (sub p) (sub q) e
  | lt p q e => exact .lt (sub p) (sub q) e
  | neg p e => exact .neg (sub p) e
  | and p q e => exact .and (sub p) (sub q) e
  | or p q e => exact .or (sub p) (sub q) e
  | imp p q e => exact .imp (sub p) (sub q) e
  | iff p q e => exact .iff (sub p) (sub q) e
  | ex p a b =>
    refine .ex (sub p) ?_ (fun h i hi => sub (b h i hi))
    intro h
    obtain ⟨i,l,u⟩ := a h
    exact ⟨i,l,sub u⟩
  | all p a b =>
    refine .all (sub p) (fun h i hi => sub (a h i hi)) ?_
    intro h
    obtain ⟨i,l,u⟩ := b h
    exact ⟨i,l,sub u⟩

theorem Good.append (a : Good s) (b : Good t) : Good (s ++ t) := by
  intro r h
  rcases List.mem_append.mp h with l | r'
  · exact (a _ l).mono (fun _ => List.mem_append_left _)
  · exact (b _ r').mono (fun _ => List.mem_append_right _)

theorem insert (g : Good s) (st : Step s r) : Can r := by
  refine ⟨r::s,?_,List.mem_cons_self ..⟩
  intro i h
  have sub : s ⊆ r :: s := fun _ => List.mem_cons_of_mem _
  rcases List.mem_cons.mp h with rfl | l
  · exact st.mono sub
  · exact (g _ l).mono sub

theorem leaf (st : Step [] r) : Can r := insert (fun _ h => (List.not_mem_nil h).elim) st
theorem unary (l : Can x) (st : ∀ s, x ∈ s → Step s r) : Can r := by
  obtain ⟨s,g,h⟩ := l
  exact insert g (st s h)
theorem both (l : Can x) (m : Can y) (st : ∀ s, x ∈ s → y ∈ s → Step s r) : Can r := by
  obtain ⟨s,g,h⟩ := l
  obtain ⟨t,k,j⟩ := m
  exact insert (g.append k) (st _ (List.mem_append_left _ h) (List.mem_append_right _ j))

theorem many {w : Nat} (f : Nat → Nat) (inputs : ∀ i < w, Can (f i)) :
    ∃ s, Good s ∧ ∀ i < w, f i ∈ s := by
  induction w with
  | zero => exact ⟨[],fun _ h => (List.not_mem_nil h).elim,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ w ih =>
    obtain ⟨s,g,h⟩ := ih (fun i l => inputs i (Nat.lt_succ_of_lt l))
    obtain ⟨t,k,j⟩ := inputs w (Nat.lt_succ_self _)
    refine ⟨s ++ t,g.append k,?_⟩
    intro i l
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with lt | rfl
    · exact List.mem_append_left _ (h i lt)
    · exact List.mem_append_right _ j

private theorem pair_eq (a b c d : Nat) : pair a b = pair c d ↔ a = c ∧ b = d :=
  Nat.pair_eq_pair
private theorem num_eq (a : Nat) : num (α := Nat) a = a := rfl

set_option maxHeartbeats 1400000 in
theorem Good.valid (g : Good s) : Valid (entry s 0) (entry s 1) := by
  constructor
  all_goals
    intros
    rename_i hit
    unfold entry at hit
    have st := g _ hit
    generalize he : address _ _ _ _ = r at st
    cases st <;> simp (config := { decide := true }) only [tm,fm,address,op,binary,exCode,
      allCode,ltCode,bvar,succ,zero,app,equal,quant,pair_eq,num_eq,true_and,false_and,and_true,
      and_false,and_assoc,Nat.zero_ne_add_one,Nat.succ_ne_zero,Nat.succ.injEq] at he
  all_goals
    obtain ⟨rfl,rfl,rfl,rfl⟩ := he
  · rfl
  · rename_i h; exact h
  · rfl
  · rename_i h; exact ⟨_,h,rfl⟩
  · rename_i h k; exact ⟨_,_,h,k,rfl⟩
  · rename_i h k; exact ⟨_,_,h,k,rfl⟩
  · rfl
  · exact Nat.zero_ne_one
  · rename_i h k e; exact ⟨_,_,h,k,e⟩
  · rename_i h k e; exact ⟨_,_,h,k,e⟩
  · rename_i h e; exact ⟨_,h,e⟩
  · rename_i h k e; exact ⟨_,_,h,k,e⟩
  · rename_i h k e; exact ⟨_,_,h,k,e⟩
  · rename_i h k e; exact ⟨_,_,h,k,e⟩
  · rename_i h k e; exact ⟨_,_,h,k,e⟩
  · rename_i h k e; exact ⟨_,h,k,e⟩
  · rename_i h k e; exact ⟨_,h,k,e⟩

end Build
end Q5Bounds.Q5.Lower.MatrixEval
end
-- END Q5Bounds.Q5.Lower.MatrixEvalBuild

-- BEGIN Q5Bounds.Q5.Lower.MatrixEvalComplete
section


/-! Every bounded matrix has a finite table at every standard input.
Both truth and falsity rows are constructed by structural induction. -/
namespace Q5Bounds.Q5.Lower.MatrixEval
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open Item1SchemaChallenge (sig fullModel)
open Item1IntrinsicQuantified (N)
open MatrixCode (term form)
open Coding

namespace Build
variable {B : SortContext sig} {a : Nat} {η : Assignment B}

def Stack (η : Assignment B) (a : Nat) :=
  ∀ i : Variable B N, Can (tm (bvar i.index) a (η.boundVal i))

theorem Stack.bind (env : Stack η a) (x : Nat) :
    Stack (MatrixEval.bind η x) (pair x a) := by
  intro i
  cases i with
  | here => exact leaf (.here (x := x) (a := a))
  | there j => exact unary (env j) (fun _ h => .there (x := x) (i := j.index) h)

theorem build_term (env : Stack η a) : (t : Arg B) → Can (tm (term t) a (readArg t η))
  | .bvar i => env i
  | .fvar i => nomatch i
  | .app Item1SchemaChallenge.Func.zero .nil => leaf .zero
  | .app Item1SchemaChallenge.Func.succ (.cons x .nil) =>
    unary (build_term env x) (fun _ r => Step.succ (x := term x) r)
  | .app Item1SchemaChallenge.Func.add (.cons x (.cons y .nil)) =>
    both (build_term env x) (build_term env y)
      (fun _ r s => Step.add (x := term x) (y := term y) r s)
  | .app Item1SchemaChallenge.Func.mul (.cons x (.cons y .nil)) =>
    both (build_term env x) (build_term env y)
      (fun _ r s => Step.mul (x := term x) (y := term y) r s)
termination_by t => t.size
decreasing_by all_goals simp only [FirstOrder.Term.size,Arguments.size]; omega

open Classical in
noncomputable def bit (p : Prop) := if p then 1 else 0
theorem bit_one {p} (h : p) : bit p = 1 := if_pos h
theorem bit_zero {p} (h : ¬p) : bit p = 0 := if_neg h
theorem bit_spec (p : Prop) : bit p = 1 ↔ p := by
  by_cases h : p
  · exact ⟨fun _ => h,bit_one⟩
  · exact ⟨fun e => (Nat.zero_ne_one ((bit_zero h).symm.trans e)).elim,bit_one⟩

theorem branches {w t p a r : Nat} (cond : Nat → Prop)
    (bound : Can (tm t (pair 0 (pair 0 a)) w))
    (each : ∀ i, Can (fm p (pair i a) (bit (cond i))))
    (st : ∀ s, tm t (pair 0 (pair 0 a)) w ∈ s →
      (∀ i < w, cond i → fm p (pair i a) 1 ∈ s) →
      (∀ i < w, ¬cond i → fm p (pair i a) 0 ∈ s) → Step s r) : Can r := by
  obtain ⟨s,g,h⟩ := bound
  obtain ⟨v,k,j⟩ := many (w := w) (fun i => fm p (pair i a) (bit (cond i))) (fun i _ => each i)
  apply insert (g.append k)
  apply st _ (List.mem_append_left _ h)
  · intro i l yes
    exact List.mem_append_right _ (by simpa only [bit_one yes] using j i l)
  · intro i l no
    exact List.mem_append_right _ (by simpa only [bit_zero no] using j i l)

set_option maxHeartbeats 650000 in
theorem build_formula (env : Stack η a) {p : Formula sig B []} (hp : RawEndpoint.Bounded p) :
    Can (fm (form p) a (bit (p.satisfies η))) := by
  induction hp generalizing a with
  | top => rw [bit_one (show Formula.satisfies η .truth from trivial)]; exact leaf .top
  | bot => rw [bit_zero (show ¬Formula.satisfies η .falsum from id)]; exact leaf .bot
  | eq x y =>
    exact both (build_term env x) (build_term env y) (fun _ r s =>
      Step.eq (x := term x) (y := term y) r s (bit_spec _))
  | less x y =>
    rw [form_lt]
    have l := build_term (env.bind 0) (shift x)
    have r := build_term (env.bind 0) (shift y)
    rw [shift_value] at l r
    exact both l r (fun _ h k => Step.lt h k ((bit_spec _).trans (less_iff x y η)))
  | @neg B p _ ih =>
    exact unary (ih env) (fun _ h => Step.neg (x := form p) h
      ((bit_spec _).trans (not_congr (bit_spec _)).symm))
  | @and B p q _ _ ih jh =>
    exact both (ih env) (jh env) (fun _ h k => Step.and (x := form p) (y := form q) h k
      ((bit_spec _).trans (and_congr (bit_spec _) (bit_spec _)).symm))
  | @or B p q _ _ ih jh =>
    exact both (ih env) (jh env) (fun _ h k => Step.or (x := form p) (y := form q) h k
      ((bit_spec _).trans (or_congr (bit_spec _) (bit_spec _)).symm))
  | @imp B p q _ _ ih jh =>
    exact both (ih env) (jh env) (fun _ h k => Step.imp (x := form p) (y := form q) h k
      ((bit_spec _).trans (imp_congr (bit_spec _) (bit_spec _)).symm))
  | @iff B p q _ _ ih jh =>
    exact both (ih env) (jh env) (fun _ h k => Step.iff (x := form p) (y := form q) h k
      ((bit_spec _).trans (iff_congr (bit_spec _) (bit_spec _)).symm))
  | @exLt B p t _ ih =>
    rw [form_ex]
    have l := build_term ((env.bind 0).bind 0) (shift (shift t))
    rw [shift_value,shift_value] at l
    apply branches (fun i => p.satisfies (bind η i)) l (p := form p) (fun i => ih (env.bind i))
    intro s h yes no
    refine Step.ex h ?_ ?_
    · intro e
      obtain ⟨i,lt,good⟩ := (bit_spec _).mp e
      have small := (limit_iff t η i).mp lt
      exact ⟨i,small,yes i small good⟩
    · intro e i lt
      exact no i lt (fun good => e (bit_one ⟨i,(limit_iff t η i).mpr lt,good⟩))
  | @allLt B p t _ ih =>
    rw [form_all]
    have l := build_term ((env.bind 0).bind 0) (shift (shift t))
    rw [shift_value,shift_value] at l
    apply branches (fun i => p.satisfies (bind η i)) l (p := form p) (fun i => ih (env.bind i))
    intro s h yes no
    refine Step.all h ?_ ?_
    · intro e i lt
      exact yes i lt ((bit_spec _).mp e i ((limit_iff t η i).mpr lt))
    · intro e
      by_contra bad
      apply e
      apply bit_one
      intro i lt
      have small := (limit_iff t η i).mp lt
      exact Classical.byContradiction fun f => bad ⟨i,small,no i small f⟩

end Build

theorem table_of_true {ρ : Nat → Nat} {p : Matrix} (hp : RawEndpoint.Bounded p)
    (code : ρ 1 = MatrixCode.encode p) (h : witnessed p (ρ 0)) : Table.accept.eval ρ := by
  let n := ρ 0
  have empty : Build.Stack (Env.empty (M := fullModel)) 0 := fun i => nomatch i
  have c := Build.build_formula (empty.bind n) hp
  change Build.Can (Build.fm (MatrixCode.encode p) (pair n 0) (Build.bit (witnessed p n))) at c
  rw [Build.bit_one h] at c
  obtain ⟨s,g,hit⟩ := c
  apply Table.from_list ρ g.valid
  rw [code]
  exact hit

end Q5Bounds.Q5.Lower.MatrixEval
end
-- END Q5Bounds.Q5.Lower.MatrixEvalComplete

-- BEGIN Q5Bounds.Q5.Lower.MatrixEvalReply
section


/-! Combining a syntactic rejection test with bounded matrix evaluation.
Only the first component of a valid proof code is needed after the
rejection branch has been excluded. -/

namespace Q5Bounds.Q5.Lower.MatrixEval

open LaverWA0

/-- Slot 3 keeps the input while slot 1 is reused for its first component.
The evaluator binds its private slots starting at 2. -/
def check : P :=
  .ex 3 (.both (.eq (.var 3) (.var 1)) <|
    .ex 2 (.ex 1 (.both (.eq (Coding.pair (E.var 1) (.var 2)) (.var 3)) Table.accept)))

theorem check_sound {ρ : Nat → Nat} {p : Matrix} (hp : RawEndpoint.Bounded p)
    (d : Nat) (code : ρ 1 = CodePair.join (MatrixCode.encode p) d)
    (yes : check.eval ρ) : witnessed p (ρ 0) := by
  change ∃ w, w = ρ 1 ∧ ∃ y x, CodePair.join x y = w ∧
    Table.accept.eval (extend (extend (extend ρ 3 w) 2 y) 1 x) at yes
  obtain ⟨w,rfl,y,x,e,h⟩ := yes
  obtain ⟨rfl,rfl⟩ := CodePair.join_eq.mp (e.trans code)
  obtain ⟨T,A,ok,hit⟩ := Table.accepted h
  exact accepts ok hp _ hit

theorem check_complete {ρ : Nat → Nat} {p : Matrix} (hp : RawEndpoint.Bounded p)
    (d : Nat) (code : ρ 1 = CodePair.join (MatrixCode.encode p) d)
    (h : witnessed p (ρ 0)) : check.eval ρ := by
  change ∃ w, w = ρ 1 ∧ ∃ y x, CodePair.join x y = w ∧
    Table.accept.eval (extend (extend (extend ρ 3 w) 2 y) 1 x)
  exact ⟨ρ 1,rfl,d,MatrixCode.encode p,code.symm,table_of_true hp rfl h⟩

end Q5Bounds.Q5.Lower.MatrixEval
end
-- END Q5Bounds.Q5.Lower.MatrixEvalReply

-- BEGIN Q5Bounds.Q5.Lower.MatrixEvalLimit
section


/-! # Interpretation of matrix tests with a uniform quantifier bound

Only the quantified variables are bounded. Polynomial expressions
and pairing still take their full natural number values. -/
namespace Q5Bounds.Q5.Lower.MatrixEval

def P.limited (L : Nat) (ρ : Nat → Nat) : P → Prop
  | .eq x y => x.eval ρ = y.eval ρ
  | .lt x y => x.eval ρ < y.eval ρ
  | .neg p => ¬ p.limited L ρ
  | .either p q => p.limited L ρ ∨ q.limited L ρ
  | .both p q => p.limited L ρ ∧ q.limited L ρ
  | .imp p q => p.limited L ρ → q.limited L ρ
  | .iff p q => p.limited L ρ ↔ q.limited L ρ
  | .all i p => ∀ x, x < L → p.limited L (extend ρ i x)
  | .ex i p => ∃ x, x < L ∧ p.limited L (extend ρ i x)

end Q5Bounds.Q5.Lower.MatrixEval
end
-- END Q5Bounds.Q5.Lower.MatrixEvalLimit

-- BEGIN Q5Bounds.Q5.Lower.UniformInput
section




/-! # Standard semantics of a fixed verifier with two parameters -/
namespace Q5Bounds.Q5.Lower.MatrixEval
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open Item1SchemaChallenge (sig fullModel)
open Item1IntrinsicQuantified (N)
open NumericalEndpoint (translate)
open WholenessProof (lang)
open private LaverWA0.NumericalEndpoint.standard LaverWA0.NumericalEndpoint.standard_satisfies
  from Q5Bounds.Compiler.Calibration

abbrev onPair (n z : Nat) : Env fullModel [N,N] [] :=
  ((Env.empty (M := fullModel)).pushBound (sort := N) z).pushBound (sort := N) n

theorem standard_pair (R : Fixed.Check) (n z : Nat) :
    GuardedInput.holds (translate R) n z ↔ R.satisfies (onPair n z) := by
  unfold GuardedInput.holds
  apply (NumericalEndpoint.translate_spec R _).trans
  apply (LaverWA0.NumericalEndpoint.standard_satisfies LaverWA0.NumericalEndpoint.standard R _).trans
  apply Iff.of_eq
  apply congrArg (fun e => R.satisfies e)
  exact Env.ext (fun v => by
    cases v with
    | here => rfl
    | there v => cases v with
      | here => rfl
      | there v => cases v) (fun v => nomatch v)

def data (n z : Nat) : Nat → Nat
  | 0 => n
  | 1 => z
  | _ => 0

/-- The branch for invalid proofs may certify rejection with arbitrarily
large tables. It must never reject a genuine request. -/
def Rejector (T : Theory lang) (bad : P) : Prop :=
  ∀ {p : Matrix}, RawEndpoint.Bounded p → ∀ D : Request T p,
    ∀ n L, ¬ bad.limited L (data n (ProofCode.input D))

def machine (bad : P) := P.either bad check

end Q5Bounds.Q5.Lower.MatrixEval
end
-- END Q5Bounds.Q5.Lower.UniformInput

-- BEGIN Q5Bounds.Q5.Lower.MatrixEvalLimited
section



/-! # Bounded arithmetic for a finite table test

The upper bound on table variables is a parameter of the formula.
Intermediate values, including nested pair codes, can exceed that
parameter. Each auxiliary existential is instead bounded by a term
computed from the expression and its current arguments. -/
namespace Q5Bounds.Q5.Lower.MatrixEval.Limited
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open Item1SchemaChallenge (sig fullModel)
open Item1IntrinsicQuantified (N)
open RawEndpoint (Bounded)

variable {B : SortContext sig}

abbrev Form (B : SortContext sig) := Formula sig B []
def top : Arg (N::B) := .bvar .here
def prev : Arg (N::N::B) := .bvar (.there .here)
def succ (x : Arg B) : Arg B := .app (σ := sig) .succ (.cons x .nil)
def plus (x y : Arg B) : Arg B := .app (σ := sig) .add (.cons x (.cons y .nil))
def times (x y : Arg B) : Arg B := .app (σ := sig) .mul (.cons x (.cons y .nil))
def numeral : Nat → Arg B
  | 0 => .app (σ := sig) .zero .nil
  | n+1 => succ (numeral n)

def wks (ρ : Nat → Arg B) : Nat → Arg (N::B) := fun i => shift (ρ i)
def assign (ρ : Nat → Arg B) (i j : Nat) : Arg (N::B) :=
  if j = i then top else shift (ρ j)
def values (η : Assignment B) (ρ : Nat → Arg B) (i : Nat) : Nat := readArg (ρ i) η

theorem values_wks (η : Assignment B) (ρ : Nat → Arg B) (x : Nat) :
    values (bind η x) (wks ρ) = values η ρ := funext fun _ => shift_value ..

theorem values_assign (η : Assignment B) (ρ : Nat → Arg B) (i x : Nat) :
    values (bind η x) (assign ρ i) = extend (values η ρ) i x := by
  funext j
  unfold values assign extend
  split
  · rfl
  · exact shift_value (ρ j) η x

theorem numeral_eval (η : Assignment B) (n : Nat) : readArg (numeral n) η = n := by
  induction n with
  | zero => rfl
  | succ _ ih => exact congrArg Nat.succ ih

/-- A strict bound for all three operations on inputs below x and y. -/
def cap (x y : Arg B) : Arg B :=
  succ (plus (plus (times x x) (times y y)) (plus (times x y) (plus x y)))

theorem cap_bound (op : Op) (x y : Arg B) (η : Assignment B) {a b : Nat}
    (u : a < readArg x η) (v : b < readArg y η) :
    op.eval a b < readArg (cap x y) η := by
  let X := readArg x η
  let Y := readArg y η
  have xx : a*a ≤ X*X := Nat.mul_le_mul u.le u.le
  have yy : b*b ≤ Y*Y := Nat.mul_le_mul v.le v.le
  have xy : a*b ≤ X*Y := Nat.mul_le_mul u.le v.le
  change op.eval a b < X*X + Y*Y + (X*Y + (X+Y)) + 1
  change a < X at u
  change b < Y at v
  cases op
  · change a + b < _; omega
  · change a * b < _; omega
  · rw [Op.eval,Nat.pair]; split <;> omega

def bound (ρ : Nat → Arg B) : E → Arg B
  | .var i => succ (ρ i)
  | .lit n => succ (numeral n)
  | .bin _ x y => cap (bound ρ x) (bound ρ y)

theorem bound_spec (x : E) (ρ : Nat → Arg B) (η : Assignment B) :
    x.eval (values η ρ) < readArg (bound ρ x) η := by
  induction x with
  | var => exact Nat.lt_succ_self _
  | lit n =>
    change n < readArg (numeral n) η + 1
    rw [numeral_eval]
    exact Nat.lt_succ_self _
  | bin op _ _ ih jh => exact cap_bound op _ _ η ih jh

def exLt (t : Arg B) (p : Form (N::B)) : Form B :=
  .existsE N ((RawEndpoint.lt (.bvar .here) (shift t)).conj p)

def allLt (t : Arg B) (p : Form (N::B)) : Form B :=
  .forallE N ((RawEndpoint.lt (.bvar .here) (shift t)).imp p)

theorem exLt_spec (t : Arg B) (p : Form (N::B)) (η : Assignment B) :
    (exLt t p).satisfies η ↔ ∃ x, x < readArg t η ∧ p.satisfies (bind η x) :=
  exists_congr fun x => and_congr (limit_iff t η x) Iff.rfl

theorem allLt_spec (t : Arg B) (p : Form (N::B)) (η : Assignment B) :
    (allLt t p).satisfies η ↔ ∀ x, x < readArg t η → p.satisfies (bind η x) :=
  forall_congr' fun x => imp_congr (limit_iff t η x) Iff.rfl

def operation (x y z : Arg B) : Op → Form B
  | .add => .equal (plus x y) z
  | .mul => .equal (times x y) z
  | .pair => .conj
      (.imp (RawEndpoint.lt x y) (.equal (plus (times y y) x) z))
      (.imp (.neg (RawEndpoint.lt x y)) (.equal (plus (plus (times x x) x) y) z))

theorem operation_bounded (op : Op) (x y z : Arg B) : Bounded (operation x y z op) := by
  cases op
  · exact .eq ..
  · exact .eq ..
  · exact .and (.imp (.less ..) (.eq ..)) (.imp (.neg (.less ..)) (.eq ..))

theorem operation_spec (op : Op) (x y z : Arg B) (η : Assignment B) :
    (operation x y z op).satisfies η ↔ op.eval (readArg x η) (readArg y η) = readArg z η := by
  cases op
  · rfl
  · rfl
  · change (((RawEndpoint.lt x y).satisfies η →
        readArg y η * readArg y η + readArg x η = readArg z η) ∧
      (¬(RawEndpoint.lt x y).satisfies η →
        readArg x η * readArg x η + readArg x η + readArg y η = readArg z η)) ↔
        Nat.pair (readArg x η) (readArg y η) = readArg z η
    rw [less_iff,Nat.pair]
    split <;> simp [*]

def graph {B : SortContext sig} (ρ : Nat → Arg B) (z : Arg B) : E → Form B
  | .var i => .equal (ρ i) z
  | .lit n => .equal (numeral n) z
  | .bin op x y => exLt (bound ρ x) (.conj (graph (wks ρ) top x)
      (exLt (bound (wks ρ) y) (.conj (graph (wks (wks ρ)) top y)
        (operation prev top (shift (shift z)) op))))

theorem graph_bounded (x : E) (ρ : Nat → Arg B) (z : Arg B) : Bounded (graph ρ z x) := by
  induction x generalizing B with
  | var | lit => exact .eq ..
  | bin op x y ih jh =>
    exact .exLt _ (.and (ih ..) (.exLt _ (.and (jh ..) (operation_bounded op ..))))

private theorem two_args (ρ : Nat → Arg B) (x y : E) (η : Assignment B) (p : Nat → Nat → Prop) :
    (∃ a, a < readArg (bound ρ x) η ∧ x.eval (values η ρ) = a ∧
      ∃ b, b < readArg (bound (wks ρ) y) (bind η a) ∧ y.eval (values η ρ) = b ∧ p a b) ↔
    p (x.eval (values η ρ)) (y.eval (values η ρ)) := by
  constructor
  · rintro ⟨a,_,rfl,b,_,rfl,h⟩
    exact h
  · intro h
    refine ⟨_,bound_spec x ρ η,rfl,_,?_,rfl,h⟩
    have k := bound_spec y (wks ρ) (bind η (x.eval (values η ρ)))
    rwa [values_wks] at k

theorem graph_spec (x : E) (ρ : Nat → Arg B) (z : Arg B) (η : Assignment B) :
    (graph ρ z x).satisfies η ↔ x.eval (values η ρ) = readArg z η := by
  induction x generalizing B with
  | var => rfl
  | lit n => change readArg (numeral n) η = readArg z η ↔ _; rw [numeral_eval]; rfl
  | bin op x y ih jh =>
    rw [graph,exLt_spec]
    apply Iff.trans _ (two_args ρ x y η (fun a b => op.eval a b = readArg z η))
    apply exists_congr
    intro a
    refine and_congr Iff.rfl (and_congr ?_ ?_)
    · rw [ih,values_wks]; rfl
    · rw [exLt_spec]
      apply exists_congr
      intro b
      refine and_congr Iff.rfl (and_congr ?_ ?_)
      · rw [jh,values_wks,values_wks]; rfl
      · rw [operation_spec,shift_value,shift_value]; rfl

def compareAt (ρ : Nat → Arg B) (x y : E) (lt : Bool) : Form B :=
  exLt (bound ρ x) (.conj (graph (wks ρ) top x)
    (exLt (bound (wks ρ) y) (.conj (graph (wks (wks ρ)) top y)
      (if lt then RawEndpoint.lt prev top else .equal prev top))))

theorem compare_bounded (ρ : Nat → Arg B) (x y : E) (lt : Bool) :
    Bounded (compareAt ρ x y lt) := by
  unfold compareAt
  refine .exLt _ (.and (graph_bounded ..) (.exLt _ (.and (graph_bounded ..) ?_)))
  split
  · exact .less ..
  · exact .eq ..

theorem compare_spec (ρ : Nat → Arg B) (x y : E) (lt : Bool) (η : Assignment B) :
    (compareAt ρ x y lt).satisfies η ↔
      if lt then x.eval (values η ρ) < y.eval (values η ρ)
      else x.eval (values η ρ) = y.eval (values η ρ) := by
  rw [compareAt,exLt_spec]
  apply Iff.trans _ (two_args ρ x y η (fun a b => if lt then a < b else a = b))
  apply exists_congr
  intro a
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · rw [graph_spec,values_wks]; rfl
  · rw [exLt_spec]
    apply exists_congr
    intro b
    refine and_congr Iff.rfl (and_congr ?_ ?_)
    · rw [graph_spec,values_wks,values_wks]; rfl
    · split
      · exact less_iff ..
      · rfl

def compile {B : SortContext sig} (L : Arg B) (ρ : Nat → Arg B) : P → Form B
  | .eq x y => compareAt ρ x y false
  | .lt x y => compareAt ρ x y true
  | .neg p => .neg (compile L ρ p)
  | .either p q => .disj (compile L ρ p) (compile L ρ q)
  | .both p q => .conj (compile L ρ p) (compile L ρ q)
  | .imp p q => .imp (compile L ρ p) (compile L ρ q)
  | .iff p q => .iff (compile L ρ p) (compile L ρ q)
  | .all i p => allLt L (compile (shift L) (assign ρ i) p)
  | .ex i p => exLt L (compile (shift L) (assign ρ i) p)

theorem bounded (p : P) (L : Arg B) (ρ : Nat → Arg B) : Bounded (compile L ρ p) := by
  induction p generalizing B with
  | eq | lt => exact compare_bounded ..
  | neg _ ih => exact .neg (ih ..)
  | both _ _ ih jh => exact .and (ih ..) (jh ..)
  | either _ _ ih jh => exact .or (ih ..) (jh ..)
  | imp _ _ ih jh => exact .imp (ih ..) (jh ..)
  | iff _ _ ih jh => exact .iff (ih ..) (jh ..)
  | all _ _ ih => exact .allLt _ (ih ..)
  | ex _ _ ih => exact .exLt _ (ih ..)

/-- The free term L is shifted under each quantifier, so variable
updates inside the test never change its original value. -/
theorem spec (p : P) (L : Arg B) (ρ : Nat → Arg B) (η : Assignment B) :
    (compile L ρ p).satisfies η ↔ p.limited (readArg L η) (values η ρ) := by
  induction p generalizing B with
  | eq x y => exact compare_spec ρ x y false η
  | lt x y => exact compare_spec ρ x y true η
  | neg _ ih => exact not_congr (ih L ρ η)
  | either _ _ ih jh => exact or_congr (ih L ρ η) (jh L ρ η)
  | both _ _ ih jh => exact and_congr (ih L ρ η) (jh L ρ η)
  | imp _ _ ih jh => exact imp_congr (ih L ρ η) (jh L ρ η)
  | iff _ _ ih jh => exact iff_congr (ih L ρ η) (jh L ρ η)
  | all i q ih =>
    rw [compile,allLt_spec,P.limited]
    apply forall_congr'
    intro x
    apply imp_congr Iff.rfl
    rw [ih,shift_value,values_assign]
  | ex i q ih =>
    rw [compile,exLt_spec,P.limited]
    apply exists_congr
    intro x
    apply and_congr Iff.rfl
    rw [ih,shift_value,values_assign]

end Q5Bounds.Q5.Lower.MatrixEval.Limited
end
-- END Q5Bounds.Q5.Lower.MatrixEvalLimited

-- BEGIN Q5Bounds.Q5.Lower.UniformVerifier
section



/-! # One search bound for every auxiliary quantifier

The clock bounds the answer n. The search bound L and the proof checker
tables are quantified inside the arithmetic test, without any such bound.
-/

namespace Q5Bounds.Q5.Lower.MatrixEval
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open Item1IntrinsicQuantified (N)
open NumericalEndpoint (translate)

def registers : Nat → Arg [N,N,N]
  | 0 => .bvar (.there .here)
  | 1 => .bvar (.there (.there .here))
  | _ => Limited.numeral 0

theorem values_input (n z L : Nat) :
    Limited.values (bind (onPair n z) L) registers = data n z := by
  funext i
  match i with
  | 0 | 1 | _+2 => rfl

def verifier (bad : P) : Fixed.Check :=
  .existsE N (Limited.compile Limited.top registers (machine bad))

theorem shape (bad : P) : RawEndpoint.SigmaOne (verifier bad) :=
  .ex (.bounded (Limited.bounded ..))

theorem run (bad : P) (n z : Nat) :
    GuardedInput.holds (translate (verifier bad)) n z ↔
    ∃ L, bad.limited L (data n z) ∨ check.limited L (data n z) := by
  rw [standard_pair]
  change (∃ L, (Limited.compile Limited.top registers (machine bad)).satisfies
      (bind (onPair n z) L)) ↔ _
  apply exists_congr
  intro L
  rw [Limited.spec,values_input]
  rfl

end Q5Bounds.Q5.Lower.MatrixEval
end
-- END Q5Bounds.Q5.Lower.UniformVerifier

-- BEGIN Q5Bounds.Q5.Lower.Frontend.Uniform
section




/-!
# The two outcomes of the fixed verifier

In the rejection branch the proposed output is the input itself, so its
heredity is already available. In the other branch the proof supplies an
output with its own heredity and a finite evaluation table. The search
bound for either certificate is local to that branch.
-/
namespace Q5Bounds.Frontend.Uniform
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus
open GraphSetup (names)
open NumericalEndpoint (translate)

variable {G : Ctx} {Γ : Assumptions G}

private abbrev Test (G : Ctx) := Formula language [.num] G
private abbrev PairTest (G : Ctx) := Formula language [.num,.num] G

/-- Re-introduce the very witness opened by existential elimination. -/
private def keep (b : Test G) {Δ : Assumptions (.num :: G)}
    (h : Proof Δ (b.openBoundTop (σ := language) Kind.num)) :
    Proof Δ ((Formula.existsE (σ := language) Kind.num b).weakenFree (σ := language) Kind.num) := by
  rw [← Formula.existsFreeTop_openBoundTop (σ := language) Kind.num b]
  exact .exIHere h

private def includeLeft (a b : Test G) (h : Proof Γ (.existsE .num a)) :
    Proof Γ (.existsE .num (a.disj b)) :=
  h.exEBound (keep _ (.orL (.hyp .here)))

private def includeRight (a b : Test G) (h : Proof Γ (.existsE .num b)) :
    Proof Γ (.existsE .num (a.disj b)) :=
  h.exEBound (keep _ (.orR (.hyp .here)))

private def openOutput (a : PairTest G) : Test (.num :: G) :=
  a.substituteMapped
    (VariableSubstitution.liftBound (σ := language) Kind.num
      (VariableSubstitution.instantiateTop (FreshVariable.newest (σ := language) Kind.num)))
    (VariableSubstitution.weakenBound (σ := language) Kind.num
      (VariableSubstitution.of_renaming (VariableRenaming.weaken Kind.num)))

private def result (I : Test G) (a : PairTest G) : Form G :=
  .existsE .num (I.conj (.existsE .num a))

/-- Recover both the hereditary output and the table bound, using
each again under the disjunction in the actual verifier. -/
private def accept (I : Test G) (a b : PairTest G) (d : Proof Γ (result I b)) :
    Proof Γ (result I (a.disj b)) := by
  apply Proof.exEBound d
  apply keep
  have pair : Proof (((I.conj (.existsE .num b)).openBoundTop (σ := language) Kind.num) :: liftHyps .num Γ)
      ((I.openBoundTop (σ := language) Kind.num).conj (.existsE .num (openOutput b))) := .hyp .here
  exact .andI pair.left (includeRight (openOutput a) (openOutput b) pair.right)

private def rejectAt (x : Expr G .num) (a : PairTest G) : Form G :=
  (Formula.existsE (σ := language) Kind.num a).instantiateTop x

private def atOutput (a : PairTest G) (x : Expr G .num) : Test G :=
  a.substituteMapped
    (VariableSubstitution.liftBound (σ := language) Kind.num
      (VariableSubstitution.instantiateTop x))
    (VariableSubstitution.weakenBound (σ := language) Kind.num VariableSubstitution.freeId)

/-- Split before choosing an output or a search bound. Only the
non-rejection case needs a reflection argument. -/
private def split (I : Test G) (a b : PairTest G) (x : Expr G .num)
    (input : Proof Γ (I.instantiateTop x))
    (valid : Proof ((rejectAt x a).neg :: Γ) (result I b)) :
    Proof Γ (result I (a.disj b)) := by
  refine .byCases (rejectAt x a) ?_ (accept I a b valid)
  apply Proof.exIBound _ x
  exact .andI (input.weaken _) (includeLeft (atOutput a x) (atOutput b x) (.hyp .here))

/-- The relation before the search bound is quantified. Slots zero,
one and two hold the search bound, proposed answer and input. -/
abbrev Table := Formula language [.num,.num,.num] []

def table (p : MatrixEval.P) : Table :=
  translate (MatrixEval.Limited.compile MatrixEval.Limited.top MatrixEval.registers p)

abbrev inputScope : Ctx := Kind.num :: names
def input : Expr inputScope .num := .fvar .here
def guard : Test inputScope := Clock.guard.renameFree VariableRenaming.empty

private def underSetup (p : Table) : (F : Ctx) → Formula language [.num,.num,.num] F
  | [] => p
  | i :: F => (underSetup p F).renameMapped
      (VariableRenaming.lift (VariableRenaming.lift (VariableRenaming.lift VariableRenaming.id)))
      (VariableRenaming.weaken i)

/-- Open the input while leaving the answer and the search bound as placeholders. -/
def atInput (p : Table) : PairTest inputScope :=
  (underSetup p names).substituteMapped
    (VariableSubstitution.liftBound (σ := language) Kind.num
      (VariableSubstitution.liftBound (σ := language) Kind.num
        (VariableSubstitution.instantiateTop input)))
    (VariableSubstitution.weakenBound (σ := language) Kind.num
      (VariableSubstitution.weakenBound (σ := language) Kind.num
        (VariableSubstitution.of_renaming (VariableRenaming.weaken Kind.num))))

/-- A candidate input with no rejection certificate at the default answer. -/
def noRejection (a : Table) := (rejectAt input (atInput a)).neg

def accepted (b : Table) := result guard (atInput b)

open Proof

private theorem height_keep (b : Test G) {Δ : Assumptions (.num :: G)}
    (h : Proof Δ (b.openBoundTop (σ := language) Kind.num)) :
    (keep b h).height = h.height + 1 := by
  let R := (Formula.existsFreeTop_openBoundTop (σ := language) Kind.num b).symm
  let e := congrArg (Formula.weakenFree (σ := language) Kind.num) R
  unfold keep
  erw [height_mpr e,height_exIHere]

private theorem height_left (a b : Test G) (h : Proof Γ (.existsE .num a)) :
    (includeLeft a b h).height = max h.height 5 + 1 := by
  erw [includeLeft,height_exEBound,height_keep]
  rfl

private theorem height_right (a b : Test G) (h : Proof Γ (.existsE .num b)) :
    (includeRight a b h).height = max h.height 5 + 1 := by
  erw [includeRight,height_exEBound,height_keep]
  rfl

private theorem height_accept (I : Test G) (a b : PairTest G) (d : Proof Γ (result I b)) :
    (accept I a b d).height = max d.height 11 + 1 := by
  unfold accept
  erw [height_exEBound,height_keep,height_andI,height_right]
  rfl

private theorem height_cases (p q : Form G) (l : Proof (p :: Γ) q) (r : Proof (p.neg :: Γ) q) :
    (Proof.byCases p l r).height = max (r.height + 1) (l.height + 2) + 1 := by
  simp only [Proof.byCases,height,Nat.max_zero]

private theorem height_split (I : Test G) (a b : PairTest G) (x : Expr G .num)
    (valid : Proof ((rejectAt x a).neg :: I.instantiateTop x :: Γ) (result I b)) :
    (split I a b x (.hyp .here) valid).height = max valid.height 11 + 3 := by
  unfold split
  erw [height_cases,height_accept,height_exIBound,height_andI,height_left]
  change max (max valid.height 11 + 1 + 1) 10 + 1 = _
  omega

private theorem heightIntro {p q : Form G} (d : Proof (p :: Γ) q) :
    d.intro.height = d.height + 1 := by rw [height]

end Q5Bounds.Frontend.Uniform
end
-- END Q5Bounds.Q5.Lower.Frontend.Uniform

-- BEGIN Q5Bounds.Q5.Lower.Frontend.TestRank
section


/-!
# Rank of the numerical tests

The graph of a term has rank at most two. Each intermediate value
is introduced by a bounded existential and a conjunction. Neither
operation increases the rank, no matter how large the term is.
Only the logical structure of the two tests needs to be counted.
-/
namespace Q5Bounds.Frontend.Uniform
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open NumericalEndpoint (translate)
open MoveLive (formulaRank)
open MatrixEval (P E Op Arg)
open MatrixEval.Limited

/-- Structural charge computed before bounded arithmetic compilation. -/
def testDepth : P → Nat
  | .eq .. | .lt .. => 2
  | .both p q | .either p q => max (testDepth p) (testDepth q)
  | .neg p => testDepth p + 1
  | .imp p q | .iff p q => max (testDepth p) (testDepth q) + 2
  | .all _ p => testDepth p + 4
  | .ex _ p => testDepth p

variable {B : SortContext sig}

private def charge (p : Form B) := formulaRank (translate p)

private theorem conjunction (p q : Form B) :
    charge (p.conj q) = max (charge p) (charge q) := rfl

private theorem disjunction (p q : Form B) :
    charge (p.disj q) = max (charge p) (charge q) := rfl

private theorem implication (p q : Form B) :
    charge (p.imp q) = max (charge p) (charge q + 1) + 1 := rfl

private theorem biconditional (p q : Form B) :
    charge (p.iff q) = max (max (charge p) (charge q + 1) + 1)
      (max (charge q) (charge p + 1) + 1) := rfl

private theorem negation (p : Form B) : charge p.neg = charge p + 1 := rfl

private theorem exRank (t : Arg B) (p : Form (N :: B)) :
    charge (exLt t p) = charge p := by
  change max 0 (max 0 (charge p)) = _
  simp

private theorem allRank (t : Arg B) (p : Form (N :: B)) :
    charge (allLt t p) = charge p + 4 := by
  change max 0 (charge p + 1) + 1 + 2 = _
  rw [Nat.zero_max]

private theorem opRank (x y z : Arg B) (op : Op) : charge (operation x y z op) ≤ 2 := by
  cases op
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact le_rfl

private theorem graphRank (e : E) (ρ : Nat → Arg B) (z : Arg B) :
    charge (graph ρ z e) ≤ 2 := by
  induction e generalizing B with
  | var | lit => exact Nat.zero_le _
  | bin op x y ih jh =>
    rw [graph,exRank,conjunction,exRank,conjunction]
    exact max_le (ih ..) (max_le (jh ..) (opRank ..))

private theorem compareRank (ρ : Nat → Arg B) (x y : E) (lt : Bool) :
    charge (compareAt ρ x y lt) ≤ 2 := by
  rw [compareAt,exRank,conjunction,exRank,conjunction]
  refine max_le (graphRank ..) (max_le (graphRank ..) ?_)
  cases lt <;> exact Nat.zero_le _

theorem compile_rank (p : P) (L : Arg B) (ρ : Nat → Arg B) :
    formulaRank (translate (compile L ρ p)) ≤ testDepth p := by
  change charge _ ≤ _
  induction p generalizing B with
  | eq | lt => exact compareRank ..
  | both p q ih jh => rw [compile,conjunction,testDepth]; exact max_le_max (ih ..) (jh ..)
  | either p q ih jh => rw [compile,disjunction,testDepth]; exact max_le_max (ih ..) (jh ..)
  | neg p ih => rw [compile,negation,testDepth]; exact Nat.add_le_add_right (ih ..) _
  | all i p ih => rw [compile,allRank,testDepth]; exact Nat.add_le_add_right (ih ..) _
  | ex i p ih => rw [compile,exRank,testDepth]; exact ih ..
  | imp p q ih jh =>
    rw [compile,implication,testDepth]
    have a := ih L ρ
    have b := jh L ρ
    omega
  | iff p q ih jh =>
    rw [compile,biconditional,testDepth]
    have a := ih L ρ
    have b := jh L ρ
    omega

theorem table_rank (p : P) : formulaRank (table p) ≤ testDepth p := compile_rank ..

theorem depth_check : testDepth MatrixEval.check = 28 := rfl

theorem check_rank : formulaRank (table MatrixEval.check) ≤ 28 :=
  (table_rank _).trans depth_check.le

/-- A local bound suffices for both sides of the verifier. The constant
33 is the charge for the fixed evaluation-table test plus the five
levels used in the combination of its two outcomes. -/
theorem test_bound_at {bad : P} {L : Nat} (room : 33 ≤ L) (small : testDepth bad + 5 ≤ L) :
    max 11 (max (formulaRank (table bad)) (formulaRank (table MatrixEval.check))) + 5 ≤ L := by
  have a := table_rank bad
  have b := check_rank
  omega

end Q5Bounds.Frontend.Uniform
end
-- END Q5Bounds.Q5.Lower.Frontend.TestRank

-- BEGIN Q5Bounds.Q5.Lower.RootNumeric
section


/-! # Recognizing the numerical matrix grammar

The guard for less-than introduces a variable. A guard inside a
bounded quantifier introduces two. A variable in a term must refer to
one of the original slots after accounting for these shifts.
-/
namespace Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.Numeric
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open RawEndpoint (Bounded)
open CodePair (join)
open MatrixCode (term form)

inductive Num (n d : Nat) : Nat → Prop
  | var {i} (h : i < n) : Num n d (bvar (i+d))
  | nil : Num n d (zero Nat)
  | next {x} (s : Num n d x) : Num n d (succ x)
  | bin {k x y} (hk : k = 2 ∨ k = 3) (a : Num n d x) (b : Num n d y) : Num n d (binary k x y)

inductive Valid : Nat → Nat → Prop
  | bot {n} : Valid n (join 0 0)
  | top {n} : Valid n (join 1 0)
  | eq {n x y} (l : Num n 0 x) (r : Num n 0 y) : Valid n (equal x y)
  | less {n x y} (l : Num n 1 x) (r : Num n 1 y) : Valid n (ltCode x y)
  | neg {n x} (s : Valid n x) : Valid n (join 4 x)
  | bin {n k x y} (lo : 5 ≤ k) (hi : k ≤ 8) (l : Valid n x) (r : Valid n y) :
      Valid n (op k x y)
  | ex {n x y} (l : Num n 2 x) (r : Valid (n+1) y) : Valid n (exCode x y)
  | all {n x y} (l : Num n 2 x) (r : Valid (n+1) y) : Valid n (allCode x y)

variable {B : SortContext sig} {x d n : Nat}

private def shifted (d : Nat) (t : Arg B) := match d with
  | 0 => term t
  | 1 => term (shift t)
  | _ => term (shift (shift t))

private theorem lt {s : sig.SortSymbol} (i : Variable B s) : i.index < B.length := by
  induction i with
  | here => exact Nat.succ_pos _
  | there _ ih => exact Nat.succ_lt_succ ih

set_option maxHeartbeats 900000 in
private theorem each (t : Arg B) (hd : d ≤ 2) : Num B.length d (shifted d t) := by
  match t with
  | .bvar i =>
    have lt := lt i
    rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl|rfl|rfl <;> exact .var lt
  | .fvar i => nomatch i
  | .app Item1SchemaChallenge.Func.zero .nil =>
    rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl|rfl|rfl <;> exact .nil
  | .app Item1SchemaChallenge.Func.succ (.cons a .nil) =>
    have h := each a hd
    rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl|rfl|rfl <;> exact .next h
  | .app Item1SchemaChallenge.Func.add (.cons a (.cons b .nil)) =>
    have h := each a hd
    have g := each b hd
    rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl|rfl|rfl <;> exact .bin (.inl rfl) h g
  | .app Item1SchemaChallenge.Func.mul (.cons a (.cons b .nil)) =>
    have h := each a hd
    have g := each b hd
    rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl|rfl|rfl <;> exact .bin (.inr rfl) h g
termination_by t.size
decreasing_by all_goals simp only [FirstOrder.Term.size,Arguments.size]; omega

theorem valid {p : Formula sig B []} (b : Bounded p) : Valid B.length (form p) := by
  induction b with
  | top => exact .top
  | bot => exact .bot
  | eq m n => exact .eq (each m (d := 0) (by decide)) (each n (d := 0) (by decide))
  | less m n => rw [form_lt]; exact .less (each m (d := 1) (by decide)) (each n (d := 1) (by decide))
  | neg _ ih => exact .neg ih
  | and _ _ ih jh => exact .bin (k := 5) (by decide) (by decide) ih jh
  | or _ _ ih jh => exact .bin (k := 6) (by decide) (by decide) ih jh
  | imp _ _ ih jh => exact .bin (k := 7) (by decide) (by decide) ih jh
  | iff _ _ ih jh => exact .bin (k := 8) (by decide) (by decide) ih jh
  | exLt t _ ih => rw [form_ex]; exact .ex (each t (d := 2) (by decide)) ih
  | allLt t _ ih => rw [form_all]; exact .all (each t (d := 2) (by decide)) ih

end Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.Numeric
end
-- END Q5Bounds.Q5.Lower.RootNumeric

-- BEGIN Q5Bounds.Q5.Lower.SubstSyntax
section


/-!
# Checking substitution on numerical codes

The test compares a pair of expression codes. The first `d` bound variables
are local to the expression being traversed. The next slot is replaced by
a supplied open term. Zero in that field switches off the substitution and
gives a syntax test, since no well-scoped open term has code zero.
-/

namespace Q5Bounds.Q5.Lower.MatrixEval.RejectPath

open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open WholenessProof (lang)
open CodePair (join join_eq)
open LineCode (formula term args)
open VariableSubstitution (liftBound weakenBound boundId freeId)

namespace Inst

/-- At depth d, the free variable i maps to code y. -/
abbrev Action := Nat → Nat → Nat → Prop
def keep : Action := fun _ i y => y = join 1 i

namespace Cert

/-- Each record stores the judgment and the two child certificates.
Unused children have code zero. -/
def node (r f t d x y l u : Nat) : Nat :=
  join (join r (join f (join t d))) (join (join x y) (join l u))

inductive MappedTerms (I : Action) (f t d : Nat) : Nat → Nat → Nat → Prop
  | bound {i} (lt : i < d) :
      MappedTerms I f t d (join 0 i) (join 0 i) (node 0 f t d (join 0 i) (join 0 i) 0 0)
  | insert (nz : t ≠ 0) :
      MappedTerms I f t d (join 0 d) t (node 0 f t d (join 0 d) t 0 0)
  | free {i y} (lt : i < f) (m : I d i y) :
      MappedTerms I f t d (join 1 i) y (node 0 f t d (join 1 i) y 0 0)
  | app {x y l} (h : MappedTerms I f t d x y l) :
      MappedTerms I f t d (join 2 (join x 0)) (join 2 (join y 0))
        (node 0 f t d (join 2 (join x 0)) (join 2 (join y 0)) l 0)

inductive MappedForms (I : Action) (f t : Nat) : Nat → Nat → Nat → Nat → Prop
  | bot {d} : MappedForms I f t d (join 0 0) (join 0 0) (node 1 f t d (join 0 0) (join 0 0) 0 0)
  | top {d} : MappedForms I f t d (join 1 0) (join 1 0) (node 1 f t d (join 1 0) (join 1 0) 0 0)
  | rel {d a b x y l u} (left : MappedTerms I f t d a x l) (right : MappedTerms I f t d b y u) :
      MappedForms I f t d (join 2 (join a (join b 0))) (join 2 (join x (join y 0)))
        (node 1 f t d (join 2 (join a (join b 0))) (join 2 (join x (join y 0))) l u)
  | eq {d a b x y l u} (left : MappedTerms I f t d a x l) (right : MappedTerms I f t d b y u) :
      MappedForms I f t d (join 3 (join a b)) (join 3 (join x y))
        (node 1 f t d (join 3 (join a b)) (join 3 (join x y)) l u)
  | neg {d a x l} (h : MappedForms I f t d a x l) :
      MappedForms I f t d (join 4 a) (join 4 x) (node 1 f t d (join 4 a) (join 4 x) l 0)
  | bin {d a b x y k l u} (lo : 5 ≤ k) (hi : k ≤ 8)
      (left : MappedForms I f t d a x l) (right : MappedForms I f t d b y u) :
      MappedForms I f t d (join k (join a b)) (join k (join x y))
        (node 1 f t d (join k (join a b)) (join k (join x y)) l u)
  | quant {d a x k l} (lo : 9 ≤ k) (hi : k ≤ 10) (h : MappedForms I f t (d+1) a x l) :
      MappedForms I f t d (join k a) (join k x) (node 1 f t d (join k a) (join k x) l 0)

abbrev Terms := MappedTerms keep
abbrev Forms := MappedForms keep

end Cert

/-- The finite table checks only the judgment. Its derivation carries
a certificate that can also be checked one node at a time. -/
def Terms (f t d x y : Nat) : Prop := ∃ c, Cert.Terms f t d x y c
def Forms (f t d x y : Nat) : Prop := ∃ c, Cert.Forms f t d x y c

variable {B C F G : SortContext lang} {s : lang.SortSymbol} {t d x y : Nat}

private theorem index_lt (i : Variable F s) : i.index < F.length := by
  induction i with
  | here => exact Nat.succ_pos _
  | there _ ih => exact Nat.succ_lt_succ ih

private theorem index_get {i : Nat} (lt : i < F.length) :
    ∃ j : Variable F (), j.index = i := by
  induction F generalizing i with
  | nil => simp at lt
  | cons s F ih =>
    cases i with
    | zero => exact ⟨.here,rfl⟩
    | succ i =>
      obtain ⟨j,e⟩ := ih (Nat.lt_of_succ_lt_succ lt)
      exact ⟨.there j,congrArg Nat.succ e⟩

private inductive Rigid : Term lang B F () → Prop
  | free (i : Variable F ()) : Rigid (.fvar i)
  | app {a} (h : Rigid a) : Rigid (.app () (.cons a .nil))

private theorem rigid (a : OpenTerm lang F ()) : Rigid a := by
  match a with
  | .bvar i => nomatch i
  | .fvar i => exact .free i
  | .app () (.cons x .nil) => exact .app (rigid x)

termination_by termSize a
decreasing_by simp [termSize,argsSize]

private theorem Rigid.up {a : Term lang B F ()} (h : Rigid a) (s : lang.SortSymbol) :
    Rigid (a.weakenBound s) ∧ term (a.weakenBound s) = term a := by
  induction h with
  | free => exact ⟨.free _,rfl⟩
  | app _ ih => exact ⟨.app ih.1,congrArg (fun n => join 2 (join n 0)) ih.2⟩

private theorem nonzero (a : OpenTerm lang F ()) : term a ≠ 0 := by
  match a with
  | .bvar i => nomatch i
  | .fvar i => exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 1) (Nat.left_le_pair _ _))
  | .app f ts => exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 2) (Nat.left_le_pair _ _))

/-- A substitution remains compatible under every new binder. A free
variable has a rigid image or refers to the binder at depth d. -/
private structure Fits (I : Action) (t d : Nat) (β : VariableSubstitution lang B C G)
    (σ : VariableSubstitution lang F C G) : Prop where
  unique : ∀ {e i x y}, I e i x → I e i y → x = y
  old : ∀ i, i < d → ∃ j : Variable B (), j.index = i
  slot : t ≠ 0 → ∃ j : Variable B (), j.index = d
  act : ∀ (i : Variable B ()),
    (i.index < d ∧ ∃ j, β i = .bvar j ∧ j.index = i.index) ∨
    (i.index = d ∧ t ≠ 0 ∧ Rigid (β i) ∧ term (β i) = t)
  free : ∀ i : Variable F (),
    (Rigid (σ i) ∧ ∀ e, I e i.index (term (σ i))) ∨
    ∃ j, σ i = .bvar j ∧ j.index = d ∧ ∀ e, I e i.index (join 0 e)

namespace Fits
variable {I : Action} {β : VariableSubstitution lang B C G} {σ : VariableSubstitution lang F C G}

private theorem up (h : Fits I t d β σ) (s : lang.SortSymbol) :
    Fits I t (d+1) (liftBound s β) (weakenBound s σ) where
  unique := h.unique
  old i lt := by
    cases i with
    | zero => exact ⟨.here,rfl⟩
    | succ i =>
      obtain ⟨j,e⟩ := h.old i (Nat.lt_of_succ_lt_succ lt)
      exact ⟨.there j,congrArg Nat.succ e⟩
  slot nz := by
    obtain ⟨j,e⟩ := h.slot nz
    exact ⟨.there j,congrArg Nat.succ e⟩
  act i := by
    cases i with
    | here => exact .inl ⟨Nat.succ_pos _,.here,rfl,rfl⟩
    | there i =>
      rcases h.act i with ⟨lt,j,e,idx⟩|⟨idx,nz,r,e⟩
      · left
        refine ⟨Nat.succ_lt_succ lt,.there j,?_,congrArg Nat.succ idx⟩
        change (β i).weakenBound s = _
        rw [e]
        rfl
      · exact .inr ⟨congrArg Nat.succ idx,nz,(r.up s).1,(r.up s).2.trans e⟩
  free i := by
    rcases h.free i with ⟨r,m⟩|⟨j,e,idx,m⟩
    · exact .inl ⟨(r.up s).1,fun k => (r.up s).2.symm ▸ m k⟩
    · exact .inr ⟨.there j,congrArg (Term.weakenBound (σ := lang) s) e,congrArg Nat.succ idx,m⟩

private theorem image (h : Fits I t d β σ) (i : Variable F ()) : I d i.index (term (σ i)) := by
  rcases h.free i with ⟨_,m⟩|⟨j,e,idx,m⟩
  · exact m d
  · rw [e,term,idx]
    exact m d

private theorem root (a : OpenTerm lang F ()) :
    Fits keep (term a) 0 (VariableSubstitution.instantiateTop a) freeId where
  unique p q := Eq.trans p (Eq.symm q)
  old _ lt := by omega
  slot _ := ⟨.here,rfl⟩
  act i := by
    cases i with
    | here => exact .inr ⟨rfl,nonzero a,rigid a,rfl⟩
    | there i => nomatch i
  free i := .inl ⟨.free i,fun _ => rfl⟩

private theorem empty : Fits keep 0 0 (boundId (σ := lang) (bound := []) (free := F)) freeId where
  unique p q := Eq.trans p (Eq.symm q)
  old _ lt := by omega
  slot nz := (nz rfl).elim
  act i := nomatch i
  free i := .inl ⟨.free i,fun _ => rfl⟩

private theorem terms (h : Fits I t d β σ) (a : Term lang B F ()) :
    ∃ c, Cert.MappedTerms I F.length t d (term a) (term (a.substituteMapped β σ)) c := by
  match a with
  | .bvar i =>
    rw [Term.substituteMapped,term]
    rcases h.act i with ⟨lt,j,e,idx⟩|⟨idx,nz,r,e⟩
    · rw [e,term,idx]; exact ⟨_,.bound lt⟩
    · rw [idx,e]; exact ⟨_,.insert nz⟩
  | .fvar i => exact ⟨_,.free (index_lt i) (h.image i)⟩
  | .app () (.cons x .nil) =>
    obtain ⟨_,m⟩ := terms h x
    exact ⟨_,.app m⟩
termination_by termSize a
decreasing_by simp [termSize,argsSize]

private theorem readTerm (h : Fits I t d β σ) {c}
    (m : Cert.MappedTerms I F.length t d x y c) :
    ∃ a : Term lang B F (), term a = x ∧ term (a.substituteMapped β σ) = y := by
  induction m with
  | bound lt =>
    obtain ⟨i,rfl⟩ := h.old _ lt
    rcases h.act i with ⟨_,j,e,idx⟩|⟨idx,_⟩
    · refine ⟨.bvar i,rfl,?_⟩
      rw [Term.substituteMapped,e,term,idx]
    · omega
  | insert nz =>
    obtain ⟨i,ei⟩ := h.slot nz
    rcases h.act i with ⟨lt,_⟩|⟨_,_,_,e⟩
    · omega
    · exact ⟨.bvar i,congrArg (join 0) ei,e⟩
  | free lt m =>
    obtain ⟨i,rfl⟩ := index_get lt
    exact ⟨.fvar i,rfl,h.unique (h.image i) m⟩
  | app _ ih =>
    obtain ⟨a,rfl,rfl⟩ := ih
    exact ⟨.app () (.cons a .nil),rfl,rfl⟩

private theorem forms (h : Fits I t d β σ) (p : Formula lang B F) :
    ∃ c, Cert.MappedForms I F.length t d (formula p) (formula (p.substituteMapped β σ)) c := by
  induction p generalizing d C with
  | falsum => exact ⟨_,.bot⟩
  | truth => exact ⟨_,.top⟩
  | rel r ts =>
    match r,ts with
    | (), .cons x (.cons y .nil) =>
      obtain ⟨_,l⟩ := h.terms x
      obtain ⟨_,r⟩ := h.terms y
      exact ⟨_,.rel l r⟩
  | equal x y =>
    obtain ⟨_,l⟩ := h.terms x
    obtain ⟨_,r⟩ := h.terms y
    exact ⟨_,.eq l r⟩
  | neg _ ih =>
    obtain ⟨_,m⟩ := ih h
    exact ⟨_,.neg m⟩
  | conj _ _ ih jh | disj _ _ ih jh | imp _ _ ih jh | iff _ _ ih jh =>
    rw [formula,Formula.substituteMapped,formula]
    obtain ⟨_,l⟩ := ih h
    obtain ⟨_,r⟩ := jh h
    exact ⟨_,.bin (by decide) (by decide) l r⟩
  | forallE s _ ih | existsE s _ ih =>
    rw [formula,Formula.substituteMapped,formula]
    obtain ⟨_,m⟩ := ih (h.up s)
    exact ⟨_,.quant (by decide) (by decide) m⟩

private theorem readForm (h : Fits I t d β σ) {c}
    (m : Cert.MappedForms I F.length t d x y c) :
    ∃ p : Formula lang B F, formula p = x ∧ formula (p.substituteMapped β σ) = y := by
  induction m generalizing B C with
  | bot => exact ⟨.falsum,rfl,rfl⟩
  | top => exact ⟨.truth,rfl,rfl⟩
  | rel l r =>
    obtain ⟨a,rfl,rfl⟩ := h.readTerm l
    obtain ⟨b,rfl,rfl⟩ := h.readTerm r
    exact ⟨.rel () (.cons a (.cons b .nil)),rfl,rfl⟩
  | eq l r =>
    obtain ⟨a,rfl,rfl⟩ := h.readTerm l
    obtain ⟨b,rfl,rfl⟩ := h.readTerm r
    exact ⟨.equal a b,rfl,rfl⟩
  | neg _ ih =>
    obtain ⟨a,rfl,rfl⟩ := ih h
    exact ⟨.neg a,rfl,rfl⟩
  | @bin _ _ _ _ _ k _ _ lo hi _ _ ih jh =>
    obtain ⟨a,rfl,rfl⟩ := ih h
    obtain ⟨b,rfl,rfl⟩ := jh h
    rcases (show k=5 ∨ k=6 ∨ k=7 ∨ k=8 by omega) with rfl|rfl|rfl|rfl
    · exact ⟨.conj a b,rfl,rfl⟩
    · exact ⟨.disj a b,rfl,rfl⟩
    · exact ⟨.imp a b,rfl,rfl⟩
    · exact ⟨.iff a b,rfl,rfl⟩
  | @quant _ _ _ k _ lo hi _ ih =>
    obtain ⟨a,rfl,rfl⟩ := ih (h.up ())
    rcases (show k=9 ∨ k=10 by omega) with rfl|rfl
    · exact ⟨.forallE () a,rfl,rfl⟩
    · exact ⟨.existsE () a,rfl,rfl⟩

end Fits

theorem term_iff : Terms F.length 0 0 x x ↔ ∃ a : OpenTerm lang F (), term a = x := by
  constructor
  · rintro ⟨_,m⟩
    obtain ⟨a,e,_⟩ := Fits.empty.readTerm m
    exact ⟨a,e⟩
  · rintro ⟨a,rfl⟩
    simpa only [Terms,Term.substituteMapped_id] using Fits.empty.terms a

theorem formula_iff : Forms F.length 0 0 x x ↔ ∃ a : OpenFormula lang F, formula a = x := by
  constructor
  · rintro ⟨_,m⟩
    obtain ⟨a,e,_⟩ := Fits.empty.readForm m
    exact ⟨a,e⟩
  · rintro ⟨a,rfl⟩
    simpa only [Forms,Formula.substituteMapped_id] using Fits.empty.forms a

/-- All side conditions on the three axiom schemata with annotations.
The search over predicate templates in the equality schema is eliminated
by reading the same template code `u` in both comparisons. -/
def Check (f p k u : Nat) : Prop :=
  (k = 20 → Terms f 0 0 u u ∧ ∃ x y, p = join 7 (join (join 9 x) y) ∧ Forms f u 0 x y) ∧
  (k = 23 → Terms f 0 0 u u ∧ ∃ x y, p = join 7 (join y (join 10 x)) ∧ Forms f u 0 x y) ∧
  (k = 25 → ∃ a b x y, p = join 7 (join (join 3 (join a b)) (join 7 (join x y))) ∧
    Terms f 0 0 a a ∧ Terms f 0 0 b b ∧ Forms f a 0 u x ∧ Forms f b 0 u y)

variable {a : OpenFormula lang F} {k u : Nat}

theorem checked (ax : HilbertBaseAxiom lang a) :
    Check F.length (formula a) (ProofCode.tag ax) (ProofCode.annotation ax) := by
  cases ax <;> simp [Check,ProofCode.tag,ProofCode.annotation]
  · rename_i s p t
    exact ⟨term_iff.mpr ⟨t,rfl⟩,_,_,rfl,(Fits.root t).forms p⟩
  · rename_i s p t
    exact ⟨term_iff.mpr ⟨t,rfl⟩,_,_,rfl,(Fits.root t).forms p⟩
  · rename_i s t u p
    exact ⟨_,_,_,_,rfl,term_iff.mpr ⟨t,rfl⟩,term_iff.mpr ⟨u,rfl⟩,
      (Fits.root t).forms p,(Fits.root u).forms p⟩

end Inst
end Q5Bounds.Q5.Lower.MatrixEval.RejectPath
end
-- END Q5Bounds.Q5.Lower.SubstSyntax

-- BEGIN Q5Bounds.Q5.Lower.SubstClosure
section




/-! # A finite table certificate for failed substitutions

A certificate lists a set of triples closed under every substitution
rule with conclusion weight below M. The weight d + x + y counts
binder depth and both codes. A quantifier decreases the code enough
to pay for the increase in depth. Thus absence from a closed table
refutes the given instance even for a very small search bound.
-/
namespace Q5Bounds.Q5.Lower.MatrixEval.RejectPath.Inst

open CodePair (join)
variable {M L f t d x y : Nat} {T A : Rows}

def force (M : Nat) (R : Rows) (d x y : Nat) := d+x+y < M → R d x y

/-- Two clauses are specific to the variable map. The rest of the
closure conditions are independent of which substitution is tested. -/
def Rules (L M : Nat) (U V T A : Rows) : Prop :=
  ∀ d, d < L → ∀ a, a < L → ∀ b, b < L → ∀ x, x < L → ∀ y, y < L → ∀ k, k < L →
    (a < d → force M T d (join 0 a) (join 0 a)) ∧ U d a y ∧ V d a y ∧
    (T d a x → force M T d (join 2 (join a 0)) (join 2 (join x 0))) ∧
    force M A d (join 0 0) (join 0 0) ∧
    force M A d (join 1 0) (join 1 0) ∧
    (T d a x → T d b y → force M A d (join 2 (join a (join b 0))) (join 2 (join x (join y 0)))) ∧
    (T d a x → T d b y → force M A d (join 3 (join a b)) (join 3 (join x y))) ∧
    (A d a x → force M A d (join 4 a) (join 4 x)) ∧
    (4 < k → k < 9 → A d a x → A d b y → force M A d (join k (join a b)) (join k (join x y))) ∧
    (8 < k → k < 11 → A (d+1) a x → force M A d (join k a) (join k x))

private theorem pair (a b : Nat) : a + b ≤ join a b := Nat.add_le_pair ..

theorem Rules.complete {U V : Rows} {I : Action} (h : Rules L M U V T A) (hl : M < L)
    (terms : ∀ {d a x}, (∃ c, Cert.MappedTerms I f t d a x c) → d+a+x < M → T d a x)
    (s : ∃ c, Cert.MappedForms I f t d x y c) (size : d+x+y < M) : A d x y := by
  obtain ⟨_,s⟩ := s
  have z : 0 < L := by omega
  induction s with
  | @bot d => exact (h d (by omega) 0 z 0 z 0 z 0 z 0 z).2.2.2.2.1 size
  | @top d => exact (h d (by omega) 0 z 0 z 0 z 0 z 0 z).2.2.2.2.2.1 size
  | @rel d a b x y _ _ l r =>
    have := pair b 0
    have := pair y 0
    have := pair a (join b 0)
    have := pair x (join y 0)
    have := pair 2 (join a (join b 0))
    have := pair 2 (join x (join y 0))
    exact (h d (by omega) a (by omega) b (by omega) x (by omega) y (by omega) 0 z).2.2.2.2.2.2.1
      (terms ⟨_,l⟩ (by omega)) (terms ⟨_,r⟩ (by omega)) size
  | @eq d a b x y _ _ l r =>
    have := pair a b
    have := pair x y
    have := pair 3 (join a b)
    have := pair 3 (join x y)
    exact (h d (by omega) a (by omega) b (by omega) x (by omega) y (by omega) 0 z).2.2.2.2.2.2.2.1
      (terms ⟨_,l⟩ (by omega)) (terms ⟨_,r⟩ (by omega)) size
  | @neg d a x _ _ ih =>
    have := pair 4 a
    have := pair 4 x
    exact (h d (by omega) a (by omega) 0 z x (by omega) 0 z 0 z).2.2.2.2.2.2.2.2.1
      (ih (by omega)) size
  | @bin d a b x y k _ _ lo hi _ _ ih jh =>
    have := pair a b
    have := pair x y
    have := pair k (join a b)
    have := pair k (join x y)
    exact (h d (by omega) a (by omega) b (by omega) x (by omega) y (by omega) k (by omega)).2.2.2.2.2.2.2.2.2.1
      lo (Nat.lt_succ_of_le hi) (ih (by omega)) (jh (by omega)) size
  | @quant d a x k _ lo hi _ ih =>
    have := pair k a
    have := pair k x
    exact (h d (by omega) a (by omega) 0 z x (by omega) 0 z k (by omega)).2.2.2.2.2.2.2.2.2.2
      lo (Nat.lt_succ_of_le hi) (ih (by omega)) size

def Closed (L M f t : Nat) (T A : Rows) : Prop :=
  Rules L M (fun d _ _ => t ≠ 0 → force M T d (join 0 d) t)
    (fun d a _ => a < f → force M T d (join 1 a) (join 1 a)) T A

theorem Closed.terms (h : Closed L M f t T A) (hl : M < L) (s : Terms f t d x y)
    (size : d+x+y < M) : T d x y := by
  have z : 0 < L := by omega
  have hd : d < L := by omega
  obtain ⟨_,s⟩ := s
  induction s with
  | @bound i lt => exact (h d hd i (by omega) 0 z 0 z 0 z 0 z).1 lt size
  | insert nz => exact (h d hd 0 z 0 z 0 z 0 z 0 z).2.1 nz size
  | @free i _ lt m =>
    unfold keep at m
    subst_vars
    have := pair 1 i
    exact (h d hd i (by omega) 0 z 0 z 0 z 0 z).2.2.1 lt size
  | @app a b _ _ ih =>
    have := pair a 0
    have := pair b 0
    have := pair 2 (join a 0)
    have := pair 2 (join b 0)
    exact (h d hd a (by omega) 0 z b (by omega) 0 z 0 z).2.2.2.1 (ih (by omega)) size

theorem Closed.forms (h : Closed L M f t T A) (hl : M < L) (s : Forms f t d x y)
    (size : d+x+y < M) : A d x y :=
  Rules.complete (I := keep) (f := f) (t := t) h hl (fun m => h.terms hl m) s size

def seen (L l c m k : Nat) : Rows := fun d x y =>
  let i := address k d x y
  i < l ∧ ∃ q, q < L ∧ c = q * (m*(i+1)+1) + 1

/-- This is one finite test with six number variables. The two table
columns refer to term and formula instances respectively. -/
def closeCheck : P :=
  let d := E.var 15
  let a := E.var 16
  let b := E.var 17
  let x := E.var 18
  let y := E.var 19
  let k := E.var 20
  let f := E.var 9
  let t := E.var 12
  let atD := fun i u v => Table.row i d u v
  let T := atD 0
  let A := atD 1
  let hit := fun (R : E → E → P) u v =>
    P.imp (.lt (Table.plus (Table.plus d u) v) (.var 14)) (R u v)
  let j := fun (u v : E) => Coding.pair u v
  let bnd := j (.lit 0)
  let fr := j (.lit 1)
  let app := fun u => j (.lit 2) (j u (.lit 0))
  let rel := fun u v => j (.lit 2) (j u (j v (.lit 0)))
  let eq := fun u v => j (.lit 3) (j u v)
  .all 15 <| .all 16 <| .all 17 <| .all 18 <| .all 19 <| .all 20 <|
  .both (.imp (.lt a d) (hit T (bnd a) (bnd a))) <|
  .both (.imp (.neg (.eq t (.lit 0))) (hit T (bnd d) t)) <|
  .both (.imp (.lt a f) (hit T (fr a) (fr a))) <|
  .both (.imp (T a x) (hit T (app a) (app x))) <|
  .both (hit A (bnd (.lit 0)) (bnd (.lit 0))) <|
  .both (hit A (fr (.lit 0)) (fr (.lit 0))) <|
  .both (.imp (T a x) (.imp (T b y) (hit A (rel a b) (rel x y)))) <|
  .both (.imp (T a x) (.imp (T b y) (hit A (eq a b) (eq x y)))) <|
  .both (.imp (A a x) (hit A (j (.lit 4) a) (j (.lit 4) x))) <|
  .both (.imp (.lt (.lit 4) k) (.imp (.lt k (.lit 9))
    (.imp (A a x) (.imp (A b y) (hit A (j k (j a b)) (j k (j x y))))))) <|
  .imp (.lt (.lit 8) k) (.imp (.lt k (.lit 11))
    (.imp (Table.row 1 (Table.plus d (.lit 1)) a x) (hit A (j k a) (j k x))))

set_option maxHeartbeats 1000000 in
private theorem close_iff (ρ : Nat → Nat) :
    closeCheck.limited L ρ ↔ Closed L (ρ 14) (ρ 9) (ρ 12)
      (seen L (ρ 2) (ρ 3) (ρ 4) 0) (seen L (ρ 2) (ρ 3) (ρ 4) 1) := by
  simp (config := {decide := true}) only [closeCheck,P.limited,Table.row,Table.plus,Table.times,
    Table.one,Table.pair_eval,E.eval,Op.eval,extend,if_true,if_false]
  rfl

/-- 9 = context length, 12 = substitution, 13 and 21 = input and output.
The finite table uses private registers, without changing an outer path. -/
def missing (k : Nat) : P :=
  .ex 14 <| .ex 2 <| .ex 3 <| .ex 4 <|
  .both (.lt (Table.plus (Table.plus (.lit 0) (.var 13)) (.var 21)) (.var 14)) <|
  .both closeCheck (.neg (Table.row k (.lit 0) (.var 13) (.var 21)))

def Absent (L f t k x y : Nat) : Prop :=
  ∃ M, M < L ∧ ∃ l, l < L ∧ ∃ c, c < L ∧ ∃ m, m < L ∧ 0+x+y < M ∧
    Closed L M f t (seen L l c m 0) (seen L l c m 1) ∧ ¬ seen L l c m k 0 x y

theorem missing_iff (ρ : Nat → Nat) (k : Nat) :
    (missing k).limited L ρ ↔ Absent L (ρ 9) (ρ 12) k (ρ 13) (ρ 21) := by
  let S := fun M l c m => Table.context (extend ρ 14 M) l c m
  change (∃ M, M < L ∧ ∃ l, l < L ∧ ∃ c, c < L ∧ ∃ m, m < L ∧ 0+ρ 13+ρ 21 < M ∧
    closeCheck.limited L (S M l c m) ∧ ¬ seen L l c m k 0 (ρ 13) (ρ 21)) ↔ _
  simp only [close_iff]
  rfl

theorem absent_term (s : Terms f t 0 x y) : ¬ Absent L f t 0 x y := by
  rintro ⟨_,hl,_,_,_,_,_,_,size,closed,miss⟩
  exact miss (closed.terms hl s size)

theorem absent_form (s : Forms f t 0 x y) : ¬ Absent L f t 1 x y := by
  rintro ⟨_,hl,_,_,_,_,_,_,size,closed,miss⟩
  exact miss (closed.forms hl s size)

end Q5Bounds.Q5.Lower.MatrixEval.RejectPath.Inst
end
-- END Q5Bounds.Q5.Lower.SubstClosure

-- BEGIN Q5Bounds.Q5.Lower.MatrixEvalFinite
section



/-! A common finite bound suffices for all the row checks.
An occupied row is below the table length, and each component of
its address is at most the address. Checking the residue also needs
the dividend. The modulus and intermediate products may be larger. -/
namespace Q5Bounds.Q5.Lower.MatrixEval.Table
open Coding

def body : P :=
  .both testTerms (.both testFormulas (f (.var 1) (pair (.var 0) z) one))

private theorem limited_row (L : Nat) (ρ : Nat → Nat) (k : Nat) (p s w : E) :
    (row k p s w).limited L ρ ↔
    pair k (pair (p.eval ρ) (pair (s.eval ρ) (w.eval ρ))) < ρ 2 ∧
      ∃ q, q < L ∧ ρ 3 = q * (ρ 4 * (pair k (pair (p.eval (extend ρ 11 q))
        (pair (s.eval (extend ρ 11 q)) (w.eval (extend ρ 11 q)))) + 1) + 1) + 1 := by rfl

variable {L l d : Nat}

private theorem quotient (hd : d < L) (b : Nat) :
    (∃ q, q < L ∧ d = q * (b + 1) + 1) ↔ ∃ q, d = q * (b + 1) + 1 := by
  constructor
  · rintro ⟨q,_,e⟩; exact ⟨q,e⟩
  · rintro ⟨q,e⟩
    have h : q ≤ q * (b + 1) := Nat.le_mul_of_pos_right q (Nat.succ_pos b)
    exact ⟨q,by omega,e⟩

private theorem all2 {R P Q : Nat → Nat → Prop}
    (cover : ∀ a b, R a b → a < L ∧ b < L)
    (eq : ∀ a b, P a b ↔ Q a b) :
    (∀ a < L, ∀ b < L, R a b → P a b) ↔ ∀ a b, R a b → Q a b := by
  constructor
  · intro h a b r
    obtain ⟨i,j⟩ := cover a b r
    exact (eq a b).mp (h a i b j r)
  · exact fun h a _ b _ r => (eq a b).mpr (h a b r)

private theorem all3 {R P Q : Nat → Nat → Nat → Prop}
    (cover : ∀ x a b, R x a b → x < L ∧ a < L ∧ b < L)
    (eq : ∀ x a b, P x a b ↔ Q x a b) :
    (∀ x < L, ∀ a < L, ∀ b < L, R x a b → P x a b) ↔ ∀ x a b, R x a b → Q x a b := by
  constructor
  · intro h x a b r
    obtain ⟨i,j,k⟩ := cover x a b r
    exact (eq x a b).mp (h x i a j b k r)
  · exact fun h x _ a _ b _ r => (eq x a b).mpr (h x a b r)

private theorem all4 {R P Q : Nat → Nat → Nat → Nat → Prop}
    (cover : ∀ x y a b, R x y a b → x < L ∧ y < L ∧ a < L ∧ b < L)
    (eq : ∀ x y a b, P x y a b ↔ Q x y a b) :
    (∀ x < L, ∀ y < L, ∀ a < L, ∀ b < L, R x y a b → P x y a b) ↔
      ∀ x y a b, R x y a b → Q x y a b := by
  constructor
  · intro h x y a b r
    obtain ⟨i,j,k,n⟩ := cover x y a b r
    exact (eq x y a b).mp (h x i y j a k b n r)
  · exact fun h x _ y _ a _ b _ r => (eq x y a b).mpr (h x y a b r)

private theorem some1 {R P Q : Nat → Prop}
    (cover : ∀ w, R w → w < L)
    (eq : ∀ w < L, P w ↔ Q w) :
    (∃ w, w < L ∧ R w ∧ P w) ↔ ∃ w, R w ∧ Q w := by
  constructor
  · rintro ⟨w,l,r,h⟩; exact ⟨w,r,(eq w l).mp h⟩
  · rintro ⟨w,r,h⟩; exact ⟨w,cover w r,r,(eq w (cover w r)).mpr h⟩

private theorem some2 {R P : Nat → Nat → Prop}
    (cover : ∀ u v, R u v → P u v → u < L ∧ v < L) :
    (∃ u, u < L ∧ ∃ v, v < L ∧ R u v ∧ P u v) ↔ ∃ u v, R u v ∧ P u v := by
  constructor
  · rintro ⟨u,_,v,_,r,h⟩; exact ⟨u,v,r,h⟩
  · rintro ⟨u,v,r,h⟩
    obtain ⟨i,j⟩ := cover u v r h
    exact ⟨u,i,v,j,r,h⟩

private theorem some_child {w : Nat} (hw : w < L) (C : Nat → Prop) :
    (∃ i, i < L ∧ i < w ∧ C i) ↔ ∃ i, i < w ∧ C i := by
  constructor
  · rintro ⟨i,_,l,h⟩; exact ⟨i,l,h⟩
  · rintro ⟨i,l,h⟩; exact ⟨i,l.trans hw,l,h⟩

private theorem all_children {w : Nat} (hw : w < L) (C : Nat → Prop) :
    (∀ i < L, i < w → C i) ↔ ∀ i, i < w → C i :=
  ⟨fun h i l => h i (l.trans hw) l,fun h i _ l => h i l⟩

private theorem below_left {x a b : Nat} (h : x ≤ a) : x ≤ pair a b :=
  h.trans (Nat.left_le_pair _ _)
private theorem below_right {x a b : Nat} (h : x ≤ b) : x ≤ pair a b :=
  h.trans (Nat.right_le_pair _ _)

local syntax "component" : tactic
macro_rules
  | `(tactic| component) => `(tactic|
    first
    | exact le_rfl
    | exact Nat.le_succ _
    | (apply below_left; component)
    | (apply below_right; component))

set_option maxHeartbeats 1800000 in
theorem limited_iff (ρ : Nat → Nat) (l d m L : Nat) (hl : l < L) (hd : d < L) :
    body.limited L (context ρ l d m) ↔ body.eval (context ρ l d m) := by
  simp (config := { decide := true }) only [body,testTerms,testFormulas,t,f,tm,atom,connective,
    allChildren,someChild,binder,context,unary,two,under,out,both,x,y,a,b,u,v,yes,z,
    row_eval,limited_row,plus,times,one,op,binary,exCode,allCode,ltCode,bvar,succ,zero,app,equal,quant,
    P.eval,P.limited,E.eval,Op.eval,pair_eval,num_eval,extend,if_true,if_false,quotient hd]
  repeat' first | rfl | apply and_congr
  all_goals first | apply all4 | apply all3 | apply all2
  all_goals
    intros
    first
    | rfl
    | (apply some2; intro _ _ r h; exact ⟨Nat.lt_of_le_of_lt
        (below_right (below_right (below_right le_rfl))) (r.1.trans hl),
        Nat.lt_of_le_of_lt (below_right (below_right (below_right le_rfl))) (h.1.1.trans hl)⟩)
    | (apply some1
       · intro _ r
         exact Nat.lt_of_le_of_lt (below_right (below_right (below_right le_rfl))) (r.1.trans hl)
       · intro w small
         first | rfl | simp only [some_child small,all_children small])
    | (rename_i r
       have lo := Nat.lt_trans r.1 hl
       repeat' apply And.intro
       all_goals apply Nat.lt_of_le_of_lt _ lo; component)

theorem finite_spec {ρ : Nat → Nat} :
    accept.eval ρ ↔ ∃ l d m L, l < L ∧ d < L ∧ body.limited L (context ρ l d m) := by
  constructor
  · rintro ⟨l,d,m,h⟩
    have lt : l < l + d + 1 := by omega
    have dt : d < l + d + 1 := by omega
    exact ⟨l,d,m,_,lt,dt,(limited_iff ρ l d m _ lt dt).mpr h⟩
  · rintro ⟨l,d,m,L,lt,dt,h⟩
    exact ⟨l,d,m,(limited_iff ρ l d m L lt dt).mp h⟩

end Q5Bounds.Q5.Lower.MatrixEval.Table
end
-- END Q5Bounds.Q5.Lower.MatrixEvalFinite

-- BEGIN Q5Bounds.Q5.Lower.UniformReply
section



/-! # Truth of the single verifier at actual proof inputs

The finite evaluation table has its own search bound. Its size and
the code of its accepting run never enter the output of the clock. -/
namespace Q5Bounds.Q5.Lower.MatrixEval
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open NumericalEndpoint (translate)
open WholenessProof (lang)

def saved (ρ : Nat → Nat) (w y x : Nat) :=
  extend (extend (extend ρ 3 w) 2 y) 1 x

theorem check_iff (ρ : Nat → Nat) :
    (∃ L, check.limited L ρ) ↔ check.eval ρ := by
  change (∃ L, ∃ w, w < L ∧ w = ρ 1 ∧ ∃ y, y < L ∧ ∃ x, x < L ∧
    CodePair.join x y = w ∧ ∃ l, l < L ∧ ∃ d, d < L ∧ ∃ m, m < L ∧
      Table.body.limited L (Table.context (saved ρ w y x) l d m)) ↔
    ∃ w, w = ρ 1 ∧ ∃ y x, CodePair.join x y = w ∧ ∃ l d m,
      Table.body.eval (Table.context (saved ρ w y x) l d m)
  constructor
  · rintro ⟨L,w,_,hw,y,_,x,_,hx,l,hl,d,hd,m,_,ok⟩
    exact ⟨w,hw,y,x,hx,l,d,m,(Table.limited_iff _ _ _ _ _ hl hd).mp ok⟩
  · rintro ⟨w,hw,y,x,hx,l,d,m,ok⟩
    let L := w+y+x+l+d+m+1
    have hl : l < L := by unfold L; omega
    have hd : d < L := by unfold L; omega
    refine ⟨L,w,?_,hw,y,?_,x,?_,hx,l,hl,d,hd,m,?_,(Table.limited_iff _ _ _ _ _ hl hd).mpr ok⟩
    all_goals unfold L; omega

variable {T : Theory lang} {bad : P}

theorem verifier_spec (safe : Rejector T bad) {p : Matrix} (hp : RawEndpoint.Bounded p)
    (D : Request T p) (n : Nat) :
    GuardedInput.holds (translate (verifier bad)) n (ProofCode.input D) ↔ witnessed p n := by
  rw [run]
  constructor
  · rintro ⟨L,no | table⟩
    · exact (safe hp D n L no).elim
    · exact check_sound hp (ProofCode.tree D) rfl ((check_iff _).mp ⟨L,table⟩)
  · intro yes
    obtain ⟨L,table⟩ := (check_iff (data n (ProofCode.input D))).mpr
      (check_complete hp (ProofCode.tree D) rfl yes)
    exact ⟨L,.inr table⟩

theorem answers (safe : Rejector T bad) : Fixed.Answers T (verifier bad) :=
  fun hp D n => (verifier_spec safe hp D n).mp

end Q5Bounds.Q5.Lower.MatrixEval
end
-- END Q5Bounds.Q5.Lower.UniformReply
