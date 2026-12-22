import Hub.MatrixEvalTable
import Two.Theory

-- BEGIN Q5Bounds.Q5.Lower.RejectPath
section


/-!
# Certifying a failed check at any node of a coded proof

Register 1 holds the input. Registers 2–4 encode a finite set of marked
subtrees, and 5–8 hold a marked node, its head, rule tag and payload.
Each marked node must either fail a local test or point to a marked
premise of that rule. A genuine proof has no marked nodes reachable
from the root, by induction on that very proof. All tests run with the
same search bound, which may be arbitrarily small.
-/
namespace Q5Bounds.Q5.Lower.MatrixEval.RejectPath
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open WholenessProof (lang)
open Coding (pair)
open CodePair (join)
open ProofCode (tree)
variable {T : Theory lang} {F : SortContext lang} {a : OpenFormula lang F}

def flag (i : Nat) : P := Table.row 0 (.var i) (.lit 0) (.lit 0)

private def tag (n : Nat) : P := .eq (.var 7) (.lit n)

/-- Generalisation and strengthening have one direct child. MP may
choose either premise. A substitution may use only its proof operand. -/
def child : P :=
  .either (.both (.either (tag 29) (tag 30)) (flag 8))
    (.ex 9 (.ex 10 (.both (.eq (.var 8) (pair (E.var 9) (.var 10)))
      (.either (.both (tag 28) (.either (flag 9) (flag 10))) (.both (tag 31) (flag 10))))))

def step (bad : P) : P :=
  .ex 6 (.ex 7 (.ex 8 (.both
    (.eq (.var 5) (pair (E.var 6) (pair (E.var 7) (.var 8))))
    (.either bad child))))

def report (bad : P) : P :=
  .ex 2 (.ex 3 (.ex 4 (.both
    (.all 5 (.imp (flag 5) (step bad)))
    (.ex 5 (.ex 6 (.both (.eq (.var 1) (pair (E.var 6) (.var 5))) (flag 5)))))))

/-- The local test gets the actual fields, after successful decoding.
It needs no assumption on the other registers or the search limit. -/
def Safe (T : Theory lang) (bad : P) : Prop :=
  ∀ {F : SortContext lang} {a : OpenFormula lang F} (D : HilbertDerivation T F a)
    (L : Nat) (ρ : Nat → Nat), ρ 5 = tree D → ρ 5 = join (ρ 6) (join (ρ 7) (ρ 8)) →
    ¬ bad.limited L ρ

def Child (marked : Nat → Prop) (k v : Nat) : Prop :=
  ((k = 29 ∨ k = 30) ∧ marked v) ∨ ∃ x y, v = join x y ∧
    ((k = 28 ∧ (marked x ∨ marked y)) ∨ (k = 31 ∧ marked y))

private theorem leaves (marked : Nat → Prop) {k v : Nat} (h : k ≤ 27) :
    ¬ Child marked k v := by
  intro c
  rcases c with ⟨hk,_⟩ | ⟨_,_,_,⟨hk,_⟩ | ⟨hk,_⟩⟩ <;> omega

/-- Marking the root forces a marked premise at every further node. -/
theorem unmarked (marked : Nat → Prop)
    (follow : ∀ {G : SortContext lang} {b : OpenFormula lang G} (E : HilbertDerivation T G b),
      marked (tree E) → ∃ h k v, tree E = join h (join k v) ∧ Child marked k v)
    (D : HilbertDerivation T F a) : ¬ marked (tree D) := by
  induction D with
  | logical_axiom ax =>
    intro m
    obtain ⟨h,k,v,e,c⟩ := follow _ m
    rw [tree,CodePair.join_eq,CodePair.join_eq] at e
    have small : ProofCode.tag ax ≤ 27 := by cases ax <;> simp [ProofCode.tag]
    exact leaves marked (by omega) c
  | theory_axiom ax =>
    intro m
    obtain ⟨h,k,v,e,c⟩ := follow _ m
    rw [tree,CodePair.join_eq,CodePair.join_eq] at e
    exact leaves marked (by omega) c
  | modus_ponens a b i j =>
    intro m
    obtain ⟨h,k,v,e,c⟩ := follow _ m
    rw [tree,CodePair.join_eq,CodePair.join_eq] at e
    rcases c with ⟨hk,_⟩ | ⟨x,y,eq,c⟩
    · omega
    obtain ⟨rfl,rfl⟩ := CodePair.join_eq.mp (e.2.2.trans eq)
    rcases c with ⟨_,l|r⟩ | ⟨hk,_⟩
    · exact i l
    · exact j r
    · omega
  | forall_generalization _ ih | free_strengthening _ ih =>
    intro m
    obtain ⟨h,k,v,e,c⟩ := follow _ m
    rw [tree,CodePair.join_eq,CodePair.join_eq] at e
    rcases c with ⟨_,l⟩ | ⟨_,_,_,⟨hk,_⟩ | ⟨hk,_⟩⟩
    · exact ih (e.2.2.symm ▸ l)
    all_goals omega
  | free_substitution σ a ih =>
    intro m
    obtain ⟨h,k,v,e,c⟩ := follow _ m
    rw [tree,CodePair.join_eq,CodePair.join_eq] at e
    rcases c with ⟨hk,_⟩ | ⟨x,y,eq,c⟩
    · omega
    obtain ⟨rfl,rfl⟩ := CodePair.join_eq.mp (e.2.2.trans eq)
    rcases c with ⟨hk,_⟩ | ⟨_,r⟩
    · omega
    · exact ih r

private def Seen (L l d m i : Nat) : Prop :=
  let r := join 0 (join i (join 0 0))
  r < l ∧ ∃ q, q < L ∧ d = q * (m * (r+1) + 1) + 1

private def atNode (ρ : Nat → Nat) (h k v : Nat) :=
  extend (extend (extend ρ 6 h) 7 k) 8 v

private theorem followStep {bad : P} (safe : Safe T bad)
    (D : HilbertDerivation T F a) (L : Nat) (ρ : Nat → Nat)
    (node : ρ 5 = tree D) (ok : (step bad).limited L ρ) :
    ∃ h k v, tree D = join h (join k v) ∧
      Child (fun i => i < L ∧ Seen L (ρ 2) (ρ 3) (ρ 4) i) k v := by
  change ∃ h, h < L ∧ ∃ k, k < L ∧ ∃ v, v < L ∧
    ρ 5 = join h (join k v) ∧
    (bad.limited L (atNode ρ h k v) ∨ child.limited L (atNode ρ h k v)) at ok
  obtain ⟨h,_,k,_,v,hv,eq,failure | next⟩ := ok
  · exact (safe D L (atNode ρ h k v) node eq failure).elim
  refine ⟨h,k,v,node.symm.trans eq,?_⟩
  let seen := Seen L (ρ 2) (ρ 3) (ρ 4)
  change ((k = 29 ∨ k = 30) ∧ seen v) ∨
    ∃ x, x < L ∧ ∃ y, y < L ∧ v = join x y ∧
      ((k = 28 ∧ (seen x ∨ seen y)) ∨ (k = 31 ∧ seen y)) at next
  rcases next with ⟨t,s⟩ | ⟨x,hx,y,hy,e,c⟩
  · exact .inl ⟨t,hv,s⟩
  refine .inr ⟨x,y,e,?_⟩
  rcases c with ⟨t,s | s⟩ | ⟨t,s⟩
  · exact .inl ⟨t,.inl ⟨hx,s⟩⟩
  · exact .inl ⟨t,.inr ⟨hy,s⟩⟩
  · exact .inr ⟨t,hy,s⟩

/-- A limited run must certify a failure all the way down. In particular,
a small search bound cannot itself justify rejection of a genuine proof. -/
theorem rejector {bad : P} (safe : Safe T bad) : Rejector T (report bad) := by
  intro p _ D n L run
  let ρ := data n (ProofCode.input D)
  change ∃ l, l < L ∧ ∃ d, d < L ∧ ∃ m, m < L ∧
    (∀ i, i < L → Seen L l d m i →
      (step bad).limited L (extend (Table.context ρ l d m) 5 i)) ∧
    ∃ t, t < L ∧ ∃ b, b < L ∧ ProofCode.input D = join b t ∧ Seen L l d m t at run
  obtain ⟨l,_,d,_,m,_,steps,t,ht,b,_,eq,root⟩ := run
  have same : tree D = t := (CodePair.join_eq.mp eq).2
  subst t
  apply unmarked (fun i => i < L ∧ Seen L l d m i) _ D ⟨ht,root⟩
  intro G q E mark
  exact followStep safe E L (extend (Table.context ρ l d m) 5 (tree E))
    rfl (steps _ mark.1 mark.2)

/-- Reject any subtree whose rule tag falls outside the proof grammar. -/
def badTag : P := .lt (.lit 31) (.var 7)

theorem badTag_safe : Safe T badTag := by
  intro G b D L ρ node fields bad
  change 31 < ρ 7 at bad
  have e := node.symm.trans fields
  cases D <;> rw [tree, CodePair.join_eq, CodePair.join_eq] at e
  case logical_axiom ax =>
    have small : ProofCode.tag ax ≤ 27 := by cases ax <;> simp [ProofCode.tag]
    omega
  all_goals omega

theorem tag_rejector : Rejector T (report badTag) := rejector badTag_safe

end Q5Bounds.Q5.Lower.MatrixEval.RejectPath
end
-- END Q5Bounds.Q5.Lower.RejectPath

-- BEGIN Q5Bounds.Q5.Lower.RejectRule
section


/-!
# Local certificates of malformed inference steps

Register 6 is the current line's header, 7 its tag and 8 its payload.
Each test exhibits the decomposition before comparing the fields. Thus a
search bound too small to see a field can never be a reason to reject.
-/

namespace Q5Bounds.Q5.Lower.MatrixEval.RejectPath
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open WholenessProof (lang)
open Coding (pair)
open CodePair (join join_eq)
open ProofCode (tree)
open LineCode (formula)
variable {T : Theory lang} {F : SortContext lang} {a : OpenFormula lang F}

theorem Safe.either {p q : P} (l : Safe T p) (r : Safe T q) : Safe T (.either p q) := by
  intro G b D L ρ node fields bad
  exact Or.elim bad (l D L ρ node fields) (r D L ρ node fields)

private theorem header (D : HilbertDerivation T F a) :
    ∃ tail, tree D = join (join F.length (formula a)) tail := by
  rw [tree.eq_def]
  exact ⟨_,rfl⟩

private theorem logicalTag (ax : HilbertBaseAxiom lang a) :
    ProofCode.tag ax ≤ 26 := by cases ax <;> simp [ProofCode.tag]

private theorem smaller {x y L : Nat} (h : join x y < L) : x < L ∧ y < L :=
  ⟨lt_of_le_of_lt (Nat.left_le_pair ..) h,lt_of_le_of_lt (Nat.right_le_pair ..) h⟩

private def line (n p tail : E) : E := pair (pair n p) tail
private def tagIs (k : Nat) : P := .eq (.var 7) (.lit k)

/-- The right child must have the header (i, A → B), where the parent
header is (i, B) and the left child concludes A in the same context. -/
def badMP : P :=
  .both (tagIs 28) <|
    .ex 9 (.ex 10 (.ex 11 (.ex 12 (.ex 13 (.ex 14 (.ex 15 <|
      .both (.eq (.var 6) (pair (E.var 9) (.var 10))) <|
      .both (.eq (.var 8) (pair (line (.var 11) (.var 12) (.var 13))
        (pair (E.var 14) (.var 15)))) <|
      .neg (.both (.eq (.var 11) (.var 9)) (.eq (.var 14)
        (pair (E.var 9) (pair (E.lit 7) (pair (E.var 12) (.var 10))))))))))))

def MismatchMP (h k v : Nat) : Prop :=
  k = 28 ∧ ∃ i b j a l g r, h = join i b ∧ v = join (join (join j a) l) (join g r) ∧
    ¬ (j = i ∧ g = join i (join 7 (join a b)))

private theorem mp_fields (L : Nat) (ρ : Nat → Nat) :
    badMP.limited L ρ ↔ ρ 7 = 28 ∧
      ∃ i, i < L ∧ ∃ b, b < L ∧ ∃ j, j < L ∧ ∃ a, a < L ∧
      ∃ l, l < L ∧ ∃ g, g < L ∧ ∃ r, r < L ∧
      ρ 6 = join i b ∧ ρ 8 = join (join (join j a) l) (join g r) ∧
      ¬ (j = i ∧ g = join i (join 7 (join a b))) := by rfl

theorem mp_sound {L : Nat} {ρ : Nat → Nat} (hit : badMP.limited L ρ) :
    MismatchMP (ρ 6) (ρ 7) (ρ 8) := by
  obtain ⟨k,i,_,b,_,j,_,a,_,l,_,g,_,r,_,facts⟩ := (mp_fields L ρ).mp hit
  exact ⟨k,i,b,j,a,l,g,r,facts⟩

/-- The local test detects every such mismatch at the very bound
that was already used to read the current header and payload. -/
theorem mp_iff {L : Nat} {ρ : Nat → Nat} (h : ρ 6 < L) (v : ρ 8 < L) :
    badMP.limited L ρ ↔ MismatchMP (ρ 6) (ρ 7) (ρ 8) := by
  refine ⟨mp_sound,?_⟩
  rintro ⟨k,i,b,j,a,l,g,r,eh,ev,bad⟩
  rw [eh] at h
  rw [ev] at v
  obtain ⟨hi,hb⟩ := smaller h
  obtain ⟨hl,hr⟩ := smaller v
  obtain ⟨hja,hll⟩ := smaller hl
  obtain ⟨hj,ha⟩ := smaller hja
  obtain ⟨hg,hrr⟩ := smaller hr
  exact (mp_fields L ρ).mpr ⟨k,i,hi,b,hb,j,hj,a,ha,l,hll,g,hg,r,hrr,eh,ev,bad⟩

theorem badMP_safe : Safe T badMP := by
  intro G b D L ρ node fields hit
  obtain ⟨k,i,c,j,p,l,g,r,h,v,bad⟩ := mp_sound hit
  have e := node.symm.trans fields
  rw [h,k,v] at e
  cases D <;> rw [tree] at e <;> simp only [join_eq] at e
  case logical_axiom ax =>
    have t := logicalTag ax
    omega
  case modus_ponens left right =>
    obtain ⟨s,hs⟩ := header left
    obtain ⟨t,ht⟩ := header right
    simp only [hs,ht,formula,join_eq] at e
    exact bad ⟨e.2.2.1.1.1.symm.trans e.1.1,by rw [← e.2.2.2.1,← e.1.1,← e.2.2.1.1.2,← e.1.2]⟩
  all_goals omega

/- All three unary rules preserve the outermost constructor of the
premise formula. For generalisation, look under the new quantifier. -/

private theorem sameTag {B G C H : SortContext lang} (p : Formula lang B G)
    (σ : Substitution lang B G C H) {i j x y : Nat}
    (old : formula p = join i x) (new : formula (p.substitute σ) = join j y) :
    i = j := by
  cases σ with
  | id => exact (join_eq.mp (old.symm.trans new)).1
  | map b f =>
    cases p <;>
      simp only [Formula.substitute, Formula.substituteMapped, formula, join_eq] at old new <;>
      exact old.1.symm.trans new.1

private theorem genTag {s : lang.SortSymbol} (p : OpenFormula lang (s :: F))
    {a b c d u : Nat} (old : formula p = join a b)
    (new : formula (p.forallFreeTop s) = join c (join d u)) :
    c = 9 ∧ d = a := by
  rw [Formula.forallFreeTop, formula, join_eq] at new
  exact ⟨new.1.symm,(sameTag p Substitution.abstractFreeTop old new.2).symm⟩

private theorem weakeningTag (s : lang.SortSymbol) (p : OpenFormula lang F)
    {a b c u : Nat} (old : formula (p.weakenFree s) = join a b)
    (new : formula p = join c u) : c = a := by
  let σ : VariableSubstitution lang F [] (s :: F) := VariableSubstitution.of_renaming (σ := lang) (bound := [])
    (VariableRenaming.weaken (Γ := F) s)
  apply sameTag p (Substitution.free_map σ) new
  exact (congrArg formula (Formula.substituteMapped_of_renaming
    (VariableRenaming.weaken s) p)).trans old

private theorem substHeader {G : SortContext lang}
    (σ : VariableSubstitution lang F [] G) {i x : Nat}
    (code : LineCode.subst σ = join i x) :
    (F.length = 0 → join i x = 0) ∧ (0 < F.length → i = 1) := by
  cases F with
  | nil => exact ⟨fun _ => code.symm,fun h => (Nat.lt_irrefl 0 h).elim⟩
  | cons s F =>
    rw [LineCode.subst, join_eq] at code
    exact ⟨fun h => by simp at h,fun _ => code.1.symm⟩

/-- Parent header (i, (p, (u, d))) and child header (j, (a, l)).
For a binder, check the extra slot and the outer constructor. For a
substitution, check the constructor and the empty or cons list header. -/
def badUnary : P :=
  let i := E.var 9
  let p := E.var 10
  let u := E.var 11
  let d := E.var 12
  let j := E.var 13
  let a := E.var 14
  let premise := line j (pair a (E.var 15)) (.var 16)
  let binder := P.both (.eq (.var 8) premise)
    (.both (.either (tagIs 29) (tagIs 30))
      (.neg (.both (.eq j (.bin .add i (.lit 1)))
        (.both (.imp (tagIs 29) (.both (.eq p (.lit 9)) (.eq u a)))
          (.imp (tagIs 30) (.eq p a))))))
  let subst := pair (E.var 17) (E.var 18)
  let substitution := P.both (tagIs 31)
    (.ex 17 (.ex 18 (.both (.eq (.var 8) (pair subst premise))
      (.neg (.both (.eq p a)
        (.both (.imp (.eq j (.lit 0)) (.eq subst (.lit 0)))
          (.imp (.lt (.lit 0) j) (.eq (.var 17) (.lit 1)))))))))
  .ex 9 (.ex 10 (.ex 11 (.ex 12 (.ex 13 (.ex 14 (.ex 15 (.ex 16
    (.both (.eq (.var 6) (pair i (pair p (pair u d)))) (.either binder substitution)))))))))

private theorem unary_fields (L : Nat) (ρ : Nat → Nat) :
    badUnary.limited L ρ →
      ∃ i p u d j a l t, ρ 6 = join i (join p (join u d)) ∧
        ((ρ 8 = join (join j (join a l)) t ∧ (ρ 7 = 29 ∨ ρ 7 = 30) ∧
          ¬(j = i+1 ∧ (ρ 7 = 29 → p = 9 ∧ u = a) ∧ (ρ 7 = 30 → p = a))) ∨
        (ρ 7 = 31 ∧ ∃ x y, ρ 8 = join (join x y) (join (join j (join a l)) t) ∧
          ¬(p = a ∧ (j = 0 → join x y = 0) ∧ (0 < j → x = 1)))) := by
  intro hit
  change ∃ i, i < L ∧ ∃ p, p < L ∧ ∃ u, u < L ∧ ∃ d, d < L ∧ ∃ j, j < L ∧
    ∃ a, a < L ∧ ∃ l, l < L ∧ ∃ t, t < L ∧ ρ 6 = join i (join p (join u d)) ∧
    ((ρ 8 = join (join j (join a l)) t ∧ (ρ 7 = 29 ∨ ρ 7 = 30) ∧
      ¬(j = i+1 ∧ (ρ 7 = 29 → p = 9 ∧ u = a) ∧ (ρ 7 = 30 → p = a))) ∨
    (ρ 7 = 31 ∧ ∃ x, x < L ∧ ∃ y, y < L ∧ ρ 8 = join (join x y) (join (join j (join a l)) t) ∧
      ¬(p = a ∧ (j = 0 → join x y = 0) ∧ (0 < j → x = 1)))) at hit
  obtain ⟨i,_,p,_,u,_,d,_,j,_,a,_,l,_,t,_,h,fail⟩ := hit
  refine ⟨i,p,u,d,j,a,l,t,h,?_⟩
  rcases fail with b | ⟨k,x,_,y,_,v⟩
  · exact .inl b
  · exact .inr ⟨k,x,y,v⟩

theorem badUnary_safe : Safe T badUnary := by
  intro G b D L ρ node fields hit
  obtain ⟨i,p,u,d,j,c,l,t,h,fail⟩ := unary_fields L ρ hit
  have large : 29 ≤ ρ 7 := by
    rcases fail with ⟨_,k,_⟩ | ⟨k,_⟩ <;> omega
  have e := node.symm.trans fields
  rw [h] at e
  cases D <;> rw [tree] at e <;> simp only [join_eq] at e
  case logical_axiom ax =>
    have small := logicalTag ax
    omega
  case forall_generalization body =>
    rcases fail with ⟨v,_,bad⟩ | ⟨k,_⟩
    · obtain ⟨_,lineEq⟩ := header body
      have f := e.2.2.trans v
      rw [lineEq,join_eq,join_eq] at f
      exact bad ⟨by rw [← f.1.1,← e.1.1]; rfl,fun _ => genTag _ f.1.2 e.1.2,fun k => by omega⟩
    · omega
  case free_strengthening body =>
    rcases fail with ⟨v,_,bad⟩ | ⟨k,_⟩
    · obtain ⟨_,lineEq⟩ := header body
      have f := e.2.2.trans v
      rw [lineEq,join_eq,join_eq] at f
      exact bad ⟨by rw [← f.1.1,← e.1.1]; rfl,fun k => by omega,fun _ => weakeningTag _ _ f.1.2 e.1.2⟩
    · omega
  case free_substitution body σ =>
    rcases fail with ⟨_,k,_⟩ | ⟨_,x,y,v,bad⟩
    · omega
    · obtain ⟨_,lineEq⟩ := header body
      have f := e.2.2.trans v
      rw [lineEq,join_eq,join_eq,join_eq] at f
      apply bad
      rw [← f.2.1.1]
      exact ⟨(sameTag _ (Substitution.free_map σ) f.2.1.2 e.1.2).symm,substHeader σ f.1⟩
  all_goals omega

/-- Local checks for rule tags, the complete MP relation on headers,
and the context and outer constructors of the unary inferences. -/
def badRule : P := .either badTag (.either badMP badUnary)

theorem badRule_safe : Safe T badRule :=
  badTag_safe.either (badMP_safe.either badUnary_safe)

theorem rule_rejector : Rejector T (report badRule) := rejector badRule_safe

end Q5Bounds.Q5.Lower.MatrixEval.RejectPath
end
-- END Q5Bounds.Q5.Lower.RejectRule

-- BEGIN Q5Bounds.Q5.Lower.RejectPatterns
section


/-!
# Matching repeated slots in arithmetic proof codes

A pattern contains pairs, constants and up to four slots. Each occurrence
of a slot reads the same value. A bounded search can decide the match
once its bound exceeds the code being matched. Every slot that occurs is
a component of that code, and unused slots can be filled with small values.
-/
namespace Q5Bounds.Q5.Lower.MatrixEval.RejectPath

open CodePair (join)
open Coding (pair)

inductive Pattern where
  | x | y | z | w
  | lit (n : Nat)
  | node (a b : Pattern)

namespace Pattern

def read {α : Type} [Coding α] (a b c d : α) : Pattern → α
  | .x => a
  | .y => b
  | .z => c
  | .w => d
  | .lit n => Coding.num n
  | .node p q => pair (read a b c d p) (read a b c d q)

def Matches (p : Pattern) (f : Nat) : Prop := ∃ a b c d, f = p.read a b c d

theorem clip (p : Pattern) (a b c d n : Nat) (h : p.read a b c d ≤ n) :
    p.read (min a n) (min b n) (min c n) (min d n) = p.read a b c d := by
  induction p with
  | x | y | z | w => exact min_eq_left h
  | lit _ => rfl
  | node p q left right =>
    change join (p.read a b c d) (q.read a b c d) ≤ n at h
    rw [read, read, left ((Nat.left_le_pair ..).trans h), right ((Nat.right_le_pair ..).trans h)]

private theorem eval_read (p : Pattern) (a b c d : E) (ρ : Nat → Nat) :
    (p.read a b c d).eval ρ = p.read (a.eval ρ) (b.eval ρ) (c.eval ρ) (d.eval ρ) := by
  induction p with
  | x | y | z | w | lit _ => rfl
  | node p q left right =>
    change join ((p.read a b c d).eval ρ) ((q.read a b c d).eval ρ) = _
    rw [left, right]
    rfl

/-- Register 10 contains the conclusion code. Registers 11–14 are private. -/
def accept (p : Pattern) : P :=
  .ex 11 (.ex 12 (.ex 13 (.ex 14
    (.eq (.var 10) (p.read (E.var 11) (.var 12) (.var 13) (.var 14))))))

private def assign (ρ : Nat → Nat) (a b c d : Nat) :=
  extend (extend (extend (extend ρ 11 a) 12 b) 13 c) 14 d

theorem accept_iff (p : Pattern) (L : Nat) (ρ : Nat → Nat) (small : ρ 10 < L) :
    p.accept.limited L ρ ↔ p.Matches (ρ 10) := by
  change (∃ a, a < L ∧ ∃ b, b < L ∧ ∃ c, c < L ∧ ∃ d, d < L ∧
    ρ 10 = (p.read (E.var 11) (.var 12) (.var 13) (.var 14)).eval (assign ρ a b c d)) ↔ _
  have eq (a b c d : Nat) :
      (p.read (E.var 11) (.var 12) (.var 13) (.var 14)).eval (assign ρ a b c d)
        = p.read a b c d := eval_read ..
  simp only [eq]
  constructor
  · rintro ⟨a,_,b,_,c,_,d,_,hit⟩
    exact ⟨a,b,c,d,hit⟩
  · rintro ⟨a,b,c,d,hit⟩
    have low (i : Nat) := lt_of_le_of_lt (min_le_right i _) small
    exact ⟨_,low a,_,low b,_,low c,_,low d,
      hit.trans (clip p a b c d _ hit.symm.le).symm⟩

/-- The finite choice is compiled into a disjunction indexed by rule tag. -/
def select (pattern : Nat → Pattern) : Nat → P
  | 0 => .lt (.lit 0) (.lit 0)
  | k+1 => .either (.both (.eq (.var 7) (.lit k)) (pattern k).accept) (select pattern k)

theorem select_iff (pattern : Nat → Pattern) (k L : Nat) (ρ : Nat → Nat) (small : ρ 10 < L) :
    (select pattern k).limited L ρ ↔ ρ 7 < k ∧ (pattern (ρ 7)).Matches (ρ 10) := by
  induction k with
  | zero =>
    change 0 < 0 ↔ _
    simp
  | succ k ih =>
    change (ρ 7 = k ∧ (pattern k).accept.limited L ρ ∨ (select pattern k).limited L ρ) ↔ _
    rw [accept_iff _ _ _ small, ih]
    by_cases tag : ρ 7 = k
    · simp [tag]
    · have lt : ρ 7 < k+1 ↔ ρ 7 < k := by omega
      simp [tag,lt]

end Pattern
end Q5Bounds.Q5.Lower.MatrixEval.RejectPath
end
-- END Q5Bounds.Q5.Lower.RejectPatterns

-- BEGIN Q5Bounds.Q5.Lower.RejectChecks
section


/-! Disjunction preserves soundness of rejection tests. -/

namespace Q5Bounds.Q5.Lower.MatrixEval

open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open WholenessProof (lang)

variable {T : Theory lang}

theorem Rejector.either {p q : P} (left : Rejector T p) (right : Rejector T q) :
    Rejector T (.either p q) := by
  intro a ha D n L bad
  exact Or.elim bad (left ha D n L) (right ha D n L)

end Q5Bounds.Q5.Lower.MatrixEval
end
-- END Q5Bounds.Q5.Lower.RejectChecks

-- BEGIN Q5Bounds.Q5.Lower.RecoverVacuity
section




/-! # Detecting a nonvacuous occurrence in a Hilbert axiom

The body of a vacuous quantifier has the same code as the original
formula. Its free variables keep their indices. Its bound variables
refer to binders introduced inside that formula, so they also keep
their indices. This repeated-slot test also checks the conclusion in
the existential elimination schema.
-/
namespace Q5Bounds.Q5.Lower.MatrixEval.RejectPath

open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open WholenessProof (lang)
open CodePair (join join_eq)
open LineCode (formula term args)
open Coding (pair)
open VariableSubstitution (liftBound weakenBound boundId freeId of_renaming)

variable {T : Theory lang} {B C F : SortContext lang} {a : OpenFormula lang F}

private structure Keep (β : VariableSubstitution lang B C F)
    (σ : VariableSubstitution lang F C F) : Prop where
  bound : ∀ {s} (i : Variable B s), ∃ j, β i = .bvar j ∧ j.index = i.index
  free : ∀ {s} (i : Variable F s), σ i = .fvar i

namespace Keep

variable {β : VariableSubstitution lang B C F} {σ : VariableSubstitution lang F C F}

private theorem up (h : Keep β σ) (s : lang.SortSymbol) :
    Keep (liftBound s β) (weakenBound s σ) where
  bound i := by
    cases i with
    | here => exact ⟨.here,rfl,rfl⟩
    | there i =>
      obtain ⟨j,hj,eq⟩ := h.bound i
      refine ⟨.there j,?_,congrArg Nat.succ eq⟩
      change (β i).weakenBound s = _
      rw [hj]
      rfl
  free i := congrArg (Term.weakenBound (σ := lang) s) (h.free i)

private theorem terms (h : Keep β σ) {s : lang.SortSymbol} (t : Term lang B F s) :
    term (t.substituteMapped β σ) = term t := by
  induction t using Term.rec (motive_2 := fun _ (ts : Arguments lang B F _) =>
    args (ts.substituteMapped β σ) = args ts) with
  | bvar i =>
    obtain ⟨j,hj,eq⟩ := h.bound i
    rw [Term.substituteMapped,hj,term,term,eq]
  | fvar i => rw [Term.substituteMapped,h.free]; rfl
  | app _ _ ih => exact congrArg (join 2) ih
  | nil => rfl
  | cons _ _ ih jh => exact congrArg₂ join ih jh

private theorem formulas (h : Keep β σ) (p : Formula lang B F) :
    formula (p.substituteMapped β σ) = formula p := by
  induction p generalizing C with
  | falsum | truth => rfl
  | rel r ts =>
    match r,ts with
    | (), .cons x (.cons y .nil) =>
      simp only [Formula.substituteMapped,Arguments.substituteMapped,formula,args,h.terms]
  | equal => simp only [Formula.substituteMapped,formula,h.terms]
  | neg _ ih => exact congrArg (join 4) (ih h)
  | conj _ _ ih jh | disj _ _ ih jh | imp _ _ ih jh | iff _ _ ih jh =>
    rw [Formula.substituteMapped,formula,formula,ih h,jh h]
  | forallE s _ ih | existsE s _ ih =>
    rw [Formula.substituteMapped,formula,formula,ih (h.up s)]

end Keep

theorem code_vacuous (p : OpenFormula lang F) (s : lang.SortSymbol) :
    formula (p.weakenFree s).abstractFreeTop = formula p := by
  have eq : p.weakenFree s = p.substituteMapped boundId (of_renaming (VariableRenaming.weaken s)) :=
    (Formula.substituteMapped_of_renaming _ p).symm
  rw [eq,Formula.abstractFreeTop,Substitution.abstractFreeTop,Formula.substitute,
    Formula.substituteMapped_comp]
  apply Keep.formulas
  exact ⟨(fun i => nomatch i),fun _ => rfl⟩

namespace Pattern

private def impl (p q : Pattern) := node (.lit 7) (node p q)
private def uni (p : Pattern) := node (.lit 9) p
private def someOf (p : Pattern) := node (.lit 10) p

def vacuous : Pattern := impl x (uni x)
def eliminate : Pattern := impl (uni (impl x y)) (impl (someOf x) y)

theorem vacuous_iff (n : Nat) :
    vacuous.Matches n ↔ ∃ p, n = join 7 (join p (join 9 p)) := by
  constructor
  · rintro ⟨p,_,_,_,e⟩
    exact ⟨p,e⟩
  · rintro ⟨p,e⟩
    exact ⟨p,0,0,0,e⟩

theorem eliminate_iff (n : Nat) :
    eliminate.Matches n ↔ ∃ p q,
      n = join 7 (join (join 9 (join 7 (join p q))) (join 7 (join (join 10 p) q))) := by
  constructor
  · rintro ⟨p,q,_,_,e⟩
    exact ⟨p,q,e⟩
  · rintro ⟨p,q,e⟩
    exact ⟨p,q,0,0,e⟩

end Pattern

def VacuousShape (f k : Nat) : Prop :=
  (k = 22 → Pattern.vacuous.Matches f) ∧ (k = 24 → Pattern.eliminate.Matches f)

theorem vacuous_shape (ax : HilbertBaseAxiom lang a) :
    VacuousShape (formula a) (ProofCode.tag ax) := by
  cases ax <;> simp [VacuousShape,ProofCode.tag]
  · apply (Pattern.vacuous_iff _).mpr
    simp only [Formula.forallFreeTop,formula,code_vacuous]
    exact ⟨_,rfl⟩
  · apply (Pattern.eliminate_iff _).mpr
    rw [Formula.forallFreeTop, Formula.existsFreeTop,formula,formula,formula,formula]
    rename_i s p q
    refine ⟨formula p.abstractFreeTop,formula q,?_⟩
    change join 7 (join (join 9 (join 7 (join (formula p.abstractFreeTop)
      (formula (q.weakenFree s).abstractFreeTop)))) _) = _
    rw [code_vacuous]

/-- The field comparison takes place only when both parts of the header
are available under the bound. -/
def badVacuity : P :=
  .ex 9 (.ex 10 (.both (.eq (.var 6) (pair (E.var 9) (.var 10)))
    (.neg (.both (.imp (.eq (.var 7) (.lit 22)) Pattern.vacuous.accept)
      (.imp (.eq (.var 7) (.lit 24)) Pattern.eliminate.accept)))))

theorem vacuity_fields {L : Nat} {ρ : Nat → Nat} :
    badVacuity.limited L ρ ↔ ∃ i f, i < L ∧ f < L ∧ ρ 6 = join i f ∧ ¬ VacuousShape f (ρ 7) := by
  let env := fun i f => extend (extend ρ 9 i) 10 f
  change (∃ i, i < L ∧ ∃ f, f < L ∧ ρ 6 = join i f ∧
    ¬ ((ρ 7 = 22 → Pattern.vacuous.accept.limited L (env i f)) ∧
       (ρ 7 = 24 → Pattern.eliminate.accept.limited L (env i f)))) ↔ _
  have ok (i f : Nat) (lt : f < L) :
      ((ρ 7 = 22 → Pattern.vacuous.accept.limited L (env i f)) ∧
       (ρ 7 = 24 → Pattern.eliminate.accept.limited L (env i f))) ↔ VacuousShape f (ρ 7) := by
    rw [Pattern.accept_iff _ _ _ lt,Pattern.accept_iff _ _ _ lt]
    rfl
  constructor
  · rintro ⟨i,hi,f,hf,e,h⟩
    exact ⟨i,f,hi,hf,e,fun a => h ((ok i f hf).mpr a)⟩
  · rintro ⟨i,f,hi,hf,e,h⟩
    exact ⟨i,hi,f,hf,e,fun a => h ((ok i f hf).mp a)⟩

theorem badVacuity_safe : Safe T badVacuity := by
  intro G b D L ρ node fields hit
  obtain ⟨i,f,_,_,e,no⟩ := vacuity_fields.mp hit
  have eq := node.symm.trans fields
  rw [e,ProofCode.tree.eq_def,join_eq,join_eq] at eq
  rw [← eq.1.2] at no
  cases D <;> simp only [join_eq] at eq
  case logical_axiom ax =>
    rw [← eq.2.1] at no
    exact no (vacuous_shape ax)
  all_goals exact no ⟨fun e => by omega,fun e => by omega⟩

end Q5Bounds.Q5.Lower.MatrixEval.RejectPath
end
-- END Q5Bounds.Q5.Lower.RecoverVacuity

-- BEGIN Q5Bounds.Q5.Lower.RejectLogic
section


/-!
# Arithmetic checks for the Hilbert logical axioms

The patterns mirror the constructors of `HilbertBaseAxiom`. They test all
positions, including repeated positions, in propositional instances. The
logical variables here stand for codes. Separate syntax checks must ensure
that these codes denote well-scoped expressions. For rules that transform a
formula by substitution or weakening, this module tests the outer pattern
and leaves that transformation to a separate check.
-/
namespace Q5Bounds.Q5.Lower.MatrixEval.RejectPath

open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open WholenessProof (lang)
open CodePair (join join_eq)
open Coding (pair)
open ProofCode (tree)
open LineCode (formula term)

variable {T : Theory lang} {F : SortContext lang} {a : OpenFormula lang F}

namespace Pattern
private def bin (n : Nat) (p q : Pattern) := node (.lit n) (node p q)
private def bot := node (.lit 0) (.lit 0)
private def top := node (.lit 1) (.lit 0)
private def neg (p : Pattern) := node (.lit 4) p
private def all (p : Pattern) := node (.lit 9) p
private def ex (p : Pattern) := node (.lit 10) p
local infixr:55 " ⇒ₚ " => bin 7

/-- For tags 20, 22, 23, 24 and 25 the instantiated body has its own
slot. Tag 24 still shares the same abstracted body in both quantifiers. -/
def logical : Nat → Pattern
  | 0 => (x ⇒ₚ y ⇒ₚ z) ⇒ₚ (x ⇒ₚ y) ⇒ₚ x ⇒ₚ z
  | 1 => x ⇒ₚ x ⇒ₚ x
  | 2 => x ⇒ₚ y ⇒ₚ x
  | 3 => x ⇒ₚ neg x ⇒ₚ y
  | 4 => (neg x ⇒ₚ x) ⇒ₚ x
  | 5 => neg x ⇒ₚ x ⇒ₚ y
  | 6 => (x ⇒ₚ y) ⇒ₚ (neg x ⇒ₚ y) ⇒ₚ y
  | 7 => top
  | 8 => bot ⇒ₚ x
  | 9 => (x ⇒ₚ bot) ⇒ₚ neg x
  | 10 => x ⇒ₚ neg x ⇒ₚ bot
  | 11 => x ⇒ₚ y ⇒ₚ bin 5 x y
  | 12 => bin 5 x y ⇒ₚ x
  | 13 => bin 5 x y ⇒ₚ y
  | 14 => x ⇒ₚ bin 6 x y
  | 15 => y ⇒ₚ bin 6 x y
  | 16 => (x ⇒ₚ z) ⇒ₚ (y ⇒ₚ z) ⇒ₚ bin 6 x y ⇒ₚ z
  | 17 => (x ⇒ₚ y) ⇒ₚ (y ⇒ₚ x) ⇒ₚ bin 8 x y
  | 18 => bin 8 x y ⇒ₚ x ⇒ₚ y
  | 19 => bin 8 x y ⇒ₚ y ⇒ₚ x
  | 20 => all x ⇒ₚ y
  | 21 => all (x ⇒ₚ y) ⇒ₚ all x ⇒ₚ all y
  | 22 => x ⇒ₚ all y
  | 23 => x ⇒ₚ ex y
  | 24 => all (x ⇒ₚ y) ⇒ₚ ex x ⇒ₚ z
  | 25 => bin 3 x y ⇒ₚ z ⇒ₚ w
  | 26 => bin 3 x x
  | _ => bot

private theorem pair_nat (a b : Nat) : pair a b = join a b := rfl
private theorem num_nat (n : Nat) : Coding.num n = n := rfl

local macro "read_pattern" : tactic =>
  `(tactic| (simp only [ProofCode.tag, logical, read, bin, neg, top, bot, all, ex, formula,
    pair_nat, num_nat] <;> rfl))

theorem logical_matches (ax : HilbertBaseAxiom lang a) :
    (logical (ProofCode.tag ax)).Matches (formula a) := by
  unfold Matches
  cases ax with
  | implication_distribution p q r | disjunction_elimination p q r =>
    refine ⟨formula p,formula q,formula r,0,?_⟩
    read_pattern
  | self_implication p | classical p | falsum_elimination p
  | negation_intro p | negation_elimination p =>
    refine ⟨formula p,0,0,0,?_⟩
    read_pattern
  | weakening p q | contradiction p q | explosion p q | case_analysis p q
  | conjunction_intro p q | conjunction_elim_left p q | conjunction_elim_right p q
  | disjunction_intro_left p q | disjunction_intro_right p q
  | biconditional_intro p q | biconditional_elim_left p q | biconditional_elim_right p q =>
    refine ⟨formula p,formula q,0,0,?_⟩
    read_pattern
  | truth_intro => refine ⟨0,0,0,0,?_⟩; read_pattern
  | forall_specialization _ p t =>
    refine ⟨formula p,formula (p.instantiateTop t),0,0,?_⟩
    read_pattern
  | forall_distribution _ p q =>
    refine ⟨formula p.abstractFreeTop,formula q.abstractFreeTop,0,0,?_⟩
    read_pattern
  | vacuous_forall s p =>
    refine ⟨formula p,formula (p.weakenFree s).abstractFreeTop,0,0,?_⟩
    read_pattern
  | exists_introduction _ p t =>
    refine ⟨formula (p.instantiateTop t),formula p,0,0,?_⟩
    read_pattern
  | exists_elimination s p q =>
    refine ⟨formula p.abstractFreeTop,formula (q.weakenFree s).abstractFreeTop,formula q,0,?_⟩
    read_pattern
  | equality_substitution _ t u p =>
    refine ⟨term t,term u,formula (p.instantiateTop t),formula (p.instantiateTop u),?_⟩
    read_pattern
  | equality_reflexivity t => refine ⟨term t,0,0,0,?_⟩; read_pattern

end Pattern

/-- An open term is a free variable or an application of the unique
unary function. The inner term will need its own syntax check. -/
def TermHeader (i u : Nat) : Prop :=
  (∃ j, j < i ∧ u = join 1 j) ∨ (∃ t, u = join 2 (join t 0))

/-- In the equality substitution rule the annotation is a formula body. -/
def FormulaHeader (u : Nat) : Prop :=
  ∃ k x, u = join k x ∧ k < 11 ∧ (k < 2 → x = 0)

def Annotation (i k u : Nat) : Prop :=
  ((k = 20 ∨ k = 23) ∧ TermHeader i u) ∨ (k = 25 ∧ FormulaHeader u) ∨
    (¬ (k = 20 ∨ k = 23 ∨ k = 25)) ∧ u = 0

private theorem index_lt {s : lang.SortSymbol} (i : Variable F s) :
    i.index < F.length := by
  induction i with
  | here => exact Nat.succ_pos _
  | there _ ih => exact Nat.succ_lt_succ ih

private theorem emptyArgs (ts : Arguments lang [] F []) : ts = .nil := by
  cases ts
  rfl

theorem term_header {s : lang.SortSymbol} (t : Term lang [] F s) :
    TermHeader F.length (term t) := by
  cases t with
  | bvar v => cases v
  | fvar v => exact .inl ⟨_,index_lt v,rfl⟩
  | app f args =>
    cases args with
    | cons t rest =>
      rw [emptyArgs rest]
      exact .inr ⟨term t,rfl⟩

theorem formula_header {B : SortContext lang} (p : Formula lang B F) :
    FormulaHeader (formula p) := by
  cases p <;> rw [formula] <;> refine ⟨_,_,rfl,by decide,?_⟩ <;> simp

theorem annotation_ok (ax : HilbertBaseAxiom lang a) :
    Annotation F.length (ProofCode.tag ax) (ProofCode.annotation ax) := by
  cases ax
  case forall_specialization t => exact .inl ⟨.inl rfl,term_header t⟩
  case exists_introduction t => exact .inl ⟨.inr rfl,term_header t⟩
  case equality_substitution p => exact .inr (.inl ⟨rfl,formula_header p⟩)
  all_goals exact .inr (.inr ⟨by simp [ProofCode.tag],rfl⟩)

private def termCheck : P :=
  .ex 11 (.either
    (.both (.lt (.var 11) (.var 9)) (.eq (.var 8) (pair (E.lit 1) (.var 11))))
    (.eq (.var 8) (pair (E.lit 2) (pair (E.var 11) (.lit 0)))))

private def formulaCheck : P :=
  .ex 11 (.ex 12 (.both (.eq (.var 8) (pair (E.var 11) (.var 12)))
    (.both (.lt (.var 11) (.lit 11))
      (.imp (.lt (.var 11) (.lit 2)) (.eq (.var 12) (.lit 0))))))

private def isTag (k : Nat) : P := .eq (.var 7) (.lit k)

def annotationCheck : P :=
  .either (.both (.either (isTag 20) (isTag 23)) termCheck)
    (.either (.both (isTag 25) formulaCheck)
      (.both (.neg (.either (isTag 20) (.either (isTag 23) (isTag 25)))) (.eq (.var 8) (.lit 0))))

private theorem termCheck_iff {L : Nat} {ρ : Nat → Nat} (small : ρ 8 < L) :
    termCheck.limited L ρ ↔ TermHeader (ρ 9) (ρ 8) := by
  change (∃ t, t < L ∧ ((t < ρ 9 ∧ ρ 8 = join 1 t) ∨ ρ 8 = join 2 (join t 0))) ↔ _
  constructor
  · rintro ⟨t,_,h | h⟩
    · exact .inl ⟨t,h⟩
    · exact .inr ⟨t,h⟩
  · rintro (⟨t,lo,h⟩ | ⟨t,h⟩) <;> rw [h] at small
    · exact ⟨t,lt_of_le_of_lt (Nat.right_le_pair ..) small,.inl ⟨lo,h⟩⟩
    · exact ⟨t,lt_of_le_of_lt ((Nat.left_le_pair ..).trans (Nat.right_le_pair ..)) small,.inr h⟩

private theorem formulaCheck_iff {L : Nat} {ρ : Nat → Nat} (small : ρ 8 < L) :
    formulaCheck.limited L ρ ↔ FormulaHeader (ρ 8) := by
  change (∃ k, k < L ∧ ∃ x, x < L ∧ ρ 8 = join k x ∧ k < 11 ∧ (k < 2 → x = 0)) ↔ _
  constructor
  · rintro ⟨k,_,x,_,h⟩
    exact ⟨k,x,h⟩
  · rintro ⟨k,x,e,h⟩
    rw [e] at small
    exact ⟨k,lt_of_le_of_lt (Nat.left_le_pair ..) small,x,
      lt_of_le_of_lt (Nat.right_le_pair ..) small,e,h⟩

theorem annotationCheck_iff {L : Nat} {ρ : Nat → Nat} (small : ρ 8 < L) :
    annotationCheck.limited L ρ ↔ Annotation (ρ 9) (ρ 7) (ρ 8) := by
  change (((ρ 7 = 20 ∨ ρ 7 = 23) ∧ termCheck.limited L ρ) ∨
    (ρ 7 = 25 ∧ formulaCheck.limited L ρ) ∨
    (¬ (ρ 7 = 20 ∨ ρ 7 = 23 ∨ ρ 7 = 25)) ∧ ρ 8 = 0) ↔ _
  rw [termCheck_iff small, formulaCheck_iff small]
  rfl

/-- Read the context and conclusion from register 6. The extra copy of
the annotation into register 15 certifies that it fits the search bound
before the result of the bounded annotation test can be negated. -/
def badLogic : P :=
  .both (.lt (.var 7) (.lit 27))
    (.ex 9 (.ex 10 (.both (.eq (.var 6) (pair (E.var 9) (.var 10)))
      (.both (.ex 15 (.eq (.var 15) (.var 8)))
        (.neg (.both (Pattern.select Pattern.logical 27) annotationCheck))))))

def LogicalShape (i f k u : Nat) : Prop :=
  (Pattern.logical k).Matches f ∧ Annotation i k u

/-- Exact scope of the local rejection test. No bound on a hidden
substitution or on the complexity of a formula is assumed. -/
theorem logic_iff {ρ : Nat → Nat} {i f : Nat} (L : Nat) (head : ρ 6 = join i f) :
    badLogic.limited L ρ ↔
      ρ 7 < 27 ∧ i < L ∧ f < L ∧ ρ 8 < L ∧ ¬ LogicalShape i f (ρ 7) (ρ 8) := by
  let scope (n p : Nat) := extend (extend ρ 9 n) 10 p
  change (ρ 7 < 27 ∧ ∃ n, n < L ∧ ∃ p, p < L ∧ ρ 6 = join n p ∧
      (∃ u, u < L ∧ u = ρ 8) ∧ ¬((Pattern.select Pattern.logical 27).limited L (scope n p) ∧
        annotationCheck.limited L (scope n p))) ↔ _
  have ok (k : ρ 7 < 27) (lo : f < L) (small : ρ 8 < L) :
      ((Pattern.select Pattern.logical 27).limited L (scope i f) ∧
        annotationCheck.limited L (scope i f)) ↔ LogicalShape i f (ρ 7) (ρ 8) := by
    rw [Pattern.select_iff _ _ _ _ lo, annotationCheck_iff (ρ := scope i f) small]
    exact and_congr (and_iff_right k) Iff.rfl
  constructor
  · rintro ⟨k,n,hn,p,hp,g,⟨_,hu,rfl⟩,fail⟩
    obtain ⟨rfl,rfl⟩ := join_eq.mp (head.symm.trans g)
    exact ⟨k,hn,hp,hu,fun passed => fail ((ok k hp hu).mpr passed)⟩
  · rintro ⟨k,hi,hf,hu,fail⟩
    exact ⟨k,i,hi,f,hf,head,⟨_,hu,rfl⟩,fun passed => fail ((ok k hf hu).mp passed)⟩

theorem badLogic_safe : Safe T badLogic := by
  intro G b D L ρ node fields hit
  have e := node.symm.trans fields
  rw [tree.eq_def,join_eq] at e
  obtain ⟨small,_,_,_,fail⟩ := (logic_iff L e.1.symm).mp hit
  cases D <;> simp only [join_eq] at e
  case logical_axiom ax =>
    rw [← e.2.1,← e.2.2] at fail
    exact fail ⟨Pattern.logical_matches ax,annotation_ok ax⟩
  all_goals omega

/-- Rule tests and logical axiom tests share a single path certificate. -/
def badLine : P := .either badRule badLogic

theorem badLine_safe : Safe T badLine := badRule_safe.either badLogic_safe

theorem line_rejector : Rejector T (report badLine) := rejector badLine_safe

end Q5Bounds.Q5.Lower.MatrixEval.RejectPath
end
-- END Q5Bounds.Q5.Lower.RejectLogic

-- BEGIN Q5Bounds.Q5.Lower.RejectRoot
section



/-!
# Checking the outer translation in a request header

A single pattern checks the matrix payload and the proof header together.
The sort indices, the empty proof context and the translated domain tests
are fixed. The four holes admit the two matrix children and their two
translations. Deeper comparisons must be made separately.
-/
namespace Q5Bounds.Q5.Lower.MatrixEval.RejectRoot
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open WholenessProof (lang)
open Item1IntrinsicQuantified (N)
open CodePair (join join_eq)
open Coding (pair)
open RejectPath (Pattern)
open RejectPath.Pattern (node x y z w)

variable {T : Theory lang} {B F : SortContext lang}

/- Emit the fixed syntax as nested pairs rather than as a unary numeral
for a whole formula code. Only tags and variable indices need literals. -/
mutual
  private def fixedTerm : {s : lang.SortSymbol} → Term lang B F s → Pattern
    | _, .bvar v => node (.lit 0) (.lit v.index)
    | _, .fvar v => node (.lit 1) (.lit v.index)
    | _, .app _ ts => node (.lit 2) (fixedArgs ts)

  private def fixedArgs : {S : SortContext lang} → Arguments lang B F S → Pattern
    | _, .nil => .lit 0
    | _, .cons t ts => node (fixedTerm t) (fixedArgs ts)
end

private def fixed : {B F : SortContext lang} → Formula lang B F → Pattern
  | _, _, .falsum => node (.lit 0) (.lit 0)
  | _, _, .truth => node (.lit 1) (.lit 0)
  | _, _, .rel _ ts => node (.lit 2) (fixedArgs ts)
  | _, _, .equal t u => node (.lit 3) (node (fixedTerm t) (fixedTerm u))
  | _, _, .neg p => node (.lit 4) (fixed p)
  | _, _, .conj p q => node (.lit 5) (node (fixed p) (fixed q))
  | _, _, .disj p q => node (.lit 6) (node (fixed p) (fixed q))
  | _, _, .imp p q => node (.lit 7) (node (fixed p) (fixed q))
  | _, _, .iff p q => node (.lit 8) (node (fixed p) (fixed q))
  | _, _, .forallE _ p => node (.lit 9) (fixed p)
  | _, _, .existsE _ p => node (.lit 10) (fixed p)

mutual
  private theorem read_term (a b c d : Nat) {s : lang.SortSymbol} (t : Term lang B F s) :
      (fixedTerm t).read a b c d = LineCode.term t := by
    cases t with
    | bvar | fvar => rfl
    | app _ ts =>
      rw [fixedTerm,Pattern.read,read_args]
      rfl

  private theorem read_args (a b c d : Nat) {S : SortContext lang} (ts : Arguments lang B F S) :
      (fixedArgs ts).read a b c d = LineCode.args ts := by
    cases ts with
    | nil => rfl
    | cons t ts =>
      rw [fixedArgs,Pattern.read,read_term,read_args]
      rfl
end

private theorem read_fixed (a b c d : Nat) (p : Formula lang B F) :
    (fixed p).read a b c d = LineCode.formula p := by
  induction p <;> simp only [fixed,Pattern.read,read_args,read_term, *] <;> rfl

open private LaverWA0.WholenessProof.onTuple LaverWA0.WholenessProof.top
  LaverWA0.WholenessProof.wk from Q5Bounds.Theory.WholenessProof
open private LaverWA0.SetArithmetic.noSlots LaverWA0.SetArithmetic.Slots.up
  from Q5Bounds.Theory.Arithmetic

private def first : Fin 1 → Term lang [()] [] () :=
  Fin.cases LaverWA0.WholenessProof.top (LaverWA0.WholenessProof.wk ∘ Fin.elim0)
private def second : Fin 2 → Term lang [(),()] [] () :=
  Fin.cases LaverWA0.WholenessProof.top (LaverWA0.WholenessProof.wk ∘ first)

private def domain {k} (S : SetArithmetic.Symbols) {n : Nat}
    (ρ : Fin (n+1) → Term lang k [] ()) :=
  fixed (LaverWA0.WholenessProof.onTuple (SetArithmetic.rename (fun _ => 0) S.domain) ρ)

private def bot : Pattern := node (.lit 0) (.lit 0)
private def imp (a b : Pattern) := node (.lit 7) (node a b)
private def neg (a : Pattern) := imp a bot
private def conj (a b : Pattern) := neg (imp a (neg b))
private def all (a : Pattern) := node (.lit 9) a
private def ex (a : Pattern) := neg (all (neg a))

/-- MatrixCode places a tag before this payload. Equality and the
two quantifiers must record the numerical sort. -/
private def payload : Nat → Pattern
  | 0 | 1 => .lit 0
  | 3 => node (.lit 0) (node x y)
  | 4 => x
  | 9 | 10 => node (.lit 0) x
  | _ => node x y

private def translated (S : SetArithmetic.Symbols) : Nat → Pattern
  | 0 => bot
  | 1 => imp bot bot
  | 3 => ex (conj z w)
  | 4 => neg z
  | 5 => conj z w
  | 6 => imp (neg z) w
  | 7 => imp z w
  | 8 => conj (imp z w) (imp w z)
  | 9 => all (imp (domain S second) z)
  | 10 => ex (conj (domain S second) z)
  | _ => bot

def root (S : SetArithmetic.Symbols) (i : Nat) : Pattern :=
  node (payload i) (node (.lit 0) (ex (conj (domain S first) (translated S i))))

def part (S : SetArithmetic.Symbols) (p : Matrix) :=
  LineCode.formula (LaverWA0.WholenessProof.onTuple
    (SetArithmetic.formula S LaverWA0.SetArithmetic.noSlots.bind p) first)

private def quantified (S : SetArithmetic.Symbols)
    (p : Formula Item1SchemaChallenge.sig [N,N] []) :=
  LineCode.formula (LaverWA0.WholenessProof.onTuple
    (SetArithmetic.formula S LaverWA0.SetArithmetic.noSlots.bind.bind p) second)

private def value (S : SetArithmetic.Symbols) (t : Term Item1SchemaChallenge.sig [N] [] N) :=
  LineCode.formula (LaverWA0.WholenessProof.onTuple
    (SetArithmetic.graph S (LaverWA0.SetArithmetic.Slots.up LaverWA0.SetArithmetic.noSlots.bind) 0 t)
    second)

private def header (S : SetArithmetic.Symbols) (p : Matrix) :=
  join 0 (LineCode.formula (WholenessProof.pureSentence
    (SetArithmetic.sentence S (.existsE N p))))

def Compatible (S : SetArithmetic.Symbols) (i m h : Nat) : Prop :=
  i ≠ 2 ∧ i < 11 ∧ (root S i).Matches (join m h)

/-- The numerical test fixes the entire guard on the outer existential.
For a quantified matrix it also fixes the guard on the inner variable. -/
private theorem shape (S : SetArithmetic.Symbols) (p : Matrix)
    (hp : Item1IntrinsicArithmeticLeaves.Arithmetic p) :
    ∃ i m, MatrixCode.encode p = join i m ∧ Compatible S i m (header S p) := by
  cases p
  case' falsum => refine ⟨0,0,rfl,by decide,by decide,0,0,0,0,?_⟩
  case' truth => refine ⟨1,0,rfl,by decide,by decide,0,0,0,0,?_⟩
  case' rel => exact hp.elim
  case' equal i a b =>
    change i = N at hp
    subst i
    refine ⟨3,join 0 (join (MatrixCode.term a) (MatrixCode.term b)),rfl,by decide,by decide,
      MatrixCode.term a,MatrixCode.term b,value S a,value S b,?_⟩
  case' neg a => refine ⟨4,MatrixCode.form a,rfl,by decide,by decide,MatrixCode.form a,0,part S a,0,?_⟩
  case' conj a b => refine ⟨5,join (MatrixCode.form a) (MatrixCode.form b),rfl,by decide,by decide,
      MatrixCode.form a,MatrixCode.form b,part S a,part S b,?_⟩
  case' disj a b => refine ⟨6,join (MatrixCode.form a) (MatrixCode.form b),rfl,by decide,by decide,
      MatrixCode.form a,MatrixCode.form b,part S a,part S b,?_⟩
  case' imp a b => refine ⟨7,join (MatrixCode.form a) (MatrixCode.form b),rfl,by decide,by decide,
      MatrixCode.form a,MatrixCode.form b,part S a,part S b,?_⟩
  case' iff a b => refine ⟨8,join (MatrixCode.form a) (MatrixCode.form b),rfl,by decide,by decide,
      MatrixCode.form a,MatrixCode.form b,part S a,part S b,?_⟩
  case' forallE i a =>
    obtain ⟨rfl,_⟩ := hp
    refine ⟨9,join 0 (MatrixCode.form a),rfl,by decide,by decide,MatrixCode.form a,0,quantified S a,0,?_⟩
  case' existsE i a =>
    obtain ⟨rfl,_⟩ := hp
    refine ⟨10,join 0 (MatrixCode.form a),rfl,by decide,by decide,MatrixCode.form a,0,quantified S a,0,?_⟩
  all_goals
    simp only [root,payload,translated,ex,conj,neg,imp,all,bot,domain,Pattern.read,read_fixed]
    rfl

/-- The expected outer conclusion code as a function of the translated
matrix body. The whole domain test is part of the check. -/
def outerCode (S : SetArithmetic.Symbols) (body : Nat) :=
  (ex (conj (domain S first) x)).read body 0 0 0

theorem translated_header (S : SetArithmetic.Symbols) (p : Matrix) :
    LineCode.formula (WholenessProof.pureSentence (SetArithmetic.sentence S (.existsE N p))) =
      outerCode S (part S p) := by
  simp only [outerCode,ex,conj,neg,imp,all,bot,domain,Pattern.read,read_fixed]
  rfl

/-- The input has the form ((tag,payload),(header,tail)). Register 10
holds (payload,header), so a negative pattern test is used only after
the search has actually reached the whole value it needs to inspect. -/
def badRoot : P :=
  .ex 7 (.ex 8 (.ex 9 (.ex 6 (.ex 10 <|
    .both (.eq (.var 1) (pair (pair (E.var 7) (.var 8)) (pair (E.var 9) (.var 6)))) <|
    .both (.eq (.var 10) (pair (E.var 8) (.var 9))) <|
    .neg (.both (.neg (.eq (.var 7) (.lit 2)))
      (Pattern.select (root ArithmeticPath.canonical) 11))))))

private def store (ρ : Nat → Nat) (i m h t u : Nat) :=
  extend (extend (extend (extend (extend ρ 7 i) 8 m) 9 h) 6 t) 10 u

def Mismatch (input : Nat) : Prop :=
  ∃ i m h t, input = join (join i m) (join h t) ∧
    ¬ Compatible ArithmeticPath.canonical i m h

theorem fields (L : Nat) (ρ : Nat → Nat) :
    badRoot.limited L ρ ↔
    ∃ i, i < L ∧ ∃ m, m < L ∧ ∃ h, h < L ∧ ∃ t, t < L ∧
      ρ 1 = join (join i m) (join h t) ∧ join m h < L ∧
      ¬ Compatible ArithmeticPath.canonical i m h := by
  let scan := Pattern.select (root ArithmeticPath.canonical) 11
  change (∃ i, i < L ∧ ∃ m, m < L ∧ ∃ h, h < L ∧ ∃ t, t < L ∧ ∃ u, u < L ∧
    ρ 1 = join (join i m) (join h t) ∧ u = join m h ∧
    ¬ (i ≠ 2 ∧ scan.limited L (store ρ i m h t u))) ↔ _
  have hit (i m h t : Nat) (bound : join m h < L) :
      (i ≠ 2 ∧ scan.limited L (store ρ i m h t (join m h))) ↔
        Compatible ArithmeticPath.canonical i m h :=
    and_congr Iff.rfl (Pattern.select_iff _ _ _ _ bound)
  constructor
  · rintro ⟨i,hi,m,hm,h,hh,t,ht,_,hu,eq,rfl,no⟩
    exact ⟨i,hi,m,hm,h,hh,t,ht,eq,hu,fun ok => no ((hit i m h t hu).mpr ok)⟩
  · rintro ⟨i,hi,m,hm,h,hh,t,ht,eq,hu,no⟩
    exact ⟨i,hi,m,hm,h,hh,t,ht,_,hu,eq,rfl,fun ok => no ((hit i m h t hu).mp ok)⟩

theorem sound {L : Nat} {ρ : Nat → Nat} (hit : badRoot.limited L ρ) : Mismatch (ρ 1) := by
  obtain ⟨i,_,m,_,h,_,t,_,eq,_,bad⟩ := (fields L ρ).mp hit
  exact ⟨i,m,h,t,eq,bad⟩

theorem safe : Rejector T badRoot := by
  intro p hp D n L hit
  obtain ⟨i,m,h,t,eq,bad⟩ := sound hit
  change ProofCode.input D = _ at eq
  obtain ⟨k,v,code,good⟩ := shape ArithmeticPath.canonical p hp.arithmetic
  have dec : ∃ u, ProofCode.tree D = join (header ArithmeticPath.canonical p) u := by
    rw [ProofCode.tree.eq_def]
    exact ⟨_,rfl⟩
  obtain ⟨u,tail⟩ := dec
  rw [ProofCode.input,code,tail,join_eq,join_eq,join_eq] at eq
  obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := eq
  exact bad good

end Q5Bounds.Q5.Lower.MatrixEval.RejectRoot
end
-- END Q5Bounds.Q5.Lower.RejectRoot

-- BEGIN Q5Bounds.Q5.Lower.RecoverUnannotated
section






/-! Rejection tests for unannotated logical axioms. -/

namespace Q5Bounds.Q5.Lower.MatrixEval.RejectPath
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open WholenessProof (lang)

variable {T : Theory lang}

def unannotated : P := .either badLine badVacuity

theorem unannotated_safe : Safe T unannotated :=
  badLine_safe.either badVacuity_safe

theorem plain_rejector : Rejector T (report unannotated) := rejector unannotated_safe

end Q5Bounds.Q5.Lower.MatrixEval.RejectPath

namespace Q5Bounds.Q5.Lower.MatrixEval.RejectChecks

open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open WholenessProof (lang)

open Q5Bounds.Frontend.Uniform (testDepth)
open RejectPath

/-- Incorporate the vacuity check into the same path search. -/
def plain : P := .either RejectRoot.badRoot (report unannotated)

theorem plain_safe {T : Theory lang} : Rejector T plain :=
  RejectRoot.safe.either plain_rejector

theorem plain_depth : testDepth plain = 11 := rfl

end Q5Bounds.Q5.Lower.MatrixEval.RejectChecks
end
-- END Q5Bounds.Q5.Lower.RecoverUnannotated

-- BEGIN Q5Bounds.Q5.Lower.TheoryCode
section



/-! # Exact recognition of theory axioms on Hilbert lines

The two copies of the relation in Collection differ by a shift across the
binder for the collecting set. Compare both occurrences in one traversal.
The depth counts binders inside the relation. A parameter moves by one
in Collection and stays put in Separation. Neither predicate may read
the set being formed. -/
namespace Q5Bounds.Q5.Lower.MatrixEval.RejectPath.TheoryCode
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open WholenessProof (lang separation collection pureSentence choice)
open CodePair (join join_eq)
open LineCode (formula term args)
open Coding (pair num)

open private LaverWA0.WholenessProof.onTuple LaverWA0.WholenessProof.close
  LaverWA0.WholenessProof.slot LaverWA0.WholenessProof.ctx LaverWA0.WholenessProof.params
  LaverWA0.WholenessProof.top LaverWA0.WholenessProof.wk LaverWA0.WholenessProof.mem
  from Q5Bounds.Theory.WholenessProof
open WholenessProof (onTuple top wk params)

section
variable {α : Type} [Coding α]

def memAt (i j : α) : α := pair (num 2) (pair (bvar i) (pair (bvar j) (num 0)))
def eqAt (i j : α) : α := op 3 (bvar i) (bvar j)
def allAt (p : α) : α := pair (num 9) p
def someAt (p : α) : α := pair (num 10) p
def sepAt (p : α) : α := allAt (someAt (allAt
  (op 8 (memAt (num 0) (num 1)) (op 5 (memAt (num 0) (num 2)) p))))
def collAt (p q : α) : α := allAt (op 7
  (allAt (op 7 (memAt (num 0) (num 1)) (someAt p)))
  (someAt (allAt (op 7 (memAt (num 0) (num 2))
    (someAt (op 5 (memAt (num 0) (num 2)) q))))))
end

/-- k is 0 for Separation and 1 for Collection. -/
def Slot (n k d i j : Nat) : Prop :=
  (i < d + k + 1 ∧ j = i) ∨ (d + 3 ≤ i ∧ i < d + 3 + n ∧ j = i+k)

inductive Body (n k : Nat) : Nat → Nat → Nat → Prop where
  | bot {d} : Body n k d 0 0
  | eq {d i j u v} : Slot n k d i j → Slot n k d u v →
      Body n k d (eqAt i u) (eqAt j v)
  | mem {d i j u v} : Slot n k d i j → Slot n k d u v →
      Body n k d (memAt i u) (memAt j v)
  | imp {d p q r s} : Body n k d p q → Body n k d r s →
      Body n k d (op 7 p r) (op 7 q s)
  | all {d p q} : Body n k (d+1) p q → Body n k d (allAt p) (allAt q)

private abbrev Env (m : Nat) (B : SortContext lang) := Fin m → Term lang B [] ()
variable {n k d m : Nat} {B C : SortContext lang}

private structure Layout (n k d : Nat) (a : Env m B) (b : Env m C) : Prop where
  bound : ∀ x, ∃ i j, a x = .bvar i ∧ b x = .bvar j
  slots : ∀ i j, Slot n k d i j ↔ ∃ x, term (a x) = bvar i ∧ term (b x) = bvar j

private abbrev up (a : Env m B) : Env (m+1) (()::B) := Fin.cases LaverWA0.WholenessProof.top (LaverWA0.WholenessProof.wk ∘ a)

private theorem Layout.upward {a : Env m B} {b : Env m C} (l : Layout n k d a b) :
    Layout n k (d+1) (up a) (up b) where
  bound x := by
    refine Fin.cases ?_ (fun i => ?_) x
    · exact ⟨.here,.here,rfl,rfl⟩
    obtain ⟨p,q,hp,hq⟩ := l.bound i
    exact ⟨.there p,.there q,congrArg LaverWA0.WholenessProof.wk hp,congrArg LaverWA0.WholenessProof.wk hq⟩
  slots i j := by
    constructor
    · intro h
      rcases i with _ | i
      · have : j = 0 := by unfold Slot at h; omega
        exact ⟨0,rfl,by rw [this];rfl⟩
      rcases j with _ | j
      · unfold Slot at h; omega
      obtain ⟨x,hx,hy⟩ := (l.slots i j).mp (by unfold Slot at *; omega)
      obtain ⟨p,q,hp,hq⟩ := l.bound x
      rw [hp,term] at hx
      rw [hq,term] at hy
      have e : p.index = i := (join_eq.mp hx).2
      have f : q.index = j := (join_eq.mp hy).2
      subst i j
      refine ⟨x.succ,?_,?_⟩
      · change term (LaverWA0.WholenessProof.wk (a x)) = _
        rw [hp]; rfl
      · change term (LaverWA0.WholenessProof.wk (b x)) = _
        rw [hq]; rfl
    · rintro ⟨x,hx,hy⟩
      induction x using Fin.cases with
      | zero =>
        have hi : 0 = i := (join_eq.mp hx).2
        have hj : 0 = j := (join_eq.mp hy).2
        unfold Slot; omega
      | succ x =>
        obtain ⟨p,q,hp,hq⟩ := l.bound x
        have h := (l.slots p.index q.index).mpr ⟨x,by rw [hp];rfl,by rw [hq];rfl⟩
        change term (LaverWA0.WholenessProof.wk (a x)) = _ at hx
        change term (LaverWA0.WholenessProof.wk (b x)) = _ at hy
        rw [hp] at hx
        rw [hq] at hy
        have hi : p.index + 1 = i := (join_eq.mp hx).2
        have hj : q.index + 1 = j := (join_eq.mp hy).2
        unfold Slot at *; omega

private theorem body_iff {a : Env m B} {b : Env m C} (l : Layout n k d a b) (p q : Nat) :
    Body n k d p q ↔ ∃ φ : HF.Formula m, formula (onTuple φ a) = p ∧ formula (onTuple φ b) = q := by
  constructor
  · intro h
    induction h generalizing m B C with
    | bot => exact ⟨.bot,rfl,rfl⟩
    | eq h g | mem h g =>
      obtain ⟨x,hx,hx'⟩ := (l.slots ..).mp h
      obtain ⟨y,hy,hy'⟩ := (l.slots ..).mp g
      first | refine ⟨.eq x y,?_,?_⟩ <;> simp only [onTuple,formula,hx,hy,hx',hy'] <;> rfl
            | refine ⟨.mem x y,?_,?_⟩ <;>
                simp only [onTuple,LaverWA0.WholenessProof.mem,formula,args,hx,hy,hx',hy'] <;> rfl
    | imp _ _ left right =>
      obtain ⟨s,hs,gs⟩ := left l
      obtain ⟨t,ht,gt⟩ := right l
      exact ⟨.imp s t,congrArg (join 7) (congrArg₂ join hs ht),
        congrArg (join 7) (congrArg₂ join gs gt)⟩
    | all _ ih =>
      obtain ⟨s,hs,gs⟩ := ih l.upward
      exact ⟨.all s,congrArg (join 9) hs,congrArg (join 9) gs⟩
  · rintro ⟨φ,rfl,rfl⟩
    induction φ generalizing B C d with
    | bot => exact .bot
    | eq i j | mem i j =>
      obtain ⟨u,v,hu,hv⟩ := l.bound i
      obtain ⟨s,t,hs,ht⟩ := l.bound j
      have x := (l.slots u.index v.index).mpr ⟨i,by rw [hu];rfl,by rw [hv];rfl⟩
      have y := (l.slots s.index t.index).mpr ⟨j,by rw [hs];rfl,by rw [ht];rfl⟩
      simp only [onTuple,hu,hv,hs,ht]
      first | exact .eq x y | exact .mem x y
    | imp _ _ left right => exact .imp (left l) (right l)
    | all _ ih => exact .all (ih l.upward)

local notation "wkₛ" => LaverWA0.WholenessProof.wk
local notation "topₛ" => LaverWA0.WholenessProof.top
local notation "ctxₛ" => LaverWA0.WholenessProof.ctx
local notation "slotₛ" => LaverWA0.WholenessProof.slot
local notation "paramₛ" => LaverWA0.WholenessProof.params

private theorem index (x : Fin n) : (slotₛ n x).index = x.val := by
  induction n with
  | zero => exact x.elim0
  | succ n ih =>
    induction x using Fin.cases with
    | zero => rfl
    | succ x => exact congrArg Nat.succ (ih x)

private abbrev sepEnv (n : Nat) : Env (n+1) (()::()::()::ctxₛ n) :=
  Fin.cases topₛ (wkₛ ∘ wkₛ ∘ wkₛ ∘ paramₛ n)
private abbrev colLeft (n : Nat) : Env (n+2) (()::()::()::ctxₛ n) :=
  Fin.cases topₛ (Fin.cases (wkₛ topₛ) (wkₛ ∘ wkₛ ∘ wkₛ ∘ paramₛ n))
private abbrev colRight (n : Nat) : Env (n+2) (()::()::()::()::ctxₛ n) :=
  Fin.cases topₛ (Fin.cases (wkₛ topₛ) (wkₛ ∘ wkₛ ∘ wkₛ ∘ wkₛ ∘ paramₛ n))

private theorem bv_inj {x y : Nat} (e : bvar x = bvar y) : x = y :=
  (join_eq (a := 0) (c := 0) (b := x) (d := y) |>.mp e).2

private theorem sepLayout (n : Nat) : Layout n 0 0 (sepEnv n) (sepEnv n) where
  bound x := by
    induction x using Fin.cases with
    | zero => exact ⟨.here,.here,rfl,rfl⟩
    | succ i =>
      exact ⟨.there (.there (.there (slotₛ n i))),.there (.there (.there (slotₛ n i))),rfl,rfl⟩
  slots i j := by
    unfold Slot
    have e (v : Fin n) : term (sepEnv n v.succ) = bvar (v.val+3) :=
      by rw [← index v]; rfl
    constructor
    · rintro (⟨h,ej⟩ | ⟨h,f,ej⟩) <;> subst j
      · have : i = 0 := by omega
        subst i
        exact ⟨0,rfl,rfl⟩
      · let v : Fin n := ⟨i-3,by omega⟩
        have ev := (e v).trans (congrArg bvar (show v.val+3 = i by dsimp [v];omega))
        exact ⟨v.succ,ev,ev⟩
    · rintro ⟨x,hx,hy⟩
      induction x using Fin.cases with
      | zero =>
        have : 0 = i := (join_eq.mp hx).2
        have : 0 = j := (join_eq.mp hy).2
        omega
      | succ x =>
        rw [e] at hx hy
        have : x.val+3 = i := bv_inj hx
        have : x.val+3 = j := bv_inj hy
        omega

private theorem colLayout (n : Nat) : Layout n 1 0 (colLeft n) (colRight n) where
  bound x := by
    induction x using Fin.cases with
    | zero => exact ⟨.here,.here,rfl,rfl⟩
    | succ i =>
      induction i using Fin.cases with
      | zero => exact ⟨.there .here,.there .here,rfl,rfl⟩
      | succ x =>
        exact ⟨.there (.there (.there (slotₛ n x))),
          .there (.there (.there (.there (slotₛ n x)))),rfl,rfl⟩
  slots i j := by
    unfold Slot
    have e (v : Fin n) : term (colLeft n v.succ.succ) = bvar (v.val+3) :=
      by rw [← index v]; rfl
    have f (v : Fin n) : term (colRight n v.succ.succ) = bvar (v.val+4) :=
      by rw [← index v]; rfl
    constructor
    · rintro (⟨h,ej⟩ | ⟨h,g,ej⟩) <;> subst j
      · have hi : i = 0 ∨ i = 1 := by omega
        rcases hi with rfl | rfl
        · exact ⟨0,rfl,rfl⟩
        · exact ⟨1,rfl,rfl⟩
      · let v : Fin n := ⟨i-3,by omega⟩
        refine ⟨v.succ.succ,(e v).trans (congrArg bvar ?_),(f v).trans (congrArg bvar ?_)⟩ <;>
          dsimp [v] <;> omega
    · rintro ⟨x,hx,hy⟩
      induction x using Fin.cases with
      | zero =>
        have : 0 = i := (join_eq.mp hx).2
        have : 0 = j := (join_eq.mp hy).2
        omega
      | succ x =>
        induction x using Fin.cases with
        | zero =>
          have : 1 = i := (join_eq.mp hx).2
          have : 1 = j := (join_eq.mp hy).2
          omega
        | succ x =>
          rw [e] at hx
          rw [f] at hy
          have : x.val+3 = i := bv_inj hx
          have : x.val+4 = j := bv_inj hy
          omega

def wrap : Nat → Nat → Nat
  | 0, p => p
  | n+1, p => wrap n (allAt p)

private theorem code_close (n : Nat) (p : Formula lang (ctxₛ n) []) :
    formula (LaverWA0.WholenessProof.close n p) = wrap n (formula p) := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih (.forallE () p)

/-- The flag at n records a schema after removing n parameter binders. -/
inductive Schema : Nat → Nat → Prop where
  | sep {n p} : Body n 0 0 p p → Schema n (sepAt p)
  | coll {n p q} : Body n 1 0 p q → Schema n (collAt p q)
  | close {n p} : Schema (n+1) p → Schema n (allAt p)

private theorem lower {p : Nat} (a : Schema n p) : Schema 0 (wrap n p) := by
  induction n generalizing p with
  | zero => exact a
  | succ n ih => exact ih (.close a)

def FixedAxiom (p : Nat) : Prop :=
  (∃ ax, p = formula (pureSentence (PureZFCore.sentence ax))) ∨
  p = formula choice ∨ p = formula threeHugeSentence

def Accepted (p : Nat) := FixedAxiom p ∨ Schema 0 p

private theorem jp (x y : Nat) : pair x y = join x y := rfl
private theorem nm (x : Nat) : num x = x := rfl

private theorem sep_form (φ : HF.Formula (n+1)) :
    formula (separation φ) = wrap n (sepAt (formula (onTuple φ (sepEnv n)))) := by
  unfold separation
  rw [code_close]
  simp only [formula,LaverWA0.WholenessProof.mem,args,sepAt,allAt,someAt,op,memAt,bvar,jp,nm]
  rfl

private theorem col_form (φ : HF.Formula (n+2)) :
    formula (collection φ) = wrap n
      (collAt (formula (onTuple φ (colLeft n))) (formula (onTuple φ (colRight n)))) := by
  unfold collection
  rw [code_close]
  simp only [formula,LaverWA0.WholenessProof.mem,args,collAt,allAt,someAt,op,memAt,bvar,jp,nm]
  rfl

private theorem generates {p : Nat} (s : Schema n p) :
    ∃ a, PureZF a ∧ formula a = wrap n p := by
  induction s with
  | @sep n p b =>
    obtain ⟨φ,h,_⟩ := (body_iff (sepLayout n) _ _).mp b
    refine ⟨_,.sep φ,?_⟩
    rw [sep_form,h]
  | @coll n p q b =>
    obtain ⟨φ,h,g⟩ := (body_iff (colLayout n) _ _).mp b
    refine ⟨_,.collect φ,?_⟩
    rw [col_form,h,g]
  | close _ ih => exact ih

theorem accepted_iff (p : Nat) : Accepted p ↔ ∃ s, ZFCthreeHuge s ∧ formula s = p := by
  constructor
  · rintro ((⟨ax,e⟩|e|e)|s)
    · exact ⟨_,.inl (.inl (.core ax)),e.symm⟩
    · exact ⟨choice,.inl (.inr rfl),e.symm⟩
    · exact ⟨threeHugeSentence,.inr rfl,e.symm⟩
    · obtain ⟨a,h,e⟩ := generates s
      exact ⟨_,.inl (.inl h),e⟩
  · rintro ⟨s,hs,rfl⟩
    rcases hs with (zf|rfl)|rfl
    · cases zf with
      | core ax => exact .inl (.inl ⟨ax,rfl⟩)
      | sep φ =>
        rw [sep_form]
        exact .inr (lower (.sep ((body_iff (sepLayout _) _ _).mpr ⟨φ,rfl,rfl⟩)))
      | collect φ =>
        rw [col_form]
        exact .inr (lower (.coll ((body_iff (colLayout _) _ _).mpr ⟨φ,rfl,rfl⟩)))
    · exact .inl (.inr (.inl rfl))
    · exact .inl (.inr (.inr rfl))

private theorem free_ctx {F G : SortContext lang} (p : Formula lang B G)
    (σ : VariableRenaming G F) (same : ∀ {s} (i : Variable G s), (σ i).index = i.index) :
    formula (p.renameMapped VariableRenaming.id σ) =
      formula p := by
  have terms {B : SortContext lang} {s : lang.SortSymbol} (t : Term lang B G s) :
      term (t.renameMapped VariableRenaming.id σ) =
        term t := by
    induction t using Term.rec (motive_2 := fun _ (ts : Arguments lang B G _) =>
      args (ts.renameMapped VariableRenaming.id σ) =
        args ts) with
    | bvar => rfl
    | fvar i => exact congrArg (join 1) (same i)
    | app _ _ ih => exact congrArg (join 2) ih
    | nil => rfl
    | cons _ _ ih jh => exact congrArg₂ join ih jh
  have lists {B I : SortContext lang} (ts : Arguments lang B G I) :
      args (ts.renameMapped VariableRenaming.id σ) = args ts := by
    induction ts using Arguments.rec
      (motive_1 := fun s (t : Term lang B G s) =>
        term (t.renameMapped VariableRenaming.id σ) = term t) with
    | bvar => rfl
    | fvar i => exact congrArg (join 1) (same i)
    | app _ _ ih => exact congrArg (join 2) ih
    | nil => rfl
    | cons _ _ ih jh => exact congrArg₂ join ih jh
  induction p with
  | truth | falsum => rfl
  | rel _ ts => exact congrArg (join 2) (lists ts)
  | equal a b => exact congrArg (join 3) (congrArg₂ join (terms a) (terms b))
  | neg _ ih | forallE _ _ ih | existsE _ _ ih =>
    simp only [Formula.renameMapped,VariableRenaming.lift_id,formula,ih σ same terms lists]
  | conj _ _ ih jh | disj _ _ ih jh | imp _ _ ih jh | iff _ _ ih jh =>
    simp only [Formula.renameMapped,formula,ih σ same terms lists,jh σ same terms lists]

variable {F : SortContext lang}

theorem fromSentence (s : Sentence lang) :
    formula (Formula.fromSentence (free := F) s) = formula s := by
  cases F with
  | nil => rfl
  | cons i F => exact free_ctx s VariableRenaming.empty (fun i => nomatch i)

theorem line_iff (p : OpenFormula lang F) :
    Accepted (formula p) ↔ ∃ s, ZFCthreeHuge s ∧ Formula.fromSentence s = p := by
  rw [accepted_iff]
  exact exists_congr fun s => and_congr_right fun _ => by rw [← LineCode.formula_eq,fromSentence]

end Q5Bounds.Q5.Lower.MatrixEval.RejectPath.TheoryCode
end
-- END Q5Bounds.Q5.Lower.TheoryCode

-- BEGIN Q5Bounds.Q5.Lower.TheoryClosure
section



/-! # Finite certificates that a sentence is outside the two ZF schemas

A rejecting table contains every instance generated by the formation
rules within a finite window. Omitting the proposed sentence then proves
failure. The code lost under a quantifier pays for one additional slot,
so no actual derivation can leave this window on the way to the root. -/
namespace Q5Bounds.Q5.Lower.MatrixEval.RejectPath.TheoryCode
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open WholenessProof (lang separation collection pureSentence choice)
open CodePair (join join_eq)
open LineCode (formula term args)
open Coding (pair num)

variable {M L n k d p q : Nat} {B A : Rows}

def rel (B : Rows) (n k d : Nat) := B (join k (join n d))
def ax (A : Rows) (n p : Nat) := A n p 0
def force (M : Nat) (B : Rows) (n k d p q : Nat) :=
  n+d+p < M → n+d+q < M → rel B n k d p q
def flag (M : Nat) (A : Rows) (n p : Nat) := n+p < M → ax A n p

def Rules (L M : Nat) (B : Rows) (k : Nat) : Prop :=
  ∀ n, n < L → ∀ d, d < L → ∀ i, i < L → ∀ j, j < L → ∀ u, u < L → ∀ v, v < L →
    force M B n k d 0 0 ∧
    (Slot n k d i j → Slot n k d u v →
      force M B n k d (eqAt i u) (eqAt j v) ∧ force M B n k d (memAt i u) (memAt j v)) ∧
    (rel B n k d i j → rel B n k d u v → force M B n k d (op 7 i u) (op 7 j v)) ∧
    (rel B n k (d+1) i j → force M B n k d (allAt i) (allAt j))

def Close (L M : Nat) (B A : Rows) : Prop :=
  ∀ n, n < L → ∀ p, p < L → ∀ q, q < L →
    (rel B n 0 0 p p → flag M A n (sepAt p)) ∧
    (rel B n 1 0 p q → flag M A n (collAt p q)) ∧
    (ax A (n+1) p → flag M A n (allAt p))

def Closed (L M : Nat) (B A : Rows) := Rules L M B 0 ∧ Rules L M B 1 ∧ Close L M B A

private theorem boundAll (p : Nat) : p+1 ≤ allAt p := by
  change _ ≤ Nat.pair 9 p
  have := Nat.add_le_pair 9 p
  omega

private theorem boundOp (a b : Nat) : a+b ≤ op 7 a b :=
  (Nat.add_le_pair ..).trans (Nat.right_le_pair ..)

private theorem boundEq (a b : Nat) : a+b ≤ eqAt a b :=
  (Nat.add_le_add (Nat.right_le_pair 0 a) (Nat.right_le_pair 0 b)).trans
    ((Nat.add_le_pair ..).trans (Nat.right_le_pair ..))

private theorem boundMem (a b : Nat) : a+b ≤ memAt a b :=
  (Nat.add_le_add (Nat.right_le_pair 0 a)
    ((Nat.right_le_pair 0 b).trans (Nat.left_le_pair _ 0))).trans
    ((Nat.add_le_pair ..).trans (Nat.right_le_pair ..))

theorem Rules.holds (r : Rules L M B k) (h : M < L) (g : Body n k d p q)
    (a : n+d+p < M) (b : n+d+q < M) : rel B n k d p q := by
  have hn : n < L := by omega
  have z : 0 < L := by omega
  induction g with
  | @bot d => exact (r n hn d (by omega) 0 z 0 z 0 z 0 z).1 a b
  | @eq d i j u v x y =>
    have := boundEq i u
    have := boundEq j v
    exact ((r n hn d (by omega) i (by omega) j (by omega) u (by omega) v
      (by omega)).2.1 x y).1 a b
  | @mem d i j u v x y =>
    have := boundMem i u
    have := boundMem j v
    exact ((r n hn d (by omega) i (by omega) j (by omega) u (by omega) v
      (by omega)).2.1 x y).2 a b
  | @imp d i j u v _ _ ih jh =>
    have := boundOp i u
    have := boundOp j v
    exact (r n hn d (by omega) i (by omega) j (by omega) u (by omega) v
      (by omega)).2.2.1 (ih (by omega) (by omega)) (jh (by omega) (by omega)) a b
  | @all d i j _ ih =>
    have := boundAll i
    have := boundAll j
    exact (r n hn d (by omega) i (by omega) j (by omega) 0 z 0 z).2.2.2
      (ih (by omega) (by omega)) a b

private theorem all_le (p : Nat) : p ≤ allAt p := Nat.right_le_pair ..
private theorem ex_le (p : Nat) : p ≤ someAt p := Nat.right_le_pair ..
private theorem left (k p q : Nat) : p ≤ op k p q :=
  (Nat.left_le_pair ..).trans (Nat.right_le_pair ..)
private theorem right (k p q : Nat) : q ≤ op k p q :=
  (Nat.right_le_pair ..).trans (Nat.right_le_pair ..)

private theorem boundSep (p : Nat) : p ≤ sepAt p := by
  unfold sepAt
  refine le_trans ?_ (all_le _)
  refine le_trans ?_ (ex_le _)
  refine le_trans ?_ (all_le _)
  refine le_trans ?_ (right ..)
  exact right ..

private theorem boundColl (p q : Nat) : p ≤ collAt p q ∧ q ≤ collAt p q := by
  unfold collAt
  constructor
  · refine le_trans ?_ (all_le _)
    refine le_trans ?_ (left ..)
    refine le_trans ?_ (all_le _)
    refine le_trans ?_ (right ..)
    exact ex_le _
  · refine le_trans ?_ (all_le _)
    refine le_trans ?_ (right ..)
    refine le_trans ?_ (ex_le _)
    refine le_trans ?_ (all_le _)
    refine le_trans ?_ (right ..)
    refine le_trans ?_ (ex_le _)
    exact right ..

theorem Closed.holds (r : Closed L M B A) (h : M < L) (g : Schema n p) (a : n+p < M) :
    ax A n p := by
  induction g with
  | @sep n p s =>
    have := boundSep p
    exact (r.2.2 n (by omega) p (by omega) 0 (by omega)).1
      (r.1.holds h s (by omega) (by omega)) a
  | @coll n p q s =>
    obtain ⟨u,v⟩ := boundColl p q
    exact (r.2.2 n (by omega) p (by omega) q (by omega)).2.1
      (r.2.1.holds h s (by omega) (by omega)) a
  | @close n p _ ih =>
    have := boundAll p
    exact (r.2.2 n (by omega) p (by omega) 0 (by omega)).2.2 (ih (by omega)) a

open Inst (seen)

def Missing (L p : Nat) : Prop :=
  ∃ M, M < L ∧ ∃ l, l < L ∧ ∃ c, c < L ∧ ∃ m, m < L ∧ p < M ∧
    Closed L M (seen L l c m 0) (seen L l c m 1) ∧ ¬ ax (seen L l c m 1) 0 p

theorem protected_schema (s : Schema 0 p) : ¬ Missing L p := by
  rintro ⟨_,h,_,_,_,_,_,_,size,r,m⟩
  exact m (r.holds h s (by omega))

end Q5Bounds.Q5.Lower.MatrixEval.RejectPath.TheoryCode
end
-- END Q5Bounds.Q5.Lower.TheoryClosure
