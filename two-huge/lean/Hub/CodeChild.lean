import Hub.ClassCost
import Hub.Bundle

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeChild
section



/-! # Looking up the induction hypothesis for a smaller number

The numerical membership law in the graph context applies to arbitrary
number variables, including indices supplied inside quantifiers.
-/
namespace Q5Bounds.Frontend.CodeInduction
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Proof
open RawAccessibleNames (guard)
variable {F : Ctx} {Γ : Assumptions F} {k : Nat}

open RawEventualStage (numeralLaw)

abbrev number (i : Variable F Kind.num) : Expr F .num := .fvar i
abbrev name (i : Variable F Kind.num) := nu (number i)

/-- The same fixed script works on the model's own numbers. The proof
of the inequality can itself have been computed in this branch. -/
theorem descend {d : Nat} (i j : Variable F Kind.num) (N : Ref Γ (numeralLaw F))
    (lt : Deduction Γ (numLess (number i) (number j)) k d) :
    Deduction Γ (member (name i) (name j)) (max k 7) (d+5) := by
  have spec : Deduction Γ ((member (name i) (name j)).iff
      (numeralMembers (name i) (number j))) 7 2 :=
    ((Deduction.hyp N).allEBound (name i)).allEBound (number j)
  have refl : Deduction Γ (.equal (name i) (name i)) 0 0 :=
    ⟨.eqRefl _,le_rfl,le_rfl⟩
  have witness : Deduction Γ (numeralMembers (name i) (number j))
      (max (max k 4) 2) (max d 1 + 1 + 1) :=
    Deduction.exIBound _ (number i) (refl.andI lt)
  have h : Deduction Γ (member (name i) (name j))
      (max (max (max k 4) 2) 7) (max (max d 1 + 1 + 1) 3 + 1) :=
    spec.backward.mp witness
  exact h.enlarge (by omega) (by omega)

/-- One common interface for the recursive calls of the verifier.
The caller can carry arbitrary parameters under the quantifier. -/
def below (x : Variable F Kind.raw) (p : Form (.raw :: F)) : Form F :=
  ((member top (.fvar (.there x))).imp p).forallFreeTop Kind.raw

theorem smaller {p : Form (.raw :: F)} (hp : formulaRank p ≤ k)
    (i j : Variable F Kind.num) (x : Variable F Kind.raw)
    (N : Ref Γ (numeralLaw F))
    (lt : Ref Γ (numLess (number i) (number j)))
    (eq : Ref Γ (.equal (name j) (.fvar x)))
    (ih : Ref Γ (below x p)) :
    Deduction Γ (p.instantiateFreeTop (name i)) (k+16) 16 := by
  have edge : Deduction Γ (member (name i) (.fvar x)) 7 6 :=
    (Deduction.hyp eq).eqSubstBound
      (.rel .member (.cons (nu (.fvar i)) (.cons (.bvar .here) .nil)))
      (descend i j N (.hyp lt))
  let r := (member top (.fvar (.there x))).imp p
  have use : Deduction Γ ((member (name i) (.fvar x)).imp (p.instantiateFreeTop (name i)))
      (max 0 (formulaRank r + 3)) 1 :=
    Deduction.allE (b := r) (.hyp ih) (name i)
  apply (use.mp edge).enlarge
  · simp only [r,member,formulaRank]
    omega
  · decide

private theorem inherited (j : Variable F Kind.num) (g : Ref Γ (guard (name j))) :
    Deduction Γ ((guard (name j)).conj ((children (H F)).instantiateFreeTop (name j)))
      (48 + 2 * F.length + 64) (48 + 2 * F.length + Γ.length + 66) := by
  let P := children (H F)
  have step : Deduction (scope Γ P) P 48 48 :=
    ((childGuards (Γ := Γ) P (k := 16) (by change 15 ≤ 16; decide)).weaken (H F)).enlarge
      le_rfl (by decide)
  have all := strong P (k := 48) (by change 15 ≤ 48; decide) step
  have a := Deduction.allE (b := (H F).imp (node P)) all (name j)
  apply (Deduction.mp (p := (H F).instantiateFreeTop (name j))
      (q := (node P).instantiateFreeTop (name j)) a (.hyp g)).enlarge
  · change max 0 (max _ (17 + 3)) ≤ _
    omega
  · omega

set_option maxHeartbeats 450000 in
/-- Downward closure of the hereditary numerical cut. This proof uses
the membership law and class comprehension, with no change to the
kernel's arithmetic induction scheme. -/
theorem cutDown {d : Nat} (i j : Variable F Kind.num) (N : Ref Γ (numeralLaw F))
    (g : Ref Γ (guard (name j)))
    (lt : Deduction Γ (numLess (number i) (number j)) k d) :
    Deduction Γ (guard (name i)) (max k (2 * F.length + 120))
      (max (d+6) (2 * F.length + Γ.length + 120)) := by
  have b := inherited j g
  let q := (member top (name (F := .raw :: F) (.there j))).imp (H F)
  have c := Deduction.allE (b := q) b.right (name i)
  apply (Deduction.mp (p := member (name i) (name j)) (q := guard (name i)) c
    (descend i j N lt)).enlarge
  · have sub : formulaRank ((children (H F)).instantiateFreeTop (name j)) =
        formulaRank (children (H F)) := formulaRank_subst _ _
    simp only [q,formulaRank,sub,rank_children,member]
    simp only [H,rank_guard]
    omega
  · omega

end Q5Bounds.Frontend.CodeInduction
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeChild

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRootTerms
section


/-! Arithmetic of the verifier, in open numerical terms. In particular
the two arms of `pair` coincide with the two clauses of
`MatrixEval.Limited.operation` and use the same witness bound. -/
namespace Q5Bounds.Frontend.CodeInduction.Root
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive

abbrev Num (F : Ctx) := Expr F .num
variable {F : Ctx}

def zero : Num F := .app (σ := language) .zero .nil
def succ (x : Num F) : Num F := .app (σ := language) .succ (.cons x .nil)
def plus (x y : Num F) : Num F := .app (σ := language) .add (.cons x (.cons y .nil))
def times (x y : Num F) : Num F := .app (σ := language) .mul (.cons x (.cons y .nil))

def lt (x y : Num F) : Form F :=
  .existsE .num (.equal (.app (σ := language) .add (.cons (x.weakenBound Kind.num)
    (.cons (.app (σ := language) .succ (.cons (.bvar .here) .nil)) .nil)))
    (y.weakenBound Kind.num))

def pair (x y z : Num F) : Form F := .conj
  ((lt x y).imp (.equal (plus (times y y) x) z))
  ((lt x y).neg.imp (.equal (plus (plus (times x x) x) y) z))

def cap (x y : Num F) : Num F :=
  succ (plus (plus (times x x) (times y y)) (plus (times x y) (plus x y)))

def limit (a b c d e : Num F) : Num F := succ (plus (plus a b) (plus c (plus d e)))

end Q5Bounds.Frontend.CodeInduction.Root
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRootTerms

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInput
section



namespace Q5Bounds.Frontend.CodeInduction
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Proof

variable {F : Ctx} {Γ : Assumptions F} {k : Nat}

theorem run (p : Form (.raw :: F)) (hp : formulaRank p ≤ k)
    (step : Deduction (scope Γ p) p k k)
    (x : Raw F) (g : Ref Γ ((H F).instantiateFreeTop x))
    {q : Form F} (hq : formulaRank q ≤ k)
    (out : Deduction ((node p).instantiateFreeTop x :: Γ) q k k) :
    Deduction Γ q (k + 2 * F.length + 96) (k + 2 * F.length + Γ.length + 96) := by
  have a := Deduction.allE (b := (H F).imp (node p)) (strong p hp step) x
  have b := Deduction.mp (p := (H F).instantiateFreeTop x)
    (q := (node p).instantiateFreeTop x) a (.hyp g)
  apply (b.cut out).enlarge
  · have rn : formulaRank ((node p).instantiateFreeTop x) = formulaRank (node p) :=
      formulaRank_subst (node p) _
    simp only [formulaRank,rn]
    simp only [formulaRank,node,H,rank_guard]
    omega
  · omega

end Q5Bounds.Frontend.CodeInduction
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInput

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeNumbers
section



/-! # Strong induction on the model's own guarded numerical codes

An open predicate may mention parameters of any sort. The argument
of the raw induction is a name x. Its assertion says that the
predicate holds for every number i with ν(i) = x.
-/
namespace Q5Bounds.Frontend.CodeInduction
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Proof
open RawAccessibleNames (guard)
variable {F : Ctx} {Γ : Assumptions F} {k : Nat}

open RawEventualStage (numeralLaw)
namespace Numeric

abbrev Pred (F : Ctx) := Form (.num :: F)
def keep (s : Kind) (P : Pred F) : Pred (s :: F) :=
  P.renameFree (VariableRenaming.lift (VariableRenaming.weaken s))

def same (F : Ctx) : Form (.num :: .raw :: F) := .equal (name .here) (.fvar (.there .here))
def atRaw (P : Pred F) : Form (.raw :: F) :=
  ((same F).imp (keep .raw P)).forallFreeTop Kind.num
def previous (P : Pred F) : Form (.num :: F) :=
  ((numLess top (.fvar (.there .here))).imp (keep .num P)).forallFreeTop Kind.num
def step (P : Pred F) : Form F :=
  ((guard (name .here)).imp ((previous P).imp P)).forallFreeTop Kind.num

theorem keep_rank (s : Kind) (P : Pred F) : formulaRank (keep s P) = formulaRank P := by
  simp only [keep,Formula.renameFree,Renaming.free,Formula.rename]
  rw [← Formula.substituteMapped_of_renaming _ P]
  exact formulaRank_subst P (Substitution.free_map (VariableSubstitution.of_renaming (VariableRenaming.lift (VariableRenaming.weaken s))))

theorem keep_atRaw (P : Pred F) (s : Kind) :
    underParam s (atRaw P) = atRaw (keep s P) := by
  unfold underParam atRaw
  rw [rename_forall]
  change Formula.forallFreeTop (σ := language) Kind.num ((same _).imp
    ((keep .raw P).renameFree (VariableRenaming.lift
      (VariableRenaming.lift (VariableRenaming.weaken s))))) = _
  simp only [keep, Formula.renameFree, Renaming.free, Formula.rename, Formula.renameMapped_comp]
  congr 4
  funext _ i
  cases i <;> rfl

theorem keep_previous (P : Pred F) (s : Kind) :
    keep s (previous P) = previous (keep s P) := by
  unfold keep previous
  rw [rename_forall]
  change Formula.forallFreeTop (σ := language) Kind.num ((numLess top (.fvar (.there .here))).imp
    ((keep .num P).renameFree (VariableRenaming.lift (VariableRenaming.lift (VariableRenaming.weaken s))))) = _
  simp only [keep,Formula.renameFree,Renaming.free,Formula.rename,Formula.renameMapped_comp]
  congr 4
  funext _ i
  cases i <;> rfl

theorem weaken_step (P : Pred F) (s : Kind) :
    (step P).weakenFree s = step (keep s P) := by
  unfold step
  rw [weaken_forall]
  change Formula.forallFreeTop (σ := language) Kind.num
    ((guard (name .here)).imp ((keep s (previous P)).imp (keep s P))) = _
  rw [keep_previous]

theorem keep_cancel (P : Pred F) :
    (keep .num P).instantiateFreeTop top = P := by
  simp only [keep,Formula.renameFree,Renaming.free,Formula.rename,Formula.instantiateFreeTop,
    Formula.substitute,Substitution.instantiateFreeTop]
  rw [← Formula.substituteMapped_of_renaming _ P, Formula.substituteMapped_comp]
  convert Formula.substituteMapped_id P using 2 <;> funext _ i <;> cases i <;> rfl

private noncomputable def liftRef {p : Form F} (s : Kind) (i : Ref Γ p) : Ref (liftHyps s Γ) (p.weakenFree s) := by
  induction i with
  | here => exact .here
  | there _ ih => exact .there ih

private def hit (i : Variable F Kind.num) : Pred F :=
  .equal (name .here) (name (.there i))

private theorem openAt (P : Pred F) (i : Variable F Kind.num) :
    (atRaw P).instantiateFreeTop (name i) = ((hit i).imp P).forallFreeTop Kind.num := by
  simp only [atRaw,keep,Formula.instantiateFreeTop,Formula.forallFreeTop,Formula.abstractFreeTop,
    Formula.renameFree,Renaming.free,Formula.rename,Substitution.abstractFreeTop,
    Formula.substitute,Substitution.instantiateFreeTop,Formula.substituteMapped]
  rw [← Formula.substituteMapped_of_renaming _ P]
  simp only [Formula.substituteMapped_comp]
  congr 2
  congr 1
  funext _ j
  cases j <;> rfl

theorem read {d : Nat} {P : Pred F} (hp : formulaRank P ≤ k) (i : Variable F Kind.num)
    (e : Deduction Γ ((atRaw P).instantiateFreeTop (name i)) (k+32) d) :
    Deduction Γ (P.instantiateFreeTop (number i)) (k+32) (d+2) := by
  rw [openAt] at e
  have h := Deduction.allE (b := (hit i).imp P) e (number i)
  have e0 : Deduction Γ (Formula.equal (name i) (name i)) 0 0 := ⟨.eqRefl _,le_rfl,le_rfl⟩
  have a := Deduction.mp (p := Formula.equal (name i) (name i))
    (q := P.instantiateFreeTop (number i)) h e0
  apply a.enlarge
  · simp only [formulaRank,hit]; omega
  · omega

private theorem retain {x : Variable F Kind.raw} (s : Kind) (P : Pred F) :
    (below x (node (atRaw P))).weakenFree s =
      below (.there x) (node (atRaw (keep s P))) := by
  unfold below
  rw [weaken_forall]
  change Formula.forallFreeTop (σ := language) Kind.raw
    ((member top (.fvar (.there (.there x)))).imp (node (underParam s (atRaw P)))) = _
  rw [keep_atRaw]

private theorem raw_rank (P : Pred F) : formulaRank (atRaw P) ≤ formulaRank P + 4 := by
  rw [atRaw,formulaRank_all,formulaRank,keep_rank]
  simp only [same,formulaRank]
  omega

private theorem node_rank (P : Pred F) : formulaRank (node (atRaw P)) ≤ formulaRank P + 16 := by
  have h := raw_rank P
  simp only [node,H,formulaRank,rank_guard]
  omega

private theorem guardAt (j : Variable F Kind.num) (x : Variable F Kind.raw)
    (eq : Ref Γ (.equal (name j) (.fvar x))) (g : Ref Γ (guard (.fvar x))) :
    Deduction Γ (guard (name j)) 16 5 := by
  have a : Deduction Γ (.equal (name j) (name j)) 0 0 := ⟨.eqRefl _,le_rfl,le_rfl⟩
  have e : Deduction Γ (.equal (.fvar x) (name j)) 4 2 :=
    (Deduction.hyp eq).eqSubstBound (.equal (.bvar .here) (nu (.fvar j))) a
  obtain ⟨r,rr,rh⟩ := e
  let b : Proof Γ ((H F).instantiateFreeTop (.fvar x)) := .hyp g
  refine ⟨r.eqSubst (H F) b,?_,?_⟩
  · erw [rank_eqSubst]
    change max 0 (max r.rank (11+4)) ≤ _
    omega
  · erw [height_eqSubst]
    change max 0 (r.height+1) + 1 ≤ _
    omega

private theorem smallerAt (P : Pred F) (hp : formulaRank P ≤ k)
    (i j : Variable F Kind.num) (x : Variable F Kind.raw)
    (N : Ref Γ (numeralLaw F))
    (lt : Ref Γ (numLess (number i) (number j)))
    (eq : Ref Γ (.equal (name j) (.fvar x)))
    (ih : Ref Γ (below x (node (atRaw P)))) :
    Deduction Γ (P.instantiateFreeTop (number i)) (k+32) 19 := by
  have a := smaller (p := node (atRaw P))
    ((node_rank P).trans (Nat.add_le_add_right hp _)) i j x N lt eq ih
  have b := Deduction.right (p := guard (name i))
    (q := (atRaw P).instantiateFreeTop (name i)) a
  apply read hp i
  apply b.enlarge
  · have h := raw_rank P
    have he : formulaRank ((atRaw P).instantiateFreeTop (name i)) = formulaRank (atRaw P) :=
      formulaRank_subst _ _
    simp only [formulaRank,rank_guard,he]
    omega
  · decide

set_option maxHeartbeats 650000 in
private theorem history {P : Pred F} (hp : formulaRank P ≤ k)
    (N : Ref Γ (numeralLaw F)) :
    Deduction (same F :: liftHyps .num (scope Γ (atRaw P)))
      (previous (keep .raw P)) (k+32) 21 := by
  let Q := keep .raw P
  let B := same F :: liftHyps .num (scope Γ (atRaw P))
  let lt : Form (.num :: .num :: .raw :: F) := numLess top (.fvar (.there .here))
  let C := lt :: liftHyps .num B
  have nx : Ref (scope Γ (atRaw P)) (numeralLaw _) := .there (.there (liftRef .raw N))
  have ny : Ref B (numeralLaw _) := .there (liftRef .num nx)
  have N' : Ref C (numeralLaw _) := .there (liftRef .num ny)
  have h : Ref (scope Γ (atRaw P)) (below .here (node (atRaw Q))) := by
    have eq : children (node (atRaw P)) = below .here (node (atRaw Q)) := by
      change below .here (node (underParam .raw (atRaw P))) = _
      rw [keep_atRaw]
    rw [← eq]
    exact .there .here
  have h₁ : Ref B (below (.there .here) (node (atRaw (keep .num Q)))) := by
    rw [← retain]
    exact .there (liftRef _ h)
  have h₂ : Ref C (below (.there (.there .here)) (node (atRaw (keep .num (keep .num Q))))) := by
    rw [← retain]
    exact .there (liftRef _ h₁)
  have hk : formulaRank (keep .num (keep .num Q)) ≤ k := by
    unfold Q
    rwa [keep_rank,keep_rank,keep_rank]
  have c := smallerAt (Γ := C) (keep .num (keep .num Q)) hk .here (.there .here) (.there (.there .here)) N' .here (.there .here) h₂
  rw [keep_cancel] at c
  apply (Deduction.allI (Deduction.intro (p := lt) c)).enlarge
  · have lr : formulaRank lt = 0 := rfl
    simp only [Q,keep_rank,formulaRank,lr]
    omega
  · decide

private theorem rank_previous (P : Pred F) : formulaRank (previous P) ≤ formulaRank P + 5 := by
  rw [previous,formulaRank_all,formulaRank,keep_rank]
  change max 0 (formulaRank P + 1) + 1 + 2 ≤ _
  omega

private theorem useStep (P : Pred F) (hp : formulaRank P ≤ k)
    (prem : Deduction Γ (step P) k k) :
    Deduction (liftHyps .num Γ)
      ((guard (name .here)).imp ((previous P).imp P)) (k+32) (k+2) := by
  obtain ⟨d,r,h⟩ := prem
  let p := (guard (name (F := .num :: F) .here)).imp ((previous P).imp P)
  refine ⟨allEHere (p := p) (d.lift .num),?_,?_⟩
  · erw [rank_allEHere,rank_lift]
    have u := rank_previous P
    simp only [formulaRank,rank_guard]
    omega
  · erw [height_allEHere,height_lift]
    omega

theorem rawStep (P : Pred F) (hp : formulaRank P ≤ k) (N : Ref Γ (numeralLaw F))
    (prem : Deduction Γ (step P) k k) :
    Deduction (scope Γ (atRaw P)) (atRaw P) (k+40) (k+40) := by
  let Q := keep .raw P
  have hq : formulaRank Q ≤ k := by unfold Q; rwa [keep_rank]
  have w := prem.lift .raw
  rw [weaken_step] at w
  have u : Deduction (scope Γ (atRaw P)) (step Q) (k+3) (k+3) :=
    ((w.weaken _).weaken _).enlarge (by omega) le_rfl
  have d := (useStep Q (hq.trans (by omega : k ≤ k+3)) u).weaken (same F)
  have g := guardAt (Γ := same F :: liftHyps .num (scope Γ (atRaw P)))
    .here (.there .here) .here (.there .here)
  have h := history hp N
  have c := (d.mp g).mp h
  apply (Deduction.allI (Deduction.intro c)).enlarge
  · simp only [same,formulaRank]
    omega
  · omega

/-- Strong induction with arbitrary class and graph parameters, restricted
to a guarded input. The step uses ordinary numerical order throughout.
No conversion of the formula P or its parameters is charged to a caller. -/
theorem applyAt (P : Pred F) (hp : formulaRank P ≤ k) (N : Ref Γ (numeralLaw F))
    (prem : Deduction Γ (step P) k k) (i : Variable F .num) (g : Ref Γ (guard (name i))) :
    Deduction Γ (P.instantiateFreeTop (number i)) (k+2*F.length+136)
      (k+2*F.length+Γ.length+136) := by
  have h := rawStep P hp N prem
  have hr := raw_rank P
  have rank : formulaRank (P.instantiateFreeTop (number i)) = formulaRank P := formulaRank_subst _ _
  have r : Deduction ((node (atRaw P)).instantiateFreeTop (name i) :: Γ)
      (P.instantiateFreeTop (number i)) (k+32) 3 := by
    apply read hp i (d := 1)
    apply (Deduction.right (p := guard (name i)) (q := (atRaw P).instantiateFreeTop (name i))
      (Deduction.hyp .here)).enlarge
    · have he : formulaRank ((atRaw P).instantiateFreeTop (name i)) = formulaRank (atRaw P) :=
        formulaRank_subst _ _
      simp only [formulaRank,rank_guard,he]
      omega
    · decide
  have main := run (k := k+40) (atRaw P) (by omega) h (name i) g (q := P.instantiateFreeTop (number i))
    (by omega) (r.enlarge (by omega) (by omega))
  exact main.enlarge (by omega) (by omega)
end Numeric
end Q5Bounds.Frontend.CodeInduction
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeNumbers

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeAll
section



namespace Q5Bounds.Frontend.CodeInduction
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Proof
open RawAccessibleNames (guard)
open RawEventualStage (numeralLaw)

variable {F : Ctx} {Γ : Assumptions F} {k d : Nat}

namespace Numeric
variable {P : Pred F}

def valid (P : Pred F) : Form F :=
  ((guard (name .here)).imp P).forallFreeTop Kind.num

abbrev hypotheses (Γ : Assumptions F) (P : Pred F) :=
  previous P :: guard (name .here) :: liftHyps .num Γ

theorem valid_rank (P : Pred F) : formulaRank (valid P) ≤ formulaRank P + 14 := by
  simp only [valid,formulaRank_all,formulaRank,rank_guard]
  omega

private noncomputable def shift {p : Form F} (s : Kind) (a : Ref Γ p) :
    Ref (liftHyps s Γ) (p.weakenFree s) := by
  induction a with
  | here => exact .here
  | there _ ih => exact .there ih

private theorem closeStep (hp : formulaRank P ≤ k)
    (body : Deduction (hypotheses Γ P) P k k) :
    Deduction Γ (step P) (k+20) (k+20) := by
  apply (Deduction.allI (Deduction.intro (Deduction.intro body))).enlarge
  · have h : formulaRank (previous P) ≤ k+4 := by
      rw [previous,formulaRank_all,formulaRank,keep_rank]
      change max 0 (formulaRank P + 1) + 1 + 2 ≤ _
      omega
    simp only [formulaRank,rank_guard]
    omega
  · omega

theorem allIndices (hp : formulaRank P ≤ k)
    (N : Ref Γ (numeralLaw F)) (body : Deduction (hypotheses Γ P) P k k) :
    Deduction Γ (valid P) (k+2*F.length+164) (k+2*F.length+Γ.length+164) := by
  let Δ := guard (name (F:=.num :: F) .here) :: liftHyps .num Γ
  have N' : Ref Δ (numeralLaw _) := .there (shift .num N)
  have s := (closeStep hp body).lift .num
  rw [weaken_step] at s
  have t : Deduction Δ (step (keep .num P)) (k+22) (k+22) :=
    (s.weaken _).enlarge (by omega) le_rfl
  have h : formulaRank (keep .num P) ≤ k+22 := by rw [keep_rank]; omega
  have result := applyAt (keep .num P) h N' t .here .here
  rw [keep_cancel] at result
  have len : Δ.length = Γ.length+1 := by simp [Δ,liftHyps]
  apply (Deduction.allI (Deduction.intro result)).enlarge
  · simp only [formulaRank,rank_guard,List.length_cons]
    omega
  · rw [len,List.length_cons]
    omega

def upTo (i j : Variable F Kind.num) : Form F :=
  (numLess (number i) (number j)).disj (.equal (number j) (number i))

/-- The root code can coincide with the request. Only an actual descent
uses downward closure of the numerical cut. -/
theorem guardedRoot (i j : Variable F Kind.num)
    (N : Ref Γ (numeralLaw F)) (g : Ref Γ (guard (name j)))
    (h : Deduction Γ (upTo i j) k d) :
    Deduction Γ (guard (name i)) (max k (2*F.length+128))
      (max (d+1) (2*F.length+Γ.length+128)) := by
  let l := numLess (number i) (number j)
  let e := Formula.equal (number j) (number i)
  have a := cutDown (Γ := l :: Γ) i j (.there N) (.there g) (Deduction.hyp .here)
  have b : Deduction (e :: Γ) (guard (name i)) 15 2 :=
    (Deduction.hyp (p := e) .here).eqSubstBound (guard (name (F := .num :: F) .here)).abstractFreeTop
      (.hyp (.there g))
  change Deduction Γ (l.disj e) k d at h
  obtain ⟨t,hr,ht⟩ := h
  obtain ⟨u,ur,ut⟩ := a
  obtain ⟨v,vr,vt⟩ := b
  refine ⟨t.orE u v,?_,?_⟩
  · have hrank : formulaRank l = 0 := rfl
    have erank : formulaRank e = 0 := rfl
    simp only [orE,Proof.rank,formulaRank,rank_guard,hrank,erank]
    omega
  · simp only [orE,height]
    rw [List.length_cons] at ut
    omega

end Numeric
end Q5Bounds.Frontend.CodeInduction
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeAll

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeTuple
section


/-! # Opening a decoder in an existing proof context

The decoder witnesses may depend on the request. Only the answer
formula and old assumptions must be independent of them.
-/
namespace Q5Bounds.Frontend.CodeInduction.Telescope
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Proof
open GraphKit (quantify)
variable {F : Ctx} {Γ : Assumptions F} {k d : Nat}

def lift (p : Form F) : (B : Ctx) → Form (B ++ F)
  | [] => p
  | s :: B => (lift p B).weakenFree s

def extend (Γ : Assumptions F) : (B : Ctx) → Assumptions (B ++ F)
  | [] => Γ
  | s :: B => liftHyps s (extend Γ B)

def witnesses (F : Ctx) : (B : Ctx) → Form (B ++ F) → Form F
  | [], p => p
  | s :: B, p => witnesses F B (p.existsFreeTop s)

theorem rank_lift (q : Form F) (B : Ctx) : formulaRank (lift q B) = formulaRank q := by
  induction B with
  | nil => rfl
  | cons s B ih => rw [lift,formulaRank_weaken,ih]

theorem universal (B : Ctx) (p : Form (B ++ F)) (hp : formulaRank p ≤ k)
    (body : Deduction (extend Γ B) p k d) :
    Deduction Γ (quantify F B p) (k+2*B.length) (d+B.length) := by
  induction B generalizing k d with
  | nil => exact body.enlarge (by simp) (by simp)
  | cons s B ih =>
    have rank : formulaRank (p.forallFreeTop s) ≤ k+2 := by rw [formulaRank_all]; omega
    have inner : Deduction (extend Γ B) (p.forallFreeTop s) (k+2) (d+1) :=
      (Deduction.allI (s := s) body).enlarge (by omega) le_rfl
    apply (ih _ rank inner).enlarge <;> rw [List.length_cons] <;> omega

private theorem collapse (q : Form F) (hq : formulaRank q + 1 ≤ k)
    (B : Ctx) (p : Form (B ++ F)) (hp : formulaRank p ≤ k)
    (body : Deduction (extend Γ B) (p.imp (lift q B)) (k+4) d) :
    Deduction Γ ((witnesses F B p).imp q) (k+4) (d+2*B.length) := by
  induction B generalizing d with
  | nil => exact body.enlarge le_rfl (by simp)
  | cons s B ih =>
    change Deduction (liftHyps s (extend Γ B)) (p.imp ((lift q B).weakenFree s)) (k+4) d at body
    obtain ⟨a,ar,ah⟩ := body
    have r : formulaRank (p.existsFreeTop s) ≤ k := by
      have h : sortRank s ≤ 1 := by cases s <;> decide
      rw [formulaRank_ex]
      omega
    have inner : Deduction (extend Γ B) ((p.existsFreeTop s).imp (lift q B)) (k+4) (d+2) := by
      refine ⟨.mp (.logical (.exists_elimination s p (lift q B))) (.allI a),?_,?_⟩
      · have h : sortRank s ≤ 1 := by cases s <;> decide
        simp only [Proof.rank,formulaRank_all,formulaRank_ex,formulaRank,formulaRank_weaken,rank_lift]
        omega
      · simp only [Proof.height,Nat.max_zero]
        omega
    apply (ih _ r inner).enlarge le_rfl
    rw [List.length_cons]; omega

theorem consume (q : Form F) (hq : formulaRank q + 1 ≤ k)
    (B : Ctx) (p : Form (B ++ F)) (hp : formulaRank p ≤ k)
    (producer : Deduction Γ (witnesses F B p) k d)
    (body : Deduction (p :: extend Γ B) (lift q B) k d) :
    Deduction Γ q (k+4) (d+2*B.length+2) := by
  have useD : Deduction (extend Γ B) (p.imp (lift q B)) (k+4) (d+1) := by
    apply body.intro.enlarge _ le_rfl
    rw [formulaRank,rank_lift]
    omega
  exact ((collapse q hq B p hp useD).mp producer).enlarge (by omega) (by omega)

end Q5Bounds.Frontend.CodeInduction.Telescope
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeTuple
