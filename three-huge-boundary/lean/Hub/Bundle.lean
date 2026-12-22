import Hub.LogicCost
import Q5Bounds.Q5.Lower.GraphBundle
import Hub.Meter
import Q5Bounds.Q5.Lower.GraphTests
import Q5Bounds.Compiler.Calculus
import Hub.ContextProof
import Q5Bounds.Q5.Lower.GraphEntry

-- BEGIN Q5Bounds.Q5.Lower.Frontend.Bundle
section



/-! Project graph tests from the *same* tuple of cutoff and graph
witnesses. Asking for a test is indexed by its position in the list.
The branch height charge is linear in the distance to the test. -/
namespace Q5Bounds.Frontend.Proof
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open GraphKit (Test bundle)
variable {Γ : Assumptions GraphSetup.names} {ts : List Test}

def initialFacts (d : Proof Γ (bundle ts)) : Proof Γ GraphKit.initial := by
  induction ts with
  | nil => exact d
  | cons t ts ih => exact ih d.right

def testAt (d : Proof Γ (bundle ts)) (i : Fin ts.length) :
    Proof Γ (ts.get i).statement := by
  induction ts with
  | nil => exact Fin.elim0 i
  | cons t ts ih =>
    refine Fin.cases d.left (fun j => ih d.right j) i

@[simp] theorem height_initialFacts (d : Proof Γ (bundle ts)) :
    d.initialFacts.height = d.height + ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change (initialFacts (ts := ts) d.right).height = _
    erw [ih,height_right,List.length_cons]
    exact Nat.add_right_comm _ 1 _ |>.trans (Nat.add_assoc ..)

theorem height_testAt (d : Proof Γ (bundle ts)) (i : Fin ts.length) :
    (d.testAt i).height = d.height + i.val + 1 := by
  induction ts with
  | nil => exact Fin.elim0 i
  | cons t ts ih =>
    cases i using Fin.cases with
    | zero => exact height_left (p := t.statement) (q := bundle ts) d
    | succ j =>
      change (testAt (ts := ts) d.right j).height = d.height + (j.val + 1) + 1
      erw [ih,height_right]
      exact congrArg (· + 1) ((Nat.add_right_comm _ 1 _).trans (Nat.add_assoc ..))

private theorem projectRight {p q : Form GraphSetup.names} (d : Proof Γ (p.conj q)) :
    max d.right.rank (formulaRank q + 2) ≤ max d.rank (formulaRank (p.conj q) + 2) := by
  simp only [rank_right,formulaRank]
  omega

private theorem projectLeft {p q : Form GraphSetup.names} (d : Proof Γ (p.conj q)) :
    d.left.rank ≤ max d.rank (formulaRank (p.conj q) + 2) := by
  simp only [rank_left,formulaRank]
  omega

theorem rank_initialFacts (d : Proof Γ (bundle ts)) :
    d.initialFacts.rank ≤ max d.rank (formulaRank (bundle ts) + 2) := by
  induction ts with
  | nil => exact Nat.le_max_left _ _
  | cons t ts ih =>
    change (initialFacts (ts := ts) d.right).rank ≤ _
    refine (ih d.right).trans ?_
    exact projectRight (p := t.statement) (q := bundle ts) d

theorem rank_testAt (d : Proof Γ (bundle ts)) (i : Fin ts.length) :
    (d.testAt i).rank ≤ max d.rank (formulaRank (bundle ts) + 2) := by
  induction ts with
  | nil => exact Fin.elim0 i
  | cons t ts ih =>
    cases i using Fin.cases with
    | zero =>
      change (left (p := t.statement) (q := bundle ts) d).rank ≤ _
      exact projectLeft (p := t.statement) (q := bundle ts) d
    | succ j =>
      change (testAt (ts := ts) d.right j).rank ≤ _
      refine (ih d.right j).trans ?_
      exact projectRight (p := t.statement) (q := bundle ts) d

end Q5Bounds.Frontend.Proof
end
-- END Q5Bounds.Q5.Lower.Frontend.Bundle

-- BEGIN Q5Bounds.Q5.Lower.Frontend.Instantiate
section



/-! Simultaneous instantiation of a graph test, keeping the original
parameters and hypotheses fixed. -/
namespace Q5Bounds.Frontend
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open GraphKit (quantify before after)
variable {F G U : Ctx} {s : Kind} {Γ : Assumptions F}

def fill : {U : Ctx} → Actual U F → Actual (U ++ F) F
  | [], _ => fun j => .fvar j
  | _ :: _, σ => fun j => match j with
    | .here => σ .here
    | .there k => fill (fun i => σ (.there i)) k

theorem fill_before (σ : Actual U F) (i : Variable U s) :
    fill σ (before F i) = σ i := by
  induction i with
  | here => rfl
  | there i ih => exact ih (fun k => σ (.there k))

theorem fill_after (σ : Actual U F) (i : Variable F s) :
    fill σ (after U i) = Term.fvar i := by
  induction U with
  | nil => rfl
  | cons u U ih => exact ih (fun k => σ (.there k))

theorem inst_subst (P : Form U) (ρ : Actual U G) (σ : Actual G F) :
    (inst P ρ).substituteFree σ =
      inst P (fun i => (ρ i).substituteMapped VariableSubstitution.boundId σ) := by
  simp only [inst,Formula.substituteFree,Formula.substitute,Substitution.free_map]
  rw [Formula.substituteMapped_comp]
  congr 1

private def lifts (Γ : Assumptions F) : (U : Ctx) → Assumptions (U ++ F)
  | [] => Γ
  | i :: U => liftHyps i (lifts Γ U)

private theorem restore (Γ : Assumptions F) (σ : Actual U F) :
    (lifts Γ U).map (fun a => a.substituteFree (fill σ)) = Γ := by
  induction U with
  | nil =>
    change Γ.map (fun a => a.substituteMapped VariableSubstitution.boundId VariableSubstitution.freeId) = Γ
    simp
  | cons s U ih =>
    simp only [lifts,liftHyps,List.map_map]
    refine Eq.trans ?_ (ih (fun i => σ (.there i)))
    apply congrArg (fun f => List.map f (lifts Γ U))
    funext a
    change (a.weakenFree s).substituteFree (fill σ) = _
    rw [show a.weakenFree s = inst a (VariableSubstitution.of_renaming (VariableRenaming.weaken s))
      from (Formula.substituteMapped_of_renaming (VariableRenaming.weaken s) a).symm,inst_subst]
    rfl

namespace Proof

private def reopen (U : Ctx) (P : Form (U ++ F)) (d : Proof Γ (quantify F U P)) :
    Proof (lifts Γ U) P := by
  induction U with
  | nil => exact d
  | cons i U ih =>
    exact allEHere (p := P) ((ih (P.forallFreeTop i) d).lift i)

def specialise (U : Ctx) (P : Form (U ++ F)) (σ : Actual U F)
    (d : Proof Γ (quantify F U P)) : Proof Γ (P.substituteFree (fill σ)) :=
  restore Γ σ ▸ subst (fill σ) (reopen U P d)

private theorem reopen_cost (U : Ctx) (P : Form (U ++ F)) (d : Proof Γ (quantify F U P)) :
    (reopen U P d).height = d.height + 2 * U.length ∧
    (reopen U P d).rank ≤ max d.rank (formulaRank P + 2 * U.length + 1) := by
  induction U with
  | nil => exact ⟨rfl, Nat.le_max_left _ _⟩
  | cons i U ih =>
    let t := reopen U (P.forallFreeTop i) d
    obtain ⟨h, r⟩ := ih (P.forallFreeTop i) d
    rw [formulaRank_all] at r
    change (allEHere (p := P) (t.lift i)).height = _ ∧ (allEHere (p := P) (t.lift i)).rank ≤ _
    rw [height_allEHere, height_lift, rank_allEHere, rank_lift, List.length_cons]
    change t.height = d.height + _ at h
    change t.rank ≤ max d.rank _ at r
    omega

private theorem metrics_cast {Δ : Assumptions F} {p : Form F} (e : Δ = Γ) (d : Proof Δ p) :
    (e ▸ d : Proof Γ p).height = d.height ∧ (e ▸ d : Proof Γ p).rank = d.rank := by
  cases e
  exact ⟨rfl, rfl⟩

theorem specialise_cost (U : Ctx) (P : Form (U ++ F)) (σ : Actual U F)
    (d : Proof Γ (quantify F U P)) :
    (specialise U P σ d).height = d.height + 2 * U.length + 1 ∧
    (specialise U P σ d).rank ≤ max d.rank (formulaRank P + 2 * U.length + 1) := by
  have paid := metrics_cast (restore Γ σ) (subst (fill σ) (reopen U P d))
  unfold specialise
  rw [paid.1, paid.2, height, rank, (reopen_cost U P d).1]
  exact ⟨rfl, (reopen_cost U P d).2⟩

end Proof
end Q5Bounds.Frontend
end
-- END Q5Bounds.Q5.Lower.Frontend.Instantiate

-- BEGIN Q5Bounds.Q5.Lower.Frontend.Reflect
section


/-! # Substitution commutes with abstraction of a raw witness -/
namespace Q5Bounds.Frontend
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus
variable {F G : Ctx} {s : Kind}

private theorem abstractTerm (x : Expr F s) :
    (x.weakenFree Kind.raw).substituteMapped (VariableSubstitution.abstractBound (σ := language) Kind.raw)
      VariableSubstitution.abstractFreeTop = x.weakenBound Kind.raw := by
  induction x using Term.rec (motive_2 := fun k (a : Arguments language [] F k) =>
    (a.weakenFree Kind.raw).substituteMapped (VariableSubstitution.abstractBound (σ := language) Kind.raw)
      VariableSubstitution.abstractFreeTop = a.weakenBound Kind.raw) with
  | bvar i => cases i
  | fvar => rfl
  | app f a ih => exact congrArg (Term.app f) ih
  | nil => rfl
  | cons x a ih jh => exact congrArg₂ Arguments.cons ih jh

theorem subst_exists (P : Form (.raw :: G)) (σ : Actual G F) :
    inst (P.existsFreeTop Kind.raw) σ = (pullNext P σ).existsFreeTop Kind.raw := by
  simp only [inst,pullNext,Formula.substituteFree,Formula.existsFreeTop,Formula.abstractFreeTop,
    Formula.substitute,Substitution.abstractFreeTop,Substitution.free_map,Formula.substituteMapped]
  rw [Formula.substituteMapped_comp,Formula.substituteMapped_comp]
  congr 2
  funext i v
  cases v with
  | here => rfl
  | there v => exact (abstractTerm (σ v)).symm

end Q5Bounds.Frontend
end
-- END Q5Bounds.Q5.Lower.Frontend.Reflect

-- BEGIN Q5Bounds.Q5.Lower.Frontend.Costed
section




/-! # Composing priced deductions

The witnesses remain ordinary frontend proofs. Clients can compose
their bounds without unfolding the proof terms. A cut uses the larger
branch height plus introduction and application, even if the body
uses the assumption repeatedly.
-/
namespace Q5Bounds.Frontend.Source.Deduction
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Q5Bounds.Frontend.Proof
variable {F : Ctx} {Γ : Assumptions F} {p q : Form F}
  {k d r e : Nat} {s : Kind} {b : Form (s :: F)}

theorem hyp (i : Ref Γ p) : Deduction Γ p 0 0 :=
  ⟨.hyp i, le_rfl, le_rfl⟩

theorem weaken (a : Deduction Γ p k d) (q : Form F) :
    Deduction (q :: Γ) p k (d + 1) := by
  obtain ⟨t,tk,td⟩ := a
  exact ⟨t.weaken q,tk,Nat.succ_le_succ td⟩

theorem lift (a : Deduction Γ p k d) (s : Kind) :
    Deduction (liftHyps s Γ) (p.weakenFree s) k (d + 1) := by
  obtain ⟨t,tk,td⟩ := a
  exact ⟨t.lift s, (rank_lift s t).le.trans tk, (height_lift s t).le.trans (Nat.succ_le_succ td)⟩

theorem mp (f : Deduction Γ (p.imp q) k d) (a : Deduction Γ p r e) :
    Deduction Γ q (max r k) (max e d + 1) := by
  obtain ⟨t,tk,td⟩ := f
  obtain ⟨u,ur,ue⟩ := a
  exact ⟨t.mp u,max_le_max ur tk,Nat.succ_le_succ (max_le_max ue td)⟩

theorem intro (a : Deduction (p :: Γ) q k d) :
    Deduction Γ (p.imp q) (max k (formulaRank (p.imp q))) (d + 1) := by
  obtain ⟨t,tk,td⟩ := a
  exact ⟨t.intro, max_le_max tk le_rfl, Nat.succ_le_succ td⟩

theorem cut (a : Deduction Γ p r e) (body : Deduction (p :: Γ) q k d) :
    Deduction Γ q (max r (max k (formulaRank (p.imp q)))) (max e (d+1) + 1) :=
  body.intro.mp a

theorem allI (a : Deduction (liftHyps s Γ) b k d) :
    Deduction Γ (b.forallFreeTop s) (max k (formulaRank b + 2)) (d + 1) := by
  obtain ⟨t,tk,td⟩ := a
  refine ⟨.allI t,?_, Nat.succ_le_succ td⟩
  rw [rank,formulaRank_all]
  exact max_le_max tk le_rfl

theorem allE (a : Deduction Γ (b.forallFreeTop s) k d) (x : Expr F s) :
    Deduction Γ (b.instantiateFreeTop x) (max k (formulaRank b + 3)) (d + 1) := by
  obtain ⟨t,tk,td⟩ := a
  refine ⟨t.allE x,?_,?_⟩
  · rw [rank_allE]; exact max_le_max tk le_rfl
  · rw [height_allE]; exact Nat.succ_le_succ td

theorem exE (a : Deduction Γ (b.existsFreeTop s) k d)
    (body : Deduction (b :: liftHyps s Γ) (q.weakenFree s) r e) :
    Deduction Γ q (max k (max r (max (formulaRank b) (formulaRank q + 1) + 4)))
      (max d (e+3) + 1) := by
  obtain ⟨t,tk,td⟩ := a
  obtain ⟨u,ur,ue⟩ := body
  refine ⟨t.exE u,?_,?_⟩
  · rw [rank_exE]; exact max_le_max tk (max_le_max ur le_rfl)
  · rw [height_exE]; exact Nat.succ_le_succ (max_le_max td (Nat.add_le_add_right ue 3))

theorem andI (a : Deduction Γ p k d) (b : Deduction Γ q r e) :
    Deduction Γ (p.conj q) (max r (max k (formulaRank (p.imp (q.imp (p.conj q))))))
      (max e (d+1) + 1) := by
  obtain ⟨t,tk,td⟩ := a
  obtain ⟨u,ur,ue⟩ := b
  refine ⟨t.andI u,?_,?_⟩
  · rw [rank_andI]; exact max_le_max ur (max_le_max tk le_rfl)
  · rw [height_andI]; exact Nat.succ_le_succ (max_le_max ue (Nat.succ_le_succ td))

theorem backward (a : Deduction Γ (p.iff q) k d) :
    Deduction Γ (q.imp p) (max k (formulaRank ((p.iff q).imp (q.imp p)))) (d+1) := by
  obtain ⟨t,tk,td⟩ := a
  refine ⟨t.backward,?_,?_⟩
  · rw [rank_backward]; exact max_le_max tk le_rfl
  · rw [height_backward]; exact Nat.succ_le_succ td

theorem left (a : Deduction Γ (p.conj q) k d) :
    Deduction Γ p (max k (formulaRank ((p.conj q).imp p))) (d+1) := by
  obtain ⟨t,tk,td⟩ := a
  refine ⟨t.left,?_,?_⟩
  · rw [rank_left]; exact max_le_max tk le_rfl
  · rw [height_left]; exact Nat.succ_le_succ td

theorem right (a : Deduction Γ (p.conj q) k d) :
    Deduction Γ q (max k (formulaRank ((p.conj q).imp q))) (d+1) := by
  obtain ⟨t,tk,td⟩ := a
  refine ⟨t.right,?_,?_⟩
  · rw [rank_right]; exact max_le_max tk le_rfl
  · rw [height_right]; exact Nat.succ_le_succ td

variable {c : Formula language [s] F}

theorem allEBound (a : Deduction Γ (.forallE s c) k d) (x : Expr F s) :
    Deduction Γ (c.instantiateTop x) (max k (formulaRank c + 3)) (d+1) := by
  obtain ⟨t,tk,td⟩ := a
  refine ⟨t.allEBound x,?_,?_⟩
  · rw [rank_allEBound]; exact max_le_max tk le_rfl
  · rw [height_allEBound]; exact Nat.succ_le_succ td

theorem exIBound (c : Formula language [s] F) (x : Expr F s)
    (a : Deduction Γ (c.instantiateTop x) k d) :
    Deduction Γ (.existsE s c) (max k (max (sortRank s) (formulaRank c) + 2)) (d+1) := by
  obtain ⟨t,tk,td⟩ := a
  refine ⟨.exIBound c x t,?_,?_⟩
  · rw [rank_exIBound]; exact max_le_max tk le_rfl
  · rw [height_exIBound]; exact Nat.succ_le_succ td

theorem eqSubstBound {x y : Expr F s} (h : Deduction Γ (.equal x y) k d)
    (c : Formula language [s] F) (a : Deduction Γ (c.instantiateTop x) r e) :
    Deduction Γ (c.instantiateTop y) (max r (max k (formulaRank c + 4))) (max e (d+1) + 1) := by
  obtain ⟨t,tk,td⟩ := h
  obtain ⟨u,ur,ue⟩ := a
  refine ⟨t.eqSubstBound c u,?_,?_⟩
  · rw [rank_eqSubstBound]; exact max_le_max ur (max_le_max tk le_rfl)
  · rw [height_eqSubstBound]; exact Nat.succ_le_succ (max_le_max ue (Nat.succ_le_succ td))

end Q5Bounds.Frontend.Source.Deduction
end
-- END Q5Bounds.Q5.Lower.Frontend.Costed

-- BEGIN Q5Bounds.Q5.Lower.Frontend.Transfer
section


/-! # Pairing source and target assignments for graph slots -/
namespace Q5Bounds.Frontend
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus
open GraphEntry (slots atSlot)

variable {U F : Ctx}

private def paired : {U : Ctx} → Actual U F → Actual U F → Actual (slots U) F
  | [], _, _ => VariableSubstitution.empty
  | _ :: _, ρ, η =>
    VariableSubstitution.cons (ρ .here) (VariableSubstitution.cons (η .here)
      (paired (fun i => ρ (.there i)) (fun i => η (.there i))))

private theorem paired_at (ρ η : Actual U F) {s : Kind} (i : Variable U s) (b : Bool) :
    paired ρ η (atSlot b i) = if b then η i else ρ i := by
  induction i with
  | here => cases b <;> rfl
  | there i ih => exact ih (fun j => ρ (.there j)) (fun j => η (.there j))

end Q5Bounds.Frontend
end
-- END Q5Bounds.Q5.Lower.Frontend.Transfer

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeGraph
section







/-! # Graph tests in the positive branch

A single projection supplies each test in the graph scope. For an
application, open its quantified variables and simultaneously substitute
their values in the input scope. These values can depend on the input.
-/
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Critical
open Q5Bounds.Q5 Q5Bounds.Q5.Lower GraphKit
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open GraphSetup (names)
open Uniform (inputScope)

variable {t : Test}

private theorem bundleRank : formulaRank (bundle (standard requests)) + 1 ≤ 5960 :=
  (GraphKit.rank_le _).trans setupCost

private theorem projection (ts : List Test) (i : Fin ts.length) :
    Deduction (assumptions ts) (ts.get i).statement
      (formulaRank (bundle ts) + 2) (i.val + 1) := by
  let d : Proof (assumptions ts) (bundle ts) := .hyp .here
  refine ⟨d.testAt i,(d.rank_testAt i).trans (max_le (Nat.zero_le _) le_rfl),?_⟩
  rw [Proof.height_testAt]
  exact (congrArg (· + 1) (Nat.zero_add _)).le

private theorem paid {ts : List Test} (cost : formulaRank (bundle ts) + 1 ≤ 5960)
    (i : Fin ts.length) : Deduction (assumptions ts) (ts.get i).statement 5961 (i.val+1) :=
  (projection ts i).enlarge (Nat.succ_le_succ cost) le_rfl

private theorem project {p : Form names} (h : ∃ u ∈ standard requests, u.statement = p) :
    Deduction (assumptions (standard requests)) p 5961 105 := by
  obtain ⟨u,hu,rfl⟩ := h
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hu
  exact (paid bundleRank i).enlarge le_rfl (i.isLt.trans_le count.le)

private theorem enter {p : Form names} {k d : Nat}
    (a : Deduction (assumptions (standard requests)) p k d) :
    Deduction context (p.weakenFree Kind.num) k (d+3) :=
  ((a.lift .num).weaken _).weaken _

theorem testAt (i : Fin (standard requests).length) :
    Deduction context (((standard requests).get i).statement.weakenFree Kind.num) 5961 (i.val + 4) :=
  enter (paid bundleRank i)

theorem test (ht : t ∈ standard requests) :
    Deduction context (t.statement.weakenFree Kind.num) 5961 108 :=
  enter (project ⟨t,ht,rfl⟩)

private theorem startFacts {ts : List Test} (cost : formulaRank (bundle ts) + 1 ≤ 5960)
    (len : ts.length = 105) : Deduction (assumptions ts) GraphKit.initial 5961 105 := by
  let d : Proof (assumptions ts) (bundle ts) := .hyp .here
  refine ⟨d.initialFacts,d.rank_initialFacts.trans (max_le (Nat.zero_le _)
    (Nat.succ_le_succ cost)),?_⟩
  rw [Proof.height_initialFacts]
  exact (Nat.zero_add _).le.trans len.le

theorem initialFacts : Deduction context (GraphKit.initial.weakenFree Kind.num) 5961 108 :=
  enter (startFacts bundleRank count)

theorem inRequests (ht : t ∈ requests) : t ∈ standard requests :=
  List.mem_append_right _ (.tail _ ht)

theorem inOrders (ht : t ∈ Orders.tests) : t ∈ standard requests :=
  inRequests (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ht)))

theorem inLift (ht : t ∈ liftTests) : t ∈ standard requests :=
  inRequests (List.mem_append_left _ (List.mem_append_right _ ht))

theorem inForcing (ht : t ∈ moveTests) : t ∈ standard requests :=
  inRequests (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ht)))

theorem inNames {c : Clause} (hc : c ∈ tests.clauses) : c.test ∈ standard requests :=
  inRequests (List.mem_append_right _ (List.mem_map_of_mem (f := Clause.test) hc))

theorem nameClause {c : Clause} (hc : c ∈ tests.clauses) :
    Deduction context (c.test.statement.weakenFree Kind.num) 5961 108 :=
  test (inNames hc)



variable {U : Ctx} {s : Kind}

/-- The graph parameters retain their values under the input binder. -/
def plug : {U : Ctx} → Actual U inputScope → Actual (U ++ names) inputScope
  | [], _ => fun j => .fvar (.there j)
  | _ :: _, σ => fun j => match j with
    | .here => σ .here
    | .there k => plug (fun i => σ (.there i)) k

theorem plug_before (σ : Actual U inputScope) (i : Variable U s) :
    plug σ (before names i) = σ i := by
  induction i with
  | here => rfl
  | there i ih => exact ih (fun k => σ (.there k))

theorem plug_after (σ : Actual U inputScope) (i : Variable names s) :
    plug σ (after U i) = .fvar (.there i) := by
  induction U with
  | nil => rfl
  | cons u U ih => exact ih (fun k => σ (.there k))

private theorem restore (Γ : Assumptions names) (σ : Actual U inputScope) :
    (Q5Bounds.Frontend.lifts Γ U).map (fun a => a.substituteFree (plug σ)) = liftHyps .num Γ := by
  induction U with
  | nil =>
    apply congrArg (fun f => List.map f Γ)
    funext a
    exact Formula.substituteMapped_of_renaming (VariableRenaming.weaken Kind.num) a
  | cons s U ih =>
    simp only [Q5Bounds.Frontend.lifts,liftHyps,List.map_map]
    refine Eq.trans ?_ (ih (fun i => σ (.there i)))
    apply congrArg (fun f => List.map f (Q5Bounds.Frontend.lifts Γ U))
    funext a
    change (a.weakenFree s).substituteFree (plug σ) = _
    rw [show a.weakenFree s = inst a (VariableSubstitution.of_renaming (VariableRenaming.weaken s))
      from (Formula.substituteMapped_of_renaming (VariableRenaming.weaken s) a).symm,inst_subst]
    rfl

private theorem statementRank {ts : List Test} (ht : t ∈ ts) :
    formulaRank t.statement ≤ formulaRank (bundle ts) := by
  induction ts with
  | nil => cases ht
  | cons a ts ih =>
    rw [bundle,formulaRank]
    rcases List.mem_cons.mp ht with rfl|h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

private theorem testRank {ts : List Test} (cost : formulaRank (bundle ts) + 1 ≤ 5960)
    (ht : t ∈ ts) : formulaRank t.statement + 1 ≤ 5960 :=
  (Nat.succ_le_succ (statementRank ht)).trans cost

theorem specialise (P : Form (U ++ names)) (σ : Actual U inputScope)
    (ht : t ∈ standard requests) (eq : t.statement = quantify names U P) :
    Deduction context (P.substituteFree (plug σ)) 5961 (108 + 2 * U.length) := by
  obtain ⟨d,r,h⟩ := project ⟨t,ht,eq⟩
  have rank := testRank bundleRank ht
  rw [eq,quantify_rank] at rank
  have lifted : Deduction (liftHyps .num (assumptions (standard requests)))
      (P.substituteFree (plug σ)) 5961 (106 + 2 * U.length) := by
    rw [← restore _ σ]
    obtain ⟨hd,rd⟩ := Q5Bounds.Frontend.Proof.reopen_cost U P d
    refine ⟨.subst _ (Q5Bounds.Frontend.Proof.reopen U P d),rd.trans (max_le r (rank.trans (by decide))),?_⟩
    rw [Proof.height,hd]
    omega
  have step := (lifted.weaken (Uniform.guard.instantiateTop Uniform.input)).weaken
    (Uniform.noRejection (Uniform.table MatrixEval.reject))
  exact step.enlarge le_rfl (by omega)


open GraphEntry (slots atSlot)

abbrev key : Cls inputScope := GraphSetup.graph.weakenFree Kind.num

private theorem gates {G : Ctx} {P : Form G} {α : Type} {r h k d : Nat}
    (is : List α) (gate : α → Gate G) (σ : Actual G inputScope)
    (a : Deduction context ((guardList (is.map gate) P).substituteFree σ) k d)
    (facts : ∀ i, Deduction context ((gate i).test.substituteFree σ) r h) :
    Deduction context (P.substituteFree σ) (max k r) (max d h + is.length) := by
  induction is generalizing k d with
  | nil => exact a.enlarge (le_max_left ..) (le_max_left ..)
  | cons i is ih =>
    have step := Deduction.mp (p := (gate i).test.substituteFree σ)
      (q := (guardList (is.map gate) P).substituteFree σ) a (facts i)
    exact (ih step).enlarge (by omega) (by rw [List.length_cons]; omega)

private theorem leftEq (ρ η : Actual U inputScope) :
    Eq (α := Actual U inputScope) (fun i => (GraphKit.source U i).substituteMapped
      VariableSubstitution.boundId (plug (Q5Bounds.Frontend.paired ρ η))) ρ := by
  funext s i
  change plug (Q5Bounds.Frontend.paired ρ η) (before names (atSlot false i)) = _
  rw [plug_before,Q5Bounds.Frontend.paired_at]
  rfl

private theorem rightEq (ρ η : Actual U inputScope)
    (same : ∀ i : Variable U .num, ρ i = η i)
    (closed : ∀ _ : Variable U .cls, False) :
    Eq (α := Actual U inputScope) (fun i => (GraphKit.target U i).substituteMapped
      VariableSubstitution.boundId (plug (Q5Bounds.Frontend.paired ρ η))) η := by
  funext s i
  cases s with
  | cls => exact (closed i).elim
  | num =>
    change plug (Q5Bounds.Frontend.paired ρ η) (before names (atSlot false i)) = _
    rw [plug_before,Q5Bounds.Frontend.paired_at]
    exact same i
  | raw =>
    change plug (Q5Bounds.Frontend.paired ρ η) (before names (atSlot true i)) = _
    rw [plug_before,Q5Bounds.Frontend.paired_at]
    rfl

private def arcGate (i : Variable U .raw) :=
  GraphKit.Gate.link (label (slots U)) (GraphKit.source U i) (GraphKit.target U i)

private theorem gateEq (ρ η : Actual U inputScope) (i : Variable U .raw) :
    (arcGate i).test.substituteFree (plug (Q5Bounds.Frontend.paired ρ η)) = edge key (ρ i) (η i) := by
  let σ : Actual (slots U) inputScope := Q5Bounds.Frontend.paired ρ η
  change edge (plug σ (GraphKit.after (slots U) (F := names) .here))
    (plug σ (before names (atSlot false i))) (plug σ (before names (atSlot true i))) = _
  rw [plug_after,plug_before,plug_before]
  unfold σ
  rw [Q5Bounds.Frontend.paired_at,Q5Bounds.Frontend.paired_at]
  rfl

variable {r h : Nat}

/-- Transfer a formula on the actual argument terms. Each free raw
variable costs one graph application, even when two values coincide. -/
theorem moveAt {P : Form U} {closed : ∀ _ : Variable U .cls, False}
    (ht : Test.move P closed ∈ standard requests) (ρ η : Actual U inputScope)
    (same : ∀ i : Variable U .num, ρ i = η i)
    (edges : ∀ i : Variable U .raw, Deduction context (edge key (ρ i) (η i)) r h) :
    Deduction context ((inst P ρ).iff (inst P η)) (max 5961 r)
      (max (108 + 2 * (slots U).length) h + (indices U).length) := by
  let σ : Actual (slots U) inputScope := Q5Bounds.Frontend.paired ρ η
  have all := specialise (GraphKit.transfer P (label (slots U)) (GraphKit.source U) (GraphKit.target U)) σ ht rfl
  have result := gates (P := (inst P (GraphKit.source U)).iff (inst P (GraphKit.target U)))
    (indices U) arcGate (plug σ) all (r := r) (h := h)
    (fun i => (gateEq ρ η i).symm ▸ edges i)
  change Deduction context (((inst P (GraphKit.source U)).substituteFree (plug σ)).iff
    ((inst P (GraphKit.target U)).substituteFree (plug σ))) _ _ at result
  rw [inst_subst,inst_subst,leftEq ρ η,rightEq ρ η same closed] at result
  exact result

open private Q5Bounds.Q5.Lower.GraphKit.onlyRaw Q5Bounds.Q5.Lower.GraphKit.lengths
  from Hub.GraphRank

/-- Ambient formulas have exactly one graph guard per argument. -/
theorem ambientAt {n : Nat} (P : HF.Formula n) (ht : ambientTest P ∈ standard requests)
    (ρ η : Actual (ScopeTransfer.slots n) inputScope)
    (edges : ∀ i : Variable (ScopeTransfer.slots n) .raw,
      Deduction context (edge key (ρ i) (η i)) r h) :
    Deduction context ((inst (ambientPattern P) ρ).iff (inst (ambientPattern P) η))
      (max 5961 r) (max (108 + 4*n) h + n) := by
  have a := moveAt (P := ambientPattern P)
    (closed := fun v => Kind.noConfusion (Q5Bounds.Q5.Lower.GraphKit.onlyRaw v)) ht ρ η
    (fun i => Kind.noConfusion (Q5Bounds.Q5.Lower.GraphKit.onlyRaw i)) edges
  obtain ⟨guards,slots⟩ := Q5Bounds.Q5.Lower.GraphKit.lengths n
  refine a.enlarge le_rfl ?_
  rw [guards,slots]
  omega

abbrev start : Raw inputScope := GraphSetup.critical.weakenFree Kind.num
abbrev image : Raw inputScope := GraphSetup.image.weakenFree Kind.num

private theorem first {Γ : Assumptions names} (a : Deduction Γ GraphKit.initial 5961 105) :
    Deduction Γ (edge GraphSetup.graph GraphSetup.critical GraphSetup.image) 5961 109 :=
  a.left.left.left.left.enlarge (by decide) le_rfl

theorem startEdge : Deduction context (edge key start image) 5961 112 :=
  enter (first (startFacts bundleRank count))

def oneArg (x : Raw inputScope) : Actual [.raw] inputScope :=
  VariableSubstitution.cons x VariableSubstitution.empty

theorem unaryAt (P : HF.Formula 1) (ht : ambientTest P ∈ standard requests)
    {x y : Raw inputScope} (d : Deduction context (edge key x y) 5961 112) :
    Deduction context ((inst (ambientPattern P) (oneArg x)).iff
      (inst (ambientPattern P) (oneArg y))) 5961 113 := by
  apply ambientAt P ht (oneArg x) (oneArg y) (r := 5961) (h := 112)
  intro i
  cases i with
  | here => exact d
  | there i => cases i

/-- The first displayed edge transports the limit-stage assertion. -/
theorem limitAtStart :
    Deduction context ((inst (ambientPattern Orders.limitStage) (oneArg start)).iff
      (inst (ambientPattern Orders.limitStage) (oneArg image))) 5961 113 :=
  unaryAt _ (inLift (.head _)) startEdge

/-- Numeral names are fixed for all terms of the opened input language. -/
theorem numeralEdge (n : Expr inputScope .num) :
    Deduction context (edge key (nu n) (nu n)) 5961 113 := by
  have b := (initialFacts.right.left.right.allEBound n)
  have f := initialFacts.left.right.right.allEBound (nu n)
  exact (Deduction.mp (p := below (nu n) start) (q := edge key (nu n) (nu n)) f b).enlarge
    (by decide) le_rfl

def twoArgs (x y : Raw inputScope) : Actual [.raw,.raw] inputScope :=
  VariableSubstitution.cons x (oneArg y)

theorem binaryAt (P : HF.Formula 2) (ht : ambientTest P ∈ standard requests)
    {x x' y y' : Raw inputScope} (d : Deduction context (edge key x x') r h)
    (e : Deduction context (edge key y y') r h) :
    Deduction context ((inst (ambientPattern P) (twoArgs x y)).iff
      (inst (ambientPattern P) (twoArgs x' y'))) (max 5961 r) (max 116 h + 2) := by
  apply ambientAt P ht (twoArgs x y) (twoArgs x' y') (r := r) (h := h)
  intro i
  cases i with
  | here => exact d
  | there i => cases i with
    | here => exact e
    | there i => cases i

theorem carrierTransfer {x y : Raw inputScope} (d : Deduction context (edge key x y) 5961 113) :
    Deduction context ((inst (ambientPattern (Orders.setF Orders.carrierF)) (twoArgs x start)).iff
      (inst (ambientPattern (Orders.setF Orders.carrierF)) (twoArgs y image))) 5961 118 := by
  have ht : ambientTest (Orders.setF Orders.carrierF) ∈ Orders.tests :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (.tail _ (.head _))))
  exact binaryAt _ (inOrders ht) d (startEdge.enlarge le_rfl (by decide))

/-- The bounded good-head test permits the actual input as a parameter. -/
theorem goodHeadAtInput :
    Deduction context ((inst (ambientPattern (boundedStage goodHead))
        (twoArgs (nu Uniform.input) start)).iff
      (inst (ambientPattern (boundedStage goodHead))
        (twoArgs (nu Uniform.input) image))) 5961 118 := by
  have h : ambientTest (boundedStage goodHead) ∈ dcGapTests := List.mem_append_right _ (.head _)
  exact binaryAt _ (inLift (.tail _ (List.mem_append_right _ h))) (numeralEdge Uniform.input)
    (startEdge.enlarge le_rfl (by decide))

abbrev cutoff : Raw inputScope := GraphSetup.right.weakenFree Kind.num

private theorem single_plug (ρ : Actual U inputScope) :
    Eq (α := Actual U inputScope) (fun i => (single U i).substituteMapped
      VariableSubstitution.boundId (plug ρ)) ρ := by
  funext _ i
  exact plug_before ρ i

private theorem lift_plug (ρ : Actual U inputScope) :
    Eq (α := Actual (.raw :: U) (.raw :: inputScope))
      (fun i => (VariableSubstitution.liftFree Kind.raw (single U) i).substituteMapped
        VariableSubstitution.boundId (VariableSubstitution.liftFree Kind.raw (plug ρ)))
      (VariableSubstitution.liftFree Kind.raw ρ) := by
  funext s i
  cases i with
  | here => rfl
  | there i =>
    exact congrArg (fun t => Term.weakenFree Kind.raw t) (plug_before ρ i)

private theorem law_plug (P : Form (.raw :: U)) (ρ : Actual U inputScope) :
    (graphLaw (cutAt U) P (single U)).substituteFree (plug ρ) =
      graphLaw cutoff P ρ := by
  change ((existence P (single U)).substituteFree (plug ρ)).imp
    (inst (bounded (cutAt U) (pullNext P (single U))) (plug ρ)) = _
  unfold existence bounded
  rw [inst_subst,single_plug,subst_exists _ (plug ρ)]
  let c := GraphKit.after U (F := names) (.there (.there .here))
  change (existence P ρ).imp (((below (.fvar .here)
    ((plug ρ c).weakenFree Kind.raw)).conj
    ((pullNext P (single U)).substituteFree
      (VariableSubstitution.liftFree Kind.raw (plug ρ)))).existsFreeTop Kind.raw) = _
  unfold c pullNext
  rw [plug_after,inst_subst,lift_plug]
  rfl

private def markAt (i : Variable U .raw) := Gate.mark (single U i) (cutAt U)

private theorem mark_plug (ρ : Actual U inputScope) (i : Variable U .raw) :
    (markAt i).test.substituteFree (plug ρ) = below (ρ i) cutoff := by
  change below (plug ρ (GraphKit.before names i))
    (plug ρ (GraphKit.after U (F := names) (.there (.there .here)))) = _
  rw [plug_before,plug_after]
  rfl

/-- Reflection uses one smallness proof per raw parameter. The conclusion
keeps the witness and its cutoff receipt under one existential. -/
theorem reflectAt {P : Form (.raw :: U)} {closed : ∀ _ : Variable U .cls, False}
    (ht : Test.reflect P closed ∈ standard requests) (ρ : Actual U inputScope)
    (small : ∀ i : Variable U .raw, Deduction context (below (ρ i) cutoff) r h) :
    Deduction context (graphLaw cutoff P ρ) (max 5961 r)
      (max (108 + 2 * U.length) h + (indices U).length) := by
  have all := specialise (GraphKit.reflect P (cutAt U) (single U)) ρ ht rfl
  rw [← law_plug]
  exact gates (P := graphLaw (cutAt U) P (single U))
    (indices U) markAt (plug ρ) all (r := r) (h := h)
    (fun i => (mark_plug ρ i).symm ▸ small i)

/-- A registered name-transfer clause can be used without indexing
through the list of the other tests. -/
theorem moveName {n : Nat} {P : HF.Formula n} (hc : Clause.move P ∈ tests.clauses)
    (ρ η : Actual (ScopeTransfer.slots n) inputScope)
    (edges : ∀ i : Variable (ScopeTransfer.slots n) .raw,
      Deduction context (edge key (ρ i) (η i)) r h) :
    Deduction context ((inst (ambientPattern P) ρ).iff (inst (ambientPattern P) η))
      (max 5961 r) (max (108 + 4*n) h + n) :=
  ambientAt P (inNames hc) ρ η edges

theorem reflectFailure {n : Nat} (P : HF.Formula (n+1))
    (ht : failureTest P ∈ standard requests) (ρ : Actual (ScopeTransfer.slots n) inputScope)
    (small : ∀ i : Variable (ScopeTransfer.slots n) .raw,
      Deduction context (below (ρ i) cutoff) r h) :
    Deduction context (graphLaw cutoff (counterexample P) ρ)
      (max 5961 r) (max (108 + 2*n) h + n) := by
  have slots : ∀ m, (ScopeTransfer.slots m).length = m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [ScopeTransfer.slots,List.length_cons,ih]
  have t := reflectAt (P := counterexample P)
    (closed := fun i => Kind.noConfusion (Q5Bounds.Q5.Lower.GraphKit.onlyRaw i)) ht ρ small
  refine t.enlarge le_rfl ?_
  rw [slots,(Q5Bounds.Q5.Lower.GraphKit.lengths n).1]

theorem reflectName {n : Nat} {P : HF.Formula (n+1)} (hc : Clause.reflect P ∈ tests.clauses)
    (ρ : Actual (ScopeTransfer.slots n) inputScope)
    (small : ∀ i : Variable (ScopeTransfer.slots n) .raw,
      Deduction context (below (ρ i) cutoff) r h) :
    Deduction context (graphLaw cutoff (counterexample (.imp P .bot)) ρ)
      (max 5961 r) (max (108 + 2*n) h + n) :=
  reflectFailure _ (inNames hc) ρ small

theorem imageBelow : Deduction context (below image cutoff) 5961 113 :=
  initialFacts.left.left.right.right.left.enlarge (by decide) le_rfl

/-- Specialize the second witness test for the two names in a failed
choice rule. The right cutoff bounds the reflected witness. -/
theorem containerAt {x : Raw inputScope} (small : Deduction context (below x cutoff) r h) :
    Deduction context (graphLaw cutoff (counterexample (.imp container .bot)) (oneArg x))
      (max 5961 r) (max 110 h + 1) := by
  have ht : failureTest (.imp container .bot) ∈ liftTests :=
    .tail _ (List.mem_append_left _ (.tail _ (.head _)))
  apply reflectFailure _ (inLift ht) (oneArg x) (r := r) (h := h)
  intro i
  cases i with
  | here => exact small
  | there i => cases i

theorem containerAtImage :
    Deduction context (graphLaw cutoff (counterexample (.imp container .bot)) (oneArg image))
      5961 114 :=
  containerAt imageBelow

end Q5Bounds.Frontend.Source.Forcing.Realize.Critical
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeGraph
