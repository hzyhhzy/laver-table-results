import Q5Bounds.Frontend.Hilbert
import Hub.Meter
import Q5Bounds.Q5.Lower.ReserveHilbert
import Hub.LogicCost
import Q5Bounds.Q5.Lower.GraphSetup
import Q5Bounds.Q5.Lower.GraphBundle
import Hub.MatrixEvalTable
import Hub.GraphNameSet
import Two.Theory
import Hub.RootLink

-- BEGIN Q5Bounds.Q5.Lower.ContextProof
section




/-!
# Charging the raw Hilbert proof by height

A proof with local assumptions is translated using one conjunction as
antecedent. Conjunction takes the maximum rank. Introducing an implication
then has a constant local cost, independent of the size of the subproof
in which the assumption was used.
-/

namespace Q5Bounds.Q5.Lower.RawKernel

open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive

namespace ContextProof

variable {F : Ctx} {s : Kind} {Γ : Assumptions F} {c p q : Form F} {R : Nat}

open Q5Bounds.Frontend.Hilbert
export Q5Bounds.Frontend.Hilbert (pack emitOpen)

private theorem rank_weak (p : Form F) (s : Kind) :
    formulaRank (p.weakenFree s) = formulaRank p := by
  let r : VariableRenaming F (s::F) := fun j => .there j
  change formulaRank (p.renameFree r) = _
  rw [show p.renameFree r = p.substituteFree (VariableSubstitution.of_renaming r) from
    (@Formula.substituteMapped_of_renaming language [] F (s::F) r p).symm]
  exact formulaRank_subst p _

private theorem rank_sentence (a : Sentence language) :
    formulaRank (Formula.fromSentence (free := F) a) = formulaRank a := by
  cases F with
  | nil => rfl
  | cons s F =>
    let r : VariableRenaming ([] : Ctx) (s::F) := VariableRenaming.empty
    change formulaRank (a.renameFree r) = _
    rw [show a.renameFree r = a.substituteFree (VariableSubstitution.of_renaming r) from
      (@Formula.substituteMapped_of_renaming language [] [] (s::F) r a).symm]
    exact formulaRank_subst a _

-- Distribute additions before bounding each branch of a maximum.
local macro "bound_cost" : tactic =>
  `(tactic| (
    simp only [← Nat.add_max_add_right, ← Nat.add_max_add_left,
      ← Nat.mul_max_mul_left, Nat.max_le]
    repeat' apply And.intro
    all_goals omega))

private theorem cost_under (d : ProofOf p) (rc : formulaRank c ≤ R) (rp : formulaRank p ≤ R) :
    cost (under c d) ≤ max (cost d) (2*R+40) + 6 := by
  simp only [under,cost,leafCost,formulaRank]
  bound_cost

private theorem cost_app (a : ProofOf (c.imp p)) (f : ProofOf (c.imp (p.imp q)))
    (rc : formulaRank c ≤ R) (rp : formulaRank p ≤ R) (rq : formulaRank q ≤ R) :
    cost (app a f) ≤ max (max (cost a) (cost f)) (2*R+48) + 12 := by
  simp only [app,cost,leafCost,formulaRank]
  bound_cost

private theorem cost_compose (a : ProofOf (c.imp p)) (f : ProofOf (p.imp q))
    (rc : formulaRank c ≤ R) (rp : formulaRank p ≤ R) (rq : formulaRank q ≤ R) :
    cost (compose a f) ≤ max (max (cost a) (cost f)) (2*R+48) + 18 := by
  simp only [compose,app,under,cost,leafCost,formulaRank]
  bound_cost

private theorem cost_curry (d : ProofOf ((c.conj p).imp q))
    (rc : formulaRank c ≤ R) (rp : formulaRank p ≤ R) (rq : formulaRank q ≤ R) :
    cost (curry d) ≤ max (cost d) (2*R+64) + 30 := by
  simp only [curry,app,under,cost,leafCost,formulaRank]
  bound_cost

private theorem cost_general {a : Form (s::F)} (d : ProofOf ((c.weakenFree s).imp a))
    (rc : formulaRank c ≤ R) (ra : formulaRank a ≤ R) :
    cost (general d) ≤ max (cost d) (2*R+64) + 27 := by
  simp only [general,compose,app,under,cost,leafCost,Formula.forallFreeTop,
    Formula.abstractFreeTop,formulaRank,formulaRank_subst,rank_weak]
  bound_cost

open Frontend

private theorem cost_castGoal (e : p = q) (t : ProofOf p) :
    cost (castGoal e t) = cost t := by
  subst q
  rfl

private theorem project (i : Ref Γ p) (small : formulaRank (pack Γ) ≤ R) :
    formulaRank p ≤ R ∧ cost (projection i) ≤ 2*R + 64*(Γ.length+1) := by
  induction i with
  | here =>
    rw [pack,formulaRank,Nat.max_le] at small
    refine ⟨small.2,?_⟩
    simp only [projection,cost,leafCost,pack,formulaRank,List.length_cons]
    omega
  | @there Γ p a i ih =>
    rw [pack,formulaRank,Nat.max_le] at small
    obtain ⟨rp,paid⟩ := ih small.1
    let l : ProofOf (((pack Γ).conj a).imp (pack Γ)) :=
      .logical_axiom (.conjunction_elim_left _ _)
    have rl : formulaRank ((pack Γ).conj a) ≤ R := by rwa [formulaRank,Nat.max_le]
    rw [projection,List.length_cons]
    refine ⟨rp,(cost_compose l _ rl small.1 rp).trans ?_⟩
    have price : cost l ≤ 2*R + 32 := by
      simp only [l,cost,leafCost,formulaRank]
      omega
    omega

/-- The rank and height are computed on frontend terms. The bound
applies to the specific derivation emitted by `emitOpen`. -/
theorem cost_emitOpen (d : Proof Γ p) (rank : d.rank ≤ R)
    (small : formulaRank (pack Γ) ≤ R) :
    formulaRank p ≤ R ∧ cost (emitOpen d) ≤ 2*R + 64*(2*d.height + Γ.length + 1) := by
  induction d with
  | hyp i => simpa only [emitOpen,Proof.height,Nat.mul_zero,Nat.zero_add] using project i small
  | @logical F Γ p ax =>
    let t : ProofOf p := .logical_axiom ax
    rw [Proof.rank] at rank
    rw [emitOpen,Proof.height]
    refine ⟨rank,(cost_under t small rank).trans ?_⟩
    rw [show cost t = 24 + 2*formulaRank p from rfl]
    omega
  | @theory F Γ a ax =>
    let t : HilbertDerivation Core F (Formula.fromSentence a) := .theory_axiom ax
    rw [Proof.rank] at rank
    have rp := (rank_sentence (F := F) a).le.trans rank
    rw [emitOpen,Proof.height]
    refine ⟨rp,(cost_under t small rp).trans ?_⟩
    rw [show cost t = 24 + 2*formulaRank a from rfl]
    omega
  | @mp F Γ p q f a right left =>
    rw [Proof.rank,Nat.max_le] at rank
    obtain ⟨rp,paid⟩ := left rank.1 small
    obtain ⟨rf,paid'⟩ := right rank.2 small
    have rq : formulaRank q ≤ R := by rw [formulaRank] at rf; omega
    rw [emitOpen,Proof.height]
    refine ⟨rq,(cost_app _ _ small rp rq).trans ?_⟩
    omega
  | @intro F Γ p q b ih =>
    rw [Proof.rank,Nat.max_le] at rank
    have rp : formulaRank p ≤ R := by have := rank.2; rw [formulaRank] at this; omega
    have body := ih rank.1 (by rw [pack,formulaRank]; exact Nat.max_le.mpr ⟨small,rp⟩)
    rw [List.length_cons] at body
    obtain ⟨rq,paid⟩ := body
    rw [emitOpen,Proof.height]
    have lift : max (cost (emitOpen b)) (2*R+64) + 30 ≤
        2*R + 64*(2*(b.height+1)+Γ.length+1) := by omega
    exact ⟨rank.2,(cost_curry (emitOpen b) small rp rq).trans lift⟩
  | @allI F s Γ a b ih =>
    rw [Proof.rank,Nat.max_le] at rank
    obtain ⟨ra,paid⟩ := ih rank.1 (by rwa [pack_lift,rank_weak])
    simp only [liftHyps,List.length_map] at paid
    rw [emitOpen,Proof.height]
    refine ⟨rank.2,(cost_general _ small ra).trans ?_⟩
    rw [cost_castGoal]
    unfold liftHyps
    omega
  | @subst F G Γ p σ b ih =>
    rw [Proof.rank] at rank
    rw [pack_subst,Formula.substituteFree,formulaRank_subst] at small
    obtain ⟨rp,paid⟩ := ih rank small
    erw [emitOpen,Proof.height,List.length_map,cost_castGoal,cost]
    exact ⟨by rwa [Formula.substituteFree,formulaRank_subst], by omega⟩
  | @weaken F Γ p b a ih =>
    rw [Proof.rank] at rank
    have sep := small
    rw [pack,formulaRank,Nat.max_le] at sep
    obtain ⟨rp,paid⟩ := ih rank sep.1
    rw [emitOpen,Proof.height,List.length_cons]
    let l : ProofOf (((pack Γ).conj a).imp (pack Γ)) :=
      .logical_axiom (.conjunction_elim_left _ _)
    refine ⟨rp,(cost_compose l _ small sep.1 rp).trans ?_⟩
    have price : cost l ≤ 2*R + 32 := by
      simp only [l,cost,leafCost,formulaRank]
      omega
    omega
  | @strengthen F s Γ p b ih =>
    rw [Proof.rank] at rank
    obtain ⟨rp,paid⟩ := ih rank (by rwa [pack_lift,rank_weak])
    rw [rank_weak] at rp
    simp only [liftHyps,List.length_map] at paid
    erw [emitOpen,Proof.height,cost,cost_castGoal]
    unfold liftHyps
    exact ⟨rp,by omega⟩

end ContextProof
end Q5Bounds.Q5.Lower.RawKernel

namespace Q5Bounds.Frontend.Proof
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive MoveLive.Source RawKernel

variable {F : Ctx} {p : Form F}

theorem cost_emit (d : Proof [] p) : cost d.emit ≤ d.budget := by
  have paid := (ContextProof.cost_emitOpen d le_rfl (by rw [Hilbert.pack,formulaRank]; omega)).2
  simp only [List.length_nil] at paid
  unfold budget
  change max 24 (cost (Hilbert.emitOpen d)) + 6 ≤ _
  omega

end Q5Bounds.Frontend.Proof
end
-- END Q5Bounds.Q5.Lower.ContextProof

-- BEGIN Q5Bounds.Q5.Lower.Frontend.Scope
section




/-! Eliminate the existential closure of a whole tuple of parameters in
one scope. Its length determines the overhead, independently of the
proof performed using the tuple. -/
namespace Q5Bounds.Frontend
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open GraphSetup (close)

def raise (q : Sentence language) : (F : Ctx) → Form F
  | [] => q
  | i :: F => (raise q F).weakenFree i

def extend (Γ : Assumptions []) : (F : Ctx) → Assumptions F
  | [] => Γ
  | i :: F => liftHyps i (extend Γ F)

namespace Proof
variable {Γ : Assumptions []} {q : Sentence language} {F : Ctx} {p : Form F}

/-- Bring an already proved sentence into a scope with fresh parameters. -/
def overParameters (d : Proof [] q) (F : Ctx) : Proof [] (raise q F) := by
  induction F with
  | nil => exact d
  | cons s F ih => exact ih.lift s

@[simp] theorem height_overParameters (d : Proof [] q) (F : Ctx) :
    (d.overParameters F).height = d.height + F.length := by
  induction F with
  | nil => rfl
  | cons s F ih =>
    change ((d.overParameters F).lift s).height = _
    rw [height_lift, ih, List.length_cons, Nat.add_assoc]

@[simp] theorem rank_overParameters (d : Proof [] q) (F : Ctx) :
    (d.overParameters F).rank = d.rank := by
  induction F with
  | nil => rfl
  | cons s F ih =>
    change ((d.overParameters F).lift s).rank = _
    rw [rank_lift, ih]

/-- The consequent and every old assumption were lifted over the entire
tuple. This enforces all eigenvariable restrictions simultaneously. -/
def eliminateTuple {F : Ctx} {p : Form F}
    (body : Proof (extend Γ F) (p.imp (raise q F))) :
    Proof Γ ((close p).imp q) := by
  induction F with
  | nil => exact body
  | cons s F ih =>
    exact ih (p := p.existsFreeTop s)
      (.mp (.logical (.exists_elimination s p (raise q F))) (.allI body))

def withTuple (body : Proof (p :: extend Γ F) (raise q F)) :
    Proof Γ ((close p).imp q) :=
  eliminateTuple (intro body)

@[simp] theorem formulaRank_raise (q : Sentence language) (F : Ctx) :
    formulaRank (raise q F) = formulaRank q := by
  induction F with
  | nil => rfl
  | cons i F ih => rw [raise,formulaRank_weaken,ih]

private theorem height_eliminateTuple (body : Proof (extend Γ F) (p.imp (raise q F))) :
    (eliminateTuple body).height = body.height + 2 * F.length := by
  induction F with
  | nil => rfl
  | cons s F ih =>
    let b : Proof (extend Γ F) ((p.existsFreeTop s).imp (raise q F)) :=
      .mp (.logical (.exists_elimination s p (raise q F))) (.allI body)
    change (eliminateTuple b).height = _
    rw [ih,List.length_cons]
    have step : b.height = body.height + 2 := by
      simp only [b,height,Nat.max_zero]
      rfl
    rw [step]
    omega

private theorem rank_step {s : Kind} {a : Form (s::F)} {z : Form F}
    {Δ : Assumptions F} (body : Proof (liftHyps s Δ) (a.imp (z.weakenFree s))) :
    (mp (.logical (.exists_elimination s a z)) (.allI body)).rank ≤
      max body.rank (max (formulaRank a) (formulaRank z + 1) + 4) := by
  have h : sortRank s ≤ 1 := by cases s <;> decide
  simp only [rank,formulaRank_all,formulaRank_ex,formulaRank,formulaRank_weaken]
  omega

private theorem rank_eliminateTuple (body : Proof (extend Γ F) (p.imp (raise q F))) :
    (eliminateTuple body).rank ≤
      max body.rank (max (formulaRank p) (formulaRank q + 1) + 4) := by
  induction F with
  | nil => exact Nat.le_max_left _ _
  | cons s F ih =>
    let b : Proof (extend Γ F) ((p.existsFreeTop s).imp (raise q F)) :=
      .mp (.logical (.exists_elimination s p (raise q F))) (.allI body)
    change (eliminateTuple b).rank ≤ _
    refine (ih b).trans ?_
    have h : sortRank s ≤ 1 := by cases s <;> decide
    have step : b.rank ≤ max body.rank (max (formulaRank p) (formulaRank (raise q F) + 1) + 4) :=
      rank_step (a := p) (z := raise q F) (Δ := extend Γ F) body
    rw [formulaRank_raise] at step
    rw [formulaRank_ex]
    omega

theorem height_withTuple (body : Proof (p :: extend Γ F) (raise q F)) :
    (withTuple body).height = body.height + 1 + 2 * F.length := by
  rw [withTuple,height_eliminateTuple,height]

theorem rank_withTuple (body : Proof (p :: extend Γ F) (raise q F)) :
    (withTuple body).rank ≤
      max body.rank (max (formulaRank p) (formulaRank q + 1) + 4) := by
  refine (rank_eliminateTuple (intro body)).trans ?_
  rw [rank,formulaRank,formulaRank_raise]
  omega

end Proof
end Q5Bounds.Frontend
end
-- END Q5Bounds.Q5.Lower.Frontend.Scope

-- BEGIN Q5Bounds.Q5.Lower.Frontend.Reflection
section




/-!
# From a proof under the seven graph parameters to the finite verifier

The author works with the bundle of graph tests and the numeral law as
ordinary assumptions. The graph witnesses must be the same at every use
of these tests. Eliminate the entire tuple once when exporting the proof.
-/
namespace Q5Bounds.Frontend
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open GraphKit (Test bundle)
open GraphSetup (names close)
open FiniteTest (numeralLaw)

abbrev assumptions (ts : List Test) : Assumptions names :=
  bundle ts :: extend [numeralLaw] names

namespace Proof
variable {ts : List Test} {Q : Sentence language}

/-- Export any closed conclusion from a shared graph scope. -/
def finish (body : Proof (assumptions ts) (raise Q names)) :
    Proof [] (numeralLaw.imp ((GraphKit.sentence ts).imp Q)) :=
  .intro (withTuple (Γ := [numeralLaw]) (p := bundle ts) (q := Q) body)

theorem height_finish (body : Proof (assumptions ts) (raise Q names)) :
    body.finish.height = body.height + 16 := by
  unfold finish
  erw [height,height_withTuple]
  rfl

private theorem rank_close {F : Ctx} (p : Form F) :
    formulaRank (close p) ≤ max 1 (formulaRank p) := by
  induction F with
  | nil => exact Nat.le_max_right _ _
  | cons i F ih =>
    refine (ih (p.existsFreeTop i)).trans ?_
    rw [formulaRank_ex]
    have h : sortRank i ≤ 1 := by cases i <;> decide
    omega

private theorem rank_output (body : Proof (assumptions ts) (raise Q names)) {r : Nat}
    (rb : body.rank ≤ r) (rt : formulaRank (bundle ts) ≤ r) (rn : formulaRank numeralLaw ≤ r) :
    formulaRank Q ≤ r := by
  have rp := (RawKernel.ContextProof.cost_emitOpen body rb (by
    change formulaRank (Hilbert.pack [bundle ts, raise numeralLaw names]) ≤ r
    simp only [Hilbert.pack,formulaRank,formulaRank_raise]
    omega)).1
  rwa [formulaRank_raise] at rp

private theorem rank_export {F : Ctx} {p : Form F} {A : Sentence language}
    (body : Proof (p :: extend [A] F) (raise Q F)) {r : Nat}
    (rb : body.rank ≤ r) (rp : formulaRank p ≤ r) (ra : formulaRank A ≤ r)
    (rq : formulaRank Q ≤ r) :
    (intro (withTuple (Γ := [A]) (p := p) (q := Q) body)).rank ≤ r + 5 := by
  have closed := rank_close p
  rw [rank,formulaRank,formulaRank]
  refine Nat.max_le.mpr ⟨(rank_withTuple body).trans ?_,by omega⟩
  omega

theorem rank_finish (body : Proof (assumptions ts) (raise Q names)) {r : Nat}
    (rb : body.rank ≤ r) (rt : formulaRank (bundle ts) ≤ r) (rn : formulaRank numeralLaw ≤ r) :
    body.finish.rank ≤ r + 5 := by
  exact rank_export (p := bundle ts) (A := numeralLaw) (Q := Q)
    body rb rt rn (rank_output body rb rt rn)

end Proof
end Q5Bounds.Frontend
end
-- END Q5Bounds.Q5.Lower.Frontend.Reflection

-- BEGIN Q5Bounds.Q5.Lower.Frontend.UniformRank
section


/-! Symbolic rank of the two branches of the verifier. The large
evaluation predicate is a parameter until the last application. -/
namespace Q5Bounds.Frontend.Uniform
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open GraphSetup (names)
open Q5Bounds.Frontend.Proof
open private Test PairTest keep includeLeft includeRight openOutput result accept rejectAt
  atOutput split underSetup from Hub.MatrixEvalTable

variable {G : Ctx} {Γ : Assumptions G}

private theorem rank_mapped {B C H : Ctx} (p : Formula language B G)
    (β : VariableSubstitution language B C H) (σ : VariableSubstitution language G C H) :
    formulaRank (p.substituteMapped β σ) = formulaRank p := formulaRank_subst p (.map β σ)

private theorem rank_num : sortRank Kind.num = 0 := rfl

private theorem rank_keep (b : Test G) {Δ : Assumptions (.num :: G)}
    (h : Proof Δ (b.openBoundTop (σ := language) Kind.num)) :
    (keep b h).rank = max h.rank (formulaRank b + 2) := by
  let R := (Formula.existsFreeTop_openBoundTop (σ := language) Kind.num b).symm
  let e := congrArg (Formula.weakenFree (σ := language) Kind.num) R
  unfold keep
  erw [rank_mpr e,rank_exIHere,formulaRank_open,rank_num,Nat.zero_max]

private theorem rank_includeLeft (a b : Test G) (h : Proof Γ (.existsE .num a)) :
    (includeLeft a b h).rank = max h.rank (max (formulaRank a) (formulaRank b) + 5) := by
  erw [includeLeft,rank_exEBound,rank_keep,orL]
  simp only [rank,formulaRank,formulaRank_open,rank_mapped,rank_num,Nat.zero_max]
  omega

private theorem rank_includeRight (a b : Test G) (h : Proof Γ (.existsE .num b)) :
    (includeRight a b h).rank = max h.rank (max (formulaRank a) (formulaRank b) + 5) := by
  erw [includeRight,rank_exEBound,rank_keep,orR]
  simp only [rank,formulaRank,formulaRank_open,rank_mapped,rank_num,Nat.zero_max]
  omega

private theorem rank_openOutput (a : PairTest G) :
    formulaRank (openOutput a) = formulaRank a :=
  by rw [openOutput,rank_mapped]

private theorem rank_atOutput (a : PairTest G) (x : Expr G .num) :
    formulaRank (atOutput a x) = formulaRank a :=
  by rw [atOutput,rank_mapped]

private theorem rank_result (I : Test G) (a : PairTest G) :
    formulaRank (result I a) = max (formulaRank I) (formulaRank a) := by
  simp only [result,formulaRank,rank_num,Nat.zero_max]

private theorem dist (a b c : Nat) : max a b + c = max (a + c) (b + c) := by omega

private theorem rank_accept (I : Test G) (a b : PairTest G) (d : Proof Γ (result I b)) :
    (accept I a b d).rank ≤
      max d.rank (max (formulaRank I) (max (formulaRank a) (formulaRank b)) + 5) := by
  unfold accept
  erw [rank_exEBound,rank_keep,rank_andI,rank_includeRight,rank_left,rank_right]
  apply max_le_max le_rfl
  simp only [rank,formulaRank,formulaRank_open,rank_num,rank_openOutput,rank_mapped,rank_result,Nat.zero_max]
  generalize formulaRank I = i
  generalize formulaRank a = j
  generalize formulaRank b = k
  simp only [dist, max_le_iff]
  repeat' apply And.intro
  all_goals omega

private theorem rank_cases (p q : Form G) (l : Proof (p :: Γ) q) (r : Proof (p.neg :: Γ) q)
    (h : formulaRank p ≤ formulaRank q) :
    (Proof.byCases p l r).rank ≤ max r.rank (max l.rank (formulaRank q + 5)) := by
  simp only [Proof.byCases,rank,formulaRank]
  generalize formulaRank p = a at *
  generalize formulaRank q = b at *
  simp only [dist,max_le_iff]
  repeat' apply And.intro
  all_goals omega

private theorem rank_instantiate (p : Test G) (x : Expr G .num) :
    formulaRank (p.instantiateTop x) = formulaRank p := formulaRank_subst p _

private theorem rank_split (I : Test G) (a b : PairTest G) (x : Expr G .num)
    (valid : Proof ((rejectAt x a).neg :: I.instantiateTop x :: Γ) (result I b)) :
    (split I a b x (.hyp .here) valid).rank ≤
      max valid.rank (max (formulaRank I) (max (formulaRank a) (formulaRank b)) + 5) := by
  unfold split
  refine (rank_cases _ _ _ _ ?_).trans (max_le (rank_accept ..) (max_le (le_trans ?_ (le_max_right ..))
    (le_trans ?_ (le_max_right ..))))
  · rw [rejectAt,rank_instantiate,formulaRank,rank_num,Nat.zero_max,rank_result,formulaRank]
    omega
  · erw [rank_exIBound,rank_andI,rank_includeLeft]
    simp only [rank,formulaRank,rank_num,rank_mapped,rank_atOutput,Nat.zero_max]
    generalize formulaRank I = i
    generalize formulaRank a = j
    generalize formulaRank b = k
    simp only [dist,max_le_iff]
    repeat' apply And.intro
    all_goals omega
  · rw [rank_result,formulaRank]

private theorem rank_under (p : Table) (F : Ctx) :
    formulaRank (underSetup p F) = formulaRank p := by
  induction F with
  | nil => rfl
  | cons i F ih =>
    simp only [underSetup,VariableRenaming.lift_id]
    exact (formulaRank_weaken (underSetup p F) i).trans ih

theorem rank_atInput (p : Table) : formulaRank (atInput p) = formulaRank p := by
  rw [atInput,rank_mapped,rank_under]

private theorem rank_guard : formulaRank guard = 11 := rfl

private theorem rank_intro_step {p q : Form G} (d : Proof (p :: Γ) q) :
    d.intro.rank = max d.rank (formulaRank (p.imp q)) := by rw [rank]

private theorem rank_terminal (a b : Table) :
    formulaRank ((guard.instantiateTop input).imp (result guard ((atInput a).disj (atInput b)))) + 2 ≤
      max 11 (max (formulaRank a) (formulaRank b)) + 5 := by
  rw [formulaRank,rank_instantiate,rank_result,formulaRank,rank_atInput,rank_atInput,rank_guard]
  omega

private theorem viaEquality {p q : Form G} {N : Nat} (eq : p = q)
    (cost : formulaRank q + 2 ≤ N) : formulaRank p + 2 ≤ N := eq.symm ▸ cost

end Q5Bounds.Frontend.Uniform
end
-- END Q5Bounds.Q5.Lower.Frontend.UniformRank

-- BEGIN Q5Bounds.Q5.Lower.Frontend.GenericZFDCAssemble
section





/-! # Export from an arbitrary list of graph tests

The case split only uses the opened input and the rejection hypothesis.
It leaves every graph test available to the proof of the positive case.
-/
namespace Q5Bounds.Frontend.Uniform.General
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open GraphSetup (names)
open GuardedInput (Relation statement)
open Proof
open private split heightIntro height_split from Hub.MatrixEvalTable


abbrev context (ts : List GraphKit.Test) (a : Table) : Assumptions inputScope :=
  noRejection a :: guard.instantiateTop input ::
    liftHyps .num (assumptions (GraphKit.standard ts))

abbrev Body (ts : List GraphKit.Test) (R : Relation) :=
  Proof (assumptions (GraphKit.standard ts)) (raise (statement R) names)

def assemble (ts : List GraphKit.Test) (a b : Table)
    (valid : Proof (context ts a) (accepted b)) :
    Body ts (.existsE .num (a.disj b)) := by
  apply Proof.allIBound
  apply Proof.intro
  exact split guard (atInput a) (atInput b) input (.hyp .here) valid

theorem height_assemble (ts : List GraphKit.Test) (a b : Table)
    (valid : Proof (context ts a) (accepted b)) :
    (assemble ts a b valid).height = max valid.height 11 + 5 := by
  unfold assemble
  refine Eq.trans (Proof.height_allIBound _) ?_
  refine Eq.trans (congrArg Nat.succ (heightIntro _)) ?_
  exact congrArg (fun k : Nat => k + 2) (height_split guard (atInput a) (atInput b) input
    (Γ := liftHyps .num (assumptions (GraphKit.standard ts))) valid)

theorem rank_assemble (ts : List GraphKit.Test) (a b : Table)
    (valid : Proof (context ts a) (accepted b)) :
    (assemble ts a b valid).rank ≤
      max valid.rank (max 11 (max (formulaRank a) (formulaRank b)) + 5) := by
  have step := rank_split guard (atInput a) (atInput b) input
    (Γ := liftHyps .num (assumptions (GraphKit.standard ts))) valid
  rw [rank_atInput,rank_atInput,show formulaRank guard = 11 from rfl] at step
  unfold assemble
  refine (rank_allIBound _).le.trans (max_le ?_ ?_)
  · refine (rank_intro_step _).le.trans (max_le step ?_)
    exact ((Nat.le_add_right _ 2).trans (rank_terminal a b)).trans (le_max_right ..)
  · rw [← formulaRank_open]
    refine viaEquality ?_ ((rank_terminal a b).trans (le_max_right ..))
    rfl

variable {ts : List GraphKit.Test} {R : Relation}

def script (body : Body ts R) : Fixed.Proof (Fixed.setup ts) R := body.finish.emit

theorem script_cost (body : Body ts R) {L : Nat} (room : 32 ≤ L)
    (fit : GraphKit.size (GraphKit.standard ts) ≤ L)
    (rank : body.rank ≤ L) (height : body.height ≤ L) :
    RawKernel.cost (script body) ≤ Replay.localLimit L - 6 := by
  have test := GraphKit.rank_le (GraphKit.standard ts)
  have numeral : formulaRank FiniteTest.numeralLaw ≤ 32 := by decide
  have paid := rank_finish body rank ((Nat.le_of_succ_le test).trans fit) (numeral.trans room)
  refine body.finish.cost_emit.trans ?_
  rw [budget,height_finish]
  have := Fixed.margin L
  omega

end Q5Bounds.Frontend.Uniform.General
end
-- END Q5Bounds.Q5.Lower.Frontend.GenericZFDCAssemble

-- BEGIN Q5Bounds.Q5.Lower.Frontend.SourceReplay
section


/-! # Bounds on the rank and height of a source deduction -/
namespace Q5Bounds.Frontend.Source
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open ScopeCalculus CutoffCompactness MoveLive

variable {K : Ctx} {k d : Nat} {Γ : Assumptions K}

def Deduction (Γ : Assumptions K) (a : Form K) (k d : Nat) : Prop :=
  ∃ p : Proof Γ a, p.rank ≤ k ∧ p.height ≤ d

theorem Deduction.enlarge {a : Form K} {r e : Nat}
    (x : Deduction Γ a k d) (rank : k ≤ r) (height : d ≤ e) :
    Deduction Γ a r e := by
  obtain ⟨p,p₁,p₂⟩ := x
  exact ⟨p,p₁.trans rank,p₂.trans height⟩

end Q5Bounds.Frontend.Source
end
-- END Q5Bounds.Q5.Lower.Frontend.SourceReplay

-- BEGIN Q5Bounds.Q5.Lower.Frontend.GenericZFDCScript
section




/-! # A bounded positive deduction produces a raw kernel proof

Both tests are kept symbolic when estimating the cost of the script.
The proof of the graph setup is charged separately.
-/
namespace Q5Bounds.Frontend.Uniform.General
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open NumericalEndpoint (translate)
open Source (Deduction)

variable {ts : List GraphKit.Test} {bad : MatrixEval.P} {k L : Nat}

theorem compile (valid : Deduction (context ts (table bad))
    (accepted (table MatrixEval.check)) k k) (small : k + 5 ≤ L)
    (room : 33 ≤ L) (depth : testDepth bad + 5 ≤ L)
    (fit : GraphKit.size (GraphKit.standard ts) ≤ L) :
    ∃ d : Fixed.Proof (Fixed.setup ts) (translate (MatrixEval.verifier bad)),
      RawKernel.cost d ≤ Replay.localLimit L - 6 := by
  obtain ⟨d,r,h⟩ := valid
  let body := assemble ts (table bad) (table MatrixEval.check) d
  have rank : body.rank ≤ L :=
    (rank_assemble ts (table bad) (table MatrixEval.check) d).trans
      (max_le (r.trans ((Nat.le_add_right _ _).trans small)) (test_bound_at room depth))
  have height : body.height ≤ L := by
    rw [show body.height = _ from height_assemble ts (table bad) (table MatrixEval.check) d]
    omega
  exact ⟨script body,script_cost body (by omega) fit rank height⟩

end Q5Bounds.Frontend.Uniform.General
end
-- END Q5Bounds.Q5.Lower.Frontend.GenericZFDCScript

-- BEGIN Q5Bounds.Q5.Lower.Frontend.GenericZFDCPositive
section







/-! # The bounded positive branch in the strengthened graph scope

A deduction in the opened graph and input context gives a priced script
directly. The arithmetic verifier, tests and installation are fixed.
-/
noncomputable section
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Critical
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive

abbrev context := Uniform.General.context requests (Uniform.table MatrixEval.reject)
abbrev conclusion := Uniform.accepted (Uniform.table MatrixEval.check)

variable {k L : Nat}

theorem boundedScript (small : k + 5 ≤ L) (room : 5960 ≤ L)
    (valid : Deduction context conclusion k k) :
    ∃ D : Script (MatrixEval.verifier MatrixEval.reject),
      RawKernel.cost D ≤ Lower.Replay.localLimit L - 6 := by
  have depth : Uniform.testDepth MatrixEval.reject + 5 ≤ L :=
    (Nat.add_le_add_right MatrixEval.reject_depth.le 5).trans
      (le_trans (by decide : 42 + 5 ≤ 5960) room)
  exact Uniform.General.compile valid small
    (le_trans (by decide : 33 ≤ 5960) room) depth (setupCost.trans room)

set_option exponentiation.threshold 512 in
theorem positive (h : ∃ d, 32 ≤ period d 1) (small : k + 5 ≤ allowance)
    (valid : Deduction context conclusion k k) :
    WitnessBound ZFCsuperTwo (q5 h) symbolLimit := by
  have rise := allowance_le_limit
  have room : 5960 ≤ allowance := by decide
  obtain ⟨D,paid⟩ := boundedScript (small.trans rise) (room.trans rise) valid
  intro p hp
  exact Fixed.bound h le_rfl
    ⟨MoveDynamicNumericalExit.translatedArithmetic _ (MatrixEval.shape MatrixEval.reject).arithmetic,
      MatrixEval.answers MatrixEval.reject_safe⟩ (install _) D paid hp

end Q5Bounds.Frontend.Source.Forcing.Realize.Critical
end
-- END Q5Bounds.Q5.Lower.Frontend.GenericZFDCPositive
