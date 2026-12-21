import Q5Bounds.Frontend.Classes
import Hub.Meter
import Hub.LogicCost
import Hub.ContextProof
import Hub.MatrixEvalTable
import Q5Bounds.Theory.VonNeumannArithmetic
import Q5Bounds.Choice.AtomicConstruction
import Hub.GraphRank
import Hub.Domain
import Q5Bounds.Choice.InternalForcing

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ClassCost
section




/-!
# Pricing comprehension, hereditary induction and PA induction

Rank is insensitive to the parameter renamings. The two steps for each
parameter in a closed schema reopen it by lifting and specialisation.
-/

namespace Q5Bounds.Frontend

open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive

variable {F : Ctx} {Γ : Assumptions F} {P Q : Form (.raw :: F)}

theorem rank_underParam (i : Kind) (P : Form (.raw :: F)) :
    formulaRank (underParam i P) = formulaRank P := by
  simp only [underParam, Formula.renameFree, Renaming.free, Formula.rename]
  rw [← Formula.substituteMapped_of_renaming _ P]
  exact formulaRank_subst P (Substitution.free_map
    (VariableSubstitution.of_renaming (VariableRenaming.lift (VariableRenaming.weaken i))))

theorem rank_belongs (x : Raw F) (C : Cls F) :
    formulaRank (belongs x C) = 1 := rfl

theorem rank_guard (x : Raw F) :
    formulaRank (RawAccessibleNames.guard x) = 11 := rfl

theorem rank_classLaw (P : Form (.raw :: F)) :
    formulaRank (classLaw P) = max 1 (formulaRank P) + 4 := by
  unfold classLaw
  rw [Proof.formulaRank_all, formulaRank, rank_belongs, rank_underParam]
  omega

theorem rank_children (P : Form (.raw :: F)) :
    formulaRank (children P) = formulaRank P + 4 := by
  unfold children
  rw [Proof.formulaRank_all, formulaRank, rank_underParam]
  simp only [member, formulaRank]
  omega

theorem rank_progressive (P : Form (.raw :: F)) :
    formulaRank (progressive P) = formulaRank P + 7 := by
  unfold progressive
  rw [Proof.formulaRank_all, formulaRank, rank_children]
  omega

theorem rank_hereditary (P : Form (.raw :: F)) :
    formulaRank (hereditary P) = max 10 (formulaRank P) + 4 := by
  unfold hereditary
  rw [Proof.formulaRank_all, formulaRank, rank_guard]
  omega

namespace Proof

@[simp] theorem height_classOf (P : Form (.raw :: F)) :
    (classOf (Γ := Γ) P).height = 2 * F.length + Γ.length := by
  simp only [classOf, height_useLemma, height_openClose]
  erw [height_cast, height, Nat.zero_add]

theorem rank_classOf (P : Form (.raw :: F)) :
    (classOf (Γ := Γ) P).rank ≤ max 1 (formulaRank P) + 2 * F.length + 5 := by
  unfold classOf
  rw [rank_useLemma]
  apply (rank_openClose _ _).trans
  dsimp only
  erw [rank_cast, rank]
  change max (formulaRank (Metatheory.Formula.forall_close
      (Item1Comprehension.comprehension (σ := language) (N := Kind.raw) (S := Kind.cls)
        ⟨.belongs, rfl⟩ P))) _ ≤ _
  rw [← classLaw_formula, formulaRank_close, formulaRank_ex, rank_classLaw]
  simp only [sortRank]
  omega

@[simp] theorem height_classCase {q : Form F}
    (body : Proof (classLaw P :: liftHyps .cls Γ) (q.weakenFree Kind.cls)) :
    (classCase P body).height = max (2 * F.length + Γ.length) (body.height + 3) + 1 := by
  rw [classCase, height_exE, height_classOf]

theorem rank_classCase {q : Form F}
    (body : Proof (classLaw P :: liftHyps .cls Γ) (q.weakenFree Kind.cls)) :
    (classCase P body).rank ≤ max (max 1 (formulaRank P) + 2 * F.length + 5)
      (max body.rank (max (max 1 (formulaRank P) + 4) (formulaRank q + 1) + 4)) := by
  rw [classCase, rank_exE, rank_classLaw]
  exact max_le_max (rank_classOf _) le_rfl

@[simp] theorem height_progressiveTransfer
    (law : Proof Γ ((Q.iff P).forallFreeTop Kind.raw))
    (prog : Proof Γ (progressive P)) :
    (progressiveTransfer law prog).height = max (law.height + 13) (prog.height + 7) := by
  simp only [progressiveTransfer, forward, backward, height,
    height_allEHere, height_lift]
  erw [height_allEHere, height_allEHere, height_lift, height_cast]
  simp only [height, height_lift]
  erw [height_lift]
  omega

theorem rank_progressiveTransfer
    (law : Proof Γ ((Q.iff P).forallFreeTop Kind.raw))
    (prog : Proof Γ (progressive P)) :
    (progressiveTransfer law prog).rank ≤
      max (max law.rank prog.rank) (max (formulaRank P) (formulaRank Q) + 8) := by
  simp only [progressiveTransfer, forward, backward, rank,
    rank_allEHere, rank_lift, rank_progressive, formulaRank, rank_children,
    rank_underParam, member]
  erw [rank_allEHere, rank_allEHere, rank_lift, rank_cast]
  simp only [rank, rank_lift, formulaRank, rank_underParam, rank_children]
  erw [rank_lift]
  simp only [← Nat.add_max_add_right, Nat.max_le]
  repeat' apply And.intro
  all_goals omega

/-- The branch using the class has a fixed length. Only the branch opening
the comprehension leaf depends on the numbers of parameters and hypotheses. -/
@[simp] theorem height_hereditaryInduction (P : Form (.raw :: F)) :
    (hereditaryInduction (Γ := Γ) P).height = max (2 * F.length + Γ.length) 23 + 1 := by
  simp only [hereditaryInduction, height_classCase]
  erw [height_cast]
  simp only [height, forward, height_allEHere, height_lift]
  erw [height_lift, height_progressiveTransfer, height_allE]
  rfl

theorem rank_hereditaryInduction (P : Form (.raw :: F)) :
    (hereditaryInduction (Γ := Γ) P).rank ≤
      max (max 1 (formulaRank P) + 2 * F.length + 5) (max (formulaRank P + 13) 21) := by
  unfold hereditaryInduction
  apply (rank_classCase _).trans
  dsimp only
  erw [rank_cast]
  simp only [rank, forward, rank_allEHere, rank_lift, rank_progressive,
    rank_hereditary, formulaRank, rank_guard, rank_belongs, rank_underParam]
  apply max_le_max le_rfl
  repeat' apply max_le
  · erw [rank_lift]
    apply (rank_progressiveTransfer _ _).trans
    simp only [rank, rank_belongs, rank_underParam]
    omega
  · exact Nat.zero_le _
  · change 12 ≤ _
    omega
  all_goals omega

@[simp] theorem height_paInduction (p : Form (.num :: F)) (params : ∀ s ∈ F, s = Kind.num)
    (arith : Arithmetic p) (base : Proof Γ (p.instantiateFreeTop numZero))
    (step : Proof (p :: liftHyps .num Γ) (atSuccessor p)) :
    (paInduction p params arith base step).height =
      max (max (step.height + 2) (base.height + 1) + 1) (2 * F.length + Γ.length) + 1 := by
  simp only [paInduction, id, height, height_andI]
  erw [height_cast, height_cast, height_useLemma, height_openClose, height, height, height,
    Nat.zero_add]

open private LaverWA0.ScopeArithmetic.allN from Q5Bounds.Compiler.Calculus

theorem formulaRank_induction (p : Formula language [.num] F) :
    formulaRank (ScopeArithmetic.inductionFormula p) = formulaRank p + 5 := by
  simp only [ScopeArithmetic.inductionFormula, LaverWA0.ScopeArithmetic.allN, formulaRank,
    Formula.instantiateTop, formulaRank_subst]
  omega

theorem rank_paInduction (p : Form (.num :: F)) (params : ∀ s ∈ F, s = Kind.num)
    (arith : Arithmetic p) (base : Proof Γ (p.instantiateFreeTop numZero))
    (step : Proof (p :: liftHyps .num Γ) (atSuccessor p)) :
    (paInduction p params arith base step).rank ≤
      max (max base.rank step.rank) (formulaRank p + max 8 (2 * F.length + 6)) := by
  simp only [paInduction, id, rank, rank_andI]
  erw [rank_cast, rank_cast, rank_useLemma]
  apply max_le
  · simp only [rank, atSuccessor, Formula.substituteFree,
      formulaRank, Formula.instantiateTop, formulaRank_subst,
      formulaRank_abstract]
    omega
  · apply (rank_openClose (ScopeArithmetic.inductionFormula p.abstractFreeTop) _).trans
    simp only [rank, formulaRank_close, formulaRank_induction, formulaRank_abstract]
    omega

/-- An affine upper bound for one hereditary induction theorem with free
parameters, ready to use in a larger proof. -/
theorem budget_hereditaryInduction (P : Form (.raw :: F)) :
    (hereditaryInduction (Γ := []) P).budget ≤
      2 * formulaRank P + 260 * F.length + 3242 := by
  have r := rank_hereditaryInduction (Γ := []) P
  rw [budget, height_hereditaryInduction, List.length_nil]
  omega

end Proof
end Q5Bounds.Frontend
end
-- END Q5Bounds.Q5.Lower.Frontend.ClassCost

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInduction
section




/-! # Induction on a guarded code with arbitrary parameters

Every child supplies two facts. It is hereditary, and the induction
predicate holds there. This permits a step to use the guard at the
current node and at any smaller node.
-/
namespace Q5Bounds.Frontend.CodeInduction
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Proof
open RawAccessibleNames (guard)
variable {F : Ctx} {Γ : Assumptions F} {k : Nat}

abbrev top {s : Kind} : Expr (s :: F) s := .fvar .here
abbrev H (F : Ctx) := guard (top (F := F))
abbrev edgeTo (F : Ctx) : Form (.raw :: .raw :: F) := member top (.fvar (.there .here))

def node (p : Form (.raw :: F)) := (H F).conj p

open private LaverWA0.RawAccessibleNames.progressive from Q5Bounds.Compiler.Heredity
private abbrev law (C : Cls F) := LaverWA0.RawAccessibleNames.progressive C

theorem makeGuard_cost :
    Deduction (children (H F) :: liftHyps .raw Γ) (H F) 32 24 := by
  let Q := (law (top (F := Kind.raw :: F))).imp
    (belongs (.fvar (.there .here)) top)
  let Δ := law (top (F := Kind.raw :: F)) ::
    liftHyps .cls (children (H F) :: liftHyps .raw Γ)
  let c : Proof Δ (law top) := .hyp .here
  let r : Form (.raw :: .cls :: .raw :: F) :=
    member top (.fvar (.there (.there .here)))
  let Ξ := r :: liftHyps .raw Δ
  let w : Proof Ξ (r.imp (H (.cls :: .raw :: F))) :=
    allEHere (p := r.imp (H (.cls :: .raw :: F))) (.hyp (.there (.there .here)))
  have wr : w.rank = 16 := by
    unfold w
    erw [rank_allEHere,rank]
    rfl
  have wh : w.height = 1 := by
    unfold w
    erw [height_allEHere,height]
  let g : Proof Ξ (guard top) := w.mp (.hyp .here)
  let pre := g.allEBound (.fvar (.there .here))
  have pr : pre.rank = 16 := by
    rw [show pre.rank = _ from rank_allEBound g (.fvar (.there .here))]
    change max (max 0 w.rank) 12 = 16
    rw [wr]; decide
  have ph : pre.height = 3 := by
    rw [show pre.height = _ from height_allEBound g (.fvar (.there .here))]
    change max 0 w.height + 1 + 1 = 3
    rw [wh]; decide
  let v := c.allEBound (.fvar (.there .here))
  have vr : v.rank ≤ 16 := by
    rw [show v.rank = _ from rank_allEBound c (.fvar (.there .here))]
    exact (by decide : 9 ≤ 16)
  have vh : v.height = 1 := height_allEBound c _
  let u : Proof Δ ((r.imp (belongs top (.fvar (.there .here)))).forallFreeTop .raw) :=
    .allI (.intro (.mp pre (.hyp (.there .here))))
  refine ⟨.allI (p := Q) (.intro (.mp v u)),?_,?_⟩
  · have ur : u.rank ≤ 16 := by
      change max (max (max 0 pre.rank) 3) 5 ≤ 16
      omega
    change max (max (max u.rank v.rank) 9) 11 ≤ 32
    omega
  · have uh : u.height ≤ 8 := by
      change max 0 pre.height + 1 + 1 + 1 ≤ 8
      omega
    change max u.height v.height + 1 + 1 + 1 ≤ 24
    omega

/-- The child hypotheses are used at their original addresses by
specialising at the new member before projecting its guard. -/
theorem childGuards (p : Form (.raw :: F)) (hp : formulaRank p ≤ k) :
    Deduction (children (node p) :: liftHyps .raw Γ) (children (H F)) (k+32) 6 := by
  let q := (edgeTo F).imp (underParam .raw (node p))
  let w : Proof (edgeTo F :: liftHyps .raw (children (node p) :: liftHyps .raw Γ)) q :=
    allEHere (p := q) (.hyp (.there .here))
  refine ⟨.allI (p := (edgeTo F).imp (underParam .raw (H F))) (.intro
    (.left (q := underParam .raw p) (.mp w (.hyp .here)))),?_,?_⟩
  · simp only [w,Proof.rank,rank_left]
    erw [rank_allEHere]
    simp only [q,Proof.rank,rank_children,formulaRank,rank_underParam,edgeTo,member,H,rank_guard]
    omega
  · simp only [w,Proof.height,height_left]
    erw [height_allEHere,Proof.height]
    decide

abbrev scope (Γ : Assumptions F) (p : Form (.raw :: F)) :=
  H F :: children (node p) :: liftHyps .raw Γ

theorem strong (p : Form (.raw :: F)) (hp : formulaRank p ≤ k)
    (step : Deduction (scope Γ p) p k k) :
    Deduction Γ (hereditary (node p)) (k + 2 * F.length + 64)
      (k + 2 * F.length + Γ.length + 64) := by
  obtain ⟨g,gr,gh⟩ := makeGuard_cost (F := F) (Γ := Γ)
  obtain ⟨c,cr,ch⟩ := childGuards (Γ := Γ) p hp
  obtain ⟨d,dr,dh⟩ := step
  let Q := children (node p)
  let guardProof := ((Proof.intro g).weaken Q).mp c
  let a : Proof (scope Γ p) (node p) := .andI (.hyp .here) d
  let b : Proof Γ (progressive (node p)) :=
    .allI (.intro (guardProof.cut a))
  have ar : a.rank ≤ k + 32 := by
    unfold a
    erw [rank_andI,rank]
    simp only [H,formulaRank,rank_guard]
    omega
  have ah : a.height ≤ k + 3 := by
    unfold a
    erw [height_andI,height]
    omega
  have v := rank_hereditaryInduction (Γ := Γ) (node p)
  refine ⟨.mp (.hereditaryInduction (node p)) b,?_,?_⟩
  · rw [Proof.rank]
    refine max_le ?_ (v.trans ?_)
    · simp only [b,rank_cut,guardProof,Proof.rank,rank_progressive]
      simp only [formulaRank,rank_children,H,node,rank_guard]
      simp only [max_le_iff]
      repeat' apply And.intro
      all_goals first | exact (le_trans ar (by omega)) | exact (le_trans cr (by omega)) | omega
    · simp only [node,H,formulaRank,rank_guard]
      omega
  · simp only [b,height_cut,guardProof,Proof.height,height_hereditaryInduction]
    omega

end Q5Bounds.Frontend.CodeInduction
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInduction

-- BEGIN Q5Bounds.Q5.Lower.Frontend.SatisfactionPolynomial
section


noncomputable section
namespace Q5Bounds.Frontend.Source.Forcing.Arithmetic
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (three)

def prodF {n} (x y z : Fin n) := SetArithmetic.rename (three x y z) symbols.mul

end Q5Bounds.Frontend.Source.Forcing.Arithmetic
end
end
-- END Q5Bounds.Q5.Lower.Frontend.SatisfactionPolynomial

-- BEGIN Q5Bounds.Q5.Lower.Frontend.SatisfactionDecode
section


noncomputable section
namespace Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test
open LaverWA0 VonNeumannArithmetic

def numeralF {n : Nat} (x : Fin n) : Nat → HF.Formula n
  | 0 => empty x
  | k+1 => ex (andF (numeralF 0 k) (successor 0 x.succ))
termination_by k => k

/-- These are pairs of internal numbers. The graph used for assignments
separately employs ordinary ordered sets. -/
def pairF {n : Nat} (x y z : Fin n) : HF.Formula n :=
  orF (andF (.mem x y)
      (ex (andF (prodF y.succ y.succ 0) (plus 0 x.succ z.succ))))
    (andF (.imp (.mem x y) .bot)
      (ex (ex (andF (prodF x.succ.succ x.succ.succ 1)
        (andF (plus 1 x.succ.succ 0) (plus 0 y.succ.succ z.succ.succ))))))

end Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test
end
end
-- END Q5Bounds.Q5.Lower.Frontend.SatisfactionDecode

-- BEGIN Q5Bounds.Q5.Lower.Frontend.Satisfaction
section


namespace Q5Bounds.Frontend.Source.Forcing
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (Holds)
variable {V : Type} {m : V → V → Prop}

/-- Arguments of the defining formula are U, decoder data, prior
history, the node code and an assignment. It can inspect truth at
earlier nodes under arbitrary assignments. -/
structure SyntaxStep (m : V → V → Prop) where
  step : V → V → (V → V → Prop) → V → V → Prop
  formula : ∀ {n}, Fin n → Fin n → Fin n → Fin n → Fin n → HF.Formula n
  spec : ∀ {n} (u d g a x : Fin n) (ρ : Fin n → V),
    Holds m (formula u d g a x) ρ ↔ step (ρ u) (ρ d) (Entry m (ρ g)) (ρ a) (ρ x)
  small : ∀ U D R a x, step U D R a x → m x U
  congr : ∀ U D (R T : V → V → Prop) a, (∀ b, m b a → ∀ x, R b x ↔ T b x) →
    ∀ x, step U D R a x ↔ step U D T a x

namespace SyntaxStep
variable (S : SyntaxStep m)

def historyF {n} (u d g a : Fin n) : HF.Formula n :=
  let t := entry g.succ.succ 1 0
  let v := S.formula u.succ.succ d.succ.succ g.succ.succ 1 0
  .all (.imp (.mem 0 a.succ) (.all (andF (.imp t v) (.imp v t))))

def satF {n} (u d a x : Fin n) : HF.Formula n :=
  ex (andF (S.historyF u.succ d.succ 0 a.succ)
    (S.formula u.succ d.succ 0 a.succ x.succ))

end SyntaxStep
end Q5Bounds.Frontend.Source.Forcing
end
-- END Q5Bounds.Q5.Lower.Frontend.Satisfaction

-- BEGIN Q5Bounds.Q5.Lower.Frontend.SatisfactionLogic
section


namespace Q5Bounds.Frontend.Source.Forcing
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (Holds two three rename holds_rename two_map three_map)
variable {V : Type} {m : V → V → Prop}

inductive Head (V : Type)
  | atom
  | neg (b : V)
  | and (b c : V)
  | or (b c : V)
  | imp (b c : V)
  | iff (b c : V)
  | all (b : V)
  | some (b : V)

/-- Parse tags 0–3 using `atomic`, and their truth using `value`.
`value` takes U, D, the code and the valuation. The one-step parse
relations take D, the code and the zero, one or two immediate children. -/
structure Decoder where
  atomic : HF.Formula 2
  value : HF.Formula 4
  neg : HF.Formula 3
  and : HF.Formula 4
  or : HF.Formula 4
  imp : HF.Formula 4
  iff : HF.Formula 4
  all : HF.Formula 3
  some : HF.Formula 3

namespace Decoder
variable (L : Decoder)

def four {X : Type} (a b c d : X) : Fin 4 → X := Fin.cases a (three b c d)

theorem four_map {X Y : Type} (f : X → Y) (a b c d : X) :
    f ∘ four a b c d = four (f a) (f b) (f c) (f d) :=
  funext (Fin.cases rfl fun i => congrFun (three_map f b c d) i)

def parses (m : V → V → Prop) (D a : V) : Head V → Prop
  | .atom => Holds m L.atomic (two D a)
  | .neg b => m b a ∧ Holds m L.neg (three D a b)
  | .and b c => m b a ∧ m c a ∧ Holds m L.and (four D a b c)
  | .or b c => m b a ∧ m c a ∧ Holds m L.or (four D a b c)
  | .imp b c => m b a ∧ m c a ∧ Holds m L.imp (four D a b c)
  | .iff b c => m b a ∧ m c a ∧ Holds m L.iff (four D a b c)
  | .all b => m b a ∧ Holds m L.all (three D a b)
  | .some b => m b a ∧ Holds m L.some (three D a b)

def denotes (m : V → V → Prop) (U D : V) (R : V → V → Prop) (a σ : V) : Head V → Prop
  | .atom => Holds m L.value (four U D a σ)
  | .neg b => ¬R b σ
  | .and b c => R b σ ∧ R c σ
  | .or b c => R b σ ∨ R c σ
  | .imp b c => R b σ → R c σ
  | .iff b c => R b σ ↔ R c σ
  | .all b => ∀ x, m x U → ∀ y, Ordered m x σ y → R b y
  | .some b => ∃ x, m x U ∧ ∃ y, Ordered m x σ y ∧ R b y

def step (m : V → V → Prop) (U D : V) (R : V → V → Prop) (a σ : V) : Prop :=
  m σ U ∧ ∃ t, L.parses m D a t ∧ L.denotes m U D R a σ t

private theorem some_head (P : Head V → Prop) : (∃ t, P t) ↔
      P .atom ∨
      (∃ b, P (.neg b)) ∨
      (∃ b c, P (.and b c)) ∨
      (∃ b c, P (.or b c)) ∨
      (∃ b c, P (.imp b c)) ∨
      (∃ b c, P (.iff b c)) ∨
      (∃ b, P (.all b)) ∨
      (∃ b, P (.some b)) := by
  constructor
  · rintro ⟨t,h⟩
    cases t with
    | atom => exact .inl h
    | neg b => right; left; exact ⟨b,h⟩
    | and b c => right; right; left; exact ⟨b,c,h⟩
    | or b c => right; right; right; left; exact ⟨b,c,h⟩
    | imp b c => right; right; right; right; left; exact ⟨b,c,h⟩
    | iff b c => right; right; right; right; right; left; exact ⟨b,c,h⟩
    | all b => right; right; right; right; right; right; left; exact ⟨b,h⟩
    | some b => right; right; right; right; right; right; right; exact ⟨b,h⟩
  · rintro (h | ⟨b,h⟩ | ⟨b,c,h⟩ | ⟨b,c,h⟩ | ⟨b,c,h⟩ | ⟨b,c,h⟩ | ⟨b,h⟩ | ⟨b,h⟩)
    · exact ⟨.atom,h⟩
    · exact ⟨.neg b,h⟩
    · exact ⟨.and b c,h⟩
    · exact ⟨.or b c,h⟩
    · exact ⟨.imp b c,h⟩
    · exact ⟨.iff b c,h⟩
    · exact ⟨.all b,h⟩
    · exact ⟨.some b,h⟩

private def test {n} (u d g a x : Fin n) : HF.Formula n :=
  andF (.mem x u)
      (orF (andF (rename (two d a) L.atomic) (rename (four u d a x) L.value))
      (orF (ex (andF (andF (.mem 0 a.succ) (rename (three d.succ a.succ 0) L.neg))
        (.imp (entry g.succ 0 x.succ) .bot)))
      (orF (ex (ex (andF (andF (.mem 1 a.succ.succ) (andF (.mem 0 a.succ.succ)
        (rename (four d.succ.succ a.succ.succ 1 0) L.and)))
        (andF (entry g.succ.succ 1 x.succ.succ) (entry g.succ.succ 0 x.succ.succ)))))
      (orF (ex (ex (andF (andF (.mem 1 a.succ.succ) (andF (.mem 0 a.succ.succ)
        (rename (four d.succ.succ a.succ.succ 1 0) L.or)))
        (orF (entry g.succ.succ 1 x.succ.succ) (entry g.succ.succ 0 x.succ.succ)))))
      (orF (ex (ex (andF (andF (.mem 1 a.succ.succ) (andF (.mem 0 a.succ.succ)
        (rename (four d.succ.succ a.succ.succ 1 0) L.imp)))
        (.imp (entry g.succ.succ 1 x.succ.succ) (entry g.succ.succ 0 x.succ.succ)))))
      (orF (ex (ex (andF (andF (.mem 1 a.succ.succ) (andF (.mem 0 a.succ.succ)
        (rename (four d.succ.succ a.succ.succ 1 0) L.iff)))
        (andF (.imp (entry g.succ.succ 1 x.succ.succ) (entry g.succ.succ 0 x.succ.succ)) (.imp (entry g.succ.succ 0 x.succ.succ) (entry g.succ.succ 1 x.succ.succ))))))
      (orF (ex (andF (andF (.mem 0 a.succ) (rename (three d.succ a.succ 0) L.all))
        (.all (.imp (.mem 0 u.succ.succ) (.all (.imp (ordered 1 x.succ.succ.succ 0) (entry g.succ.succ.succ 2 0)))))))
      (ex (andF (andF (.mem 0 a.succ) (rename (three d.succ a.succ 0) L.some))
        (ex (andF (.mem 0 u.succ.succ) (ex (andF (ordered 1 x.succ.succ.succ 0) (entry g.succ.succ.succ 2 0))))))))))))))

private theorem spec {n} (u d g a x : Fin n) (ρ : Fin n → V) :
    Holds m (L.test u d g a x) ρ ↔ L.step m (ρ u) (ρ d) (Entry m (ρ g)) (ρ a) (ρ x) := by
  rw [step,some_head]
  simp only [test,eval_all,eval_ex,eval_mem,eval_ordered,eval_and,eval_or,eval_imp,eval_entry,
    holds_rename,two_map,three_map,four_map,Fin.cases_succ,Fin.cases_zero,
    parses,denotes,iff_iff_implies_and_implies]
  exact ⟨id,id⟩

def recursion (m : V → V → Prop) : SyntaxStep m where
  step := L.step m
  formula := L.test
  spec := L.spec
  small _ _ _ _ _ h := h.1
  congr U D R T a ih σ := by
    unfold step
    apply and_congr Iff.rfl
    apply exists_congr
    intro t
    apply and_congr_right
    intro parse
    cases t with
    | atom => exact Iff.rfl
    | neg b => simp only [denotes, ih b parse.1]
    | and b c => simp only [denotes, ih b parse.1, ih c parse.2.1]
    | or b c => simp only [denotes, ih b parse.1, ih c parse.2.1]
    | imp b c => simp only [denotes, ih b parse.1, ih c parse.2.1]
    | iff b c => simp only [denotes, ih b parse.1, ih c parse.2.1]
    | all b => simp only [denotes, ih b parse.1]
    | some b => simp only [denotes, ih b parse.1]

end Decoder
end Q5Bounds.Frontend.Source.Forcing
end
-- END Q5Bounds.Q5.Lower.Frontend.SatisfactionLogic

-- BEGIN Q5Bounds.Q5.Lower.Frontend.SatisfactionParser
section



noncomputable section
namespace Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test
open LaverWA0 VonNeumannArithmetic

def tagged {n} (k : Nat) (a b : Fin n) : HF.Formula n :=
  ex (andF (numeralF 0 k) (pairF 0 b.succ a.succ))

def tagF {n} (k : Nat) (a : Fin n) : HF.Formula n :=
  ex (andF (number 0) (tagged k a.succ 0))

def unaryF (k : Nat) : HF.Formula 3 := tagged k 1 2

def binaryF (k : Nat) : HF.Formula 4 :=
  ex (andF (pairF 3 4 0) (tagged k 2 0))

def decoder : Decoder where
  atomic := orF (tagF 0 1) (orF (tagF 1 1) (orF (tagF 2 1) (tagF 3 1)))
  value := orF (tagF 1 2) (andF (orF (tagF 2 2) (tagF 3 2)) (entry 1 2 3))
  neg := unaryF 4
  and := binaryF 5
  or := binaryF 6
  imp := binaryF 7
  iff := binaryF 8
  all := unaryF 9
  some := unaryF 10

end Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test
end
end
-- END Q5Bounds.Q5.Lower.Frontend.SatisfactionParser

-- BEGIN Q5Bounds.Q5.Lower.Frontend.SatisfactionDefine
section


noncomputable section
namespace Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.Definable
open LaverWA0 VonNeumannArithmetic

inductive Term (n : Nat) where
  | var (i : Fin n)
  | lit (k : Nat)
  | succ (x : Term n)
  | mul (x y : Term n)
  | pair (x y : Term n)

inductive Formula : Nat → Type where
  | eq {n} (x y : Term n) : Formula n
  | lt {n} (x y : Term n) : Formula n
  | and {n} (p q : Formula n) : Formula n
  | or {n} (p q : Formula n) : Formula n
  | imp {n} (p q : Formula n) : Formula n
  | some {n} (p : Formula (n+1)) : Formula n
  | all {n} (p : Formula (n+1)) : Formula n

variable {n l : Nat}

def up (σ : Fin n → Fin l) (i : Fin n) := (σ i).succ

def lift (σ : Fin n → Fin l) : Fin (n+1) → Fin (l+1) := Fin.cases 0 (up σ)

def Term.compile : Term n → {l : Nat} → (Fin n → Fin l) → Fin l → HF.Formula l
  | .var i, _, σ, z => .eq z (σ i)
  | .lit k, _, _, z => numeralF z k
  | .succ x, _, σ, z => ex (andF (x.compile (up σ) 0) (successor 0 z.succ))
  | .mul x y, _, σ, z => ex (ex (andF (x.compile (up (up σ)) 1)
      (andF (y.compile (up (up σ)) 0) (prodF 1 0 z.succ.succ))))
  | .pair x y, _, σ, z => ex (ex (andF (x.compile (up (up σ)) 1)
      (andF (y.compile (up (up σ)) 0) (pairF 1 0 z.succ.succ))))

def Formula.compile : {n : Nat} → Formula n → {l : Nat} → (Fin n → Fin l) → HF.Formula l
  | _, .eq x y, _, σ => ex (andF (x.compile (up σ) 0) (y.compile (up σ) 0))
  | _, .lt x y, _, σ => ex (ex (andF (x.compile (up (up σ)) 1)
      (andF (y.compile (up (up σ)) 0) (.mem 1 0))))
  | _, .and p q, _, σ => andF (p.compile σ) (q.compile σ)
  | _, .or p q, _, σ => orF (p.compile σ) (q.compile σ)
  | _, .imp p q, _, σ => .imp (p.compile σ) (q.compile σ)
  | _, .some p, _, σ => ex (andF (number 0) (p.compile (lift σ)))
  | _, .all p, _, σ => .all (.imp (number 0) (p.compile (lift σ)))

end Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.Definable
end
end
-- END Q5Bounds.Q5.Lower.Frontend.SatisfactionDefine

-- BEGIN Q5Bounds.Q5.Lower.Frontend.SatisfactionReach
section


noncomputable section
namespace Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.Definable
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (two)
variable {n : Nat}

def mult (l M : Fin n) : Formula n :=
  .and (.lt (.lit 0) (.var M)) (.all (.imp (.lt (.var 0) (.var l.succ))
    (.some (.eq (.mul (.succ (.var 1)) (.var 0)) (.var M.succ.succ)))))

def addr (i : Fin n) : Term n := .pair (.lit 0) (.pair (.var i) (.pair (.lit 0) (.lit 0)))

def marked (l M d i : Fin n) : Formula n :=
  .and (.lt (addr i) (.var l))
    (.some (.eq (.mul (.succ (.mul (.var M.succ) (.succ (addr i.succ)))) (.var 0))
      (.var d.succ)))

def edge (k v y : Fin n) : Formula n :=
  .or (.and (.or (.eq (.var k) (.lit 29)) (.eq (.var k) (.lit 30))) (.eq (.var v) (.var y)))
    (.some (.some (.and (.eq (.var v.succ.succ) (.pair (.var 1) (.var 0)))
      (.or (.and (.eq (.var k.succ.succ) (.lit 28))
        (.or (.eq (.var 1) (.var y.succ.succ)) (.eq (.var 0) (.var y.succ.succ))))
        (.and (.eq (.var k.succ.succ) (.lit 31)) (.eq (.var 0) (.var y.succ.succ)))))))

def follows (i y : Fin n) : Formula n := .some (.some (.some
  (.and (.eq (.var i.succ.succ.succ) (.pair (.var 2) (.pair (.var 1) (.var 0))))
    (edge 1 0 y.succ.succ.succ))))

def reach : Formula 2 :=
  .some (.some (.some (.and (mult 2 1)
    (.and (marked 2 1 0 3) (.and (marked 2 1 0 4)
      (.all (.imp (marked 3 2 1 0)
        (.imp (.imp (.eq (.var 0) (.var 5)) (.lt (.lit 0) (.lit 0)))
          (.some (.and (follows 1 0) (marked 4 3 2 0)))))))))))

def head : Formula 2 := .some (.some (.eq (.var 2) (.pair (.pair (.var 1) (.var 3)) (.var 0))))

def leaf : Formula 1 := .some (.some (.some (.and
  (.eq (.var 3) (.pair (.var 2) (.pair (.var 1) (.var 0)))) (.lt (.var 1) (.lit 28)))))

def pairAt (p : Formula 2) (x y : Fin n) : HF.Formula n := p.compile (two x y)

end Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.Definable
end
end
-- END Q5Bounds.Q5.Lower.Frontend.SatisfactionReach

-- BEGIN Q5Bounds.Q5.Lower.Frontend.SatisfactionReplay
section


namespace Q5Bounds.Frontend.Source.Forcing
open LaverWA0

structure Replay where
  language : Decoder
  line : HF.Formula 4
  axiomNode : HF.Formula 3

end Q5Bounds.Frontend.Source.Forcing
end
-- END Q5Bounds.Q5.Lower.Frontend.SatisfactionReplay

-- BEGIN Q5Bounds.Q5.Lower.Frontend.SatisfactionActive
section




noncomputable section
namespace Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test
open LaverWA0 VonNeumannArithmetic
open Definable (pairAt)

def replay : Replay where
  language := decoder
  line := andF (number 1) (andF (number 2)
    (ex (ex (andF (entry 2 1 0) (andF (.imp (number 1) .bot) (andF (.mem 5 1)
     (andF (pairAt Definable.reach 0 3) (pairAt Definable.head 3 4))))))))
  axiomNode := Definable.leaf.compile (fun _ => 1)

end Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test
end
end
-- END Q5Bounds.Q5.Lower.Frontend.SatisfactionActive

-- BEGIN Q5Bounds.Q5.Lower.Frontend.SatisfactionAtoms
section



noncomputable section
namespace Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)

private def binaryAt {n} (k : Nat) (a x y : Fin n) : HF.Formula n :=
  ex (andF (pairF x.succ y.succ 0) (tagged k a.succ 0))

private def membershipAt {n} (a x y : Fin n) : HF.Formula n :=
  ex (ex (andF (numeralF 1 0) (andF (pairF y.succ.succ 1 0)
    (binaryAt 2 a.succ.succ x.succ.succ 0))))

private def atoms : HF.Formula 3 :=
  ex (ex (ex (ex (andF (number 3) (andF (number 2)
    (andF (tripleF 6 3 4 1) (andF (tripleF 6 2 4 0)
      (orF (andF (membershipAt 5 3 2) (.mem 1 0)) (andF (binaryAt 3 5 3 2) (.eq 1 0))))))))))

end Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test
end
end
-- END Q5Bounds.Q5.Lower.Frontend.SatisfactionAtoms

-- BEGIN Q5Bounds.Q5.Lower.Frontend.TermLookup
section


noncomputable section
namespace Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.Terms
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (two rename)

private def nextVar {n} (a b : Fin n) : HF.Formula n :=
  ex (andF (number 0)
    (orF (andF (tagged 1 a.succ 0) (.eq a.succ b.succ))
      (andF (tagged 0 b.succ 0)
        (ex (andF (successor 1 0) (tagged 0 a.succ.succ 0))))))

private def initial {n} (a : Fin n) : HF.Formula n := ex (andF (empty 0) (tagged 0 a.succ 0))

private def reasonF {n} (g x σ a : Fin n) : HF.Formula n :=
  orF (andF (.imp (ex (ex (ordered 1 0 σ.succ.succ))) .bot) (entry σ a x))
    (ex (ex (andF (ordered 1 0 σ.succ.succ)
      (orF (andF (.eq x.succ.succ 1) (rename (fun _ => a.succ.succ) (initial (n := 1) 0)))
        (ex (andF (rename (two a.succ.succ.succ 0) (nextVar 0 1))
          (entry g.succ.succ.succ 1 0)))))))

def lookup : HF.Formula 3 :=
  ex (andF (entry 0 1 2) (.all (.all (.imp (entry 2 1 0) (reasonF 2 5 1 0)))))

end Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.Terms
end
end
-- END Q5Bounds.Q5.Lower.Frontend.TermLookup

-- BEGIN Q5Bounds.Q5.Lower.Frontend.TermRead
section


noncomputable section
namespace Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.Terms
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (Holds two three rename holds_rename three_map)
variable {V : Type} {m : V → V → Prop}
variable (B : HF.Formula 3)

private def nextF {n} (a b : Fin n) : HF.Formula n :=
  andF (.mem b a) (andF (number b)
    (ex (ex (andF (empty 1) (andF (pairF b.succ.succ 1 0) (tagged 2 a.succ.succ 0))))))

private def child (m : V → V → Prop) (a b : V) :=
  Holds m (nextF 0 1) (two a b)

private theorem child_lt {a b : V} (p : child m a b) : m b a :=
  ((eval_and ..).mp p).1

private def sole (m : V → V → Prop) (U σ a x : V) : Prop :=
  m x U ∧ Holds m B (three σ a x) ∧ ∀ y, m y U → Holds m B (three σ a y) → y = x

private def onlyF {n} (u σ a x : Fin n) : HF.Formula n :=
  andF (.mem x u) (andF (rename (three σ a x) B) (.all (.imp (.mem 0 u.succ)
    (.imp (rename (three σ.succ a.succ 0) B) (.eq 0 x.succ)))))

private theorem only_spec {n} (u σ a x : Fin n) (ρ : Fin n → V) :
    Holds m (onlyF B u σ a x) ρ ↔ sole B m (ρ u) (ρ σ) (ρ a) (ρ x) := by
  simp only [onlyF,eval_and,eval_mem,holds_rename,three_map,eval_all,eval_imp,eval_eq,
    Fin.cases_succ,Fin.cases_zero]
  rfl

private def base (m : V → V → Prop) (U σ a x : V) : Prop :=
  sole B m U σ a x ∨ Empty m x ∧ ¬∃ y, sole B m U σ a y

private def step (m : V → V → Prop) (U σ : V) (R : V → V → Prop) (a x : V) : Prop :=
  m x U ∧ ((∃ b, child m a b ∧ R b x) ∨ (¬∃ b, child m a b) ∧ base B m U σ a x)

private def stepF {n} (u σ g a x : Fin n) : HF.Formula n :=
  andF (.mem x u) (orF (ex (andF (rename (two a.succ 0) (nextF 0 1)) (entry g.succ 0 x.succ)))
    (andF (.imp (ex (rename (two a.succ 0) (nextF 0 1))) .bot) (orF (onlyF B u σ a x)
      (andF (empty x) (.imp (ex (onlyF B u.succ σ.succ a.succ 0)) .bot)))))

def recursion (m : V → V → Prop) : SyntaxStep m where
  step := step B m
  formula := stepF B
  spec := by
    intro n u σ g a x ρ
    simp only [stepF,eval_and,eval_mem,eval_or,eval_ex,eval_imp,eval_empty,eval_entry,
      holds_rename,SetArithmetic.two_map,only_spec,Fin.cases_succ,Fin.cases_zero]
    rfl
  small := fun _ _ _ _ _ p => p.1
  congr := by
    intro U σ R T a h x
    apply and_congr Iff.rfl
    apply or_congr _ Iff.rfl
    exact exists_congr fun b => and_congr_right fun e => h b (child_lt e) x

end Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.Terms
end
end
-- END Q5Bounds.Q5.Lower.Frontend.TermRead

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeLine
section



noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.Line
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source.Forcing Source.Forcing.Arithmetic.Test
open GraphKit (ambientPattern ambientPattern_bound depth)
open ScopeTransfer (actuals)

variable {F : Ctx} {n : Nat}

/-- The membership argument of the recursion affects only its semantic
fields. Its formula is identical for every interpretation. -/
def satF : HF.Formula 4 :=
  (decoder.recursion (fun _ _ : Unit => False)).satF 0 1 2 3

def read (p : HF.Formula n) (ρ : Fin n → Raw F) : Form F :=
  inst (ambientPattern p) (actuals n ρ)

theorem read_rank (p : HF.Formula n) (ρ : Fin n → Raw F) :
    formulaRank (read p ρ) ≤ 18 + 4 * depth p := by
  rw [read,inst,Formula.substituteFree,formulaRank_subst]
  exact ambientPattern_bound _

end Q5Bounds.Frontend.CodeInduction.Line
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeLine

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRegion
section


/-! # Recognising the domain of the line interpreter

The single parameter U denotes the entire old part of the region.
All four closure conditions are evaluated in the ambient structure.
-/
namespace Q5Bounds.Frontend.CodeInduction.Line
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (Holds)
open Superhuge (both subset)
open private LaverWA0.VonNeumannArithmetic.inductiveSet from Q5Bounds.Theory.VonNeumannArithmetic

private def downF : HF.Formula 1 :=
  .all (.all (.imp (.mem 1 2) (.imp (.mem 0 1) (.mem 0 2))))

private def powersF : HF.Formula 1 :=
  .all (.imp (.mem 0 1) (ex (andF (.mem 0 2) (.all (both (.mem 0 1) (subset 0 2))))))

private def commonF : HF.Formula 1 :=
  .all (.all (.imp (.mem 1 2) (.imp (.mem 0 2)
    (ex (andF (.mem 0 3) (andF (subset 2 0) (subset 1 0)))))))

private def omegaF : HF.Formula 1 :=
  ex (andF (.mem 0 1) (andF (LaverWA0.VonNeumannArithmetic.inductiveSet 0) (.all (both (.mem 0 1) (VonNeumannArithmetic.number 0)))))

def regionF : HF.Formula 1 :=
  andF downF (andF powersF (andF commonF omegaF))

theorem region_depth : GraphKit.depth regionF ≤ 800 := by decide +kernel

end Q5Bounds.Frontend.CodeInduction.Line
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRegion

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeLineInvariant
section







/-! # A single numerical induction predicate for proof lines

The input is fixed throughout the induction. Each line is verified for
every decoder book, formula and assignment. The designated root is the
second component of the input. The decoder book retains the two tables
and the designation from the internal verifier. The rank-specific
theory obligation is isolated at tag 27.
-/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.Line
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source.Forcing Source.Forcing.Arithmetic.Test
open GraphKit (depth quantify quantify_rank)
open ScopeTransfer (slots slot actuals)
open RawAccessibleNames (guard)
open SetArithmetic (two three)
open VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)


variable {F G : Ctx} {n : Nat}

private def both (p q : HF.Formula n) := andF (.imp p q) (.imp q p)

/-- Parameters U, D and root. Only the designation has a nonnumeric key. -/
def headerF : HF.Formula 3 :=
  .all (.all (both (andF (entry 3 1 0) (.imp (VonNeumannArithmetic.number 1) .bot))
    (andF (.eq 1 2) (.eq 0 4))))

/-- Parameters U and T. A row consists of a term, an assignment and its value. -/
def termsF : HF.Formula 2 :=
  .all (.imp (.mem 0 1) (.all (.imp (VonNeumannArithmetic.number 0) (.all
    (both (tripleF 4 1 2 0)
      ((Terms.recursion Terms.lookup (fun _ _ : Unit => False)).satF 3 2 1 0))))))

/-- Parameters U, D and T. Read atomic truth from the term table. -/
def diagramF : HF.Formula 3 :=
  .all (.imp (.mem 0 1) (.all (.imp (VonNeumannArithmetic.number 0)
    (both (entry 3 0 1)
      (SetArithmetic.rename (three 1 0 4) Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.atoms)))))

def requestRoot : Definable.Formula 2 :=
  .some (.eq (.var 1) (.pair (.var 0) (.var 2)))

def theoryNode : Definable.Formula 1 :=
  .some (.some (.eq (.var 2) (.pair (.var 1) (.pair (.lit 27) (.var 0)))))

/-- Only the theory leaves need the extra rank laws. The replay line
formula already includes reachability, the head and the live assignment. -/
def theoryF : HF.Formula 2 :=
  .all (.all (.all (.imp (SetArithmetic.rename (Decoder.four 4 2 1 0) replay.line)
    (.imp (theoryNode.compile (fun _ => 2))
      (SetArithmetic.rename (Decoder.four 3 4 1 0) satF)))))

/-- The region provides the common bounds and power sets needed for free
assignments. Ordered pairs alone would only cover bound extensions. -/
def closedF : HF.Formula 1 :=
  andF regionF <| andF (.all (.imp (VonNeumannArithmetic.number 0) (.mem 0 1)))
    (.all (.imp (.mem 0 1) (.all (.imp (.mem 0 2)
      (ex (andF (.mem 0 3) (ordered 2 1 0)))))))

/-- Slots are input, U, D, T and root. -/
def bookF : HF.Formula 5 :=
  andF (VonNeumannArithmetic.number 4) <| andF (Definable.pairAt requestRoot 0 4) <|
  andF (SetArithmetic.rename (three 1 2 4) headerF) <|
  andF (SetArithmetic.rename (two 1 3) termsF) <|
  andF (SetArithmetic.rename (three 1 2 3) diagramF) <|
  andF (SetArithmetic.rename (fun _ => 1) closedF) (SetArithmetic.rename (two 1 2) theoryF)

end Q5Bounds.Frontend.CodeInduction.Line
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeLineInvariant

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
section




/-! # Substitution in the guarded encoding of a theory node -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.Line
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test
open Source.Forcing.Realize.Critical.Local (substAmbient ambientRename)
open GraphKit (ambient ambientPattern)
open RawAccessibleNames (guard)
open VonNeumannArithmetic
open SetArithmetic (two rename)

variable {F : Ctx} {Γ : Assumptions F} {n m k d : Nat}

theorem read_ambient (p : HF.Formula n) (ρ : Fin n → Raw F) :
    read p ρ = ambient p ρ := by
  erw [read,ambientPattern,substAmbient]
  exact congrArg (ambient p) (funext (ScopeTransfer.lookup n ρ))

theorem read_rename (p : HF.Formula n) (f : Fin n → Fin m) (ρ : Fin m → Raw F) :
    read (rename f p) ρ = read p (ρ ∘ f) := by
  rw [read_ambient,ambientRename,read_ambient]

private theorem read_imp (p q : HF.Formula n) (ρ : Fin n → Raw F) :
    read (.imp p q) ρ = (read p ρ).imp (read q ρ) := rfl

private theorem drop (x y : Raw F) :
    (x.weakenFree Kind.raw).substituteMapped VariableSubstitution.boundId
      (VariableSubstitution.instantiateFreeTop y) = x := by
  simp only [Term.weakenFree,Renaming.weakenFree,Renaming.free,Term.rename]
  rw [← Term.substituteMapped_of_renaming,Term.substituteMapped_comp]
  exact Term.substituteMapped_id x

private def atTop (p : HF.Formula (n+1)) (ρ : Fin n → Raw F) : Form (.raw :: F) :=
  (guard top).imp (ambient p (Fin.cases top fun j => (ρ j).weakenFree Kind.raw))

private theorem atTop_eq (p : HF.Formula (n+1)) (ρ : Fin n → Raw F) (x : Raw F) :
    (atTop p ρ).instantiateFreeTop x = (guard x).imp (read p (Fin.cases x ρ)) := by
  rw [read_ambient]
  let τ : Actual (.raw :: F) F := VariableSubstitution.instantiateFreeTop x
  let v : Fin (n+1) → Raw (.raw :: F) := Fin.cases top fun j => (ρ j).weakenFree Kind.raw
  refine congrArg₂ Formula.imp (subst_guard top τ) ((substAmbient p v τ).trans ?_)
  apply congrArg (ambient p)
  exact funext (Fin.cases rfl fun j => drop (ρ j) x)

private theorem rename_and (f : Fin n → Fin m) (p q : HF.Formula n) :
    rename f (andF p q) = andF (rename f p) (rename f q) := rfl

private theorem rename_ex (f : Fin n → Fin m) (p : HF.Formula (n+1)) :
    rename f (ex p) = ex (rename (Fin.cases 0 (Fin.succ ∘ f)) p) := rfl

private theorem rename_num (f : Fin n → Fin m) (x : Fin n) (j : Nat) :
    rename f (numeralF x j) = numeralF (f x) j := by
  induction j generalizing n m with
  | zero => rw [numeralF,numeralF]; rfl
  | succ j ih =>
    rw [numeralF,numeralF,rename_ex,rename_and,ih]
    rfl

private theorem rename_comp {l : Nat} (p : HF.Formula l) (f : Fin n → Fin m)
    (g : Fin l → Fin n) : rename f (rename g p) = rename (f ∘ g) p := by
  induction p generalizing m n with
  | bot | eq | mem => rfl
  | imp p q a b => exact congrArg₂ HF.Formula.imp (a ..) (b ..)
  | all p ih =>
    rw [rename,rename,rename,ih]
    congr 2
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

private theorem rename_prod (f : Fin n → Fin m) (x y z : Fin n) :
    rename f (prodF x y z) = prodF (f x) (f y) (f z) := by
  rw [prodF,rename_comp,SetArithmetic.three_map,prodF]

set_option maxRecDepth 4096 in
private theorem rename_plus (f : Fin n → Fin m) (x y z : Fin n) :
    rename f (plus x y z) = plus (f x) (f y) (f z) := rfl

private theorem rename_or (f : Fin n → Fin m) (p q : HF.Formula n) :
    rename f (orF p q) = orF (rename f p) (rename f q) := rfl

private theorem rename_pair (f : Fin n → Fin m) (x y z : Fin n) :
    rename f (pairF x y z) = pairF (f x) (f y) (f z) := by
  simp only [pairF,rename_or,rename_and,rename_ex,rename_prod,rename_plus]
  rfl

private theorem rename_number (f : Fin n → Fin m) (x : Fin n) :
    rename f (VonNeumannArithmetic.number x) = VonNeumannArithmetic.number (f x) := rfl

private theorem rename_eq (f : Fin n → Fin m) (x y : Fin n) :
    rename f (.eq x y) = .eq (f x) (f y) := rfl

private theorem encoded :
    theoryNode.compile (fun _ => (2 : Fin 5)) =
      rename (fun _ => (2 : Fin 5)) (theoryNode.compile (fun _ => (0 : Fin 1))) := by
  simp only [theoryNode,Definable.Formula.compile,Definable.Term.compile,
    rename_ex,rename_and,rename_eq,rename_number,rename_pair,rename_num]
  rfl

end Q5Bounds.Frontend.CodeInduction.Line
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

-- BEGIN Q5Bounds.Q5.Lower.BoundedForcing
section


/-! # Translating forcing with a fixed set of representatives -/

namespace Q5Bounds.Q5.Lower.Superhuge.GroundTransfer

open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename)
open Q5Bounds.Choice.SetForcing
open Atomic (five)

namespace Restricted

/-- The variable slots before the tuple are the condition, carrier,
order relation and set of names, in that order. -/
def translate (a : Atomic) {k : Nat} : HF.Formula k → {n : Nat} →
    Fin n → Fin n → Fin n → Fin n → (Fin k → Fin n) → HF.Formula n
  | .bot, _, _, _, _, _, _ => .bot
  | .eq i j, _, p, c, d, _, σ => rename (five p (σ i) (σ j) c d) a.equal
  | .mem i j, _, p, c, d, _, σ => rename (five p (σ i) (σ j) c d) a.member
  | .imp φ ψ, _, p, c, d, b, σ =>
    .all (.imp (.mem 0 c.succ) (.imp (entry d.succ 0 p.succ)
      (.imp (translate a φ 0 c.succ d.succ b.succ (Fin.succ ∘ σ))
        (translate a ψ 0 c.succ d.succ b.succ (Fin.succ ∘ σ)))))
  | .all φ, _, p, c, d, b, σ =>
    .all (.imp (.mem 0 b.succ)
      (translate a φ p.succ c.succ d.succ b.succ (Fin.cases 0 (Fin.succ ∘ σ))))

def slots {k : Nat} (i : Fin k) : Fin (k+4) := i.succ.succ.succ.succ

def test (a : Atomic) {k : Nat} (φ : HF.Formula k) : HF.Formula (k+4) :=
  translate a φ 0 1 2 3 slots

end Restricted

end Q5Bounds.Q5.Lower.Superhuge.GroundTransfer
end
-- END Q5Bounds.Q5.Lower.BoundedForcing

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeLineGround
section




noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.Line.Ground
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic

open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer

open GraphKit (depth depth_and depth_rename)

variable {r n : Nat}

private theorem depth_bound (φ : HF.Formula r) (p c d b : Fin n) (σ : Fin r → Fin n) :
    depth (Restricted.translate atomic φ p c d b σ) ≤ 86 + 4 * depth φ := by
  induction φ generalizing n with
  | bot => simp only [Restricted.translate,depth]; decide
  | eq =>
    rw [Restricted.translate,depth_rename,depth]
    decide +kernel
  | mem =>
    rw [Restricted.translate,depth_rename,depth]
    decide +kernel
  | imp φ ψ ih jh =>
    have lo := ih 0 c.succ d.succ b.succ (Fin.succ ∘ σ)
    have hi := jh 0 c.succ d.succ b.succ (Fin.succ ∘ σ)
    have short : depth (entry d.succ 0 p.succ) ≤ 86 := of_decide_eq_true rfl
    rw [Restricted.translate]
    simp only [depth]
    omega
  | all φ ih =>
    have lo := ih p.succ c.succ d.succ b.succ (Fin.cases 0 (Fin.succ ∘ σ))
    rw [Restricted.translate]
    simp only [depth]
    omega

end Q5Bounds.Frontend.CodeInduction.Line.Ground
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeLineGround
