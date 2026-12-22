import Q5Bounds.Compiler.Heredity
import Q5Bounds.Compiler.Representatives
import Hub.Bundle

-- BEGIN Q5Bounds.Q5.Lower.Frontend.Domain
section



/-! # Substitution in the hereditary domain -/
namespace Q5Bounds.Frontend
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus
open RawEventualHeredity (nameEquality)
open RawMemberRepresentative (quotientMember)
open RawAccessibleNames (guard)

variable {F G : Ctx}

theorem subst_nameEquality (x y : Raw G) (σ : Actual G F) :
    inst (nameEquality x y) σ =
      nameEquality (x.substituteMapped VariableSubstitution.boundId σ)
        (y.substituteMapped VariableSubstitution.boundId σ) := by
  simp only [nameEquality, inst, Formula.substituteFree, Substitution.free_map, Formula.substitute]
  rw [Formula.substituteMapped_comp]
  congr 1
  funext s i
  cases i with
  | here => rfl
  | there j => cases j with
    | here => rfl
    | there k => cases k

theorem subst_quotientMember (x y : Raw G) (σ : Actual G F) :
    inst (quotientMember x y) σ =
      quotientMember (x.substituteMapped VariableSubstitution.boundId σ)
        (y.substituteMapped VariableSubstitution.boundId σ) := by
  simp only [quotientMember, inst, Formula.substituteFree, Substitution.free_map, Formula.substitute]
  rw [Formula.substituteMapped_comp]
  congr 1
  · funext s i
    cases i with
    | here => rfl
    | there j => cases j with
      | here => rfl
      | there k => cases k
  · funext s i
    cases i

private theorem abstractClass {s : Kind} (x : Expr F s) :
    (x.weakenFree Kind.cls).substituteMapped
      (VariableSubstitution.abstractBound (σ := language) Kind.cls)
      VariableSubstitution.abstractFreeTop = x.weakenBound Kind.cls := by
  induction x using Term.rec (motive_2 := fun k (a : Arguments language [] F k) =>
    (a.weakenFree Kind.cls).substituteMapped (VariableSubstitution.abstractBound (σ := language) Kind.cls)
      VariableSubstitution.abstractFreeTop = a.weakenBound Kind.cls) with
  | bvar i => cases i
  | fvar => rfl
  | app f a ih => exact congrArg (Term.app f) ih
  | nil => rfl
  | cons x a ih jh => exact congrArg₂ Arguments.cons ih jh

open private LaverWA0.RawAccessibleNames.progressive from Q5Bounds.Compiler.Heredity

private def classStep (F : Ctx) : Formula language [.cls] F :=
  (LaverWA0.RawAccessibleNames.progressive (.fvar .here)).abstractFreeTop

private theorem guard_eq (x : Raw F) :
    guard x = .forallE .cls ((classStep F).imp
      (.rel .belongs (.cons (x.weakenBound Kind.cls) (.cons (.bvar .here) .nil)))) := by
  rw [← abstractClass x]
  rfl

theorem subst_guard (x : Raw G) (σ : Actual G F) :
    inst (guard x) σ = guard (x.substituteMapped VariableSubstitution.boundId σ) := by
  rw [guard_eq, guard_eq]
  simp only [inst, Formula.substituteFree, Substitution.free_map, Formula.substitute,
    Formula.substituteMapped, Arguments.substituteMapped, Term.substituteMapped_weakenBound]
  rfl

end Q5Bounds.Frontend
end
-- END Q5Bounds.Q5.Lower.Frontend.Domain

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeLocalLogic
section


/-! # Witness logic for the transfer and reflection tests

The pure set language uses implication and falsity for conjunction
and existence. The public reflection test instead expects a literal
existential with the hereditary guard on its witness.
-/
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local
open Q5Bounds.Q5 Q5Bounds.Q5.Lower GraphKit
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Uniform (inputScope)
open Proof

variable {F : Ctx} {Γ : Assumptions F} {r h : Nat}
abbrev Pred (F : Ctx) := Form (.raw :: F)
variable {A P B M : Pred F}

abbrev seek (A P : Pred F) : Form F :=
  ((A.imp (P.imp .falsum)).forallFreeTop Kind.raw).imp .falsum

abbrev evidence (A P : Pred F) : Pred F := A.conj (P.imp .falsum).neg

abbrev both (M P : Pred F) : Pred F := (M.imp (P.imp .falsum)).imp .falsum

private def pack (A P : Pred F) :
    Proof Γ ((seek A P).imp ((evidence A P).existsFreeTop Kind.raw)) := by
  apply Proof.intro
  apply Proof.byContradiction
  refine Proof.mp (.hyp (.there .here)) (.allI (.intro (.intro ?_)))
  have val : Proof (P :: A :: liftHyps .raw (((evidence A P).existsFreeTop Kind.raw).neg :: seek A P :: Γ)) (evidence A P) := .andI (.hyp (.there .here))
    (.notI (.mp (.hyp .here) (.hyp (.there .here))))
  exact Proof.contradiction (Proof.exIHere val) (.hyp (.there (.there .here)))

private def send (A P B M : Pred F) (m : Proof Γ ((B.imp (A.imp M)).forallFreeTop Kind.raw)) :
    Proof Γ (((B.conj (evidence A P)).existsFreeTop Kind.raw).imp (seek A (both M P))) := by
  apply Proof.intro
  apply Proof.intro
  apply Proof.exE (p := B.conj (evidence A P)) (q := .falsum) (.hyp (.there .here))
  let left : Form F := (B.conj (evidence A P)).existsFreeTop Kind.raw
  let right : Form F := (A.imp ((both M P).imp .falsum)).forallFreeTop Kind.raw
  let Δ : Assumptions (.raw::F) := B.conj (evidence A P) :: liftHyps .raw (right :: left :: Γ)
  have witness : Proof Δ (B.conj (evidence A P)) := .hyp .here
  have atM := Proof.allEHere (p := B.imp (A.imp M))
    (((m.weaken left).weaken right).lift .raw |>.weaken (B.conj (evidence A P)))
  have mem := (atM.mp witness.left).mp witness.right.left
  have prior : Proof (right :: left :: Γ) right := .hyp .here
  have against := Proof.allEHere (p := A.imp ((both M P).imp .falsum))
    ((prior.lift .raw).weaken (B.conj (evidence A P)))
  refine (against.mp witness.right.left).mp (.intro ?_)
  exact Proof.contradiction (Proof.mp (.hyp .here) (mem.weaken _)) (witness.right.right.weaken _)

private theorem dist (a b c : Nat) : max a b + c = max (a+c) (b+c) := by omega

theorem packCost (a : formulaRank A ≤ r) (p : formulaRank P ≤ r) :
    Deduction Γ ((seek A P).imp ((evidence A P).existsFreeTop Kind.raw)) (r+20) 24 := by
  refine ⟨pack A P,?_,?_⟩
  · simp only [pack,Proof.byContradiction,Proof.falseE,Proof.notI,Proof.rank_contradiction,
      Proof.rank_exIHere,Proof.rank_andI,Proof.rank,formulaRank_weaken,formulaRank_all,formulaRank_ex,
      seek,evidence,formulaRank,sortRank,dist,max_le_iff]
    repeat' apply And.intro
    all_goals omega
  · simp only [pack,Proof.byContradiction,Proof.falseE,Proof.notI,Proof.height_contradiction,
      Proof.height_exIHere,Proof.height_andI,height]
    omega

set_option maxHeartbeats 500000 in
theorem sendCost (a : formulaRank A ≤ r) (p : formulaRank P ≤ r)
    (b : formulaRank B ≤ r) (m : formulaRank M ≤ r)
    (d : Deduction Γ ((B.imp (A.imp M)).forallFreeTop Kind.raw) r h) :
    Deduction Γ (((B.conj (evidence A P)).existsFreeTop Kind.raw).imp (seek A (both M P)))
      (r+24) (h+24) := by
  have zero : formulaRank ((Formula.falsum : Form F).weakenFree Kind.raw) = 0 := rfl
  obtain ⟨u,ur,uh⟩ := d
  refine ⟨send _ _ _ _ u,?_,?_⟩
  · simp only [send,Proof.exE,rank_contradiction,rank_allEHere,rank_lift,
      rank_left,rank_right,Proof.rank,formulaRank_weaken,formulaRank_all,formulaRank_ex,
      seek,evidence,both,formulaRank,sortRank,dist,max_le_iff]
    repeat' apply And.intro
    all_goals
      first
      | omega
      | erw [rank_allEHere,Proof.rank,rank_lift,Proof.rank]
        simp only [formulaRank,dist,max_le_iff]
        repeat' apply And.intro
        all_goals omega
  · simp only [send,Proof.exE,height_contradiction,height_allEHere,height_lift,
      height_left,height_right,height,dist,max_le_iff]
    repeat' apply And.intro
    all_goals
      first
      | omega
      | erw [height_allEHere,height,height_lift,height]
        omega

end Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeLocalLogic

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeLocalPattern
section



/-! # Matching the transfer clauses with the reflected witness formula -/
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local
open Q5Bounds.Q5 Q5Bounds.Q5.Lower GraphKit
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Uniform (inputScope)
open Proof

open RawAccessibleNames (guard)
open RawMemberRepresentative (quotientMember)
open VonNeumannArithmetic (ex andF)
open private Q5Bounds.Frontend.abstractTerm from Hub.Bundle
open private Q5Bounds.Q5.Lower.GraphKit.ambient_rank from Hub.GraphRank

variable {F G : Ctx} {m n : Nat}

abbrev top : Raw (.raw :: F) := .fvar .here
abbrev old (x : Raw F) := x.weakenFree Kind.raw

private theorem substAll (P : Pred G) (σ : Actual G F) :
    inst (P.forallFreeTop Kind.raw) σ = (pullNext P σ).forallFreeTop Kind.raw := by
  simp only [inst,pullNext,Formula.substituteFree,Formula.forallFreeTop,Formula.abstractFreeTop,
    Formula.substitute,Substitution.abstractFreeTop,Substitution.free_map,Formula.substituteMapped]
  rw [Formula.substituteMapped_comp,Formula.substituteMapped_comp]
  congr 2
  funext i v
  cases v with
  | here => rfl
  | there v => exact (Q5Bounds.Frontend.abstractTerm (σ v)).symm

private theorem mapped {s : Kind} (x : Expr G s) (σ : Actual G F) :
    (x.weakenFree Kind.raw).substituteMapped VariableSubstitution.boundId (VariableSubstitution.liftFree Kind.raw σ) =
      (x.substituteMapped VariableSubstitution.boundId σ).weakenFree Kind.raw := by
  induction x using Term.rec (motive_2 := fun k (a : Arguments language [] G k) =>
    (a.weakenFree Kind.raw).substituteMapped VariableSubstitution.boundId
      (VariableSubstitution.liftFree Kind.raw σ) =
    (a.substituteMapped VariableSubstitution.boundId σ).weakenFree Kind.raw) with
  | bvar i => cases i
  | fvar => rfl
  | app f a ih => exact congrArg (Term.app f) ih
  | nil => rfl
  | cons x a ih jh => exact congrArg₂ Arguments.cons ih jh

theorem substAmbient (P : HF.Formula n) (ρ : Fin n → Raw G) (σ : Actual G F) :
    inst (ambient P ρ) σ =
      ambient P (fun i => (ρ i).substituteMapped VariableSubstitution.boundId σ) := by
  induction P generalizing G F with
  | bot => rfl
  | eq => exact subst_nameEquality ..
  | mem => exact subst_quotientMember ..
  | imp P Q ih jh => exact congrArg₂ Formula.imp (ih ρ σ) (jh ρ σ)
  | all P ih =>
    rw [ambient,ambient,substAll]
    apply congrArg (Formula.forallFreeTop (σ := language) Kind.raw)
    let t : Actual (.raw :: G) (.raw :: F) := VariableSubstitution.liftFree Kind.raw σ
    let v : Fin _ → Raw (.raw :: G) := Fin.cases top (fun i => old (ρ i))
    refine congrArg₂ Formula.imp (subst_guard top t) ((ih v t).trans ?_)
    apply congrArg (ambient P)
    funext i
    exact Fin.cases rfl (fun j => mapped (ρ j) σ) i

theorem ambientRename (P : HF.Formula n) (f : Fin n → Fin m) (ρ : Fin m → Raw F) :
    ambient (SetArithmetic.rename f P) ρ = ambient P (ρ ∘ f) := by
  induction P generalizing F m with
  | bot | eq | mem => rfl
  | imp P Q ih jh => exact congrArg₂ Formula.imp (ih ..) (jh ..)
  | all P ih =>
    rw [SetArithmetic.rename,ambient,ambient,ih]
    congr 3
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

variable (P : HF.Formula 2) (x c : Raw inputScope)
abbrev payload := ambient P (SetArithmetic.two (top : Raw (.raw :: inputScope)) (old x))
abbrev boundMem := quotientMember (top : Raw (.raw :: inputScope)) (old c)
abbrev find := inst (ambientPattern (ex P)) (oneArg x)
abbrev inside := inst (ambientPattern (boundedBy P)) (twoArgs c x)
abbrev localize := graphLaw cutoff (counterexample (.imp P .bot)) (oneArg x)

theorem find_eq : find P x = seek (guard top) (payload P x) := by
  erw [find,ambientPattern,substAmbient]
  have e : (fun i : Fin 1 => oneArg x (ScopeTransfer.slot 1 i)) = fun _ => x :=
    funext (Fin.cases rfl fun i => nomatch i)
  change ambient (ex P) (fun i : Fin 1 => oneArg x (ScopeTransfer.slot 1 i)) = _
  rw [e]
  rfl

theorem inside_eq : inside P x c = seek (guard top) (both (boundMem c) (payload P x)) := by
  erw [inside,ambientPattern,substAmbient]
  have eq : (fun i : Fin 2 => twoArgs c x (ScopeTransfer.slot 2 i)) = SetArithmetic.two c x :=
    funext (Fin.cases rfl fun i => Fin.cases rfl (fun j => nomatch j) i)
  change ambient (boundedBy P) (fun i : Fin 2 => twoArgs c x (ScopeTransfer.slot 2 i)) = _
  rw [eq]
  let f : Fin 2 → Fin 3 := Fin.cases 0 (fun i => i.succ.succ)
  let ρ : Fin 3 → Raw (.raw :: inputScope) := Fin.cases top (fun i => old (SetArithmetic.two c x i))
  change seek (guard top) (both (boundMem c) (ambient (SetArithmetic.rename f P) ρ)) = _
  have e : ρ ∘ f = SetArithmetic.two top (old x) :=
    funext (Fin.cases rfl fun i => Fin.cases rfl (fun j => nomatch j) i)
  rw [ambientRename,e]

theorem localize_eq :
    localize P x =
    ((evidence (guard top) (payload P x)).existsFreeTop Kind.raw).imp
      (bounded cutoff (evidence (guard top) (payload P x))) := by
  have step : pullNext (counterexample (.imp P .bot)) (oneArg x) =
      evidence (guard top) (payload P x) := by
    unfold counterexample pullNext
    let t : Actual (.raw :: ScopeTransfer.slots 1) (.raw :: inputScope) :=
      VariableSubstitution.liftFree Kind.raw (oneArg x)
    refine congrArg₂ Formula.conj (subst_guard top t) (congrArg Formula.neg ?_)
    change inst (ambientPattern (.imp P .bot)) t = _
    erw [ambientPattern,substAmbient,ambient,ambient]
    refine congrArg (fun ρ => (ambient P ρ).imp .falsum) ?_
    exact funext (Fin.cases rfl fun i => Fin.cases rfl (fun j => nomatch j) i)
  erw [localize,graphLaw,existence,subst_exists,step]

theorem payloadRank (hp : GraphKit.depth P ≤ 620) : formulaRank (payload P x) ≤ 2498 :=
  (Q5Bounds.Q5.Lower.GraphKit.ambient_rank P _).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left 4 hp) 18)

theorem memberRank : formulaRank (boundMem c) ≤ 18 :=
  Q5Bounds.Q5.Lower.GraphKit.ambient_rank (.mem 0 1 : HF.Formula 2)
    (SetArithmetic.two (top : Raw (.raw :: inputScope)) (old c))

theorem findRank (hp : GraphKit.depth P ≤ 620) : formulaRank (find P x) ≤ 2520 := by
  have b := payloadRank P x hp
  have g : formulaRank (guard (top : Raw (.raw::inputScope))) ≤ 12 := by decide
  rw [find_eq]
  simp only [formulaRank_all,formulaRank]
  omega

theorem insideRank (hp : GraphKit.depth P ≤ 620) : formulaRank (inside P x c) ≤ 2520 := by
  have b := payloadRank P x hp
  have m := memberRank c
  have g : formulaRank (guard (top : Raw (.raw::inputScope))) ≤ 12 := by decide
  rw [inside_eq]
  simp only [both,formulaRank_all,formulaRank]
  omega

end Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeLocalPattern

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeLocalPull
section


/-! # Pulling a witness into a named level -/
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local
open Q5Bounds.Q5 Q5Bounds.Q5.Lower GraphKit
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Uniform (inputScope)
open Proof

open RawAccessibleNames (guard)

variable {r h : Nat} {Γ : Assumptions inputScope}
  {x y w z : Raw inputScope} {P : HF.Formula 2}

abbrev low : Pred inputScope := below top (old cutoff)
abbrev right (P : HF.Formula 2) (x : Raw inputScope) :=
  bounded cutoff (evidence (guard (top : Raw (.raw :: inputScope))) (payload P x))
abbrev covers (z : Raw inputScope) : Form inputScope :=
  (low.imp ((guard top).imp (boundMem z))).forallFreeTop Kind.raw

theorem receive (hp : GraphKit.depth P ≤ 620)
    (f : Deduction Γ (find P x) r h)
    (law : Deduction Γ (localize P x) r h) :
    Deduction Γ (right P x) (max r 2518) (max h 24 + 2) := by
  rw [find_eq] at f
  rw [localize_eq] at law
  have g : formulaRank (guard (top : Raw (.raw::inputScope))) ≤ 2498 := by decide
  have v := packCost (Γ := Γ) g (payloadRank P x hp)
  exact (law.mp (v.mp f)).enlarge (by omega) (by omega)

theorem code (hp : GraphKit.depth P ≤ 620) (lo : 2498 ≤ r)
    (d : Deduction Γ (covers z) r h) (a : Deduction Γ (right P x) r h) :
    Deduction Γ (inside P x z) (r+24) (h+25) := by
  have g : formulaRank (guard (top : Raw (.raw::inputScope))) ≤ 2498 := by decide
  have mem := sendCost (Γ := Γ) (g.trans lo) ((payloadRank P x hp).trans lo)
    ((show formulaRank low ≤ 2498 by decide).trans lo)
    ((memberRank z).trans (le_trans (by decide : 18 ≤ 2498) lo)) d
  rw [inside_eq]
  exact (mem.mp a).enlarge (by omega) (by omega)

theorem across {F : Ctx} {Δ : Assumptions F} {a b : Form F}
    (ra : formulaRank a ≤ 2520) (rb : formulaRank b ≤ 2520)
    (m : Deduction Δ (a.iff b) r h) (d : Deduction Δ a r h) :
    Deduction Δ b (max 2530 r) (h+2) := by
  obtain ⟨u,ur,uh⟩ := m
  obtain ⟨v,vr,vh⟩ := d
  refine ⟨u.forward.mp v,?_,?_⟩
  · rw [Proof.rank,rank_forward]
    simp only [formulaRank]
    omega
  · rw [height,height_forward]
    omega

theorem back {F : Ctx} {Δ : Assumptions F} {a b : Form F}
    (ra : formulaRank a ≤ 2520) (rb : formulaRank b ≤ 2520)
    (m : Deduction Δ (a.iff b) r h) (d : Deduction Δ b r h) :
    Deduction Δ a (max 2530 r) (h+2) := by
  apply (m.backward.mp d).enlarge
  · simp only [formulaRank]
    omega
  · omega

theorem pull {Γ : Assumptions inputScope} (hp : GraphKit.depth P ≤ 620)
    (lo : 5961 ≤ r) (hh : 118 ≤ h)
    (shift : Deduction Γ ((find P x).iff (find P y)) r h)
    (shrink : Deduction Γ (localize P y) r h)
    (level : Deduction Γ (covers z) r h)
    (move : Deduction Γ ((inside P x w).iff (inside P y z)) r h)
    (yes : Deduction Γ (find P x) r h) :
    Deduction Γ (inside P x w) (r+24) (h+31) := by
  have up := across (findRank _ _ hp) (findRank _ _ hp) shift yes
  have got := receive hp (up.enlarge (by omega : max 2530 r ≤ r) le_rfl)
    (shrink.enlarge le_rfl (by omega))
  have small : Deduction Γ (right P y) r (h+4) := got.enlarge (by omega) (by omega)
  have down := code hp (by omega : 2498 ≤ r) (level.enlarge le_rfl (by omega)) small
  exact (back (insideRank _ _ _ hp) (insideRank _ _ _ hp)
    (move.enlarge (by omega) (by omega)) down).enlarge (by omega) (by omega)

end Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeLocalPull

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeLocalLevel
section



/-! # Interpreting the level name in the returned existential -/
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local
open Q5Bounds.Q5 Q5Bounds.Q5.Lower GraphKit
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Uniform (inputScope)
open Proof

open RawAccessibleNames (guard)
open RawEventualHeredity (nameEquality)
open RawMemberRepresentative (quotientMember)


variable {Γ : Assumptions inputScope} {r h : Nat} {w z : Raw inputScope}

abbrev leftCut := GraphSetup.left.weakenFree Kind.num
abbrev upperCut := GraphSetup.follow.weakenFree Kind.num

abbrev eligible := guard (top : Raw (.raw::inputScope))

theorem inHierarchy {t : Test} (ht : t ∈ fixedHierarchyTests) : t ∈ standard requests := by
  have st : t ∈ stageTests :=
    List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ ht))
  exact inOrders (List.mem_append_right _ (List.mem_append_right _ st))

theorem inLevel {t : Test} (ht : t ∈ levelTests) : t ∈ standard requests :=
  inHierarchy (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ht)))

theorem inRank {t : Test} (ht : t ∈ functionTests rankFormula) : t ∈ standard requests :=
  inHierarchy (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ht)))

theorem markLeft : Deduction context (below leftCut cutoff) 5961 113 :=
  initialFacts.left.left.left.right.right.enlarge (by decide) le_rfl

def coverLaw {F : Ctx} (g : Cls F) (w r : Raw F) : Form F :=
  ((edge (g.weakenFree Kind.raw) (w.weakenFree Kind.raw) top).imp
    (((below top ((r.weakenFree Kind.raw).weakenFree Kind.raw)).imp
      (below top (old top))).forallFreeTop Kind.raw)).forallFreeTop Kind.raw

theorem limits : Deduction context (coverLaw key leftCut cutoff) 5961 113 :=
  initialFacts.right.left.left.enlarge (by decide +kernel) (by decide)

abbrev penultimate := GraphSetup.prior.weakenFree Kind.num

theorem penultBound : Deduction context (below penultimate cutoff) 5961 114 :=
  initialFacts.left.left.left.right.left.right.enlarge (by decide +kernel) le_rfl

theorem penultEdge : Deduction context (edge key image penultimate) 5961 114 :=
  initialFacts.left.left.left.right.left.left.enlarge (by decide +kernel) le_rfl

theorem nextEdge : Deduction context (edge key penultimate upperCut) 5961 113 :=
  initialFacts.left.left.right.right.right.enlarge (by decide +kernel) le_rfl

theorem highBoundary : Deduction context (below upperCut cutoff) 5961 114 :=
  initialFacts.left.left.right.left.left.right.enlarge (by decide +kernel) le_rfl

theorem leftBound : Deduction context (below leftCut upperCut) 5961 113 :=
  initialFacts.left.left.right.left.right.enlarge (by decide +kernel) le_rfl

end Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeLocalLevel

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeLocalRank
section



/-! # A reflected name of the ordinal height has an outgoing edge -/
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local
open Q5Bounds.Q5 Q5Bounds.Q5.Lower GraphKit
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Uniform (inputScope)
open Proof

variable {r h : Nat} {x y w z : Raw inputScope}

abbrev imageExists : Pred inputScope :=
  (edge ((key.weakenFree Kind.raw).weakenFree Kind.raw) (old top) top).existsFreeTop Kind.raw

theorem totality : Deduction context ((low.imp imageExists).forallFreeTop Kind.raw) 5961 111 :=
  initialFacts.left.right.left.enlarge (by decide) le_rfl
end Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeLocalRank

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeLocalCritical
section


/-! # The owner test at the displayed critical cutoff -/
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local
open Q5Bounds.Q5 Q5Bounds.Q5.Lower GraphKit
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Uniform (inputScope)
open Proof

variable {r h : Nat}

open private Q5Bounds.Q5.Lower.GraphKit.transitivity from Q5Bounds.Q5.Lower.GraphFacts

theorem lowerBelow : Deduction context (below leftCut cutoff) 5961 115 := by
  have ht : Test.deduction Q5Bounds.Q5.Lower.GraphKit.transitivity ∈ standard requests :=
    List.mem_append_left _ (.tail _ (.tail _ (.head _)))
  have law : Deduction context
      ((below leftCut upperCut).imp ((below upperCut cutoff).imp (below leftCut cutoff))) 5961 111 :=
    ((((test ht).allEBound cutoff).allEBound upperCut).allEBound leftCut).enlarge (by decide +kernel) le_rfl
  exact ((law.mp leftBound).mp highBoundary).enlarge (by decide +kernel) le_rfl

theorem startBelow : Deduction context (below start cutoff) 5961 116 := by
  have ht : Test.deduction Q5Bounds.Q5.Lower.GraphKit.transitivity ∈ standard requests :=
    List.mem_append_left _ (.tail _ (.tail _ (.head _)))
  have lower : Deduction context (below start leftCut) 5961 114 :=
    initialFacts.left.left.right.left.left.left.enlarge (by decide +kernel) le_rfl
  have law : Deduction context
      ((below start leftCut).imp ((below leftCut cutoff).imp (below start cutoff))) 5961 111 :=
    ((((test ht).allEBound cutoff).allEBound leftCut).allEBound start).enlarge (by decide +kernel) le_rfl
  exact ((law.mp lower).mp lowerBelow).enlarge (by decide +kernel) le_rfl

end Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeLocalCritical
