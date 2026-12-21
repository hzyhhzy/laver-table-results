import Hub.ForcingGraphDownBase
import Hub.ForcingGraphGapDomain
import Hub.CodeUnionAgreement
import Hub.ForcingGraphIndexScope
import Hub.ForcingGraphGapOne
import Hub.CodeComposeRank
import Hub.CodeGroundUniversal
import Hub.CodeNumericCheck
import Hub.CodeDecideChecks
import Hub.CodeSetOrderPairs

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeOwnerBinary
section


/-! # Reflection with two independently marked parameters -/
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local.Owner.Binary
open Q5Bounds.Q5 Q5Bounds.Q5.Lower GraphKit
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Uniform (inputScope)
open Proof

open GraphSetup (names)
open RawAccessibleNames (guard)
open private Q5Bounds.Q5.Lower.GraphKit.ambient_rank from Hub.GraphRank

open private bundleRank testRank from Hub.Bundle

private abbrev V : Ctx := .raw :: B
private abbrev slot : Ctx := [.raw,.raw]
private def arg : Actual slot B :=
  VariableSubstitution.cons top (VariableSubstitution.cons (old top) VariableSubstitution.empty)
private def insertNum : Actual (.raw :: .raw :: names) B :=
  VariableSubstitution.of_renaming
    (VariableRenaming.lift (VariableRenaming.lift (VariableRenaming.weaken Kind.num)))

private theorem twoSlots (P : Form (.raw :: .raw :: names)) {t : Test}
    (h : t ∈ standard requests)
    (eq : t.statement = (P.forallFreeTop Kind.raw).forallFreeTop Kind.raw) :
    Deduction (liftHyps .raw (liftHyps .raw context)) (inst P insertNum) 5961 112 := by
  have d := test h
  rw [eq,weaken_forall,rename_forall] at d
  have a := opened (opened d)
  rw [show P.renameFree (VariableRenaming.lift (VariableRenaming.lift
    (VariableRenaming.weaken Kind.num))) = inst P insertNum from
    (Formula.substituteMapped_of_renaming _ P).symm] at a
  have bound := testRank bundleRank h
  rw [eq,formulaRank_all,formulaRank_all] at bound
  rw [formulaRank_all,show formulaRank (inst P insertNum) = formulaRank P from
    formulaRank_subst P _] at a
  exact a.enlarge (by omega) le_rfl

private theorem liftLaw (P : Form (.raw :: slot)) :
    inst (graphLaw (cutAt slot) P (single slot)) insertNum = graphLaw (old (old cutoff)) P arg := by
  change ((existence P (single slot)).substituteFree insertNum).imp
    (inst (bounded (cutAt slot) (pullNext P (single slot))) insertNum) = _
  unfold existence bounded
  rw [inst_subst,subst_exists _ insertNum]
  change (inst (P.existsFreeTop Kind.raw) _).imp
    (((below top (old (old (old cutoff)))).conj
    ((pullNext P (single slot)).substituteFree
      (VariableSubstitution.liftFree Kind.raw insertNum))).existsFreeTop Kind.raw) = _
  unfold pullNext
  rw [inst_subst]
  refine congrArg₂ Formula.imp ?_ (congrArg (Formula.existsFreeTop (σ := language) Kind.raw)
    (congrArg₂ Formula.conj rfl ?_))
  · apply congrArg (fun t : Actual slot B => inst (P.existsFreeTop Kind.raw) t)
    funext _ i
    cases i with
    | here => rfl
    | there j => cases j with
      | here => rfl
      | there k => cases k
  · apply congrArg (fun t : Actual (.raw::slot) V => inst P t)
    funext _ i
    cases i with
    | here => rfl
    | there j => cases j with
      | here => rfl
      | there k => cases k with
        | here => rfl
        | there l => cases l

abbrev value (P : HF.Formula 3) := ambient P (SetArithmetic.three (top : Raw V) (old top) (old (old top)))
abbrev witness (P : HF.Formula 3) := evidence (guard top) (value P)
abbrev reflected (P : HF.Formula 3) : Form B :=
  ((witness P).existsFreeTop Kind.raw).imp (bounded (old (old cutoff)) (witness P))

private theorem reflectedEq (P : HF.Formula 3) :
    graphLaw (old (old cutoff)) (counterexample (.imp P .bot)) arg = reflected P := by
  have step : pullNext (counterexample (.imp P .bot)) arg = witness P := by
    unfold counterexample pullNext
    let t : Actual (.raw :: ScopeTransfer.slots 2) V :=
      VariableSubstitution.liftFree Kind.raw arg
    refine congrArg₂ Formula.conj (subst_guard top t) (congrArg Formula.neg ?_)
    change inst (ambientPattern (.imp P .bot)) t = _
    erw [ambientPattern,substAmbient,ambient,ambient]
    refine congrArg (fun ρ => (ambient P ρ).imp .falsum) ?_
    exact funext (Fin.cases rfl fun i => Fin.cases rfl (Fin.cases rfl fun j => j.elim0) i)
  erw [graphLaw,existence,subst_exists,step]

theorem reflectAtOwner (P : HF.Formula 3) (ht : failureTest (.imp P .bot) ∈ standard requests) :
    Deduction (liftHyps .raw (liftHyps .raw context))
      ((below top (old (old cutoff))).imp ((below (old top) (old (old cutoff))).imp
        (reflected P))) 5961 112 := by
  have d := twoSlots (reflect (counterexample (.imp P .bot)) (cutAt slot) (single slot)) ht rfl
  change Deduction (liftHyps .raw (liftHyps .raw context))
    ((below top (old (old cutoff))).imp ((below (old top) (old (old cutoff))).imp
      (inst (graphLaw (cutAt slot) (counterexample (.imp P .bot)) (single slot)) insertNum)))
    5961 112 at d
  erw [liftLaw (counterexample (.imp P .bot)),reflectedEq] at d
  exact d

theorem registered : failureTest (.imp Orders.badF .bot) ∈ standard requests :=
  inOrders (List.mem_append_right _ (List.mem_append_left _
    (List.mem_append_right _ (.head _))))

end Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local.Owner.Binary
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeOwnerBinary

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingBinaryMembers
section





/-! # Reflecting a witness for two members of a regular set -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Binary
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx)
open Graph (C up litRank)
open Compose (atRaw rConj rIff rImp)
open GraphKit (ambient depth)
open ForcedFinish.Link.Accept.Natural (ambientCost)
open ForcedFinish.Link (both quantified)
open VonNeumannArithmetic (entry)
open Force (K)
variable {F : Ctx} {Γ : Assumptions F} {G : Ctx} {k d e n : Nat}
  {x y z u v w t p a b : Idx F} {g : C F}
open RawCollect (guardRank)
open private fwd from Hub.CodeCoordBase
open private Stored.grow Stored.rawParts from Hub.ForcingGraphEntrySet
open RawUnion (lower)
open private Q5Bounds.Frontend.Sets.rename_exists from Q5Bounds.Frontend.Sets
open Stored
open private Stored.sectionRule from Hub.ForcingGraphDownBase
open SetArithmetic (two three)
open Source.Forcing.Realize (tests)
variable {P : HF.Formula 3} {r : Idx F}
open GraphKit (Clause failureTest standard)
open Uniform (inputScope)
open Reflect (right lowerRank)
variable {s : Idx F}
open private Stored.putMember from Hub.ForcingGraphGapDomain

/-! ## Opening both marked parameters of the regularity test -/

def value (P : HF.Formula 3) (z x y : Idx F) := ambient P (three (nm z) (nm x) (nm y))
def condition (P : HF.Formula 3) (x y : Idx F) : Form (.raw :: F) :=
  Local.evidence (guard top) (value P .here (up x) (up y))
def input (P : HF.Formula 3) (r x y : Idx F) : Form F :=
  ((condition P x y).existsFreeTop Kind.raw).imp
    (((lower .here (up r)).conj (condition P x y)).existsFreeTop Kind.raw)
def inner (P : HF.Formula 3) (r y : Idx F) : Form F :=
  ((lower .here (up r)).imp ((lower (up y) (up r)).imp
    (input P (up r) .here (up y)))).forallFreeTop Kind.raw
def every (P : HF.Formula 3) (r : Idx F) : Form F :=
  (inner P (up r) .here).forallFreeTop Kind.raw

theorem valueRank (h : depth P ≤ 150) (z x y : Idx F) : formulaRank (value P z x y) ≤ 640 :=
  (ambientCost P _).trans ((Nat.add_le_add_left (Nat.mul_le_mul_left 4 h) _).trans (by decide))

theorem rValue (φ : VariableRenaming F G) (P : HF.Formula 3) (z x y : Idx F) :
    (value P z x y).renameFree φ = value P (φ z) (φ x) (φ y) := by
  refine Eq.trans (Formula.substituteMapped_of_renaming φ (value P z x y)).symm ?_
  change inst (ambient P (three (nm z) (nm x) (nm y))) (VariableSubstitution.of_renaming φ) = _
  rw [Local.substAmbient]
  exact congrArg (ambient P) (funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))))

theorem rCond (φ : VariableRenaming F G) (P : HF.Formula 3) (x y : Idx F) :
    (condition P x y).renameFree (VariableRenaming.lift φ) = condition P (φ x) (φ y) := by
  simp only [condition,Local.evidence,rConj]
  exact congrArg₂ Formula.conj rfl (congrArg Formula.neg
    (congrArg₂ Formula.imp (rValue (VariableRenaming.lift φ) P .here (up x) (up y)) rfl))

theorem rAt (φ : VariableRenaming F G) (P : HF.Formula 3) (r x y : Idx F) :
    (input P r x y).renameFree φ = input P (φ r) (φ x) (φ y) := by
  simp only [input,rImp,Q5Bounds.Frontend.Sets.rename_exists,rConj]
  rw [rCond φ P x y]; rfl

theorem rInner (φ : VariableRenaming F G) (P : HF.Formula 3) (r y : Idx F) :
    (inner P r y).renameFree φ = inner P (φ r) (φ y) := by
  rw [inner,rename_forall,rImp,rImp,rAt]; rfl

theorem rEvery (φ : VariableRenaming F G) (P : HF.Formula 3) (r : Idx F) :
    (every P r).renameFree φ = every P (φ r) := by
  rw [every,rename_forall,rInner]; rfl

theorem irank (h : depth P ≤ 150) (r x y : Idx F) : formulaRank (input P r x y) ≤ 700 := by
  have v := valueRank h (.here : Idx (.raw :: F)) (up x) (up y)
  simp only [input,condition,Local.evidence,formulaRank,formulaRank_ex,sortRank,guardRank,lowerRank]
  omega

theorem innerRank (h : depth P ≤ 150) (r y : Idx F) : formulaRank (inner P r y) ≤ 720 := by
  have q := irank h (up r) .here (up y)
  simp only [inner,formulaRank_all,formulaRank,lowerRank]
  omega

theorem fromTest (h : depth P ≤ 150) (c : failureTest (.imp P .bot) ∈ standard requests) :
    D context (every P right) 124 := by
  have v : Deduction (liftHyps .raw (liftHyps .raw context))
      ((lower .here (up (up right))).imp
       ((lower (up .here) (up (up right))).imp (input P (up (up right)) .here (up .here)))) 5961 112 :=
    Local.Owner.Binary.reflectAtOwner P c
  apply v.allI.allI.enlarge _ (by decide)
  have q := irank h (up (up right)) .here (up .here)
  simp only [formulaRank_all,formulaRank,lowerRank,K]
  omega

/-! ## Binary reflection in a growing context -/

structure Context (Γ : Assumptions F) (P : HF.Formula 3) (a r : Idx F) (d : Nat) : Prop where
  laws : RawSeparate.Laws Γ (14142+d)
  size : depth P ≤ 150
  region : D Γ (Stored.sectionRule a r) (d+8)
  test : D Γ (every P r) (d+130)
  live : H Γ a (d+8)

theorem Context.weaken (c : Context Γ P a r d) (q : Form F) :
    Context (q::Γ) P a r (d+1) :=
  ⟨by rw [← Nat.add_assoc]; exact c.laws.weaken q,
    c.size,c.region.weaken q,c.test.weaken q,c.live.weaken q⟩

theorem Context.lift (c : Context Γ P a r d) :
    Context (liftHyps .raw Γ) P (up a) (up r) (d+1) := by
  have h := c.region.lift .raw
  have p := c.test.lift .raw
  rw [Stored.sectionRule,weaken_forall] at h
  rw [Compose.weaken,rEvery] at p
  exact ⟨by rw [← Nat.add_assoc]; exact c.laws.lift .raw,c.size,h,p,c.live.lift .raw⟩

theorem fromDomain (h : depth P ≤ 150) (c : failureTest (.imp P .bot) ∈ standard requests) :
    Context Local.GraphDomain.scope P .here (up right) 0 := by
  have p := (fromTest h c).lift .raw
  rw [Compose.weaken,rEvery] at p
  have v : Deduction Local.GraphDomain.scope Local.GraphDomain.packet 0 0 := .hyp .here
  exact ⟨setupInputs.laws,h,v.left.enlarge (by decide +kernel) (by decide),
    Stored.grow (p.weaken _),v.right.left.enlarge (of_decide_eq_true rfl) (by decide)⟩

theorem Context.describe (c : Context Γ P a r d) (ed : d ≤ 50) (x : Idx F) :
    D Γ ((lit x a).iff ((lower x r).conj (guard (nm x)))) 100 := by
  have h := c.region
  unfold Stored.sectionRule at h
  have v := h.allE (nm x)
  rw [atRaw,rIff,rConj] at v
  apply v.enlarge (of_decide_eq_true rfl)
  omega

theorem Context.raw (c : Context Γ P a r d) (ed : d ≤ 50)
    (s₁ : D Γ (lower x r) 30100) (s₂ : D Γ (lower y r) 30100) : D Γ (input P r x y) 30110 := by
  have h := c.test
  unfold every at h
  have v := h.allE (nm y)
  rw [atRaw,rInner] at v
  have k := innerRank c.size (up r) .here
  have h' : D Γ (inner P r y) 200 := by
    apply v.enlarge _ (by omega)
    unfold K; omega
  unfold inner at h'
  have u := h'.allE (nm x)
  rw [atRaw,rImp,rImp,rAt] at u
  apply ((u.mp s₁).mp s₂).enlarge _ (by decide)
  have k := irank c.size (up r) .here (up y)
  have l := irank c.size r x y
  simp only [formulaRank,lowerRank,K]; omega

/-! ## Reflect a witness for a pair of literal members -/

/-! The witness returned below the cutoff belongs to the domain literally. -/

def ask (P : HF.Formula 3) (x y : Idx F) : Form F :=
  quantified (value P .here (up x) (up y))
def answer (P : HF.Formula 3) (b x y : Idx F) : Form F :=
  quantified (both (mem .here (up b)) (value P .here (up x) (up y)))
def gateway (r b : Idx F) : Form F :=
  ((lower .here (up r)).imp ((guard top).imp
    (mem .here (up b)))).forallFreeTop Kind.raw

theorem answerRank (h : depth P ≤ 150) (b x y : Idx F) :
    formulaRank (answer P b x y) ≤ 2500 := by
  have a := valueRank h (.here : Idx (.raw :: F)) (up x) (up y)
  have m := memRank .here (up b)
  simp only [answer,quantified,both,formulaRank,formulaRank_all,guardRank]
  omega

theorem askRank (h : depth P ≤ 150) (x y : Idx F) :
    formulaRank (ask P x y) ≤ 2500 := by
  have a := valueRank h (.here : Idx (.raw :: F)) (up x) (up y)
  simp only [ask,quantified,formulaRank,formulaRank_all,guardRank]
  omega

theorem Context.entry (c : Context Γ P a r d) (ed : d ≤ 40) : D Γ (gateway r a) 50210 := by
  let q := lower (.here : Idx (.raw :: F)) (up r)
  let Δ := guard top :: q :: liftHyps .raw Γ
  have h := (c.lift.weaken q).weaken (guard top)
  have m : Deduction Δ q 0 0 := .hyp (.there .here)
  have t : Deduction Δ (guard top) 0 0 := .hyp .here
  have u : D Δ (lit .here (up a)) 200 := by
    apply ((h.describe (by omega) .here).backward.mp (m.andI t)).enlarge _ (by decide)
    simp only [q,formulaRank,guardRank,litRank,lowerRank,K]; omega
  have y : H Δ .here 100 := t.enlarge (by decide) (by decide)
  have e := reflexive (d:=29000) h.laws (by omega) (Stored.grow y)
  have out := Stored.putMember (d:=30100) (Stored.grow u) (Stored.grow e)
  apply out.intro.intro.allI.enlarge _ (by decide)
  have i := memRank .here (up a)
  simp only [formulaRank,q,guardRank,lowerRank,K]
  omega

theorem Context.parts (c : Context Γ P a r d) (ed : d ≤ 40)
    (lt : D Γ (lit x a) 30000) : D Γ (lower x r) 30100 ∧ H Γ x 30100 := by
  have p := (fwd (c.describe (by omega) x)).mp lt
  constructor
  · apply p.left.enlarge _ (by decide)
    simp only [formulaRank,lowerRank,guardRank,litRank,K]; omega
  · apply p.right.enlarge _ (by decide)
    simp only [formulaRank,lowerRank,guardRank,litRank,K]; omega

theorem Context.atLiteral (c : Context Γ P a r d) (ed : d ≤ 40)
    (lt : D Γ (lit x a) 30000) (lt' : D Γ (lit y a) 30000)
    (yes : D Γ (ask P x y) 40000) :
    D Γ (answer P a x y) 50300 := by
  have i : formulaRank (guard (top : Raw (.raw::F))) ≤ 3000 :=
    (guardRank _).le.trans (by decide)
  have j : formulaRank (value P (.here : Idx (.raw::F)) (up x) (up y)) ≤ 3000 :=
    (valueRank c.size ..).trans (by decide)
  have u := (c.raw (by omega) (c.parts ed lt).1 (c.parts ed lt').1).mp ((Local.packCost (Γ:=Γ) i j).mp yes)
  let L := gateway r a
  have g₀ : Deduction (L::Γ) L 3000 0 := (Deduction.hyp .here).enlarge (by decide) le_rfl
  have v := Local.sendCost (Γ:=L::Γ) i j
    ((lowerRank (.here : Idx (.raw::F)) (up r)).le.trans (by decide))
    ((memRank .here (up a)).trans (by decide))
    g₀
  have out : D (L::Γ) (answer P a x y) 40010 := by
    apply (v.mp (u.weaken _)).enlarge <;> decide
  apply ((c.entry (by omega)).cut out).enlarge _ (by decide)
  have n₁ := answerRank c.size a x y
  have n₂ := memRank .here (up a)
  simp only [formulaRank,gateway,formulaRank_all,guardRank,lowerRank,K]
  omega

/-! ## Change both representatives while the witness remains bound -/

section
open GraphKit (depth_ex depth_rename depth_and)
open VonNeumannArithmetic (andF ex)
open SetArithmetic (rename)
open private Stored.readExists from Hub.ForcingGraphDownBase

def ticket (P : HF.Formula 3) : HF.Formula 3 :=
  ex (andF (.mem 0 3) (rename (three 0 1 2) P))

private theorem ticketCost (size : depth P ≤ 150) : depth (ticket P) ≤ 580 := by
  have q : depth (.mem 0 3 : HF.Formula 4) = 0 := rfl
  rw [ticket,depth_ex,depth_and,q,depth_rename]
  omega

theorem readAsk (P : HF.Formula 3) (x y : Idx F) :
    ambient (ex P) (nm ∘ two x y) = ask P x y := by
  rw [Stored.readExists]
  exact congrArg quantified (congrArg (ambient P) (funext
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => i.elim0)))))

theorem readTicket (P : HF.Formula 3) (x y a : Idx F) :
    ambient (ticket P) (nm ∘ three x y a) = answer P a x y := by
  rw [ticket,Stored.readExists,Reflect.readBoth,Local.ambientRename]
  apply congrArg quantified
  refine congrArg₂ both rfl (congrArg (ambient P) ?_)
  exact funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => i.elim0)))

theorem Context.switch (c : Context Γ P a r d) (ed : d ≤ 40)
    (hx : H Γ x 30100) (hy : H Γ y 30100)
    (sx : D Γ (ep x u) 30100) (sy : D Γ (ep y v) 30100)
    (lt : D Γ (lit u a) 30000) (lt' : D Γ (lit v a) 30000)
    (yes : D Γ (ask P x y) 1000) : D Γ (answer P a x y) 50400 := by
  have hu := (c.parts ed lt).2
  have hv := (c.parts ed lt').2
  have forward := (changeNames (d:=30100) c.laws (by omega)
    (ex P) (by rw [depth_ex]; have := c.size; omega) (two x y) (two u v)
    (Fin.cases hx (Fin.cases hy fun i => i.elim0))
    (Fin.cases hu (Fin.cases hv fun i => i.elim0))
    (Fin.cases sx (Fin.cases sy fun i => i.elim0))).1
  rw [readAsk,readAsk] at forward
  have witness := c.atLiteral ed lt lt' ((forward.mp yes).enlarge (by simp) (by decide))
  have ha : H Γ a 30100 := Stored.grow c.live (by omega)
  have refl := reflexive c.laws (by omega) ha
  have rev := (changeNames (d:=30200) c.laws (by omega) (ticket P) (ticketCost c.size)
    (three x y a) (three u v a)
    (Fin.cases (Stored.grow hx) (Fin.cases (Stored.grow hy) (Fin.cases (Stored.grow ha) fun i => i.elim0)))
    (Fin.cases (Stored.grow hu) (Fin.cases (Stored.grow hv) (Fin.cases (Stored.grow ha) fun i => i.elim0)))
    (Fin.cases (Stored.grow sx) (Fin.cases (Stored.grow sy) (Fin.cases (Stored.grow refl) fun i => i.elim0)))).2
  rw [readTicket,readTicket] at rev
  exact (rev.mp witness).enlarge (by simp) (by decide)
end

/-! ## Eliminate both quotient memberships under the original guards -/

theorem rAsk (φ : VariableRenaming F G) (P : HF.Formula 3) (x y : Idx F) :
    (ask P x y).renameFree φ = ask P (φ x) (φ y) := by
  rw [ask,quantified,rImp,rename_forall,rImp,rImp,rValue]; rfl

theorem rAnswer (φ : VariableRenaming F G) (P : HF.Formula 3) (a x y : Idx F) :
    (answer P a x y).renameFree φ = answer P (φ a) (φ x) (φ y) := by
  rw [answer,quantified,rImp,rename_forall,rImp,rImp,both,rImp,rImp,rImp,RawCollect.rMem,rValue]
  rfl

private theorem representative {Q : Form F} (q : formulaRank Q ≤ 2500)
    (i : D Γ (mem x a) 100)
    (body : let Δ := Quot.pick x a :: liftHyps .raw Γ
            D Δ (lit .here (up a)) 1 → D Δ (ep (up x) .here) 1 →
              D Δ (Q.weakenFree Kind.raw) e) : D Γ Q (max 100 e + 8) := by
  rw [memOpen] at i
  have w : D (Quot.pick x a :: liftHyps .raw Γ)
      ((lit .here (up a)).conj (ep (up x) .here)) 0 :=
    (Deduction.hyp .here).enlarge (by decide) le_rfl
  obtain ⟨j,k⟩ := splitBoth w ((pickRank x a).trans (by decide))
  apply (i.exE (b:=Quot.pick x a) (q:=Q) (body j k)).enlarge
  · have e' : formulaRank (Quot.pick x a) ≤ 18 := pickRank x a
    unfold K; omega
  · omega

theorem Context.ofMembers (c : Context Γ P a r d) (ed : d ≤ 30)
    (hx : H Γ x 10) (hy : H Γ y 10)
    (mx : D Γ (mem x a) 10) (my : D Γ (mem y a) 10)
    (yes : D Γ (ask P x y) 10) : D Γ (answer P a x y) 50416 := by
  refine representative (e:=50408) (x:=x) (a:=a) (answerRank c.size ..) (Stored.grow mx) ?_
  intro _ lx sx
  let q := Quot.pick x a
  let s := Quot.pick (up y) (up a)
  have m := (my.lift .raw).weaken q
  rw [Compose.weaken,RawCollect.rMem] at m
  rw [Compose.weaken,rAnswer]
  refine representative (e:=50400) (x:=up y) (a:=up a) (answerRank c.size ..) (Stored.grow m) ?_
  intro _ ly sy
  have i := (((yes.lift .raw).weaken q).lift .raw).weaken s
  simp only [Compose.weaken,rAsk] at i
  have j := (sx.lift .raw).weaken s
  rw [Compose.weaken,Compose.rEp] at j
  rw [Compose.weaken,rAnswer]
  exact ((c.lift.weaken q).lift.weaken s).switch (x:=up (up x)) (y:=up (up y))
    (u:=up .here) (v:=.here) (by omega)
    (Stored.grow ((((hx.lift .raw).weaken q).lift .raw).weaken s))
    (Stored.grow ((((hy.lift .raw).weaken q).lift .raw).weaken s))
    (Stored.grow j) (Stored.grow sy)
    (Stored.grow ((lx.lift .raw).weaken s)) (Stored.grow ly) (Stored.grow i)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Binary
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingBinaryMembers

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingBinaryReflect
section



/-! # Binary reflection for the actual test of failure of regularity -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Binary
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx)
open Graph (C up litRank)
open Compose (atRaw rConj rIff rImp)
open GraphKit (ambient depth)
open ForcedFinish.Link.Accept.Natural (ambientCost)
open ForcedFinish.Link (both quantified)
open VonNeumannArithmetic (entry)
open Force (K)
variable {F : Ctx} {Γ : Assumptions F} {G : Ctx} {k d e n : Nat}
  {x y z u v w t p a b : Idx F} {g : C F}

open RawCollect (guardRank)
open private fwd from Hub.CodeCoordBase

open private Stored.grow Stored.rawParts from Hub.ForcingGraphEntrySet

open RawUnion (lower)
open private Q5Bounds.Frontend.Sets.rename_exists from Q5Bounds.Frontend.Sets

open Stored
open private Stored.sectionRule from Hub.ForcingGraphDownBase
open SetArithmetic (two three)
open Source.Forcing.Realize (tests)
variable {P : HF.Formula 3} {r : Idx F}

open GraphKit (Clause failureTest standard)
open Uniform (inputScope)

open Reflect (right lowerRank)
variable {s : Idx F}

open VonNeumannArithmetic (ex)
open SetArithmetic (rename)
open private Stored.readExists Stored.readMember from Hub.ForcingGraphDownBase
open private Stored.guardedForall Stored.fresh Stored.readAll Stored.readImp
  from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunction

/-- Reflect an existential into a section while keeping both parameters fixed. -/
def law (P : HF.Formula 3) : HF.Formula 1 :=
  .all (.all (.imp (.mem 0 2) (.imp (.mem 1 2)
     (.imp (ex (rename (three 0 1 2) P)) (ticket P)))))

private theorem readLaw (P : HF.Formula 3) (a : Idx F) :
    atGraph a (law P) = Stored.guardedForall (Stored.guardedForall
      ((mem .here (up (up a))).imp ((mem (up .here) (up (up a))).imp
        ((ask P .here (up .here)).imp (answer P (up (up a)) .here (up .here)))))) := by
  have k : Stored.fresh (Stored.fresh (fun _ : Fin 1 => a)) =
      three .here (up .here) (up (up a)) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => i.elim0)))
  rw [atGraph,show (fun _ : Fin 1 => nm a) = nm ∘ (fun _ : Fin 1 => a) from rfl]
  rw [law,Stored.readAll,Stored.readAll,k,Stored.readImp,Stored.readImp,Stored.readImp,
    Stored.readMember,Stored.readMember,readTicket,Stored.readExists,Local.ambientRename]
  apply congrArg Stored.guardedForall
  apply congrArg Stored.guardedForall
  refine congrArg₂ Formula.imp rfl (congrArg₂ Formula.imp rfl (congrArg₂ Formula.imp ?_ rfl))
  exact congrArg quantified (congrArg (ambient P)
    (funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => i.elim0)))))

theorem Context.conclude (c : Context Γ P a r 0) :
    D Γ (atGraph a (law P)) 50600 := by
  let m := mem .here (up (up a))
  let n := mem (up .here) (up (up a))
  let q := ask P (.here : Idx (.raw::.raw::F)) (up .here)
  let Δ := guard (top : Raw (.raw::F)) :: liftHyps .raw Γ
  have g₁ : H Δ .here 0 := (Deduction.hyp .here).enlarge (by decide) le_rfl
  have g₂ := ((((g₁.lift .raw).weaken (guard top)).weaken m).weaken n).weaken q
  have ctx := ((((c.lift.weaken (guard top)).lift.weaken (guard top)).weaken m).weaken n).weaken q
  have v := ctx.ofMembers (x:=.here) (y:=up .here) (by decide)
    ((Deduction.hyp (.there (.there (.there .here)))).enlarge (by decide) (by decide))
    (Stored.grow g₂)
    ((Deduction.hyp (.there (.there .here))).enlarge (by decide) (by decide))
    ((Deduction.hyp (.there .here)).enlarge (by decide) (by decide))
    ((Deduction.hyp .here).enlarge (by decide) (by decide))
  rw [readLaw]
  apply v.intro.intro.intro.intro.allI.intro.allI.enlarge _ (by decide)
  have im : formulaRank m ≤ 18 := memRank ..
  have in' : formulaRank n ≤ 18 := memRank ..
  have iq : formulaRank q ≤ 2500 := askRank c.size ..
  have ia := answerRank c.size (up (up a)) .here (up .here)
  simp only [formulaRank,formulaRank_all,guardRank,K]
  omega

open private Gap.Early.Index.keepGraph from Hub.ForcingGraphIndexScope
open Gap.Early
open GraphKit

/-- Both representatives can change. Only their quotient classes matter
    to the existential, whose witness need not be the one first supplied. -/
theorem regularityTest :
    D Gap.Early.Index.scope (atGraph (Gap.Early.Index.arrive Gap.Early.R) (law Orders.badF)) 60000 := by
  have i := (fromDomain (P:=Orders.badF) (by decide +kernel) Local.Owner.Binary.registered).conclude
  have g := Gap.Early.Index.keepGraph (P:=roster classKey .here) i
  have l := Gap.Early.Index.keepGraph (P:=Gap.Early.first) g
  have w := Gap.Early.Index.keepGraph (P:=Gap.Early.second) l
  have y := Gap.Early.Index.keepGraph (P:=Third.law) w
  have k := Gap.Early.Index.keepGraph (P:=Index.ranked (up Gap.Early.L)) y
  exact Stored.grow (Gap.Early.Index.keepGraph (P:=Index.ranked (up Third.Y)) k)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Binary
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingBinaryReflect

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialRegularInputs
section



/-! # Local data for the regular-limit argument at the critical point -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Initial
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit
open Force (Pf K get ap pad extend carry)
open Measure.Pinned (registered binary image emptyTail emptyProof renBinary bothWays)
open GraphKit.Premise (atIndex)
open Q5Bounds.Theory (ordinalFormula)
open Order.Compose (Hit Goal done small)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Hub.ClassCost
variable {n m d h k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {E x y z u v w κ l W R U i a b r t : Fin n}
  {P : HF.Formula 3} {p q : HF.Formula n}

/-- The requested level is fixed, as are all its members. -/
def fixedLevel (E α : Fin n) : HF.Formula n :=
  ex (andF (Order.Compose.level α.succ 0) (andF (entry E.succ 0 0)
    (.all (.imp (.mem 0 1) (entry E.succ.succ 0 0)))))

structure Regular (Γ : List (HF.Formula n)) (E R κ l : Fin n) : Prop where
  equality : Order.EqEnv Γ
  domain : Pf Γ (total E R) 0
  inside : Pf Γ (covered E R) 0
  reflect : Pf Γ (atIndex (Binary.law Orders.badF) R) 0
  bad : Pf Γ (registered E (.move Orders.badF)) 0
  value : Pf Γ (registered E (.move Orders.valueF)) 0
  row : Pf Γ (registered E (.move (entry 0 1 2 : HF.Formula 3))) 0
  above : Pf Γ (registered E (.move Orders.above)) 0
  critical : Pf Γ (.mem κ l) (2^238)
  edge : Pf Γ (entry E κ l) (2^238)
  fixed : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ x, Pf Δ (.mem x (f κ)) 0 → Pf Δ (entry (f E) x x) (2^238)
  level : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ α, Pf Δ (.mem α (f κ)) 0 → Pf Δ (fixedLevel (f E) α) (2^238)

theorem Regular.map (s : Regular Γ E R κ l) (j : Force.extend f Γ Δ) :
    Regular Δ (f E) (f R) (f κ) (f l) := by
  have r := carry j s.reflect
  rw [renIndex] at r
  exact ⟨s.equality.map j,carry j s.domain,carry j s.inside,r,
    renLaw _ j s.bad,renLaw _ j s.value,renLaw _ j s.row,renLaw _ j s.above,
    carry j s.critical,carry j s.edge,
    fun h => s.fixed (Force.comp j h),fun h => s.level (Force.comp j h)⟩

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Initial
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialRegularInputs

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeComposeRankOrdRight
section


/-! # Every member of an ordinal lies in its computed rank

Read the rank contributed by the member. The induction hypothesis identifies
this contribution with the member itself, so equality transports membership.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Rho
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open GraphKit (depth depth_and depth_ex)
open Force (Pf get ap pad carry)
open SetArithmetic (rename)
open Q5Bounds.Theory (ordinalFormula)
variable {n : Nat} {Γ : List (HF.Formula n)} {s t u : Fin n}

theorem prevEq (p : Pf Γ (prev s) 0) (o : Pf Γ (ordinalFormula s) 0)
    (h : Pf Γ (.mem t s) 24) (a : Pf Γ (rank t u) 60) : Pf Γ (.eq u t) 160 := by
  have sz : depth (prev s) ≤ 430 := by
    have := fSize (0 : Fin (n+1))
    simp only [prev,depth]; omega
  have i := (Hit.mk p sz).atSlot t
  rw [rename,rename,renF] at i
  have j := ((i.ap h).ap (ordinalDown o h)).atSlot u
  rw [rename,renRank,rename] at j
  exact pad (j.ap a).pf (by decide)

theorem contained : Contained := by
  intro n Γ s u x eq p o a h
  have sz : depth (gain x u) ≤ 430 := by
    rw [gain,depth_ex,depth_and,depth]; have := rankSize x.succ 0; omega
  have r := Hit.mk (lower eq a h) sz
  let b := andF (rank x.succ 0) (.mem 0 u.succ)
  have i := added b Γ
  have l := carry i p
  have m := carry i o
  rw [renPrev] at l
  rw [renOrd] at m
  have w := prevEq l m (t:=x.succ) (pad (carry i h) (by decide))
    (pad r.opened.left.pf (by decide))
  have e := eq.next b
  have z := ap (e.mem w (e.refl u.succ)) r.opened.right.pf
  exact pad (r.elim (p:=.mem x u) (done z) (of_decide_eq_true rfl)) (by decide)

end Q5Bounds.Frontend.SetProof.Order.Compose.Rho
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeComposeRankOrdRight

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeComposeRankDescent
section




/-! # Descending within one child's ordinal rank -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Rho
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Force (Pf get ap pad)
open Q5Bounds.Theory (ordinalFormula)
variable {n : Nat} {Γ : List (HF.Formula n)} {x w z : Fin n}

theorem stepOrd (eq : EqEnv Γ) (o : Pf Γ (ordinalFormula w) 160)
    (h : Pf Γ (step x w) 24) : Pf Γ (ordinalFormula x) 512 := by
  have low := ordinalDown (extra (.mem x w) o)
    (get (d:=0) (u:=.mem x w) List.mem_cons_self)
  have a := eq.push (.eq x w)
  have same := a.symm (get (d:=0) (u:=.eq x w) List.mem_cons_self)
  have imp := a.substitute (ordinalFormula (0 : Fin 1)) (of_decide_eq_true rfl)
    (fun _ => w) (fun _ => x) (fun _ => same)
  rw [renOrd,renOrd] at imp
  have high := ap imp (extra (.eq x w) o)
  exact pad (Decide.Graph.casesOr ⟨h,of_decide_eq_true rfl⟩ (small (ordDepth x))
    low high) (by decide)

theorem stepMem (eq : EqEnv Γ) (o : Pf Γ (ordinalFormula w) 160)
    (h : Pf Γ (step x w) 24) (m : Pf Γ (.mem z x) 0) : Pf Γ (.mem z w) 512 := by
  have low := trans (extra (.mem x w) o)
    (get (d:=0) (u:=.mem x w) List.mem_cons_self) (extra _ m)
  have a := eq.push (.eq x w)
  have high := ap (a.mem (a.refl z) (get (d:=0) List.mem_cons_self)) (extra _ m)
  exact pad (Order.orCases h low high (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl)) (by decide)

end Q5Bounds.Frontend.SetProof.Order.Compose.Rho
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeComposeRankDescent

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeComposeRankUnique
section



/-! # Two rank computations of the same set have the same output

Apply the one-sided inclusion in both orders, with the same arbitrary
member as input. Extensionality and one set induction instance then give
the closed univalence law.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Rho
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth)
open Force (Pf get ap pad carry)
open Line.Ground (inductionF progressiveF beforeF)
variable {n : Nat} {Γ : List (HF.Formula n)} {s u v : Fin n}

def Inclusion : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {s u v x : Fin n}, EqEnv Γ →
    Pf Γ (prior s) 0 → Pf Γ (rank s u) 0 → Pf Γ (rank s v) 0 →
    Pf Γ (.mem x u) 0 → Pf Γ (.mem x v) 1024

private theorem direction (inc : Inclusion) (eq : EqEnv Γ)
    (ih : Pf Γ (prior s) 0) (l : Pf Γ (rank s u) 0) (r : Pf Γ (rank s v) 0) :
    Goal (Γ.map (rename Fin.succ))
      ((HF.Formula.mem 0 u.succ).imp (.mem 0 v.succ)) 1026 := by
  let P := HF.Formula.mem 0 u.succ
  have i := added P Γ
  have h := carry i ih
  have a := carry i l
  have b := carry i r
  rw [renPrior] at h
  rw [renRank] at a b
  exact (done (inc (x:=0) (eq.next P) h a b (get List.mem_cons_self))).imp

private theorem agree (inc : Inclusion) (eq : EqEnv Γ)
    (ext : closed n (PureZFCore.sentence .extensionality) ∈ Γ)
    (ih : Pf Γ (prior s) 0) (l : Pf Γ (rank s u) 0) (r : Pf Γ (rank s v) 0) :
    Pf Γ (.eq u v) 1055 := by
  have both := ((direction inc eq ih l r).leftRight (direction inc eq ih r l)).all
  exact ap (Decide.CheckUnique.extAt (get (d:=0) ext) u v) (both (of_decide_eq_true rfl))

private theorem holdsAt (inc : Inclusion) (eq : EqEnv Γ)
    (ext : closed n (PureZFCore.sentence .extensionality) ∈ Γ)
    (ih : Pf Γ (prior s) 0) : Pf Γ (holds s) 1067 := by
  let L := rank s.succ.succ 1
  let R := rank s.succ.succ 0
  let Δ := (Γ.map (rename Fin.succ)).map (rename Fin.succ)
  have fresh := Force.comp (up Γ) (up (Γ.map (rename Fin.succ)))
  have h := carry fresh ih
  rw [renPrior] at h
  have env : EqEnv (R::L::Δ) := (eq.fresh.fresh.push L).push R
  have ext' : closed (n+2) (PureZFCore.sentence .extensionality) ∈ R::L::Δ :=
    .tail _ (.tail _ (fresh _ ext))
  have res := agree (s:=s.succ.succ) (u:=1) (v:=0) inc env ext'
    (extra R (extra L h)) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have proof : Goal Γ (holds s) 1067 := (done res).imp.imp.all.all
  exact proof (small (holdDepth s))

private theorem progress (inc : Inclusion) (eq : EqEnv Γ)
    (ext : closed n (PureZFCore.sentence .extensionality) ∈ Γ) :
    Pf Γ (.all (.imp (prior 0) (holds 0))) 1073 := by
  let P := prior (0 : Fin (n+1))
  have p := holdsAt (s:=0) inc (eq.next P) ((added P Γ) _ ext) (get List.mem_cons_self)
  have q : Goal Γ (.all (.imp (prior 0) (holds 0))) 1073 := (done p).imp.all
  have h := holdDepth (0 : Fin (n+1))
  have k := holdDepth (0 : Fin (n+2))
  exact q (by simp only [prior,depth]; omega)

theorem unique (inc : Inclusion) (eq : EqEnv Γ)
    (ext : closed n (PureZFCore.sentence .extensionality) ∈ Γ)
    (i : closed n (inductionF Q) ∈ Γ) :
    Pf Γ (rename Fin.elim0 (GraphCollect.Assemble.Gap.univalent GraphKit.rankFormula)) 1500 := by
  have a : Pf Γ (closed n (inductionF Q)) 0 := get i
  simp only [closed,inductionF,progressiveF,beforeF,Q,rename,renHolds] at a
  have all : Pf Γ (.all (holds 0)) 1074 := ap a (progress inc eq ext)
  change Pf Γ (rename Fin.elim0 (.all (holds 0))) 1500
  rw [rename,renHolds]
  exact pad all (by decide)

end Q5Bounds.Frontend.SetProof.Order.Compose.Rho
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeComposeRankUnique

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeComposeRankInclude
section



/-! # Compare two recorded ranks using only the induction hypothesis on children -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Rho
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex rankFormula)
open Force (Pf K get ap pad)
open SetArithmetic (rename two)
open Measure.Pinned (binary)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)}
  {x y z u v w g s t : Fin n} {σ : Fin n → Fin m}

private theorem one (ih : Pf Γ (prior s) 0) (t₀ : Pf Γ (.mem t s) 24)
    (a : Pf Γ (rank t w) 60) (b : Pf Γ (rank t y) 60) :
    Pf Γ (.eq w y) 62 := by
  have sz : depth (prior s) ≤ 430 := by
    have := holdDepth (0 : Fin (n+1))
    simp only [prior,depth]; omega
  have c := (Hit.mk ih sz).atSlot t
  rw [rename,rename,renHolds] at c
  have d := (c.ap t₀).atSlot w
  rw [rename,rename,renRank,rename,renRank,rename] at d
  have h := d.atSlot y
  rw [rename,renRank,rename,renRank,rename] at h
  exact ((h.ap a).ap b).pf

private theorem enter (eq : EqEnv Γ) (same : Pf Γ (.eq w y) 62)
    (a : Pf Γ (step x w) 24) (b : Hit Γ (into v y) 24) :
    Pf Γ (.mem x v) 230 := by
  have ch := eq.substitute (step 0 1) (of_decide_eq_true rfl) (two x w) (two x y)
    (d:=62) (Fin.cases (pad (eq.refl x) (by decide)) (Fin.cases same fun i => i.elim0))
  have r : Hit Γ ((step x y).imp (.mem x v)) 26 := b.atSlot x
  exact pad (r.ap (ap ch a)).pf (by decide)

private theorem send (eq : EqEnv Γ) (ih : Pf Γ (prior s) 0)
    (t₀ : Pf Γ (.mem t s) 24) (a : Pf Γ (rank t w) 60)
    (sx : Pf Γ (step x w) 24) (b : Pf Γ (rank s v) 0) :
    Pf Γ (.mem x v) 400 := by
  have A := read ⟨b,small (rankSize ..)⟩
  let P := trace 0 s.succ v.succ
  have B := A.opened
  have C := child (atEntry B.left B.right.pf) (t:=t.succ) (Force.carry (added P Γ) t₀)
  let D := andF (entry (Fin.succ (0 : Fin (n+1))) t.succ.succ 0) (into v.succ.succ 0)
  have G := B.left.push D
  rw [renValid] at G
  have e := Force.comp (added P Γ) (added D _)
  have h := Force.carry e ih
  have k := Force.carry e a
  rw [renPrior] at h
  rw [renRank] at k
  have same := one h (Force.carry e t₀) k (output G C.opened.left.pf)
  have got := enter (x:=x.succ.succ) ((eq.next P).next D) same (Force.carry e sx) C.opened.right
  exact pad (A.elim (C.elim (done got)) (of_decide_eq_true rfl)) (by decide)

/-- Read the first trace backwards at x, and the other trace forwards
at the very same child t. Uniqueness is used only on t ∈ s. -/
theorem inclusion : Inclusion := by
  intro n Γ s u v x eq ih a b xu
  have A := read ⟨a,small (rankSize ..)⟩
  let P := trace 0 s.succ u.succ
  have B := A.opened
  have C := explain (atEntry B.left B.right.pf) (x:=x.succ) (Force.carry (added P Γ) xu)
  let D := andF (.mem 0 s.succ.succ) (fromChild (Fin.succ (0 : Fin (n+1))) 0 x.succ.succ)
  have G := B.left.push D
  rw [renValid] at G
  let E := andF (entry (Fin.succ (Fin.succ (0 : Fin (n+1)))) 1 0)
    (step x.succ.succ.succ 0)
  have J := G.push E
  rw [renValid] at J
  have j := Force.comp (Force.comp (added P Γ) (added D _)) (added E _)
  have h := Force.carry j ih
  have k := Force.carry j b
  rw [renPrior] at h
  rw [renRank] at k
  have L := C.opened.right.opened
  have got := send (x:=x.succ.succ.succ) (((eq.next P).next D).next E)
    h (C.opened.left.push E).pf (output J L.left.pf) L.right.pf k
  exact pad (A.elim (C.elim (C.opened.right.elim (done got))) (of_decide_eq_true rfl))
    (by decide)

end Q5Bounds.Frontend.SetProof.Order.Compose.Rho
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeComposeRankInclude

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeComposeRankValue
section




/-! # Every value of a rank computation is an ordinal -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Rho
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth)
open Q5Bounds.Theory (ordinalFormula transitiveFormula)
open Force (Pf get ap pad carry)
open Line.Ground (inductionF progressiveF beforeF)
variable {n m : Nat} {Γ : List (HF.Formula n)} {s t u v w x : Fin n}

/-- A rank is ordinal even when its input is not. -/
def value (s : Fin n) := HF.Formula.all ((rank s.succ 0).imp (ordinalFormula 0))
def earlierValue (s : Fin n) :=
  HF.Formula.all ((HF.Formula.mem 0 s.succ).imp (value 0))

theorem renValue (σ : Fin n → Fin m) (s : Fin n) :
    rename σ (value s) = value (σ s) := by
  simp only [value,rename,renRank,renOrd]; rfl

theorem renEarlierValue (σ : Fin n → Fin m) (s : Fin n) :
    rename σ (earlierValue s) = earlierValue (σ s) := by
  rw [earlierValue,rename,rename,rename,renValue]; rfl

theorem valueSize (s : Fin n) : depth (value s) ≤ 64 := by
  have := rankSize s.succ 0
  have := ordDepth (0 : Fin (n+1))
  simp only [value,depth]; omega

private theorem childValue (h : Pf Γ (earlierValue s) 0)
    (m : Pf Γ (.mem t s) 24) (a : Pf Γ (rank t w) 60) :
    Pf Γ (ordinalFormula w) 160 := by
  have sz : depth (earlierValue s) ≤ 430 := by
    have := valueSize (0 : Fin (n+1))
    simp only [earlierValue,depth]; omega
  have i := (Hit.mk h sz).atSlot t
  rw [rename,rename,renValue] at i
  have j := (i.ap m).atSlot w
  rw [rename,renRank,renOrd] at j
  exact pad (j.ap a).pf (by decide)

open private Order.orLeft from Hub.CodeGroundUniversal


/-- Read the contribution from the same child a second time. Uniqueness
on children, used by send, lets the second reading use any computation. -/
private theorem inside (eq : EqEnv Γ) (ih : Pf Γ (prior s) 0)
    (m : Pf Γ (.mem t s) 24) (a : Pf Γ (rank t w) 60)
    (o : Pf Γ (ordinalFormula w) 160)
    (sx : Pf Γ (step x w) 24) (b : Pf Γ (rank s u) 0) :
    Goal Γ (sub x u) 1000 := by
  let P := HF.Formula.mem 0 x.succ
  let M := HF.Formula.mem 0 w.succ
  have j := added P Γ
  have E := eq.next P
  have z := stepMem (w:=w.succ) (x:=x.succ) (z:=0) E (carry j o) (carry j sx)
    (get (u:=P) List.mem_cons_self)
  have h := carry j ih
  have r := carry j a
  have f := carry j b
  rw [renPrior] at h
  rw [renRank] at r f
  have y : Pf (M :: P :: Γ.map (rename Fin.succ)) (step 0 w.succ) 24 :=
    pad (Order.orLeft (get (u:=M) (d:=0) List.mem_cons_self) (of_decide_eq_true rfl)
      (of_decide_eq_true rfl)) (by decide)
  have got := send (E.push M) (extra M h) (extra M (carry j m)) (extra M r) y (extra M f)
  exact (done (got.inlineProof z)).imp.all.raise (by decide)

private def member (x u : Fin n) := andF (transitiveFormula x) (sub x u)

private theorem memberValue (eq : EqEnv Γ) (ih : Pf Γ (prior s) 0)
    (hv : Pf Γ (earlierValue s) 0) (a : Pf Γ (rank s u) 0)
    (xu : Pf Γ (.mem x u) 0) : Hit Γ (member x u) 1300 := by
  have A := read ⟨a,small (rankSize ..)⟩
  let P := trace 0 s.succ u.succ
  have B := A.opened
  have C := explain (atEntry B.left B.right.pf) (x:=x.succ) (Force.carry (added P Γ) xu)
  let D := andF (.mem 0 s.succ.succ) (fromChild (Fin.succ (0 : Fin (n+1))) 0 x.succ.succ)
  have G := B.left.push D
  rw [renValid] at G
  let E := andF (entry (Fin.succ (Fin.succ (0 : Fin (n+1)))) 1 0)
    (step x.succ.succ.succ 0)
  have J := G.push E
  rw [renValid] at J
  have j := Force.comp (Force.comp (added P Γ) (added D _)) (added E _)
  have h := carry j ih
  have k := carry j hv
  have z := carry j a
  rw [renPrior] at h
  rw [renEarlierValue] at k
  rw [renRank] at z
  have L := C.opened.right.opened
  have env := ((eq.next P).next D).next E
  have m := (C.opened.left.push E).pf
  have r := output J L.left.pf
  have ord := childValue k m r
  have low := stepOrd (x:=x.succ.succ.succ) env ord L.right.pf
  have tp := (Hit.mk low (small (ordDepth ..))).left.pf
  have got := inside (x:=x.succ.succ.succ) env h m r ord L.right.pf z
  have sz : depth (member x u) ≤ 430 := of_decide_eq_true rfl
  exact ⟨pad (A.elim (C.elim (C.opened.right.elim ((done tp).leftRight got))) sz)
    (by decide),sz⟩

private theorem valueAt (eq : EqEnv Γ) (ih : Pf Γ (prior s) 0)
    (hv : Pf Γ (earlierValue s) 0) (a : Pf Γ (rank s u) 0) :
    Goal Γ (ordinalFormula u) 1354 := by
  let P := HF.Formula.mem 0 u.succ
  have j := added P Γ
  have h := carry j ih
  have k := carry j hv
  have z := carry j a
  rw [renPrior] at h
  rw [renEarlierValue] at k
  rw [renRank] at z
  have b := memberValue (x:=0) (eq.next P) h k z (get List.mem_cons_self)
  exact (done b.right.pf).imp.all.leftRight (done b.left.pf).imp.all

/-- Project the univalence law to the children of the current input. -/
private theorem restrict (s : Fin n) (all : Pf Γ (.all (holds 0)) 0) :
    Pf Γ (prior s) 8 := by
  have h := holdDepth (0 : Fin (n+1))
  have g := Hit.mk all (by rw [depth]; omega)
  let P := HF.Formula.mem 0 s.succ
  have b : Goal Γ (prior s) 8 := (done (g.fresh.under P).pf).imp.all
  exact b (by simp only [prior,depth]; omega)

private theorem progressValue (eq : EqEnv Γ) (all : Pf Γ (.all (holds 0)) 0)
    (hv : Pf Γ (earlierValue s) 0) : Goal Γ (value s) 1400 := by
  let P := prior s
  let T := rank s.succ 0
  have j := added T (P::Γ)
  have h := carry j (extra P hv)
  have k := carry j (get (Γ:=P::Γ) (d:=0) (u:=P) List.mem_cons_self)
  rw [renEarlierValue] at h
  unfold P at k
  rw [renPrior] at k
  have g := valueAt (u:=0) ((eq.push P).next T) k h (get List.mem_cons_self)
  have v : Goal (P::Γ) (value s) 1360 := g.imp.all
  exact done (pad ((v (small (valueSize ..))).inlineProof (restrict s all)) (by decide))

/-- One membership induction using the rank univalence law. There is no
assumption that every argument already has a rank. -/
theorem ordinalValues (eq : EqEnv Γ) (all : Pf Γ (.all (holds 0)) 0)
    (h : closed n (inductionF (value 0)) ∈ Γ) : Pf Γ (.all (value 0)) 1500 := by
  let P := earlierValue (0 : Fin (n+1))
  have a := carry (added P Γ) all
  rw [rename,renHolds] at a
  have z := progressValue (s:=0) (eq.next P) a (get List.mem_cons_self)
  have f := valueSize (0 : Fin (n+1))
  have g := valueSize (0 : Fin (n+2))
  have i : Pf Γ (.all (.imp (earlierValue 0) (value 0))) 1406 :=
    z.imp.all (by simp only [P,earlierValue,depth]; omega)
  have q : Pf Γ (closed n (inductionF (value 0))) 0 := get h
  simp only [closed,inductionF,progressiveF,beforeF,rename,renValue] at q
  have p : Pf Γ ((HF.Formula.all (.imp (earlierValue 0) (value 0))).imp (.all (value 0))) 0 := q
  exact pad (ap p i) (by decide)

end Q5Bounds.Frontend.SetProof.Order.Compose.Rho
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeComposeRankValue
