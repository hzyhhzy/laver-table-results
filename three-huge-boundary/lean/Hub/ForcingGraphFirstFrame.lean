import Hub.ForcingGraphOrdinalGap
import Hub.AxisShort
import Hub.ForcingHierarchyDCWitness
import Hub.CodeDecideChecks
import Hub.CodeChainActive
import Hub.CodeEquationForward
import Hub.ForcingJointCut
import Hub.CodeSetExtractInput
import Hub.CodeUnionQuotient
import Hub.CodeUnionAgreement
import Hub.ForcingGraphIndexNewLevel

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphFirstFrame
section




/-! # Read the actual forcing tables in the first DC calculation

The carrier and relation are the two objects just chosen. The uniform
check law, Pairing and the closed laws paid at the original scope survive
all nine choices. The failure calculation can now use ordinary set slots.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0
open CutoffCompactness ScopeCalculus MoveLive
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawUnion (Idx)
open Graph (up)
open GraphKit (ambient)
open GraphKit.Orders (carrierF edgeF)
open Force (K Pf get)
open Stored (D H)
open Hierarchy.FirstHead (carrier relation locate failureF withCheck locateOfFailure)
open Hierarchy.FirstHead.CheckLow.Build (allChecks)
open SetArithmetic (rename)
open private Stored.grow from Hub.ForcingGraphEntrySet
open private DC.carryClosed DC.recordFacts
  from Hub.ForcingHierarchyTable
variable {Ω : List (HF.Formula 0)}

def failureFrame (Ω : List (HF.Formula 0)) : List (HF.Formula 3) :=
  carrier :: relation :: allAt 2 :: Order.closed 3 allChecks ::
    Order.pairLaw 3 :: Order.closed 3 (PureZFCore.sentence .extensionality) ::
    (Ω.map (Order.closed 3) ++ Stored.theory 3)

abbrev FundedOrder := D scope (atGraph kappa GraphKit.Orders.both) (ceiling-2^248)

theorem FundedOrder.small (o : FundedOrder) : SmallOrder := Stored.grow o

def Grounded (Ω : List (HF.Formula 0)) : Prop :=
  ∀ p ∈ Ω, D context (ambient p Fin.elim0) (ceiling-2^248)

theorem failureEq : Order.EqEnv (failureFrame Ω) :=
  (Stored.env 3).weaken (fun _ i => .tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (List.mem_append_right _ i)))))))

private theorem closedAtTables {p : HF.Formula 0}
    (a : D context (ambient p Fin.elim0) (ceiling-2^248)) :
    D tables (Line.read (Order.closed 3 p) positioned) (ceiling-2^247) := by
  rw [Order.closed,Line.read_rename,Line.read_ambient,
      show positioned ∘ (Fin.elim0 : Fin 0 → Fin 3) = Fin.elim0 from funext fun i => i.elim0]
  exact Stored.grow (DC.carryClosed (DC.carryClosed (atRanks a)))

theorem failureSupply (o : FundedOrder) (paid : Grounded Ω) :
    Supply tables positioned (failureFrame Ω) K (ceiling-2^247) := by
  have c := DC.recordFacts (Γ:=firstTable) (x:=up kappa) smallC
  have r := DC.recordFacts (Γ:=scope) (x:=kappa) smallR
  have h : ∀ i, D tables (RawAccessibleNames.guard (positioned i)) (ceiling-2^247) :=
    fun i => Stored.grow (liveAtTables i)
  refine ⟨h,?_⟩
  intro p hp
  simp only [failureFrame,List.mem_cons,List.mem_append] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|i|i
  · rw [Line.read_ambient,carrier,Local.ambientRename,SetArithmetic.two_map]
    exact Stored.grow c.2
  · have v := (r.2.lift .raw).weaken (recordAt carrierF (up kappa))
    rw [Compose.weaken,binaryMap] at v
    rw [Line.read_ambient,relation,Local.ambientRename,SetArithmetic.two_map]
    exact Stored.grow v
  · rw [Line.read_ambient,allAt,Local.ambientRename]
    exact Stored.grow ((liftAtGraph ((liftAtGraph o).weaken (recordAt edgeF kappa))).weaken
      (recordAt carrierF (up kappa)))
  · exact closedAtTables (Stored.grow Hierarchy.FirstHead.CheckLow.Build.atSetup)
  · exact closedAtTables (p:=PureZFCore.sentence .pairing)
      (Pairing.ground.enlarge (by decide) (by decide))
  · exact closedAtTables (Hierarchy.extensionality.enlarge (by decide) (by decide))
  · obtain ⟨q,j,rfl⟩ := List.mem_map.mp i
    exact closedAtTables (paid q j)
  · obtain ⟨q,j,rfl⟩ := List.mem_map.mp i
    exact closedAtTables ((RawSeparate.startLaws _ j).enlarge (by decide) (by decide))

/-- The failed check places all names in a single container via the actual
pair axiom. The open proof has room for arbitrary additional closed laws
derived in the initial context. -/
theorem locateAt (o : FundedOrder) (paid : Grounded Ω)
    (h : Pf (withCheck (failureFrame Ω)) failureF (2^246)) :
    D tables (ambient locate positioned) ceiling := by
  have b := locateOfFailure failureEq
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (get (.head _)) (get (.tail _ (.head _))) h
  have r := b.transport le_rfl (failureSupply o paid)
  rw [Line.read_ambient] at r
  exact Stored.grow r

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphFirstFrame

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphFirstRules
section


/-! # Unrestricted forcing in the calculation of the first failed length

Only reflexivity and transitivity are used here. All the formulas whose
persistence is needed start with universals followed by an implication.
No induction over the definition of atomic forcing is needed.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing Source.Forcing.Realize
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two three)
open Force (K Pf get pad ap carry comp)
open GraphKit (depth depth_rename depth_and depth_ex)
open Hierarchy.FirstHead (renameAtomic fits room)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Hub.ClassCost
open private Line.Ground.renameEntry from Q5Bounds.Q5.Lower.Frontend.CodeForceMP

variable {n m r d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {C D p q u : Fin n} {a b : HF.Formula r} {σ : Fin r → Fin n}

abbrev tr (p C D : Fin n) (σ : Fin r → Fin n) (a : HF.Formula r) :=
  atomic.translate a p C D σ

theorem carryAt {f : Fin n → Fin m} (i : Force.extend f Γ Δ)
    (h : Pf Γ (tr p C D σ a) d) : Pf Δ (tr (f p) (f C) (f D) (f ∘ σ) a) d := by
  have t := carry i h
  rwa [renameAtomic] at t

theorem priceAt (p C D : Fin n) (σ : Fin r → Fin n)
    (h : depth a ≤ 140) : price (tr p C D σ a) ≤ K := by
  apply Hierarchy.FirstHead.fits
  exact (Critical.forceDepth a p C D σ).trans (by omega)

theorem introAt (p : Fin n) (h : depth (.imp a b) ≤ 140)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
       ∀ q, Pf Δ (.mem q (f C)) 0 → Pf Δ (entry (f D) q (f p)) 0 →
          Pf Δ (tr q (f C) (f D) (f ∘ σ) a) 0 → Pf Δ (tr q (f C) (f D) (f ∘ σ) b) d) :
    Pf Γ (tr p C D σ (.imp a b)) (d+10) := by
  let Θ := tr 0 C.succ D.succ (Fin.succ ∘ σ) a :: entry D.succ 0 p.succ ::
    .mem 0 C.succ :: Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ Θ := fun _ t => .tail _ (.tail _ (.tail _
    (List.mem_map_of_mem t)))
  have v := body i 0 (get (.tail _ (.tail _ (.head _)))) (get (.tail _ (.head _)))
    (get (.head _))
  have m := priceAt p C D σ h
  rw [tr,Atomic.translate] at m ⊢
  apply v.impI.impI.impI.allI.enlarge _ le_rfl
  simp only [tr,price,depth] at m ⊢
  omega

theorem introEvery {φ : HF.Formula (r+1)} (h : depth (.all φ) ≤ 140)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
       ∀ x, Pf Δ (tr (f p) (f C) (f D) (Fin.cases x (f ∘ σ)) φ) d) :
    Pf Γ (tr p C D σ (.all φ)) (d+4) := by
  have i : Force.extend Fin.succ Γ (Γ.map (rename Fin.succ)) :=
    fun _ t => List.mem_map_of_mem t
  exact (body i 0).allI.enlarge (max_le le_rfl (priceAt _ _ _ _ h)) le_rfl

theorem applyAt {j k : Nat} (h : depth (.imp a b) ≤ 140)
    (l : Pf Γ (tr p C D σ (.imp a b)) d) (v : Pf Γ (.mem q C) j)
    (w : Pf Γ (entry D q p) k) (x : Pf Γ (tr q C D σ a) e) :
    Pf Γ (tr q C D σ b) (max (max (max d j) k) e+5) := by
  have g := priceAt p C D σ h
  rw [tr,Atomic.translate] at l g
  have t := l.allE q
  simp only [rename,renameAtomic,show atSlot q ∘ (Fin.succ ∘ σ) = σ by rfl] at t
  exact (((t.mp v).mp w).mp x).enlarge (by omega) (by omega)

theorem everyAt {φ : HF.Formula (r+1)} (h : depth (.all φ) ≤ 140)
    (l : Pf Γ (tr p C D σ (.all φ)) d) (x : Fin n) :
    Pf Γ (tr p C D (Fin.cases x σ) φ) (d+2) := by
  have g := priceAt p C D σ h
  rw [tr,Atomic.translate] at l g
  have t := l.allE x
  rw [renameAtomic,show atSlot x ∘ Fin.cases 0 (Fin.succ ∘ σ) = Fin.cases x σ from
    funext (Fin.cases rfl fun _ => rfl)] at t
  exact t.enlarge (max_le le_rfl g) le_rfl

abbrev cost := 2^245

structure Chain (Γ : List (HF.Formula n)) (C D : Fin n) : Prop where
  refl {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m} (i : Force.extend f Γ Δ)
    {x : Fin m} (h : Pf Δ (.mem x (f C)) 0) : Pf Δ (entry (f D) x x) cost
  trans {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m} (i : Force.extend f Γ Δ)
    {x y z : Fin m} (hx : Pf Δ (.mem x (f C)) 0) (hy : Pf Δ (.mem y (f C)) 0)
    (hz : Pf Δ (.mem z (f C)) 0)
    (l : Pf Δ (entry (f D) z y) 0) (r : Pf Δ (entry (f D) y x) cost) :
    Pf Δ (entry (f D) z x) (cost+10)

theorem Chain.map {f : Fin n → Fin m} (l : Chain Γ C D) (i : Force.extend f Γ Δ) :
    Chain Δ (f C) (f D) where
  refl j := l.refl (comp i j)
  trans j := l.trans (comp i j)

theorem ofOrder {N : Fin n} (h : Force.Preorder Γ ⟨C,D,N⟩) : Chain Γ C D where
  refl i _ hx := pad (ap ((h.later i).refl _) hx) (by decide)
  trans i _ _ _ hx hy hz l r :=
    pad (ap (ap (ap (ap (ap ((h.later i).trans _ _ _) hx) hy) hz) l) r) (by decide)

inductive Guarded : {r : Nat} → HF.Formula r → Prop where
  | arrow {r : Nat} {a b : HF.Formula r} : Guarded (.imp a b)
  | every {r : Nat} {a : HF.Formula (r+1)} : Guarded a → Guarded (.all a)

/-- Persistence with no condition on the internal content of implications. -/
theorem down (l : Chain Γ C D) (g : Guarded a) (small : depth a ≤ 140)
    (hp : Pf Γ (.mem p C) 0) (hq : Pf Γ (.mem q C) 0)
    (e : Pf Γ (entry D q p) 0) (h : Pf Γ (tr p C D σ a) d) :
    Pf Γ (tr q C D σ a) (max d cost + 10 * depth a + 28) := by
  induction g generalizing n d with
  | @arrow r a b =>
    have step : Pf Γ (tr q C D σ (.imp a b)) (max d cost + 15 + 10) := by
      apply introAt _ small
      intro m Δ f i u hu uq a₁
      have t := l.trans i (carry i hp) (carry i hq) hu uq (pad (carry i e) (Nat.zero_le _))
      exact pad (applyAt small (carryAt i h) hu t a₁) (by omega)
    exact pad step (by omega)
  | @every r a ga ih =>
    have step : Pf Γ (tr q C D σ (.all a)) (max (d+2) cost + 10 * depth a + 28 + 4) := by
      apply introEvery small
      intro m Δ f i x
      exact ih (l.map i) (by rw [depth] at small; omega) (carry i hp) (carry i hq)
        (carry i e) (everyAt small (carryAt i h) x)
    exact pad step (by rw [depth]; omega)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.First
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphFirstRules

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphFirstCombine
section


/-! # Constructing the forced conjunction at the last challenge -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing Source.Forcing.Realize
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two three)
open Force (K Pf get pad ap carry comp)
open GraphKit (depth depth_rename depth_and depth_ex)
open Hierarchy.FirstHead (renameAtomic fits room)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Hub.ClassCost
open private Line.Ground.renameEntry from Q5Bounds.Q5.Lower.Frontend.CodeForceMP

variable {n m r d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {C D p q u : Fin n} {a b : HF.Formula r} {σ : Fin r → Fin n}

theorem both (l : Chain Γ C D) (ga : Guarded a) (gb : Guarded b)
    (small : depth (andF a b) ≤ 140) (hp : Pf Γ (.mem p C) 0)
    (ha : Pf Γ (tr p C D σ a) d) (hb : Pf Γ (tr p C D σ b) e) :
    Pf Γ (tr p C D σ (andF a b)) (max (max d e) cost+1500+10) := by
  change depth (.imp (.imp a (.imp b .bot)) .bot) ≤ 140 at small
  change Pf Γ (tr p C D σ (.imp (.imp a (.imp b .bot)) .bot)) _
  apply introAt _ small
  intro m Δ f i q hq qp deny
  simp only [depth] at small
  have xa := down (l.map i) ga (by omega) (carry i hp) hq qp (carryAt i ha)
  have xb := down (l.map i) gb (by omega) (carry i hp) hq qp (carryAt i hb)
  have qq := l.refl i hq
  have denyB := applyAt (by simp only [depth]; omega) deny hq qq xa
  exact pad (applyAt (by simp only [depth]; omega) denyB hq qq xb) (by omega)

theorem refused (l : Chain Γ C D) (ga : Guarded a) (small : depth a ≤ 130)
    (hp : Pf Γ (.mem p C) 0) (h : Pf Γ (tr p C D σ a) d) :
    Pf Γ (tr p C D σ (.imp (.imp a .bot) .bot)) (max d cost + 1500+10) := by
  apply introAt _ (by simp only [depth]; omega)
  intro m Δ f i q hq qp deny
  have t := down (l.map i) ga (by omega) (carry i hp) hq qp (carryAt i h)
  exact pad (applyAt (by simp only [depth]; omega) deny hq (l.refl i hq) t)
    (by omega)

open Q5Bounds.Choice (solution dcFormula)
open private Q5Bounds.Choice.total from Q5Bounds.Choice.Dependent

def previous : HF.Formula 3 :=
  .all (.imp (.mem 0 3) (rename (fun _ => 0) dcFormula))

def nonemptyF : HF.Formula 3 := ex (.mem 0 2)

def denial : HF.Formula 3 :=
  match solution with
  | .imp a _ => a
  | _ => .bot

theorem introduced (l : Chain Γ C D) (hp : Pf Γ (.mem p C) 0)
    {τ : Fin 3 → Fin n} (early : Pf Γ (tr p C D τ previous) cost)
    (hx : Pf Γ (tr p C D τ nonemptyF) (cost+3000))
    (rule : Pf Γ (tr p C D τ Q5Bounds.Choice.total) (cost+3000))
    (fail : Pf Γ (tr p C D τ denial) 0) :
    Pf Γ (tr p C D τ Critical.failure) (cost+8000) := by
  have nf : Pf Γ (tr p C D τ (.imp solution .bot)) (max 0 cost+1500+10) :=
    refused l (.every .arrow) (by decide +kernel) hp fail
  have a := both l (.every .arrow) .arrow (by decide +kernel) hp rule nf
  have b := both l .arrow .arrow (by decide +kernel) hp hx a
  exact pad (both l (.every .arrow) .arrow (by decide +kernel) hp early b) (by decide)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.First
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphFirstCombine

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphFirstRespond
section


/-! # A counterexample to forced dependent choice yields three names

The three applications of implication introduction below pick progressively
stronger conditions. Inhabitation and totality descend at the respective
choices, hence all three tests concern one final condition.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing Source.Forcing.Realize
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two three)
open Force (K Pf get pad ap carry comp)
open GraphKit (depth depth_rename depth_and depth_ex)
open Hierarchy.FirstHead (renameAtomic fits room)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Hub.ClassCost
open private Line.Ground.renameEntry from Q5Bounds.Q5.Lower.Frontend.CodeForceMP

variable {n m r d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {C D p q u : Fin n} {a b : HF.Formula r} {σ : Fin r → Fin n}

open Q5Bounds.Choice (solution dcFormula)
open Hierarchy.FirstHead (failureF recordF failureDepth forced renameForced withCheck
  success successDepth)
open Prepared (telescope shiftSlots closeBlock telescopeDepth)
open private Q5Bounds.Choice.total from Q5Bounds.Choice.Dependent
open private renameId from Hub.CodeSetBlock

variable {t : Fin n}

/-- A forcing statement on shorter lengths only. Names for the set and
relation are dummy slots in this statement. -/
def Earlier (Γ : List (HF.Formula n)) (C D t : Fin n) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ p R X, Pf Δ (.mem p (f C)) 0 → Pf Δ (tr p (f C) (f D) (three R X (f t)) previous) cost

theorem Earlier.map {f : Fin n → Fin m} (i : Force.extend f Γ Δ)
    (h : Earlier Γ C D t) : Earlier Δ (f C) (f D) (f t) :=
  fun j => h (comp i j)

def NoFailure (Γ : List (HF.Formula n)) (C D t : Fin n) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ p R X, Pf Δ (.mem p (f C)) 0 →
      Pf Δ (forced p (f C) (f D) R X (f t)) (cost+8000) → Pf Δ .bot (cost+9000)

theorem NoFailure.map {f : Fin n → Fin m} (i : Force.extend f Γ Δ)
    (h : NoFailure Γ C D t) : NoFailure Δ (f C) (f D) (f t) :=
  fun j => h (comp i j)

def instanceF : HF.Formula 3 := nonemptyF.imp (Q5Bounds.Choice.total.imp solution)

theorem respond (l : Chain Γ C D) (low : Earlier Γ C D t) (no : NoFailure Γ C D t)
    (p R X : Fin n) :
    Pf Γ (tr p C D (three R X t) instanceF) (cost+9000+10+10+10) := by
  unfold instanceF
  apply introAt _ (by decide +kernel)
  intro m Δ f i q hq _ hx
  apply introAt _ (by decide +kernel)
  intro a Λ g j r hr rq rule
  have e := comp i j
  have inhabited := down (l.map e) .arrow (by decide +kernel)
    (carry j hq) hr rq (carryAt j hx)
  change Pf Λ (tr r _ _ _ (.imp denial .bot)) _
  apply introAt _ (by decide +kernel)
  intro b Θ h k s hs sr fail
  have v := comp e k
  have ch := l.map v
  have a₁ := down ch .arrow (by decide +kernel) (carry k hr) hs sr (carryAt k inhabited)
  have a₂ := down ch (.every .arrow) (by decide +kernel) (carry k hr) hs sr (carryAt k rule)
  have sh : h ∘ g ∘ f ∘ three R X t =
      three (h (g (f R))) (h (g (f X))) (h (g (f t))) := by
    simp only [SetArithmetic.three_map]
  simp only [sh] at a₁ a₂ fail
  have w := low v s (h (g (f R))) (h (g (f X))) hs
  exact no v s _ _ hs (introduced ch hs w (pad a₁ (by decide)) (pad a₂ (by decide)) fail)

theorem decideAt (l : Chain Γ C D) (low : Earlier Γ C D t) (no : NoFailure Γ C D t)
    (p : Fin n) : Pf Γ (tr p C D (fun _ => t) dcFormula) (cost+9030+4+4) := by
  apply introEvery (by decide +kernel)
  intro m Δ f i X
  apply introEvery (by decide +kernel)
  intro a Λ g j R
  have e := comp i j
  have h := respond (l.map e) (Earlier.map e low) (NoFailure.map e no) (g (f p)) R (g X)
  have z : Fin.cases R (g ∘ Fin.cases X (f ∘ fun _ : Fin 1 => t)) =
      three R (g X) (g (f t)) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => i.elim0)))
  rw [z]
  exact h

theorem decided (l : Chain Γ C D) (low : Earlier Γ C D t) (no : NoFailure Γ C D t) :
    Pf Γ (rename (three C D t) allForceDC) (cost+9038+6) := by
  let Θ := HF.Formula.mem 0 C.succ :: Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ Θ := fun _ h => .tail _ (List.mem_map_of_mem h)
  have body := decideAt (l.map i) (Earlier.map i low) (NoFailure.map i no) 0
  have h := Critical.forceDepth dcFormula (0 : Fin (n+1)) C.succ D.succ
    (fun _ : Fin 1 => t.succ)
  have c : depth dcFormula ≤ 100 := by decide +kernel
  rw [allForceDC,rename,rename,rename,renameAtomic]
  have eq : (Fin.cases 0 (Fin.succ ∘ three C D t) : Fin 4 → Fin (n+1)) ∘
      Atomic.slots = (fun _ : Fin 1 => t.succ) := funext (Fin.cases rfl fun i => i.elim0)
  rw [eq]
  apply body.impI.allI.enlarge _ le_rfl
  simp only [tr,price,K,depth]
  omega

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.First
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphFirstRespond

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphFirstExtract
section


/-! # Bringing the three challenges back to the actual first-stage tables -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing Source.Forcing.Realize
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two three)
open Force (K Pf get pad ap carry comp)
open GraphKit (depth depth_rename depth_and depth_ex)
open Hierarchy.FirstHead (renameAtomic fits room)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Hub.ClassCost
open private Line.Ground.renameEntry from Q5Bounds.Q5.Lower.Frontend.CodeForceMP

variable {n m r d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {C D p q u : Fin n} {a b : HF.Formula r} {σ : Fin r → Fin n}

open Hierarchy.FirstHead (failureF recordF failureDepth forced renameForced withCheck
  success successDepth locate)
open Prepared (telescope shiftSlots closeBlock telescopeDepth)
open private Prepared.Part Prepared.both Prepared.one
  from Hub.CodeRowTheory
open private renameId from Hub.CodeSetBlock

private theorem blocks {f : Fin 5 → Fin n} (p R X : Fin n)
    (ok : Pf Γ (.mem p (f 2)) 0)
    (bad : Pf Γ (forced p (f 2) (f 3) R X (f 0)) (cost+8000)) :
    Pf Γ (rename f failureF) (cost+8060) := by
  let g : Fin 8 → Fin n := Fin.cases p (Fin.cases R (Fin.cases X f))
  have join : Prepared.Part Γ (rename g recordF) (cost+8000) 24 := by
    rw [recordF,Line.rename_and,rename,renameForced]
    exact Prepared.both (Prepared.one (pad ok (Nat.zero_le _))) (Prepared.one bad)
  have sm := failureDepth
  rw [failureF,telescopeDepth] at sm
  have t := join (Hierarchy.FirstHead.fits (by rw [depth_rename]; omega))
  have v := closeBlock (r:=5) (m:=3) (u:=recordF) (f:=g) t
    (Hierarchy.FirstHead.fits (failureDepth.trans (by decide)))
  have back : g ∘ shiftSlots 5 3 = f := by
    funext x
    rfl
  rw [back] at v
  exact v

private theorem blockNo {Γ : List (HF.Formula 5)} (h : Pf Γ (.imp failureF .bot) 0) :
    NoFailure Γ 2 3 0 := by
  intro m Δ f i p R X ok bad
  exact pad (ap (carry i h) (blocks p R X ok bad)) (by decide)

private theorem against {P Q : HF.Formula n} (sm : depth P ≤ 700)
    (no : Pf Γ (.imp Q .bot) 0) (yes : Pf (.imp P .bot :: Γ) Q (cost+9038+6)) :
    Pf Γ P (2^246) := by
  have v := ap (Order.extra _ no) yes
  apply v.impI.classical.enlarge _ (by decide)
  simp only [price,K,depth]
  omega

/-- In a context where forcing at the current length failed, reflexivity,
transitivity and the forced assertion on shorter lengths suffice to
obtain the failure record. In particular no generic filter is chosen. -/
theorem extract {Δ : List (HF.Formula 5)}
    (order : Chain Δ 2 3) (early : Earlier Δ 2 3 0)
    (deny : Pf Δ (.imp success .bot) 0) :
    Pf Δ failureF (2^246) := by
  let Θ := HF.Formula.imp failureF .bot :: Δ
  have i : Force.extend id Δ Θ := by
    intro p hp
    rw [renameId]
    exact .tail _ hp
  have no : NoFailure Θ 2 3 0 := blockNo (get (.head _))
  have u : Pf Θ success (cost+9038+6) := decided (order.map i) (Earlier.map i early) no
  exact against (failureDepth.trans (by decide)) deny u

theorem locateOfEarlier {Ω : List (HF.Formula 0)} (o : FundedOrder) (paid : Grounded Ω)
    (order : Force.Preorder (withCheck (failureFrame Ω)) ⟨2,3,0⟩)
    (early : Earlier (withCheck (failureFrame Ω)) 2 3 0) :
    Stored.D tables (GraphKit.ambient locate positioned) ceiling :=
  locateAt o paid (extract (ofOrder order) early (get (.head _)))

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.First
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphFirstExtract

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphFirstChild
section




/-! # Shorter lengths from the check graph already at the site

Only the actual children of the checked name are read. The graph at
that name already supplies both the lower ordinal and its check.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing Source.Forcing.Realize
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two three)
open Force (K Pf get pad ap carry comp)
open GraphKit (depth depth_rename depth_and depth_ex)
open Hierarchy.FirstHead (renameAtomic fits room)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Hub.ClassCost
open private Line.Ground.renameEntry from Q5Bounds.Q5.Lower.Frontend.CodeForceMP

variable {n m r d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {C D p q u : Fin n} {a b : HF.Formula r} {σ : Fin r → Fin n}

open Hierarchy.FirstHead (predicateDepth success withCheck withLength test)
open Force (checkAt)
open Q5Bounds.Choice (dcFormula)
open Line.Ground (beforeF)
open Atoms.EqLogic (active)
open Order.Compose.Joint.Simple (isOrdinal)

variable {Ω : List (HF.Formula 0)} {f : Fin 5 → Fin n}
    {y j : Fin n}

abbrev world (Ω : List (HF.Formula 0)) := withCheck (failureFrame Ω)

def dcAt (C D p y : Fin n) := tr p C D (fun _ => y) dcFormula

private def pred (P Q : HF.Formula 3) : HF.Formula 4 :=
  .imp (.mem 0 3) (.all (.imp (rename (three 0 1 1) P) (rename (three 2 3 0) Q)))

private theorem checkedEarlier {g : Fin 4 → Fin n}
    {P Q : HF.Formula 3} (sm : depth (pred P Q) ≤ 503)
    (pre : Pf Γ (rename g (beforeF (pred P Q))) 0)
    (hj : Pf Γ (.mem j (g 0)) 24) (small : Pf Γ (.mem j (g 3)) 542)
    (chk : Pf Γ (rename (three y j j) P) 512) :
    Pf Γ (rename (three (g 1) (g 2) y) Q) 560 := by
  have b : depth (rename g (beforeF (pred P Q))) ≤ 505 := by
    simp only [beforeF,depth_rename,depth]; omega
  rw [beforeF,rename] at pre
  have t := (pre.allE j).enlarge (max_le le_rfl
    (Hierarchy.FirstHead.fits (b.trans (by decide)))) le_rfl
  simp only [rename,Line.rename_comp] at t
  have u : Pf Γ ((HF.Formula.mem j (g 0)).imp
      (rename (Fin.cases j (g ∘ Fin.succ)) (pred P Q))) 2 := by
    have e : atSlot j ∘ Fin.cases 0 (Fin.succ ∘ g) ∘
        Fin.cases 0 (fun i : Fin 3 => i.succ.succ) = Fin.cases j (g ∘ Fin.succ) :=
      funext (Fin.cases rfl fun _ => rfl)
    rw [e] at t
    exact t
  have k := ap u hj
  have h : depth (rename (Fin.cases j (g ∘ Fin.succ)) (pred P Q)) ≤ 503 :=
    (depth_rename ..).le.trans sm
  rw [pred,rename,rename,rename] at k h
  have a := ((ap k small).allE y).enlarge (r:=K) (max_le le_rfl
    (by simp only [price,depth,K] at h ⊢; omega)) le_rfl
  simp only [rename,Line.rename_comp,SetArithmetic.three_map] at a
  exact pad (ap a chk) (by decide)

private theorem current (e : Force.extend f (world Ω) Γ) :
    Pf Γ (rename (f ∘ Fin.succ) (beforeF Hierarchy.FirstHead.predicate)) 0 ∧
    Pf Γ (.mem (f 1) (f 4)) 0 ∧
    Pf Γ (Q5Bounds.Theory.ordinalFormula (f 4)) 512 ∧
    Pf Γ (checkAt (f 0) (f 1)) 512 ∧ Order.EqEnv Γ := by
  have h : Force.extend Fin.succ (failureFrame Ω) (withLength (failureFrame Ω)) :=
    fun _ j => .tail _ (.tail _ (List.mem_map_of_mem j))
  have k : Force.extend Fin.succ (withLength (failureFrame Ω)) (world Ω) :=
    fun _ j => .tail _ (.tail _ (List.mem_map_of_mem j))
  have d := comp k e
  have l := comp h d
  have o : Pf Γ (rename ((f ∘ Fin.succ) ∘ Fin.succ) (allAt 2)) 0 :=
    get (l _ (.tail _ (.tail _ (.head _))))
  rw [allAt,Line.rename_comp] at o
  have p : Pf Γ (rename f test) 512 := get (e _ (.tail _ (.head _)))
  rw [test,Line.rename_comp,SetArithmetic.three_map] at p
  exact ⟨get (d _ (.tail _ (.head _))),get (d (.mem 0 3) (.head _)),isOrdinal o,p,
    failureEq.map l⟩

theorem earlierAt (e : Force.extend f (world Ω) Γ)
    (hj : Pf Γ (.mem j (f 1)) 24) (chk : Pf Γ (checkAt y j) 512)
    (v : Pf Γ (.mem p (f 2)) 512) :
    Pf Γ (dcAt (f 2) (f 3) p y) 600 := by
  obtain ⟨pre,i,ord,_,_⟩ := current e
  have h := checkedEarlier (P:=GraphKit.Checks.formula) (Q:=allForceDC) predicateDepth pre hj (Order.Compose.trans ord i hj) chk
  have g : depth (rename (three (f 2) (f 3) y) allForceDC) ≤ 500 :=
    (depth_rename ..).le.trans (by
      have u := Hierarchy.FirstHead.successDepth
      rwa [success,depth_rename] at u)
  change Pf Γ (rename (three (f 2) (f 3) y) allForceDC) 560 at h
  rw [allForceDC,rename] at h g
  have t := (h.allE p).enlarge (max_le le_rfl
    (Hierarchy.FirstHead.fits (g.trans (by decide)))) le_rfl
  rw [rename,rename,rename,rename,renameAtomic,renameAtomic] at t
  have z : atSlot p ∘ Fin.cases 0 (Fin.succ ∘ three (f 2) (f 3) y) ∘ Atomic.slots =
      (fun _ : Fin 1 => y) := funext (Fin.cases rfl fun i => i.elim0)
  rw [z] at t
  exact pad (ap t v) (by decide)

theorem childAt (e : Force.extend f (world Ω) Γ) {w : Force.Site n}
    (v : Pf Γ (.mem p (f 2)) 512) (a : Pf Γ (Atoms.EqLogic.active w p y (f 0)) 512) :
    Pf Γ (dcAt (f 2) (f 3) p y) 1600 := by
  obtain ⟨_,_,_,t,eq⟩ := current e
  have ch := Decide.Graph.decode eq t a
  let part := andF (HF.Formula.mem 0 (f 1).succ) (checkAt y.succ 0)
  let Θ := part :: Γ.map (rename Fin.succ)
  have h : Pf Θ part 0 := get (.head _)
  have sm : price part ≤ K := by
    have d := Decide.childDepth y (f 1)
    rw [Decide.childAt,depth_ex] at d
    exact Hierarchy.FirstHead.fits (by unfold part; omega)
  have i : Force.extend Fin.succ Γ Θ := fun _ k => .tail _ (List.mem_map_of_mem k)
  have z := earlierAt (comp e i) (h.left sm) (pad (h.right sm) (by decide)) (carry i v)
  have r : price (dcAt (f 2) (f 3) p y) + 64 ≤ K := by
    have u := Critical.forceDepth dcFormula p (f 2) (f 3) (fun _ => y)
    have c : depth dcFormula ≤ 100 := by decide +kernel
    apply Hierarchy.FirstHead.room
    exact u.trans (by omega)
  refine pad (ch.exE (e:=600) ?_ (Decide.childPrice y (f 1)) r) (by decide)
  rw [dcAt,renameAtomic]
  exact z

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.First
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphFirstChild

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphFirstDense
section



/-! # Evaluating DC below a checked name by density

The members of a check name are given by an existential over refinements.
The last witness is allowed to depend on the failure of the solution.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing Source.Forcing.Realize
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two three)
open Force (K Pf get pad ap carry comp)
open GraphKit (depth depth_rename depth_and depth_ex)
open Hierarchy.FirstHead (renameAtomic fits room)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Hub.ClassCost
open private Line.Ground.renameEntry from Q5Bounds.Q5.Lower.Frontend.CodeForceMP

variable {n m r d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {C D p q u : Fin n} {a b : HF.Formula r} {σ : Fin r → Fin n}

open Q5Bounds.Choice (dcFormula)
open private Q5Bounds.Choice.total from Q5Bounds.Choice.Dependent
open Atoms.EqLogic (eqAt)
open Force (Site)
variable {Ω : List (HF.Formula 0)} {w : Site n}
    {x y z : Fin n} {f : Fin n → Fin m}

theorem chainJoin {a b : Nat} (o : Force.Preorder Γ w)
    (hp : Pf Γ (.mem p w.carrier) 512) (hq : Pf Γ (.mem q w.carrier) 512)
    (hu : Pf Γ (.mem u w.carrier) 512)
    (uq : Pf Γ (entry w.order u q) a) (qp : Pf Γ (entry w.order q p) b) :
    Pf Γ (entry w.order u p) (max (max a b) (2^238) + 6) :=
  pad (ap (ap (ap (ap (ap (o.trans p q u) hp) hq) hu) uq) qp) (by omega)

/-- Version of persistence with explicit costs for the proof of the final
edge and validity. Both arise by splitting the two membership witnesses. -/
theorem descend (o : Force.Preorder Γ w) (g : Guarded a) (small : depth a ≤ 140)
    (hp : Pf Γ (.mem p w.carrier) 512) (hq : Pf Γ (.mem q w.carrier) 512)
    (e : Pf Γ (entry w.order q p) (2^239)) (h : Pf Γ (tr p w.carrier w.order σ a) d) :
    Pf Γ (tr q w.carrier w.order σ a) (max d (2^239) + 10 * depth a + 28) := by
  induction g generalizing n d with
  | @arrow r a b =>
    have step : Pf Γ (tr q w.carrier w.order σ (.imp a b)) (max d (2^239)+15+10) := by
      apply introAt _ small
      intro m Δ f i u hu uq a₁
      have t := chainJoin (o.map i) (carry i hp) (carry i hq) (pad hu (by decide)) uq
        (Force.carryEdge (w:=w) i e)
      exact pad (applyAt small (carryAt i h) hu t a₁) (by omega)
    exact pad step (by omega)
  | @every r a ga ih =>
    have step : Pf Γ (tr q w.carrier w.order σ (.all a))
        (max (d+2) (2^239) + 10 * depth a + 28 + 4) := by
      apply introEvery small
      intro m Δ f i x
      exact ih (o.map i) (by rw [depth] at small; omega) (carry i hp) (carry i hq)
        (Force.carryEdge (w:=w) i e) (everyAt small (carryAt i h) x)
    exact pad step (by rw [depth]; omega)

abbrev margin : Nat := 2^244+2^241

/-- The congruence input is about arbitrary *names*, not just members of
some set of names. An equation on a restricted site would not suffice. -/
def Invariant (Γ : List (HF.Formula n)) (w : Site n) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ p x y, Pf Δ (.mem p (f w.carrier)) 512 →
      Pf Δ (Atoms.EqLogic.eqAt (w.map f) p x y) 512 →
        Pf Δ (dcAt (f w.carrier) (f w.order) p y) 1600 →
          Pf Δ (dcAt (f w.carrier) (f w.order) p x) (margin)

theorem reject (o : Force.Preorder Γ w)
    (hp : Pf Γ (.mem p w.carrier) 512) (hq : Pf Γ (.mem q w.carrier) 512)
    (qp : Pf Γ (entry w.order q p) 512)
    (hx : Pf Γ (tr p w.carrier w.order (three z y x) nonemptyF) (2^240))
    (hr : Pf Γ (tr p w.carrier w.order (three z y x) Q5Bounds.Choice.total) (2^240))
    (hf : Pf Γ (tr p w.carrier w.order (three z y x) denial) 0)
    (dc : Pf Γ (dcAt w.carrier w.order q x) (margin)) :
    Pf Γ .bot (margin+100) := by
  have t := everyAt (by decide +kernel) (show Pf Γ (tr q w.carrier w.order
    (fun _ => x) dcFormula) (margin) from dc) y
  have left : Pf Γ (tr q w.carrier w.order (three z y x) instanceF) (margin+4) := by
    have e : Fin.cases z (Fin.cases y (fun _ : Fin 1 => x)) = three z y x :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => i.elim0)))
    have t' := everyAt (by decide +kernel) t z
    rw [e] at t'
    exact t'
  have u := pad qp (show 512 ≤ 2^239 by decide)
  have ax := descend o .arrow (by decide +kernel) hp hq u hx
  have ar := descend o (.every .arrow) (by decide +kernel) hp hq u hr
  have af := descend o (.every .arrow) (by decide +kernel) hp hq u hf
  have qq := ap (o.refl q) hq
  unfold instanceF at left
  have l := applyAt (by decide +kernel) left hq qq ax
  have r := applyAt (by decide +kernel) l hq qq ar
  change Pf Γ (tr q w.carrier w.order (three z y x) (.imp denial .bot)) _ at r
  exact pad (applyAt (by decide +kernel) r hq qq af) (by decide +kernel)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.First
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphFirstDense

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphFirstFinal
section


/-! # Forced choice on every member of the checked ordinal -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing Source.Forcing.Realize
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two three)
open Force (K Pf get pad ap carry comp)
open GraphKit (depth depth_rename depth_and depth_ex)
open Hierarchy.FirstHead (renameAtomic fits room)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Hub.ClassCost
open private Line.Ground.renameEntry from Q5Bounds.Q5.Lower.Frontend.CodeForceMP

variable {n m r d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {C D p q u : Fin n} {a b : HF.Formula r} {σ : Fin r → Fin n}

open Q5Bounds.Choice (dcFormula)
open private Q5Bounds.Choice.total from Q5Bounds.Choice.Dependent
open Force (Site)
open Hierarchy.FirstHead (locate)
variable {Ω : List (HF.Formula 0)} {x y z : Fin n} {f : Fin 5 → Fin n}
abbrev site : Site 5 := ⟨2,3,0⟩

theorem finalCheck (o : Force.Preorder (world Ω) site) (s : Invariant (world Ω) site)
    (e : Force.extend f (world Ω) Γ) (hu : Pf Γ (.mem u (f 2)) 512)
    (up : Pf Γ (entry (f 3) u p) (2^239))
    (mem : Pf Γ (Atoms.EqLogic.memAt (site.map f) p x (f 0)) 0)
    (a₁ : Pf Γ (tr u (f 2) (f 3) (three z y x) nonemptyF) (2^240))
    (a₂ : Pf Γ (tr u (f 2) (f 3) (three z y x) Q5Bounds.Choice.total) (2^240))
    (fail : Pf Γ (tr u (f 2) (f 3) (three z y x) denial) 0) :
    Pf Γ .bot (margin+300) := by
  refine pad (Foundation.witness (w:=site.map f) (q:=u) (k:=margin+100) mem
    (pad hu (by decide)) up ?_) (by decide)
  intro c Ψ b w v Y hv vu act eq
  have d := comp e w
  have dc := s d v (b x) Y hv eq (childAt d hv act)
  have h₁ := carryAt w a₁
  have h₂ := carryAt w a₂
  have h₃ := carryAt w fail
  rw [SetArithmetic.three_map] at h₁ h₂ h₃
  exact reject (o.map d) (carry w hu) hv vu h₁ h₂ h₃ dc

theorem notPossible {r : Fin n} (o : Force.Preorder (world Ω) site) (s : Invariant (world Ω) site)
    (e : Force.extend f (world Ω) Γ)
    (hp : Pf Γ (.mem p (f 2)) 0)
    (hq : Pf Γ (.mem q (f 2)) 0) (qp : Pf Γ (entry (f 3) q p) 0)
    (hr : Pf Γ (.mem r (f 2)) 0) (rq : Pf Γ (entry (f 3) r q) 0)
    (hu : Pf Γ (.mem u (f 2)) 0) (ur : Pf Γ (entry (f 3) u r) 0)
    (mem : Pf Γ (Atoms.EqLogic.memAt (site.map f) p x (f 0)) 0)
    (hx : Pf Γ (tr q (f 2) (f 3) (three z y x) nonemptyF) 0)
    (rule : Pf Γ (tr r (f 2) (f 3) (three z y x) Q5Bounds.Choice.total) 0)
    (fail : Pf Γ (tr u (f 2) (f 3) (three z y x) denial) 0) :
    Pf Γ .bot (margin+300) := by
  have o' := o.map e
  have hp' := pad hp (show 0 ≤ 512 by decide)
  have hq' := pad hq (show 0 ≤ 512 by decide)
  have hr' := pad hr (show 0 ≤ 512 by decide)
  have hu' := pad hu (show 0 ≤ 512 by decide)
  have uq := chainJoin o' hq' hr' hu' ur rq
  have up := chainJoin o' hp' hq' hu' uq qp
  have a₁ := descend (a:=nonemptyF) o' .arrow (by decide +kernel) hq' hu'
    (pad uq (by decide)) hx
  have a₂ := descend (a:=Q5Bounds.Choice.total) o' (.every .arrow) (by decide +kernel)
    hr' hu' (pad ur (by decide)) rule
  exact finalCheck o s e hu' (pad up (by decide)) mem
    (pad a₁ (by decide +kernel)) (pad a₂ (by decide +kernel)) fail

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.First
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphFirstFinal

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphFirstSolve
section


/-! # Forced choice on every member of the checked ordinal -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing Source.Forcing.Realize
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two three)
open Force (K Pf get pad ap carry comp)
open GraphKit (depth depth_rename depth_and depth_ex)
open Hierarchy.FirstHead (renameAtomic fits room)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Hub.ClassCost
open private Line.Ground.renameEntry from Q5Bounds.Q5.Lower.Frontend.CodeForceMP

variable {n m r d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {C D p q u : Fin n} {a b : HF.Formula r} {σ : Fin r → Fin n}

open Q5Bounds.Choice (dcFormula)
open private Q5Bounds.Choice.total from Q5Bounds.Choice.Dependent
open Force (Site)
open Hierarchy.FirstHead (locate)
variable {Ω : List (HF.Formula 0)} {x y z : Fin n} {f : Fin 5 → Fin n}
theorem solve (o : Force.Preorder (world Ω) site) (s : Invariant (world Ω) site)
    (e : Force.extend f (world Ω) Γ)
    (hp : Pf Γ (HF.Formula.mem p (f 2)) 0)
    (mem : Pf Γ (Atoms.EqLogic.memAt (site.map f) p x (f 0)) 0) (R X : Fin n) :
    Pf Γ (tr p (f 2) (f 3) (three R X x) instanceF) (margin+300+10+10+10) := by
  unfold instanceF
  apply introAt _ (by decide +kernel)
  intro m Δ g i q hq qp hx
  apply introAt _ (by decide +kernel)
  intro a Λ h j r hr rq rule
  change Pf Λ (tr r _ _ _ (.imp denial .bot)) _
  apply introAt _ (by decide +kernel)
  intro b Θ k l u hu ur fail
  have ji := comp i j
  have w := comp ji l
  have d := comp e w
  have hh := carryAt (comp j l) hx
  have ht := carryAt l rule
  simp only [SetArithmetic.three_map] at hh ht fail
  have hp' := carry w hp
  have hq' := carry (comp j l) hq
  have qp' := carry (comp j l) qp
  have hr' := carry l hr
  have rq' := carry l rq
  have mem' := Foundation.carryMem w mem
  exact notPossible (p:=k (h (g p))) (q:=k (h q)) (r:=k r) (u:=u)
    (z:=k (h (g R))) (y:=k (h (g X))) (x:=k (h (g x))) o s d
    hp' hq' qp' hr' rq' hu ur mem' hh ht fail

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.First
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphFirstSolve

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphFirstRename
section



/-! # Congruence of unrestricted forcing

The two assignments agree in the forcing sense. Bound names are arbitrary
ground sets. A universal introduces a common fresh name in both lists.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing Source.Forcing.Realize
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two three)
open Force (K Pf get pad ap carry comp)
open GraphKit (depth depth_rename depth_and depth_ex)
open Hierarchy.FirstHead (renameAtomic fits room)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Hub.ClassCost
open private Line.Ground.renameEntry from Q5Bounds.Q5.Lower.Frontend.CodeForceMP

variable {n m r d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {C D p q u : Fin n} {a b : HF.Formula r} {σ : Fin r → Fin n}

open Q5Bounds.Choice (dcFormula)
open Force (Site T valid)
open Atoms.EqLogic (eqAt memAt carryEq)
variable {w : Site n} {τ : Fin r → Fin n} {f : Fin n → Fin m}
    {h : Nat} {x y z t : Fin n}

structure EqualAt (Γ : List (HF.Formula n)) (w : Site n) (p : Fin n)
    (σ τ : Fin r → Fin n) (h : Nat) : Prop where
  go (i : Fin r) : Pf Γ (Atoms.EqLogic.eqAt w p (σ i) (τ i)) h
  back (i : Fin r) : Pf Γ (Atoms.EqLogic.eqAt w p (τ i) (σ i)) h

theorem EqualAt.flip (a : EqualAt Γ w p σ τ h) : EqualAt Γ w p τ σ h :=
  ⟨a.back,a.go⟩

theorem EqualAt.map (a : EqualAt Γ w p σ τ h) (i : Force.extend f Γ Δ) :
    EqualAt Δ (w.map f) (f p) (f ∘ σ) (f ∘ τ) h :=
  ⟨fun j => carryEq i (a.go j),fun j => carryEq i (a.back j)⟩

theorem EqualAt.descend (a : EqualAt Γ w p σ τ h) (l : Foundation.Data Γ w)
    (hp : Pf Γ (.mem p w.carrier) 512) (hq : Pf Γ (.mem q w.carrier) 512)
    (e : Pf Γ (entry w.order q p) 0) (large : T+1 ≤ h) :
    EqualAt Γ w q σ τ (h+4) :=
  ⟨fun j => pad (l.lowerEq hp hq e (a.go j)) (by omega),
    fun j => pad (l.lowerEq hp hq e (a.back j)) (by omega)⟩

theorem EqualAt.fresh (a : EqualAt Γ w p σ τ h) (l : Foundation.Data Γ w)
    (hp : Pf Γ (.mem p w.carrier) 512) (x : Fin n) (large : T+1 ≤ h) :
    EqualAt Γ w p (Fin.cases x σ) (Fin.cases x τ) h := by
  have e := pad (ap (l.here.refl p x) hp) (show max T 512 + 1 ≤ h by unfold T at *; omega)
  exact ⟨fun j => Fin.cases e a.go j, fun j => Fin.cases e a.back j⟩

private theorem member (l : Foundation.Data Γ w) (hp : Pf Γ (.mem p w.carrier) 512)
    (x y z t : Fin n) :
    Pf Γ ((Atoms.EqLogic.eqAt w p x y).imp ((Atoms.EqLogic.eqAt w p z t).imp
      ((Atoms.EqLogic.memAt w p x z).imp (Atoms.EqLogic.memAt w p y t)))) (T+640) := by
  let Ξ := Atoms.EqLogic.memAt w p x z :: Atoms.EqLogic.eqAt w p z t ::
    Atoms.EqLogic.eqAt w p x y :: Γ
  have i : Force.extend id Γ Ξ := Atoms.EqLogic.keep fun _ j => .tail _ (.tail _ (.tail _ j))
  have m := (l.map i).member (x:=x) (y:=y) (z:=z) (t:=t) (carry i hp)
    (get (.tail _ (.tail _ (.head _)))) (get (.tail _ (.head _))) (get (.head _))
  change Pf Ξ (Atoms.EqLogic.memAt w p y t) (T+630) at m
  apply m.impI.impI.impI.enlarge _ (by omega)
  have a := Atoms.EqLogic.eqDepth w p x y
  have b := Atoms.EqLogic.eqDepth w p z t
  have c : depth (Atoms.EqLogic.memAt w p x z) ≤ 86 := Atoms.Mem.memDepth ..
  have d : depth (Atoms.EqLogic.memAt w p y t) ≤ 86 := Atoms.Mem.memDepth ..
  simp only [price,depth,K]; omega

private theorem link (small : depth a ≤ 140)
    (h : Pf (tr p C D σ a :: Γ) (tr p C D τ a) d) :
    Pf Γ ((tr p C D σ a).imp (tr p C D τ a)) (d+2) := by
  have l := Critical.forceDepth a p C D σ
  have r := Critical.forceDepth a p C D τ
  apply h.impI.enlarge _ le_rfl
  rw [price,depth]
  unfold tr K
  omega

theorem EqualAt.transfer (u : EqualAt Γ w p σ τ h) (l : Foundation.Data Γ w)
    (v : Pf Γ (.mem p w.carrier) 512) (large : T+1 ≤ h) (small : depth a ≤ 140) :
    Pf Γ ((tr p w.carrier w.order σ a).imp (tr p w.carrier w.order τ a))
      (h+700+32*depth a) := by
  induction a generalizing n h with
  | bot =>
    exact pad (link (p:=p) (C:=w.carrier) (D:=w.order) (σ:=σ) (τ:=τ) (Γ:=Γ) (d:=0)
      small (get (.head _))) (by omega)
  | eq i j =>
    let E := Atoms.EqLogic.eqAt w p (σ i) (σ j)
    have m := ap (l.here.trans p (σ i) (σ j) (τ j)) v
    have n := ap (l.here.trans p (τ i) (σ i) (τ j)) v
    have e : Pf (E :: Γ) E 0 := get (.head _)
    have t := ap (ap (Order.extra E m) e) (Order.extra E (u.go j))
    have z := ap (Order.extra E (ap n (u.back i))) t
    exact pad (link (p:=p) (C:=w.carrier) (D:=w.order) (σ:=σ) (τ:=τ) small z)
      (by unfold T at *; omega)
  | mem i j =>
    have m := member l v (σ i) (τ i) (σ j) (τ j)
    exact pad (ap (ap m (u.go i)) (u.go j)) (by omega)
  | imp b c ih jh =>
    let E := tr p w.carrier w.order σ (.imp b c)
    have i := Force.addContext Γ E
    have a₁ : Pf (E :: Γ) E 0 := get (.head _)
    have step : Pf (E :: Γ) (tr p w.carrier w.order τ (.imp b c))
        (h+720+32*max (depth b) (depth c)+10) := by
      apply introAt _ small
      intro m Δ f j q vq qp b₁
      have k := comp i j
      have valid := pad vq (show 0 ≤ 512 by decide)
      have g := (u.map k).descend (l.map k) (carry k v) valid qp large
      have left := ih g.flip (l.map k) valid (by omega) (by rw [depth] at small; omega)
      have right := jh g (l.map k) valid (by omega) (by rw [depth] at small; omega)
      have use := applyAt small (carryAt j a₁) vq qp (ap left b₁)
      exact pad (ap right use) (by omega)
    exact pad (link small step) (by rw [depth]; omega)
  | all b ih =>
    let E := tr p w.carrier w.order σ (.all b)
    have i := Force.addContext Γ E
    have a₁ : Pf (E :: Γ) E 0 := get (.head _)
    have step : Pf (E :: Γ) (tr p w.carrier w.order τ (.all b)) (h+701+32*depth b+4) := by
      apply introEvery small
      intro m Δ f j x
      have k := comp i j
      have g := (u.map k).fresh (l.map k) (carry k v) x large
      have z := ih g (l.map k) (carry k v) large (by rw [depth] at small; omega)
      exact pad (ap z (everyAt small (carryAt j a₁) x)) (by omega)
    exact pad (link small step) (by rw [depth]; omega)

theorem invariant (a : Foundation.Data Γ w) : Invariant Γ w := by
  intro m Δ f i p x y v eq dc
  have s := a.map i
  have e : EqualAt Δ (w.map f) p (fun _ : Fin 1 => y) (fun _ => x) (T+1) :=
    ⟨fun _ => pad (s.symmetry v eq) (by decide), fun _ => pad eq (by decide)⟩
  have sm : depth dcFormula ≤ 140 := by decide +kernel
  exact pad (ap (e.transfer s v le_rfl sm) dc) (by unfold margin T; omega)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.First
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphFirstRename

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphFirstOn
section



/-! # Forced choice on every member of the checked ordinal -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing Source.Forcing.Realize
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two three)
open Force (K Pf get pad ap carry comp)
open GraphKit (depth depth_rename depth_and depth_ex)
open Hierarchy.FirstHead (renameAtomic fits room)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Hub.ClassCost
open private Line.Ground.renameEntry from Q5Bounds.Q5.Lower.Frontend.CodeForceMP

variable {n m r d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {C D p q u : Fin n} {a b : HF.Formula r} {σ : Fin r → Fin n}

open Q5Bounds.Choice (dcFormula)
open private Q5Bounds.Choice.total from Q5Bounds.Choice.Dependent
open Force (Site)
open Hierarchy.FirstHead (locate)
variable {Ω : List (HF.Formula 0)} {x y z : Fin n} {f : Fin 5 → Fin n}
private theorem universal {p x C D : Fin n}
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ R X, Pf Δ (tr (f p) (f C) (f D) (three R X (f x)) instanceF) (margin+330)) :
    Pf Γ (dcAt C D p x) (margin+330+4+4) := by
  unfold dcAt
  apply introEvery (by decide +kernel)
  intro m Δ g i X
  apply introEvery (by decide +kernel)
  intro a Λ h j R
  have z : Fin.cases R (h ∘ Fin.cases X (g ∘ fun _ : Fin 1 => x)) =
      three R (h X) (h (g x)) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => i.elim0)))
  rw [z]
  exact body (comp i j) R (h X)

theorem onMember (o : Force.Preorder (world Ω) site) (s : Invariant (world Ω) site)
    (e : Force.extend f (world Ω) Γ)
    (hp : Pf Γ (HF.Formula.mem p (f 2)) 0)
    (mem : Pf Γ (Atoms.EqLogic.memAt (site.map f) p x (f 0)) 0) :
    Pf Γ (dcAt (f 2) (f 3) p x) (margin+330+4+4) := by
  apply universal
  intro m Δ g i R X
  have a := carry i hp
  have b := Foundation.carryMem i mem
  exact solve (f:=g ∘ f) (p:=g p) (x:=g x) o s (comp e i) a b R X

theorem reindex {j : Nat} (φ : HF.Formula r) (f : Fin r → Fin j)
    (p C D : Fin n) (σ : Fin j → Fin n) :
    tr p C D σ (rename f φ) = tr p C D (σ ∘ f) φ := by
  unfold tr
  induction φ generalizing n j with
  | bot => rfl
  | eq | mem => rfl
  | imp φ ψ ih jh =>
    rw [rename,Atomic.translate,Atomic.translate,ih,jh]
    rfl
  | all φ ih =>
    rw [rename,Atomic.translate,Atomic.translate,ih]
    congr 2
    exact funext (Fin.cases rfl fun _ => rfl)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.First
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphFirstOn

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphFirstMember
section


/-! # Forced choice on every member of the checked ordinal -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing Source.Forcing.Realize
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two three)
open Force (K Pf get pad ap carry comp)
open GraphKit (depth depth_rename depth_and depth_ex)
open Hierarchy.FirstHead (renameAtomic fits room)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Hub.ClassCost
open private Line.Ground.renameEntry from Q5Bounds.Q5.Lower.Frontend.CodeForceMP

variable {n m r d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {C D p q u : Fin n} {a b : HF.Formula r} {σ : Fin r → Fin n}

open Q5Bounds.Choice (dcFormula)
open private Q5Bounds.Choice.total from Q5Bounds.Choice.Dependent
open Force (Site)
open Hierarchy.FirstHead (locate)
variable {Ω : List (HF.Formula 0)} {x y z : Fin n} {f : Fin 5 → Fin n}

private theorem liftPrevious {φ : HF.Formula 1} (sm : depth φ ≤ 120)
    (body : ∀ {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 5 → Fin n},
       Force.extend f (world Ω) Γ → ∀ q y, Pf Γ (.mem q (f 2)) 0 →
       Pf Γ (Atoms.EqLogic.memAt (site.map f) q y (f 0)) 0 →
       Pf Γ (tr q (f 2) (f 3) (fun _ => y) φ) (margin+338))
    (e : Force.extend f (world Ω) Γ) (p R X : Fin n) :
    Pf Γ (tr p (f 2) (f 3) (three R X (f 0))
      (.all (.imp (.mem 0 3) (rename (fun _ => 0) φ)))) cost := by
  refine pad (d:=margin+338+10+4) ?_ (by decide)
  apply introEvery (by simp only [depth,depth_rename]; omega)
  intro m Δ g i y
  apply introAt _ (by simp only [depth,depth_rename]; omega)
  intro a Λ h j q hq _ hy
  rw [reindex]
  have v := body (comp e (comp i j)) q (h y) hq hy
  exact v

theorem earlier (o : Force.Preorder (world Ω) site) (s : Invariant (world Ω) site) :
    Earlier (world Ω) 2 3 0 := by
  intro n Γ f e p R X _
  exact liftPrevious (φ:=dcFormula) (by decide +kernel)
    (fun i q y h hy => onMember (p:=q) (x:=y) o s i h hy) e p R X

theorem locateOfInvariant (a : FundedOrder) (paid : Grounded Ω)
    (o : Force.Preorder (world Ω) site) (s : Invariant (world Ω) site) :
    Stored.D tables (GraphKit.ambient locate positioned) ceiling :=
  locateOfEarlier a paid o (earlier o s)

/-- The same four atomic forcing laws used at the Foundation site now
give the entire localization deduction for unrestricted name quantifiers. -/
theorem locateOfData (a : FundedOrder) (paid : Grounded Ω)
    (o : Force.Preorder (world Ω) site) (s : Foundation.Data (world Ω) site) :
    Stored.D tables (GraphKit.ambient locate positioned) ceiling :=
  locateOfInvariant a paid o (invariant s)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.First
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphFirstMember

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphFirstExpansion
section




/-! # From the equality expansion at the actual site to localization

Two closed instances of ordinary induction are paid before opening the
tables. They yield reflexivity and transitivity on the active children of
the names. Equality substitution then applies to the unrestricted DC test.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing Source.Forcing.Realize
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two three)
open Force (K Pf get pad ap carry comp)
open GraphKit (depth depth_rename depth_and depth_ex)
open Hierarchy.FirstHead (renameAtomic fits room)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Hub.ClassCost
open private Line.Ground.renameEntry from Q5Bounds.Q5.Lower.Frontend.CodeForceMP

variable {n m r d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {C D p q u : Fin n} {a b : HF.Formula r} {σ : Fin r → Fin n}

open Foundation.AtomicInduction (Predicate reflexiveTest transitiveTest instanceFor
  progressFor moveIH reflexivity transitivity)
open Source.Forcing.Realize.Critical (context)
open Hierarchy.FirstHead (withCheck withLength locate)
open Atoms.EqLogic (Expansion)
open Line.Ground (inductionF)
open Foundation.Chain (box atomicProof twice)
open GraphKit (ambient)
open private Stored.grow from Hub.ForcingGraphEntrySet
open private renameId from Hub.CodeSetBlock
variable {Ω : List (HF.Formula 0)}

def schema (A : Predicate) :=
  box (box (Foundation.Chain.atomic A site))

def add (Ω : List (HF.Formula 0)) :=
  Foundation.close (inductionF (schema reflexiveTest)) ::
  Foundation.close (inductionF (schema transitiveTest)) :: Ω

theorem fitsSchema (A : Predicate) : depth (schema A) ≤ 2^251 :=
  twice (u:=Foundation.Chain.atomic A site) ((A.small _ _).trans (by decide))

theorem addPaid (a : Grounded Ω) : Grounded (add Ω) := by
  intro P h
  rcases List.mem_cons.mp h with rfl|h
  · exact (GroundRules.inductionAt (schema reflexiveTest) (by decide) (fitsSchema _)).enlarge (by decide) (by decide)
  rcases List.mem_cons.mp h with rfl|h
  · exact (GroundRules.inductionAt (schema transitiveTest) (by decide) (fitsSchema _)).enlarge (by decide) (by decide)
  exact a P h

private theorem growWorld : Force.extend id (world Ω) (world (add Ω)) := by
  intro P h
  rw [renameId]
  rcases List.mem_cons.mp h with rfl|h
  · exact .head _
  rcases List.mem_cons.mp h with rfl|h
  · exact .tail _ (.head _)
  apply List.mem_cons_of_mem
  apply List.mem_cons_of_mem
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
  apply List.mem_map_of_mem
  rcases List.mem_cons.mp hp with rfl|hp
  · exact .head _
  rcases List.mem_cons.mp hp with rfl|hp
  · exact .tail _ (.head _)
  apply List.mem_cons_of_mem
  apply List.mem_cons_of_mem
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
  apply List.mem_map_of_mem
  simp only [failureFrame,add,List.map_cons,List.cons_append,List.mem_cons] at hv ⊢
  tauto

private theorem liftFrame : Force.extend (Fin.succ ∘ Fin.succ) (failureFrame Ω) (world Ω) :=
  comp (f:=Fin.succ) (g:=Fin.succ) (Δ:=withLength (failureFrame Ω))
    (fun _ i => .tail _ (.tail _ (List.mem_map_of_mem i)))
    (fun _ i => .tail _ (.tail _ (List.mem_map_of_mem i)))

private theorem ground (A : Predicate) (inList : Foundation.close (inductionF (schema A)) ∈ Ω) :
    Pf (world Ω) (instanceFor A site) (2^243) := by
  apply atomicProof A (failureEq.map liftFrame)
  refine Foundation.reopen ?_ (by decide) ?_
  · rw [Line.Ground.depth_induction]
    exact (Nat.add_le_add_right (fitsSchema A) 5).trans (by decide)
  · let P := Foundation.close (inductionF (schema A))
    have h : Order.closed 3 P ∈ failureFrame Ω := .tail _ (.tail _ (.tail _ (.tail _
      (.tail _ (.tail _ (List.mem_append_left _ (List.mem_map_of_mem inList)))))))
    have u := liftFrame _ h
    rw [Order.closed,Line.rename_comp,show (Fin.succ ∘ Fin.succ : Fin 3 → Fin 5) ∘
      (Fin.elim0 : Fin 0 → Fin 3) = Fin.elim0 from funext fun i => i.elim0] at u
    exact u

private theorem atNew {A : Predicate} {f : Fin 5 → Fin n}
    (e : Force.extend f (world Ω) Γ) (h : Pf (world Ω) (instanceFor A site) (2^243)) :
    Pf Γ (instanceFor A (site.map f)) (2^243) := by
  have t := carry e h
  simp only [instanceFor,progressFor,rename,moveIH,A.move] at t ⊢
  exact t

theorem locateOfExpansion (a : FundedOrder) (paid : Grounded Ω)
    (o : Force.Preorder (world Ω) site) (s : Expansion (world Ω) site) :
    Stored.D tables (ambient locate positioned) ceiling := by
  have t : Force.Preorder (world (add Ω)) site := o.map growWorld
  have u : Expansion (world (add Ω)) site := s.map growWorld
  refine locateOfData a (addPaid paid) t ⟨Atoms.Equation.lawsAt t u,u,?_⟩
  intro m Δ f i
  exact ⟨reflexivity (t.map i) (u.map i) (atNew i (ground reflexiveTest (.head _))),
    transitivity (t.map i) (u.map i) (atNew i (ground transitiveTest (.tail _ (.head _))))⟩

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.First
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphFirstExpansion

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphFirstGraph
section




/-! # Paying for the unrestricted equality graph before the first check -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing Source.Forcing.Realize
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two three)
open Force (K Pf get pad ap carry comp)
open GraphKit (depth depth_rename depth_and depth_ex)
open Hierarchy.FirstHead (renameAtomic fits room)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Hub.ClassCost
open private Line.Ground.renameEntry from Q5Bounds.Q5.Lower.Frontend.CodeForceMP

variable {n m r d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {C D p q u : Fin n} {a b : HF.Formula r} {σ : Fin r → Fin n}

open Atoms.Equation (closeFive closeFour atV atU atS separation)
open GraphKit (ambient)
open Hierarchy.FirstHead (locate)
open private RawCollect.innerP RawCollect.middleP RawCollect.outerP
  RawCollect.innerEq RawCollect.middleEq RawCollect.outerEq
  from Hub.CodeUnionQuotient

open private renameId from Hub.CodeSetBlock
variable {Ω Ξ : List (HF.Formula 0)}

def graphList : List (HF.Formula 0) :=
  closeFive atV :: closeFive atU :: closeFour atS :: separation ::
    PureZFCore.sentence .union :: PureZFCore.sentence .pairing :: RawSeparate.laws

theorem graphPaid : Grounded graphList := by
  intro p h
  simp only [graphList,List.mem_cons] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|h
  · rw [RawCollect.innerEq]
    exact (RawCollect.atFive (P:=RawCollect.innerP)
      ((Atoms.Equation.cellDepth ..).trans (by decide))).enlarge (by decide) (by decide)
  · rw [RawCollect.middleEq]
    exact (RawCollect.atFive (P:=RawCollect.middleP)
      ((Atoms.Equation.rowDepth ..).trans (by decide))).enlarge (by decide) (by decide)
  · rw [RawCollect.outerEq]
    exact (RawCollect.atFour (P:=RawCollect.outerP)
      ((Atoms.Equation.blockDepth ..).trans (by decide))).enlarge (by decide) (by decide)
  · exact RawSeparate.ground.enlarge (by decide) (by decide)
  · exact RawUnion.ground.enlarge (by decide) (by decide)
  · exact Pairing.ground.enlarge (by decide) (by decide)
  · exact (RawSeparate.startLaws _ h).enlarge (by decide) (by decide)

theorem appendPaid (a : Grounded Ω) (b : Grounded Ξ) : Grounded (Ω ++ Ξ) := by
  intro p h
  exact (List.mem_append.mp h).elim (a p) (b p)

theorem worldOf (i : Ω ⊆ Ξ) : Force.extend id (world Ω) (world Ξ) := by
  intro P h
  rw [renameId]
  rcases List.mem_cons.mp h with rfl|h
  · exact .head _
  rcases List.mem_cons.mp h with rfl|h
  · exact .tail _ (.head _)
  apply List.mem_cons_of_mem
  apply List.mem_cons_of_mem
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
  apply List.mem_map_of_mem
  rcases List.mem_cons.mp hp with rfl|hp
  · exact .head _
  rcases List.mem_cons.mp hp with rfl|hp
  · exact .tail _ (.head _)
  apply List.mem_cons_of_mem
  apply List.mem_cons_of_mem
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
  apply List.mem_map_of_mem
  simp only [failureFrame,List.mem_cons,List.mem_append] at hv ⊢
  have j : v ∈ Ω.map (Order.closed 3) → v ∈ Ξ.map (Order.closed 3) := by
    intro a
    obtain ⟨u,b,rfl⟩ := List.mem_map.mp a
    exact List.mem_map_of_mem (i b)
  tauto

def graphLaws := graphList.map closedAtInput

theorem graphClosed : Atoms.Equation.Closed (world graphList) graphLaws := by
  intro p h
  obtain ⟨q,hq,eq⟩ := List.mem_map.mp h
  have a : Order.closed 3 q ∈ failureFrame graphList :=
    .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
      (List.mem_append_left _ (List.mem_map_of_mem hq)))))))
  have g := liftFrame _ a
  rw [Order.closed,Line.rename_comp,show (Fin.succ ∘ Fin.succ : Fin 3 → Fin 5) ∘
      (Fin.elim0 : Fin 0 → Fin 3) = Fin.elim0 from funext fun i => i.elim0] at g
  have j := congrArg (rename (fun _ => (0 : Fin 5))) eq
  simp only [closedAtInput,Line.rename_comp,show (fun _ : Fin 1 => (0 : Fin 5)) ∘
      (Fin.elim0 : Fin 0 → Fin 1) = Fin.elim0 from funext fun i => i.elim0] at j
  rwa [← j]

theorem graphSets : Atoms.Equation.Sets graphLaws := by
  constructor
  · constructor
    · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
  · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  · exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  · exact .tail _ (.tail _ (.tail _ (.head _)))

theorem graphExpansion : Atoms.EqLogic.Expansion (world graphList) site :=
  graphSets.expansionAt ⟨.head _, .tail _ (.head _), .tail _ (.tail _ (.head _))⟩ graphClosed site

theorem locateOfOrder (a : FundedOrder) (paid : Grounded Ω)
    (o : Force.Preorder (world Ω) site) : Stored.D tables (ambient locate positioned) ceiling := by
  have small : Ω ⊆ graphList ++ Ω := fun _ h => List.mem_append_right _ h
  have large : graphList ⊆ graphList ++ Ω := fun _ h => List.mem_append_left _ h
  exact locateOfExpansion a (appendPaid graphPaid paid) (o.map (worldOf small))
    (graphExpansion.map (worldOf large))

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.First
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphFirstGraph

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphFirstPreorder
section




/-! # The actual preorder at the first DC check

The two descriptions and regularity are supplied by the frame.
For chaining decoded history entries we pay only for intersection,
three inductions, pairing and the equality laws.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing Source.Forcing.Realize
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two three)
open Force (K Pf get pad ap carry comp)
open GraphKit (depth depth_rename depth_and depth_ex)
open Hierarchy.FirstHead (renameAtomic fits room)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Hub.ClassCost
open private Line.Ground.renameEntry from Q5Bounds.Q5.Lower.Frontend.CodeForceMP

variable {n m r d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {C D p q u : Fin n} {a b : HF.Formula r} {σ : Fin r → Fin n}

open _root_.Q5Bounds.Frontend.SetProof.Order Order.Compose Order.Compose.Joint.Ordinals
open GraphKit.Orders (carrierF edgeF regularF)
open private Order.Compose.Joint.Ordinals.chainAt from Hub.ForcingJointCut
open private Order.Compose.Joint.Ordinals.readEntry from Hub.ForcingJointSetup
open private Order.Compose.Joint.Simple.limit from Hub.ForcingGraphOrdinalGap


def ordList : List (HF.Formula 0) := intersection :: Change.law ::
  Foundation.close (Line.Ground.inductionF Order.Compose.Q) ::
  Foundation.close (Line.Ground.inductionF Order.Compose.C) ::
  PureZFCore.sentence .pairing :: RawSeparate.laws

theorem ordPaid : Grounded ordList := by
  intro p h
  simp only [ordList,List.mem_cons] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|h
  · exact RawMeet.ground.enlarge (by decide) (by decide)
  · exact (GroundRules.inductionAt Change.condition (by decide)
      (Change.conditionDepth.trans (by decide))).enlarge (by decide) (by decide)
  · exact (GroundRules.inductionAt Order.Compose.Q (by decide)
      (Qdepth.trans (by decide))).enlarge (by decide) (by decide)
  · exact (GroundRules.inductionAt Order.Compose.C (by decide)
      (Cdepth.trans (by decide))).enlarge (by decide) (by decide)
  · exact Pairing.ground.enlarge (by decide) (by decide)
  · exact (RawSeparate.startLaws _ h).enlarge (by decide) (by decide)

def ordLaws := ordList.map closedAtInput

private theorem base : Order.Compose.Inputs ordLaws := by
  constructor
  · constructor
    · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
  · exact .head _
  · exact .tail _ (.tail _ (.head _))
  · exact .tail _ (.tail _ (.tail _ (.head _)))

private theorem steps : Order.Steps ordLaws :=
  fromOrdinary (.tail _ (.head _)) (Order.Compose.derive base)

private theorem atWorld : Order.Inputs ordLaws (world ordList) 0 := by
  intro p h
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
  have a : Order.closed 3 q ∈ failureFrame ordList :=
    .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
      (List.mem_append_left _ (List.mem_map_of_mem hq)))))))
  have g := liftFrame _ a
  rw [Order.closed,Line.rename_comp,show (Fin.succ ∘ Fin.succ : Fin 3 → Fin 5) ∘
      (Fin.elim0 : Fin 0 → Fin 3) = Fin.elim0 from funext fun i => i.elim0] at g
  rw [closedAtInput,Line.rename_comp,show (fun _ : Fin 1 => (0 : Fin 5)) ∘
      (Fin.elim0 : Fin 0 → Fin 1) = Fin.elim0 from funext fun i => i.elim0]
  exact g

private theorem orderAt {v s C R : Fin n} (i : Order.Inputs ordLaws Γ v)
    (car : Pf Γ (Order.describes carrierF C s) 0)
    (desc : Pf Γ (Order.describes edgeF R s) 0)
    (reg : Pf Γ (regularF s) 48) (S : Fin n) : Force.OrderAt Γ ⟨C,R,S⟩ := by
  have pair : Order.pairLaw n ∈ Γ := by
    have j := i (closedAtInput (PureZFCore.sentence .pairing)) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    rw [closedAtInput,Line.rename_comp,show (fun _ : Fin 1 => v) ∘
      (Fin.elim0 : Fin 0 → Fin 1) = Fin.elim0 from funext fun i => i.elim0] at j
    exact j
  constructor
  · intro p
    let P := HF.Formula.mem p C
    have d := diagonalAt (p:=p) (extra P car) (get List.mem_cons_self)
    exact (writeAt (extra P desc) (.tail _ pair) d d).impI.enlarge
      (of_decide_eq_true rfl) (by decide)
  · intro p q u
    let Ξ := entry R q p :: entry R u q :: .mem u C :: .mem q C :: .mem p C :: Γ
    have keep : ∀ X ∈ Γ, X ∈ Ξ := fun _ k => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ k))))
    have w : Order.Inputs ordLaws Ξ v := fun _ t => keep _ (i _ t)
    have h := steps.rules base.equality
    have y := desc.weaken keep
    have d := car.weaken keep
    have uq := Order.Compose.Joint.Ordinals.readEntry (d:=u) (c:=q) h w y (get (.tail _ List.mem_cons_self))
    have qp := Order.Compose.Joint.Ordinals.readEntry (d:=q) (c:=p) h w y (get List.mem_cons_self)
    have qq := diagonalAt (p:=q) d (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    have pp := diagonalAt (p:=p) d (get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
    have reg := reg.weaken keep
    have up := Order.Compose.Joint.Ordinals.chainAt steps w (pad reg (by decide)) uq qq qp
    have z := writeAt y (keep _ pair) up (pad pp (by decide))
    apply z.impI.impI.impI.impI.impI.enlarge _ (by decide)
    have e (x y : Fin n) : depth (entry R x y) = 24 := rfl
    simp only [price,K,depth,e]
    decide

private theorem later {f : Fin 5 → Fin n} (e : Force.extend f (world ordList) Γ) :
    Force.OrderAt Γ (site.map f) := by
  have a : Order.Inputs ordLaws Γ (f 0) := by
    intro p hp
    have z := e _ (atWorld p hp)
    rw [Line.rename_comp] at z
    exact z
  have j := Force.comp (liftFrame (Ω:=ordList)) e
  have g := j Hierarchy.FirstHead.carrier (.head _)
  have h := j Hierarchy.FirstHead.relation (.tail _ (.head _))
  have z := j (allAt 2) (.tail _ (.tail _ (.head _)))
  rw [Hierarchy.FirstHead.carrier,Line.rename_comp,SetArithmetic.two_map] at g
  rw [Hierarchy.FirstHead.relation,Line.rename_comp,SetArithmetic.two_map] at h
  rw [allAt,Line.rename_comp] at z
  have k := Order.Compose.Joint.Simple.limit (x:=f 4) (Γ:=Γ) (get z)
  rw [GraphKit.Orders.limitStage,Line.rename_and] at k
  exact orderAt (C:=f 2) (R:=f 3) (s:=f 4) a (get g) (get h) k.left.pf (f 0)

theorem preorder : Force.Preorder (world ordList) site :=
  ⟨later (f:=id) (Atoms.EqLogic.keep (fun _ h => h)), fun i => later i⟩

theorem locate (a : FundedOrder) :
    Stored.D tables (GraphKit.ambient Hierarchy.FirstHead.locate positioned) ceiling :=
  locateOfOrder a ordPaid preorder

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.First
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphFirstPreorder

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexFinish
section



/-! # Assemble the initial ranks from the order and first-stage facts -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC
open Q5Bounds.Q5.Lower
open GraphKit (ambient)
open Hierarchy.FirstHead (bad)
open Stored (D)
open private Stored.grow from Hub.ForcingGraphEntrySet

/-- The order height reserves the cost of localizing failure at the
first stage. The preorder and the equality instances are supplied there. -/
structure Pending : Prop where
  orders : FundedOrder
  noContainer : D tables (ambient ((bad 2).imp .bot) positioned) ceiling

theorem Pending.needs (r : Pending) : Needs :=
  ⟨axisPaid,existence,rankUnique.unique,allStagesBelow,Stored.grow firstLevel,aboveInitial r.orders.small,
    Stored.grow r.orders.small,strictGrowth,
    fixedOfLevel firstLevel,challenges (First.locate r.orders) r.noContainer⟩

theorem Pending.ranks (r : Pending) : Ranks := ranksOf r.needs

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexFinish
