import Hub.CodeSiteMeasureSupportRank
import Hub.CodeSiteMeasureGraphTwice
import Hub.CodeSiteMeasureSupportConclude
import Hub.CodeSiteRankCollectionLogic
import Hub.CodeSiteNumericBinderRows
import Hub.ForcingSignedForward
import Hub.CodeSitePositiveNumeric
import Hub.CodeSiteNumericTailRead
import Hub.CodeRowFlagLow
import Hub.CodeSiteNumericLeastBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureFiber
section








/-! # Graph fibers at the seed

Separate the fiber at one condition and keep its original name. The
map test puts the graph, the index, and the fiber in the fifth power.
Their three images transfer the one direction of the equation needed
at the seed and contradict the denial of any suitable fiber.
-/
set_option pp.maxSteps 1300
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open Measure.Pinned (targetSite)
open Force (Pf T Site tr named edge pad carry comp carryValid carryEdge carryTr)
open Atoms.EqLogic (memAt eqAt carryEq carryActive)
open private Listing.basis from Hub.CodeSiteBuildRows

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {ps : List (HF.Formula 5)} {α : Fin 19 → Fin n}
  {S W M L H p q r s a g x y b u j J : Fin n} {t : Fin 6 → Fin n} {ρ : Fin 7 → Fin n}
attribute [local irreducible] Force.tr memAt eqAt
open Measure.Seed (fiberEquation fiberReceipt traceIndex hit fiber)
open Superhuge (subset mapOn notF)
open GraphKit (depth)
open private Force.trRename from Hub.CodeSiteTagRank

open Measure (Pr ap move take specialize)
open Measure.Seed.Support (Env)
open Q5Bounds.Frontend.SetProof.Order (closed)
variable {i l D z i' g' b' : Fin n}
namespace Fiber

open Measure.Seed.Support.Pick (args argsMap)
open Force (Bundle)
open private closedAt from Hub.ForcingMeasureSimplify
open private Listing.atomicAt from Hub.CodeSiteBuildRows
variable {w : Site n}

def four (b a g i : Fin n) : Fin 4 → Fin n := Fin.cases b (three a g i)

theorem fourMap (f : Fin n → Fin m) (b a g i : Fin n) :
    f ∘ four b a g i = four (f b) (f a) (f g) (f i) :=
  funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))))

theorem equationAt {k : Nat} (w : Site n) (p : Fin n) (σ : Fin k → Fin n) (b a g i : Fin k) :
    tr w p σ (fiberEquation b a g i) =
      tr w p (four (σ b) (σ a) (σ g) (σ i)) (fiberEquation 0 1 2 3) := by
  change tr w p σ (rename (four b a g i) (fiberEquation 0 1 2 3)) = _
  rw [Force.trRename,fourMap]

theorem selected (v : Pf Γ (Force.valid w q) 512)
    (frozen : Pf Γ (Select.frozen w b (args a g i a) test) 0) :
    Pf Γ (tr w q (four b a g i) (fiberEquation 0 1 2 3)) T := by
  have h := Select.frozenAt (small.trans (by decide)) frozen (Force.sameContext Γ) v
  rw [show fiberEquation (0 : Fin 4) 1 2 3 =
    rename (Fin.cases 0 (args 1 2 3 1)) (.all (Select.iffAt test)) from rfl,
    Force.trRename,show four b a g i ∘ Fin.cases 0 (args 1 2 3 1) =
      Fin.cases b (args a g i a) from funext
        (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))))]
  exact pad h (by decide)

private def source : List (HF.Formula 6) :=
  [closed 6 Order.eqRefl,closed 6 Order.eqSymm,closed 6 Order.eqTrans,closed 6 Order.eqMem,
   fiberEquation 0 1 2 3,subset 1 4,mapOn 2 1 5]

private theorem srcSmall : ∀ q ∈ source, depth q ≤ 2^220 := by
  simp only [source,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  decide +kernel

private theorem srcRule : Pr source (rule 0 2 3) 780 := by
  have E : Env source :=
    ⟨List.get_mem source (0 : Fin 7),List.get_mem source (1 : Fin 7),
     List.get_mem source (2 : Fin 7),List.get_mem source (3 : Fin 7)⟩
  exact makeRule (a:=1) (l:=5) E (take (List.get_mem source (6 : Fin 7)))
    (take (List.get_mem source (4 : Fin 7)))

private theorem srcSub : Pr source (subset 0 4) 120 :=
  subDomain (a:=1) (g:=2) (i:=3) (take (List.get_mem source (4 : Fin 7)))
    (take (List.get_mem source (5 : Fin 7)))

theorem input (c : TraceFrame ps Γ α W M L H t ρ j S u)
    (vq : Pf Γ (Force.valid (targetSite α) q) 512)
    (nb : Pf Γ (named (targetSite α) b) 512)
    (na : Pf Γ (named (targetSite α) a) 512)
    (ng : Pf Γ (named (targetSite α) g) 512) (ni : Pf Γ (named (targetSite α) i) 512)
    (eq : Pf Γ (tr (targetSite α) q (four b a g i) (fiberEquation 0 1 2 3)) T)
    (sub : Pf Γ (tr (targetSite α) q (two a (ρ 4)) (subset 0 1)) (2*T+2000))
    (fn : Pf Γ (tr (targetSite α) q (three g a (ρ 2)) (mapOn 0 1 2)) (2*T+2000)) :
    Pf Γ (tr (targetSite α) q (two b (ρ 4)) (subset 0 1)) (3*T) ∧
    Pf Γ (tr (targetSite α) q (three b g i) (rule 0 1 2)) (4*T) := by
  have A := Listing.basis c.frame.head.origin
  have v := pad vq (show 512 ≤ T by decide)
  let σ : Fin 6 → Fin n := Fin.cases b (Fin.cases a (Fin.cases g (three i (ρ 4) (ρ 2))))
  have env : Bundle.Ready Γ (targetSite α) q σ source (2*T+2000) := by
    refine ⟨⟨fun p hp => ?_⟩,v,?_⟩
    · simp only [source,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact pad (closedAt (ForcedUnique.refl A v)) (by decide)
      · exact pad (closedAt (ForcedUnique.symm A q)) (by decide)
      · exact pad (closedAt (ForcedUnique.trans A q)) (by decide)
      · exact pad (closedAt (ForcedUnique.mem A q)) (by decide)
      · rw [equationAt]
        exact pad eq (by decide)
      · rw [show subset (1 : Fin 6) 4 = rename (two 1 4) (subset 0 1) from rfl,
          Force.trRename,SetArithmetic.two_map]
        exact sub
      · rw [show mapOn (2 : Fin 6) 1 5 = rename (three 2 1 5) (mapOn 0 1 2) from rfl,
          Force.trRename,SetArithmetic.three_map]
        exact fn
    · exact Fin.cases (pad nb (by decide)) (Fin.cases (pad na (by decide))
        (Fin.cases (pad ng (by decide)) (Fin.cases (pad ni (by decide))
          (Fin.cases (c.frame.ready.names 4) (fun _ => c.frame.ready.names 2)))))
  have bd := env.force srcSub le_rfl srcSmall A.order (by decide)
  have law := env.force srcRule le_rfl srcSmall A.order (by decide)
  rw [show subset (0 : Fin 6) 4 = rename (two 0 4) (subset 0 1) from rfl,
    Force.trRename,SetArithmetic.two_map] at bd
  rw [show rule (0 : Fin 6) 2 3 = rename (three 0 2 3) (rule 0 1 2) from rfl,
    Force.trRename,SetArithmetic.three_map] at law
  exact ⟨pad bd (by decide),pad law (by decide)⟩

theorem indexFifth (c : TraceFrame ps Γ α W M L H t ρ j S u)
    (vq : Pf Γ (Force.valid (targetSite α) q) 512)
    (qp : Pf Γ (edge (targetSite α) q (α 13)) 512)
    (ni : Pf Γ (named (targetSite α) i) 512)
    (il : Pf Γ (memAt (targetSite α) q i (ρ 2)) (2*T+2000)) :
    Pf Γ (memAt (targetSite α) q i (t 5)) (56*T) := by
  have r := Force.allE (u:=HF.Formula.imp (.mem 0 1) (.mem 0 (2 : Fin 3)))
    (by decide) c.frame.head.firstSubsetLast ni
  let σ : Fin 3 → Fin n := Fin.cases i (two (t 0) (t 5))
  rw [← c.frame.slot] at il
  have z : Pf Γ (tr (targetSite α) q σ (.mem 0 1)) (4*T) := by
    rw [Listing.atomicAt]
    exact pad il (by decide)
  have o := Force.mp (a:=.mem 0 1) (b:=.mem 0 2) (by decide) r
    (pad vq (by decide)) (pad qp (by decide)) z
  rw [Listing.atomicAt] at o
  exact pad o (by decide)

open Collection.Cross (Run ReadyRooms Down downImp upEntry downMem)

theorem downRule : Down (rule (0 : Fin 3) 1 2) (40*T) := by
  intro n Γ α D S p c σ s pt ns yes
  exact pad (Collection.Cross.downAll (downImp (upEntry (r:=4) 2 0 3)
    (downMem 0 1) (by decide)) (by decide) s pt ns yes) (by decide)

-- Three image slots follow b,i,g,a,J,s.
private def facts : List (HF.Formula 9) :=
  [closed 9 Order.eqRefl,closed 9 Order.eqSymm,closed 9 Order.eqTrans,closed 9 Order.eqMem,
   functional 4,entry 4 0 6,entry 4 2 7,entry 4 1 8,rule 6 7 8,fiberEquation 0 3 2 1]

private theorem smallFacts : ∀ p ∈ facts, depth p ≤ 2^220 := by
  simp only [facts,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  decide +kernel

private theorem pure : Pr facts (fiberReceipt 4 5 3 2 1 0) 700 := by
  have E : Env facts :=
    ⟨List.get_mem facts (0 : Fin 10),List.get_mem facts (1 : Fin 10),
     List.get_mem facts (2 : Fin 10),List.get_mem facts (3 : Fin 10)⟩
  exact receipt (b':=6) (g':=7) (i':=8) E (take (List.get_mem facts (4 : Fin 10)))
    (take (List.get_mem facts (5 : Fin 10))) (take (List.get_mem facts (6 : Fin 10)))
    (take (List.get_mem facts (7 : Fin 10))) (take (List.get_mem facts (8 : Fin 10)))
    (take (List.get_mem facts (9 : Fin 10)))

def slots (ρ : Fin 7 → Fin n) (a g i : Fin n) : Fin 10 → Fin n :=
  Fin.cases i (Fin.cases g (Fin.cases a ρ))

theorem slotsMap (f : Fin n → Fin m) (ρ : Fin 7 → Fin n) (a g i : Fin n) :
    f ∘ slots ρ a g i = slots (f ∘ ρ) (f a) (f g) (f i) :=
  funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))

private theorem slotRule (w : Site n) (q : Fin n) (ρ : Fin 7 → Fin n)
    (a g i b b' g' i' : Fin n) :
    tr w q (Fin.cases b (slots ρ a g i)) output =
    tr w q (Fin.cases b (Fin.cases i (Fin.cases g (Fin.cases a (Fin.cases (ρ 5)
      (Fin.cases (ρ 6) (three b' g' i'))))))) (fiberReceipt 4 5 3 2 1 0) := by
  let k : Fin 6 → Fin 11 := Fin.cases 0 (Fin.cases 1 (Fin.cases 2 (three 3 9 10)))
  let l : Fin 6 → Fin 9 := Fin.cases 0 (Fin.cases 1 (Fin.cases 2 (three 3 4 5)))
  rw [show output = rename k (fiberReceipt 4 5 3 2 1 0) from rfl,
    show fiberReceipt (4 : Fin 9) 5 3 2 1 0 = rename l (fiberReceipt 4 5 3 2 1 0) from rfl,
    Force.trRename,Force.trRename]
  congr 1
  funext j
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
    (Fin.cases rfl fun _ => rfl)))) j

theorem read (c : TraceFrame ps Γ α W M L H t ρ j S u)
    (vs : Pf Γ (Force.valid (targetSite α) s) 512)
    (pin : Pf Γ (edge (targetSite α) s (α 13)) (4*T))
    (nb : Pf Γ (named (targetSite α) b) 512) (na : Pf Γ (named (targetSite α) a) 512)
    (ng : Pf Γ (named (targetSite α) g) 512) (ni : Pf Γ (named (targetSite α) i) 512)
    (left : RowAt Γ α S (ρ 5) s b x b') (middle : RowAt Γ α S (ρ 5) s g y g')
    (right : RowAt Γ α S (ρ 5) s i z i')
    (eq : Pf Γ (tr (targetSite α) s (four b a g i) (fiberEquation 0 1 2 3)) (4*T))
    (law : Pf Γ (tr (targetSite α) s (three b' g' i') (rule 0 1 2)) (270*T)) :
    Pf Γ (tr (targetSite α) s (Fin.cases b (slots ρ a g i)) output) (316*T) := by
  have A := Listing.basis c.frame.head.origin
  have v := pad vs (show 512 ≤ T by decide)
  have E := ForcedUnique.equalities (h:=315*T) A c.frame.head.un.closure v (by decide)
  let σ : Fin 9 → Fin n := Fin.cases b (Fin.cases i (Fin.cases g (Fin.cases a
    (Fin.cases (ρ 5) (Fin.cases (ρ 6) (three b' g' i'))))))
  have env : Bundle.Ready Γ (targetSite α) s σ facts (315*T) := by
    refine ⟨⟨fun p hp => ?_⟩,v,?_⟩
    · simp only [facts,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact closedAt E.refl
      · exact closedAt E.symm
      · exact closedAt E.trans
      · exact closedAt E.mem
      · rw [show functional (4 : Fin 9) = rename (fun _ => 4) (functional (0 : Fin 1))
          from rfl,Force.trRename]
        let P := edge (targetSite α) s (α 13)
        have h := Force.down (A.map (Force.addContext Γ P)).order (by decide +kernel)
          (Order.extra P c.frame.ready.live) (Order.extra P v) (Force.get List.mem_cons_self)
          (Order.extra P c.graph.fn)
        exact pad (h.inlineProof pin) (by decide +kernel)
      · rw [show entry (4 : Fin 9) 0 6 = rename (three 4 0 6) (entry 0 1 2) from rfl,
          Force.trRename,SetArithmetic.three_map]
        exact pad left.row (by decide)
      · rw [show entry (4 : Fin 9) 2 7 = rename (three 4 2 7) (entry 0 1 2) from rfl,
          Force.trRename,SetArithmetic.three_map]
        exact pad middle.row (by decide)
      · rw [show entry (4 : Fin 9) 1 8 = rename (three 4 1 8) (entry 0 1 2) from rfl,
          Force.trRename,SetArithmetic.three_map]
        exact pad right.row (by decide)
      · rw [show rule (6 : Fin 9) 7 8 = rename (three 6 7 8) (rule 0 1 2) from rfl,
          Force.trRename,SetArithmetic.three_map]
        exact pad law (by decide)
      · rw [equationAt]
        exact pad eq (by decide)
    · exact Fin.cases (pad nb (by decide)) (Fin.cases (pad ni (by decide))
        (Fin.cases (pad ng (by decide)) (Fin.cases (pad na (by decide))
          (Fin.cases (c.frame.ready.names 5) (Fin.cases (c.frame.ready.names 6)
            (Fin.cases left.image (Fin.cases middle.image fun _ => right.image)))))))
  rw [slotRule _ _ _ _ _ _ _ b' g' i']
  exact pad (env.force pure le_rfl smallFacts A.order (by decide)) (by decide)

open private Measure.Seed.Support.Pick.argsLive
  from Hub.ForcingMeasureMonotone
open private Union.botAt from Hub.CodeSiteRankPowerEntry

private theorem below (c : TraceFrame ps Γ α W M L H t ρ j S u)
    (run : Run) (rooms : ReadyRooms (Funded.inputs ps)) (paid : Collection.Payment (Funded.inputs ps))
    (vq : Pf Γ (Force.valid (targetSite α) q) 512)
    (qp : Pf Γ (edge (targetSite α) q (α 13)) 512)
    (na : Pf Γ (named (targetSite α) a) 512)
    (ng : Pf Γ (named (targetSite α) g) 512) (ni : Pf Γ (named (targetSite α) i) 512)
    (nb : Pf Γ (named (targetSite α) b) 512)
    (frozen : Pf Γ (Select.frozen (targetSite α) b (args a g i a) test) 0)
    (sub : Pf Γ (tr (targetSite α) q (two a (ρ 4)) (subset 0 1)) (2*T+2000))
    (fn : Pf Γ (tr (targetSite α) q (three g a (ρ 2)) (mapOn 0 1 2)) (2*T+2000))
    (il : Pf Γ (memAt (targetSite α) q i (ρ 2)) (2*T+2000))
    (no : Pf Γ (tr (targetSite α) q (slots ρ a g i) refusal) (2*T+2000)) :
    Pf Γ .bot (318*T) := by
  have eq := selected vq frozen
  obtain ⟨bd,law⟩ := input c vq nb na ng ni eq sub fn
  have mb := c.frame.subsetFifth vq qp nb bd
  have mg := c.frame.mapFifth vq qp na ng (pad sub (by decide)) (pad fn (by decide))
  have mi := indexFifth c vq qp ni il
  refine pad (c.withThree (d:=317*T) vq qp nb ng ni (pad mb (by decide))
    (pad mg (by decide)) mi ?_) (by decide)
  intro m Δ f e s x y z b' g' i' vs sq left middle right
  let h := c.map e
  have A := Listing.basis h.frame.head.origin
  have v := pad vs (show 512 ≤ T by decide)
  have w := pad (carryValid e vq) (show 512 ≤ T by decide)
  have pin := Foundation.chain A h.frame.ready.live w v sq (carryEdge e qp)
  have law' := carryTr e law
  rw [SetArithmetic.three_map] at law'
  have moved := Force.down A.order (by decide +kernel) w v sq law'
  have sent := h.sendThree run rooms paid vs (pad pin (by decide)) (carry e nb) (carry e ng)
    (carry e ni) left middle right (by decide +kernel) downRule (by decide)
    (pad moved (by decide +kernel))
  have eq' := carryTr e eq
  rw [fourMap] at eq'
  have test' := Force.down A.order (by decide +kernel) w v sq eq'
  have yes := read h vs (pad pin (by decide)) (carry e nb) (carry e na) (carry e ng) (carry e ni)
    left middle right (pad test' (by decide +kernel)) sent
  have n := carryTr e no
  rw [slotsMap] at n
  have badAt := Force.allE (u:=notF output) (by decide +kernel) n (carry e nb)
  have fail := Force.mp (a:=output) (b:=.bot) (e:=316*T) (by decide +kernel)
    badAt (pad vs (by decide)) (pad sq (by decide)) yes
  rw [Union.botAt] at fail
  exact pad fail (by decide)

private theorem atArgs (c : TraceFrame ps Γ α W M L H t ρ j S u)
    (fee : test ∈ ps) (run : Run) (rooms : ReadyRooms (Funded.inputs ps))
    (paid : Collection.Payment (Funded.inputs ps))
    (na : Pf Γ (named (targetSite α) a) 512)
    (ng : Pf Γ (named (targetSite α) g) 512) (ni : Pf Γ (named (targetSite α) i) 512) :
    Pf Γ (tr (targetSite α) (α 13) (slots ρ a g i) claim) (320*T) := by
  have laws : Force.Laws Γ (targetSite α) := (Listing.basis c.frame.head.origin).order
  have live : ∀ k, Pf Γ (named (targetSite α) (slots ρ a g i k)) T :=
    Fin.cases (pad ni (by decide)) (Fin.cases (pad ng (by decide))
      (Fin.cases (pad na (by decide)) c.frame.ready.names))
  refine fromDenialAt laws c.frame.ready.live live ?_
  refine pad (Decide.belowI (a:=bad) (b:=.bot) (d:=318*T+100) (by decide +kernel) ?_) (by decide)
  intro m Δ f e q vq qp badAt
  rw [Union.botAt]
  have names : ∀ k, Pf Δ (named ((targetSite α).map f) ((f ∘ slots ρ a g i) k)) T :=
    fun k => carry e (live k)
  obtain ⟨sub,fn,il,no⟩ := parts (laws.map e) (pad vq (by decide)) names badAt
  let h := c.map e
  refine pad (h.withFrozen (d:=318*T) fee small (args (f a) (f g) (f i) (f a))
    (Measure.Seed.Support.Pick.argsLive (carry e na) (carry e ng) (carry e ni) (carry e na)) ?_)
    (by decide)
  intro l Ξ k j' b nb frozen
  let ej := comp e j'
  have sub' := carryTr j' sub
  have fn' := carryTr j' fn
  rw [SetArithmetic.two_map] at sub'
  rw [SetArithmetic.three_map] at fn'
  rw [argsMap] at frozen
  rw [slotsMap] at no
  have no' := carryTr j' no
  rw [slotsMap] at no'
  exact below (c.map ej) run rooms paid (carryValid j' vq) (carryEdge j' qp)
    (carry ej na) (carry ej ng) (carry ej ni) nb frozen sub' fn' (Foundation.carryMem j' il) no'

theorem required (fee : test ∈ ps) (run : Run) (rooms : ReadyRooms (Funded.inputs ps))
    (paid : Collection.Payment (Funded.inputs ps)) : Required ps (fiber 4 5 6 2) := by
  intro n Γ α W M L H t ρ j S u c
  change Pf Γ (tr _ _ ρ (.all (.all (.all claim)))) _
  refine pad (Decide.forallI (d:=320*T+12) (by decide +kernel) ?_) (by decide)
  intro m Δ f e a na
  refine Decide.forallI (d:=320*T+6) (by decide +kernel) ?_
  intro l Ξ k j' g ng
  refine Decide.forallI (d:=320*T) (by decide +kernel) ?_
  intro r Ψ w h i ni
  let all := comp e (comp j' h)
  rw [show w ∘ Fin.cases g (k ∘ Fin.cases a (f ∘ ρ)) =
    Fin.cases (w g) (Fin.cases (w (k a)) (w ∘ k ∘ f ∘ ρ)) from
    funext (Fin.cases rfl (Fin.cases rfl fun _ => rfl))]
  exact atArgs (a:=w (k a)) (g:=w g) (i:=i) (c.map all) fee run rooms paid
    (carry (comp j' h) na) (carry h ng) ni

end Fiber
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureFiber

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSliceBounds
section




/-! # Keeping all three arguments of a slice in the graph domain -/
set_option pp.maxSteps 1100
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open Superhuge (bijective subset both)
open GraphKit (depth depth_and depth_ex depth_rename)
open Measure.Pinned (targetSite validAt)
open Force (Pf T Site tr named carry pad comp Bundle)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {α : Fin 19 → Fin n} {f : Fin n → Fin m} {w : Site n}
  {p J j l u s x y i W M L H B k : Fin n}
  {ps : List (HF.Formula 5)} {t : Fin 6 → Fin n}

variable {S : Fin n} {ρ : Fin 7 → Fin n}

attribute [local irreducible] Force.tr

open private Force.trRename from Hub.CodeSiteTagRank
open private Listing.basis from Hub.CodeSiteBuildRows
open Measure (Pr take ap move specialize)
open Measure.Seed
open Superhuge (notF)
open Force (edge carryValid carryEdge carryTr)
open Collection.Cross (Run ReadyRooms Up Down)
variable {a b c a' b' c' q r : Fin n} {z : Slice}
namespace Slices

open Measure.Seed.Support.Pick (args argsMap)
open private Measure.Seed.parts from Hub.ForcingMeasureSeed
open private Listing.atomicAt from Hub.CodeSiteBuildRows
open Atoms.EqLogic (memAt)
attribute [local irreducible] memAt

theorem fromFrozen (vq : Pf Γ (Force.valid w q) 512)
    (h : Pf Γ (Select.frozen w c (args a b a a) (test z)) 0) :
    Pf Γ (tr w q (three c a b) (equation z 0 1 2)) 515 := by
  have v := Select.frozenAt ((small _ (funded z)).trans (by decide)) h
    (Force.sameContext Γ) vq
  rw [show equation z (0 : Fin 3) 1 2 =
    rename (Fin.cases 0 (args 1 2 1 1)) (.all (Select.iffAt (test z))) from
      by cases z <;> rfl,Force.trRename,
    show three c a b ∘ Fin.cases 0 (args 1 2 1 1) =
      Fin.cases c (args a b a a) from funext
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))))]
  exact v

private def bounds (z : Slice) : List (HF.Formula 4) :=
  [equation z 0 1 2, subset 1 3]

private theorem sub (z : Slice) : Pr (bounds z) (subset 0 3) 106 := by
  have law : Pr (bounds z) (equation z 0 1 2) 24 := take List.mem_cons_self
  have h : Pr (bounds z) (subset 1 3) 0 := take (.tail _ List.mem_cons_self)
  exact subTrans (Measure.Seed.parts law).1 h

theorem subsetDomain {D : Fin n} (laws : Force.Laws Γ w)
    (vq : Pf Γ (Force.valid w q) 512)
    (nc : Pf Γ (named w c) 512) (na : Pf Γ (named w a) 512)
    (nb : Pf Γ (named w b) 512) (nD : Pf Γ (named w D) T)
    (law : Pf Γ (tr w q (three c a b) (equation z 0 1 2)) 515)
    (h : Pf Γ (tr w q (two a D) (subset 0 1)) (2*T)) :
    Pf Γ (tr w q (two c D) (subset 0 1)) (3*T) := by
  let σ : Fin 4 → Fin n := Fin.cases c (three a b D)
  have env : Bundle.Ready Γ w q σ (bounds z) (2*T) := by
    refine ⟨⟨fun t m => ?_⟩,pad vq (by decide),Fin.cases (pad nc (by decide))
      (Fin.cases (pad na (by decide)) (Fin.cases (pad nb (by decide)) (fun _ => nD)))⟩
    simp only [bounds,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl
    · rw [show equation z (0 : Fin 4) 1 2 = rename (three 0 1 2) (equation z 0 1 2)
        from by cases z <;> rfl,Force.trRename,SetArithmetic.three_map]
      exact pad law (by decide)
    · rw [show subset (1 : Fin 4) 3 = rename (two 1 3) (subset 0 1)
        from rfl,Force.trRename,SetArithmetic.two_map]
      exact h
  have sm : ∀ r ∈ bounds z, depth r ≤ 2^220 := by
    simp only [bounds,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
    cases z <;> decide +kernel
  have result := env.force (sub z) le_rfl sm laws le_rfl
  rw [show subset (0 : Fin 4) 3 = rename (two 0 3) (subset 0 1)
    from rfl,Force.trRename,SetArithmetic.two_map] at result
  exact pad result (by decide)

theorem boundRight (h : Frame ps Γ α W M L H t ρ j)
    (vq : Pf Γ (Force.valid (targetSite α) q) 512)
    (qp : Pf Γ (edge (targetSite α) q (α 13)) 512)
    (nb : Pf Γ (named (targetSite α) b) 512)
    (ok : Pf Γ (tr (targetSite α) q (three (ρ 4) (ρ 2) b) (allowed z 0 1 2)) (2*T)) :
    Pf Γ (memAt (targetSite α) q b (t 5)) (56*T) := by
  cases z with
  | meet | complement =>
    change Pf Γ (tr _ q _ (rename (two 2 0) (subset 0 1))) _ at ok
    rw [Force.trRename,SetArithmetic.two_map] at ok
    exact pad (h.subsetFifth vq qp nb (pad ok (by decide))) (by decide)
  | cone =>
    change Pf Γ (tr _ q _ (.mem 2 1)) _ at ok
    rw [Listing.atomicAt] at ok
    refine pad (h.head.memberLast vq (pad qp (by decide)) (pad nb (by decide)) ?_) (by decide)
    rw [h.slot]
    exact ok

end Slices
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSliceBounds

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSliceRows
section


/-! # Forcing a slice receipt from two equations and three graph rows -/
set_option pp.maxSteps 1100
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open Superhuge (bijective subset both)
open GraphKit (depth depth_and depth_ex depth_rename)
open Measure.Pinned (targetSite validAt)
open Force (Pf T Site tr named carry pad comp Bundle)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {α : Fin 19 → Fin n} {f : Fin n → Fin m} {w : Site n}
  {p J j l u s x y i W M L H B k : Fin n}
  {ps : List (HF.Formula 5)} {t : Fin 6 → Fin n}

variable {S : Fin n} {ρ : Fin 7 → Fin n}

attribute [local irreducible] Force.tr

open private Force.trRename from Hub.CodeSiteTagRank
open private Listing.basis from Hub.CodeSiteBuildRows
open Measure (Pr take ap move specialize)
open Measure.Seed
open Superhuge (notF)
open Force (edge carryValid carryEdge carryTr)
open Collection.Cross (Run ReadyRooms Up Down)
variable {a b c a' b' c' q r : Fin n} {z : Slice}
namespace Slices

open private closedAt from Hub.ForcingMeasureSimplify

def slots (J s a b : Fin n) : Fin 4 → Fin n := Fin.cases J (three s a b)

theorem slotsMap (f : Fin n → Fin m) (J s a b : Fin n) :
    f ∘ slots J s a b = slots (f J) (f s) (f a) (f b) :=
  funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))))

theorem atRows {h : Nat} (laws : Force.Laws Γ w) (eq : ForcedUnique.Equalities Γ w p h)
    (vp : Pf Γ (Force.valid w p) T) (room : 2*T ≤ h)
    (nc : Pf Γ (named w c) T) (nJ : Pf Γ (named w J) T) (ns : Pf Γ (named w s) T)
    (na : Pf Γ (named w a) T) (nb : Pf Γ (named w b) T)
    (nc' : Pf Γ (named w c') T) (na' : Pf Γ (named w a') T) (nb' : Pf Γ (named w b') T)
    (fn : Pf Γ (tr w p (fun _ => J) (functional (0 : Fin 1))) h)
    (chosen : Pf Γ (tr w p (three J c c') (entry 0 1 2)) h)
    (left : Pf Γ (tr w p (three J a a') (entry 0 1 2)) h)
    (right : Pf Γ (tr w p (three J b b') (entry 0 1 2)) h)
    (law : Pf Γ (tr w p (three c a b) (equation z 0 1 2)) h)
    (image : Pf Γ (tr w p (three c' a' b') (equation z 0 1 2)) h) :
    Pf Γ (tr w p (Fin.cases c (slots J s a b)) (receipt z 1 2 3 4 0)) (h+3600) := by
  let σ : Fin 8 → Fin n :=
    Fin.cases c (Fin.cases J (Fin.cases s (Fin.cases a (Fin.cases b (three c' a' b')))))
  have env : Bundle.Ready Γ w p σ (tests z) h := by
    refine ⟨⟨fun q m => ?_⟩,vp,Fin.cases nc (Fin.cases nJ (Fin.cases ns (Fin.cases na
      (Fin.cases nb (Fin.cases nc' (Fin.cases na' (fun _ => nb')))))))⟩
    simp only [tests,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact closedAt eq.refl
    · exact closedAt eq.symm
    · exact closedAt eq.trans
    · exact closedAt eq.mem
    · rw [show functional (1 : Fin 8) = rename (fun _ => 1) (functional (0 : Fin 1))
        from rfl,Force.trRename]
      exact fn
    · rw [show entry (1 : Fin 8) 0 5 = rename (three 1 0 5) (entry 0 1 2)
        from rfl,Force.trRename,SetArithmetic.three_map]
      exact chosen
    · rw [show entry (1 : Fin 8) 3 6 = rename (three 1 3 6) (entry 0 1 2)
        from rfl,Force.trRename,SetArithmetic.three_map]
      exact left
    · rw [show entry (1 : Fin 8) 4 7 = rename (three 1 4 7) (entry 0 1 2)
        from rfl,Force.trRename,SetArithmetic.three_map]
      exact right
    · rw [show equation z (0 : Fin 8) 3 4 = rename (three 0 3 4) (equation z 0 1 2)
        from by cases z <;> rfl,Force.trRename,SetArithmetic.three_map]
      exact law
    · rw [show equation z (5 : Fin 8) 6 7 = rename (three 5 6 7) (equation z 0 1 2)
        from by cases z <;> rfl,Force.trRename,SetArithmetic.three_map]
      exact image
  have out := env.force (evaluate z) le_rfl (smallTests z) laws room
  rw [show receipt z (1 : Fin 8) 2 3 4 0 =
    rename (Fin.cases 0 (slots 1 2 3 4)) (receipt z 1 2 3 4 0) from
      by rw [mapReceipt]; rfl,Force.trRename,
    show σ ∘ Fin.cases 0 (slots 1 2 3 4) = Fin.cases c (slots J s a b) from
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))))] at out
  exact out

end Slices
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSliceRows

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSliceSend
section



/-! # Sending the equation at the three literal images -/
set_option pp.maxSteps 1100
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open Superhuge (bijective subset both)
open GraphKit (depth depth_and depth_ex depth_rename)
open Measure.Pinned (targetSite validAt)
open Force (Pf T Site tr named carry pad comp Bundle)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {α : Fin 19 → Fin n} {f : Fin n → Fin m} {w : Site n}
  {p J j l u s x y i W M L H B k : Fin n}
  {ps : List (HF.Formula 5)} {t : Fin 6 → Fin n}

variable {S : Fin n} {ρ : Fin 7 → Fin n}

attribute [local irreducible] Force.tr

open private Force.trRename from Hub.CodeSiteTagRank
open private Listing.basis from Hub.CodeSiteBuildRows
open Measure (Pr take ap move specialize)
open Measure.Seed
open Superhuge (notF)
open Force (edge carryValid carryEdge carryTr)
open Collection.Cross (Run ReadyRooms Up Down)
variable {a b c a' b' c' q r : Fin n} {z : Slice}
namespace Slices

open Collection.Cross (downAll downAnd downImp downMem upMem upAnd upNot downNot)

theorem equationDepth (z : Slice) : depth (equation z (0 : Fin 3) 1 2) ≤ 99 := by
  cases z <;> decide +kernel

private theorem downLiteral (z : Slice) : Down (literal z (0 : Fin 4) 3) (9*T) := by
  cases z with
  | meet => exact Down.raise (downMem 0 3) (by decide)
  | cone => exact Down.raise (downMem 3 0) (by decide)
  | complement => exact Down.raise (downNot (upMem 0 3) (by decide)) (by decide)

private theorem upLiteral (z : Slice) : Up (literal z (0 : Fin 4) 3) (9*T) := by
  cases z with
  | meet => exact Up.raise (upMem 0 3) (by decide)
  | cone => exact Up.raise (upMem 3 0) (by decide)
  | complement => exact Up.raise (upNot (downMem 0 3) (by decide)) (by decide)

theorem downEquation (z : Slice) : Down (equation z (0 : Fin 3) 1 2) (12*T) := by
  exact Down.raise (Collection.Cross.downAll (downAnd
    (downImp (upMem 0 1) (downAnd (downMem 0 2) (downLiteral z) (by cases z <;> decide))
      (by cases z <;> decide))
    (downImp (upAnd (upMem 0 2) (upLiteral z) (by cases z <;> decide)) (downMem 0 1)
      (by cases z <;> decide)) (by cases z <;> decide))
    (by cases z <;> decide)) (by decide)

theorem afterRefinement (h : TraceFrame ps Γ α W M L H t ρ j S u)
    (run : Run) (rooms : ReadyRooms (Funded.inputs ps)) (payment : Collection.Payment (Funded.inputs ps))
    (vq : Pf Γ (Force.valid (targetSite α) q) 512)
    (qp : Pf Γ (edge (targetSite α) q (α 13)) 512)
    (nc : Pf Γ (named (targetSite α) c) 512)
    (na : Pf Γ (named (targetSite α) a) 512)
    (nb : Pf Γ (named (targetSite α) b) 512)
    (law : Pf Γ (tr (targetSite α) q (three c a b) (equation z 0 1 2)) 515)
    (vr : Pf Γ (Force.valid (targetSite α) r) 512)
    (rq : Pf Γ (edge (targetSite α) r q) (T+5))
    (chosen : RowAt Γ α S (ρ 5) r c x c') (left : RowAt Γ α S (ρ 5) r a y a')
    (right : RowAt Γ α S (ρ 5) r b i b') :
    Pf Γ (tr (targetSite α) r (Fin.cases c (slots (ρ 5) (ρ 6) a b))
      (receipt z 1 2 3 4 0)) (314*T) := by
  have A := Listing.basis h.frame.head.origin
  have v := pad vq (show 512 ≤ T by decide)
  have w := pad vr (show 512 ≤ T by decide)
  have rp := Foundation.chain A h.frame.ready.live v w rq qp
  have f := Force.down A.order (by decide +kernel) h.frame.ready.live v
    (pad qp (by decide)) h.graph.fn
  have fn := Force.down A.order (by decide +kernel) v w rq f
  have atR := Force.down A.order ((equationDepth z).trans (by decide)) v w rq law
  have hR : Pf Γ (tr (targetSite α) r (three c a b) (equation z 0 1 2)) (70*T) :=
    pad atR (by cases z <;> decide)
  have sent := h.sendThree run rooms payment vr (pad rp (by decide)) nc na nb chosen left right
    (equationDepth z) (downEquation z) (by decide) hR
  have eq := ForcedUnique.equalities (h:=313*T) A h.frame.head.un.closure w (by decide)
  have out := atRows (z:=z) (c:=c) (J:=ρ 5) (s:=ρ 6) (a:=a) (b:=b)
    A.order eq w (by decide)
    (pad nc (by decide)) (h.frame.ready.names 5) (h.frame.ready.names 6)
    (pad na (by decide)) (pad nb (by decide)) chosen.image left.image right.image
    (pad fn (by decide +kernel)) (pad chosen.row (by decide)) (pad left.row (by decide))
    (pad right.row (by decide)) (pad hR (by decide)) (pad sent (by decide))
  exact pad out (by decide)

end Slices
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSliceSend

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSliceSelect
section



/-! # Opening the frozen slice below a denial of every receipt -/
set_option pp.maxSteps 1100
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open Superhuge (bijective subset both)
open GraphKit (depth depth_and depth_ex depth_rename)
open Measure.Pinned (targetSite validAt)
open Force (Pf T Site tr named carry pad comp Bundle)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {α : Fin 19 → Fin n} {f : Fin n → Fin m} {w : Site n}
  {p J j l u s x y i W M L H B k : Fin n}
  {ps : List (HF.Formula 5)} {t : Fin 6 → Fin n}

variable {S : Fin n} {ρ : Fin 7 → Fin n}

attribute [local irreducible] Force.tr

open private Force.trRename from Hub.CodeSiteTagRank
open private Listing.basis from Hub.CodeSiteBuildRows
open Measure (Pr take ap move specialize)
open Measure.Seed
open Superhuge (notF)
open Force (edge carryValid carryEdge carryTr)
open Collection.Cross (Run ReadyRooms Up Down)
variable {a b c a' b' c' q r : Fin n} {z : Slice}
namespace Slices

open Measure.Seed.Support.Pick (args argsMap)
open private Measure.Seed.Support.Pick.argsLive from Hub.ForcingMeasureMonotone

def denial (z : Slice) : HF.Formula 4 :=
  .all (.imp (receipt z 1 2 3 4 0) .bot)

private theorem receiptDepth (z : Slice) : depth (receipt z (1 : Fin 5) 2 3 4 0) ≤ 1000 := by
  cases z <;> decide +kernel

private theorem chosen (h : TraceFrame ps Γ α W M L H t ρ j S u)
    (run : Run) (rooms : ReadyRooms (Funded.inputs ps)) (payment : Collection.Payment (Funded.inputs ps))
    (vq : Pf Γ (Force.valid (targetSite α) q) 512)
    (qp : Pf Γ (edge (targetSite α) q (α 13)) 512)
    (na : Pf Γ (named (targetSite α) a) 512)
    (nb : Pf Γ (named (targetSite α) b) 512)
    (sub : Pf Γ (tr (targetSite α) q (two a (ρ 4)) (subset 0 1)) (2*T))
    (ok : Pf Γ (tr (targetSite α) q (three (ρ 4) (ρ 2) b) (allowed z 0 1 2)) (2*T))
    (no : Pf Γ (tr (targetSite α) q (slots (ρ 5) (ρ 6) a b) (denial z)) 512)
    (nc : Pf Γ (named (targetSite α) c) 512)
    (law : Pf Γ (tr (targetSite α) q (three c a b) (equation z 0 1 2)) 515) :
    Pf Γ .bot (315*T) := by
  have A := Listing.basis h.frame.head.origin
  have cd := subsetDomain A.order vq nc na nb (h.frame.ready.names 4) law sub
  have mc := h.frame.subsetFifth vq qp nc cd
  have ma := h.frame.subsetFifth vq qp na (pad sub (by decide))
  have mb := boundRight h.frame vq qp nb ok
  refine pad (h.withThree (d:=314*T+10) vq qp nc na nb (pad mc (by decide)) (pad ma (by decide))
    mb ?_) (by decide)
  intro m Δ f e r x y i c' a' b' vr rq chosen left right
  have law' := carryTr e law
  have no' := carryTr e no
  rw [SetArithmetic.three_map] at law'
  rw [slotsMap] at no'
  have yes := afterRefinement (h.map e) run rooms payment (carryValid e vq) (carryEdge e qp)
    (carry e nc) (carry e na) (carry e nb) law' vr rq chosen left right
  exact Decide.forbid (receiptDepth z) no' (carry e nc) vr rq yes

theorem select (h : TraceFrame ps Γ α W M L H t ρ j S u)
    (paid : ∀ t ∈ filters, t ∈ ps)
    (run : Run) (rooms : ReadyRooms (Funded.inputs ps)) (payment : Collection.Payment (Funded.inputs ps))
    (vq : Pf Γ (Force.valid (targetSite α) q) 512)
    (qp : Pf Γ (edge (targetSite α) q (α 13)) 512)
    (na : Pf Γ (named (targetSite α) a) 512)
    (nb : Pf Γ (named (targetSite α) b) 512)
    (sub : Pf Γ (tr (targetSite α) q (two a (ρ 4)) (subset 0 1)) (2*T))
    (ok : Pf Γ (tr (targetSite α) q (three (ρ 4) (ρ 2) b) (allowed z 0 1 2)) (2*T))
    (no : Pf Γ (tr (targetSite α) q (slots (ρ 5) (ρ 6) a b) (denial z)) 512) :
    Pf Γ .bot (316*T) := by
  refine pad (h.withFrozen (d:=315*T) (paid _ (funded z)) (small _ (funded z))
    (args a b a a) (Measure.Seed.Support.Pick.argsLive na nb na na) ?_) (by decide)
  intro m Δ f e c nc law
  have ad := carryTr e sub
  have yes := carryTr e ok
  have neg := carryTr e no
  rw [SetArithmetic.two_map] at ad
  rw [SetArithmetic.three_map] at yes
  rw [slotsMap] at neg
  rw [argsMap] at law
  exact chosen (h.map e) run rooms payment (carryValid e vq) (carryEdge e qp) (carry e na)
    (carry e nb) ad yes neg nc (fromFrozen (carryValid e vq) law)

end Slices
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSliceSelect

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSlice
section


/-! # The three slice tests on the chosen trace and seed -/
set_option pp.maxSteps 1100
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open Superhuge (bijective subset both)
open GraphKit (depth depth_and depth_ex depth_rename)
open Measure.Pinned (targetSite validAt)
open Force (Pf T Site tr named carry pad comp Bundle)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {α : Fin 19 → Fin n} {f : Fin n → Fin m} {w : Site n}
  {p J j l u s x y i W M L H B k : Fin n}
  {ps : List (HF.Formula 5)} {t : Fin 6 → Fin n}

variable {S : Fin n} {ρ : Fin 7 → Fin n}

attribute [local irreducible] Force.tr

open private Force.trRename from Hub.CodeSiteTagRank
open private Listing.basis from Hub.CodeSiteBuildRows
open Measure (Pr take ap move specialize)
open Measure.Seed
open Superhuge (notF)
open Force (edge carryValid carryEdge carryTr)
open Collection.Cross (Run ReadyRooms Up Down)
variable {a b c a' b' c' q r : Fin n} {z : Slice}
namespace Slices

open private Union.botAt from Hub.CodeSiteRankPowerEntry

private theorem under (h : TraceFrame ps Γ α W M L H t ρ j S u)
    (paid : ∀ t ∈ filters, t ∈ ps)
    (run : Run) (rooms : ReadyRooms (Funded.inputs ps)) (payment : Collection.Payment (Funded.inputs ps))
    (na : Pf Γ (named (targetSite α) a) 512)
    (nb : Pf Γ (named (targetSite α) b) 512)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (pin : Pf Γ (edge (targetSite α) p (α 13)) 512)
    (sub : Pf Γ (tr (targetSite α) p (two a (ρ 4)) (subset 0 1)) 512)
    (vq : Pf Γ (Force.valid (targetSite α) q) 512)
    (qp : Pf Γ (edge (targetSite α) q p) 512)
    (ok : Pf Γ (tr (targetSite α) q (three (ρ 4) (ρ 2) b) (allowed z 0 1 2)) 512)
    (vr : Pf Γ (Force.valid (targetSite α) r) 512)
    (rq : Pf Γ (edge (targetSite α) r q) 512)
    (no : Pf Γ (tr (targetSite α) r (slots (ρ 5) (ρ 6) a b) (denial z)) 512) :
    Pf Γ .bot (317*T) := by
  have A := Listing.basis h.frame.head.origin
  have rp := Collection.nextEdge A vq vr (pad vp (by decide)) rq qp
  have anchor := Foundation.chain A h.frame.ready.live (pad vp (by decide))
    (pad vr (by decide)) rp pin
  have ad := Force.down A.order (by decide) (pad vp (by decide)) (pad vr (by decide)) rp sub
  have arg := Force.down A.order (by cases z <;> decide) (pad vq (by decide))
    (pad vr (by decide)) (pad rq (by decide)) ok
  let P := edge (targetSite α) r (α 13)
  have e := Force.addContext Γ P
  have out := select (h.map e) paid run rooms payment (Order.extra P vr)
    (Force.get List.mem_cons_self) (Order.extra P na) (Order.extra P nb)
    (pad (Order.extra P ad) (by decide)) (pad (Order.extra P arg) (by cases z <;> decide))
    (Order.extra P no)
  exact (anchor.cut out).enlarge (of_decide_eq_true rfl) (by decide)

private def body (z : Slice) : HF.Formula 9 :=
  .imp (subset 1 6) (.imp (allowed z 6 4 0)
    (.imp (rename (slots 7 8 1 0) (denial z)) .bot))

private theorem bodyEq (z : Slice) :
    slice z (4 : Fin 7) 5 6 2 = .all (.all (body z)) := by
  rw [body,denial,rename,rename,mapReceipt]
  rfl

private theorem bodyDepth (z : Slice) : depth (.all (.all (body z))) ≤ 512 := by
  rw [← bodyEq]
  exact smallLaws 0 4 5 6 2 _ (by
    cases z with
    | meet => exact List.get_mem (Measure.Seed.laws (0 : Fin 7) 4 5 6 2) (5 : Fin 8)
    | complement => exact List.get_mem (Measure.Seed.laws (0 : Fin 7) 4 5 6 2) (6 : Fin 8)
    | cone => exact List.get_mem (Measure.Seed.laws (0 : Fin 7) 4 5 6 2) (7 : Fin 8))

private theorem atPair (h : TraceFrame ps Γ α W M L H t ρ j S u)
    (paid : ∀ t ∈ filters, t ∈ ps)
    (run : Run) (rooms : ReadyRooms (Funded.inputs ps)) (payment : Collection.Payment (Funded.inputs ps))
    (na : Pf Γ (named (targetSite α) a) 512)
    (nb : Pf Γ (named (targetSite α) b) 512) (z : Slice) :
    Pf Γ (tr (targetSite α) (α 13) (Fin.cases b (Fin.cases a ρ)) (body z)) (317*T+30) := by
  have sm := bodyDepth z
  simp only [body,depth] at sm
  unfold body
  refine Decide.belowI (d:=317*T+20) (by simp only [depth,Force.B]; omega) ?_
  intro m Δ f e p vp pin sub
  refine Decide.belowI (d:=317*T+10) (by simp only [depth,Force.B]; omega) ?_
  intro l Ξ g e' q vq qp ok
  refine Decide.belowI (d:=317*T) (by simp only [depth,Force.B]; omega) ?_
  intro k Ψ w e'' r vr rq no
  rw [Union.botAt]
  rw [show subset (1 : Fin 9) 6 = rename (two 1 6) (subset 0 1)
    from rfl,Force.trRename,SetArithmetic.two_map] at sub
  rw [show allowed z (6 : Fin 9) 4 0 = rename (three 6 4 0) (allowed z 0 1 2)
    from by cases z <;> rfl,Force.trRename,SetArithmetic.three_map] at ok
  rw [Force.trRename,slotsMap] at no
  let u := comp e' e''
  let all := comp e u
  have ad := carryTr u sub
  have arg := carryTr e'' ok
  rw [SetArithmetic.two_map] at ad
  rw [SetArithmetic.three_map] at arg
  exact under (z:=z) (a:=w (g (f a))) (b:=w (g (f b))) (h.map all) paid run rooms payment
    (carry all na) (carry all nb) (carryValid u vp) (carryEdge u pin) ad
    (carryValid e'' vq) (carryEdge e'' qp) arg vr rq no

theorem required (paid : ∀ t ∈ filters, t ∈ ps)
    (run : Run) (rooms : ReadyRooms (Funded.inputs ps)) (payment : Collection.Payment (Funded.inputs ps))
    (z : Slice) : Required ps (slice z 4 5 6 2) := by
  intro n Γ α W M L H t ρ j S u h
  rw [bodyEq]
  have sm := bodyDepth z
  refine pad (Decide.forallI (d:=317*T+36) (sm.trans (by decide)) ?_) (by decide)
  intro m Δ f e a na
  refine Decide.forallI (d:=317*T+30) (by rw [depth] at sm; unfold Force.B; omega) ?_
  intro l Ξ g e' b nb
  rw [show g ∘ Fin.cases a (f ∘ ρ) = Fin.cases (g a) (g ∘ f ∘ ρ) from
    funext (fun v => Fin.cases rfl (fun _ => rfl) v)]
  exact atPair (a:=g a) (b:=b) (h.map (comp e e')) paid run rooms payment (carry e' na) nb z

end Slices
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSlice

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericScanEntries
section


/-! # Moving entries between numerical tables -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_ex depth_and)
open Strong (Pf K pad carry ap get extra fit)
open Row.Rejection.Trail (Fits done)
open private Line.rename_ex Line.rename_number Line.rename_and
  from Hub.ClassCost
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {W A B C x a b : Fin n} {P Q : HF.Formula n}

/-- Only the occupied numerical addresses are relevant to a row. -/
structure Included (Γ : List (HF.Formula n)) (A B : Fin n) (d : Nat) : Prop where
  use : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ i, AddSeed.Pf Δ (number i) 0 →
    Pf Δ (.mem i (f A)) 0 → Pf Δ (.mem i (f B)) d

theorem Included.map (u : Included Γ A B d) (h : Force.extend g Γ Δ) :
    Included Δ (g A) (g B) d :=
  ⟨fun j => u.use (Force.comp h j)⟩

theorem Included.refl : Included Γ A A 0 := ⟨fun _ _ _ i => i⟩

theorem Included.trans (u : Included Γ A B d) (v : Included Γ B C e) :
    Included Γ A C (d+e) := by
  constructor
  intro m Δ f h i ni a
  have j := Force.addContext Δ (.mem i (f B))
  have b := v.use (Force.comp h j) i (DecoderArithmetic.Values.num j ni) (get List.mem_cons_self)
  exact b.inlineProof (u.use h i ni a)

theorem Included.liftEntry (u : Included Γ A B d) (hk : k ≤ 1)
    (src : Pf Γ (entryF k A x a b) e) : Pf Γ (entryF k B x a b) (e+d+3200) := by
  refine pad (withEntry (Q:=entryF k B x a b) (d:=d+200) hk src
    ((entrySize hk ..).trans (by decide)) ?_) (by omega)
  intro m Δ f j i h r w ni hit addr
  rw [entryMap]
  exact pad (entered hk addr (u.use j i ni hit)) (by omega)

/-- A positive change in a child formula. The parent slot is treated
separately, since accepting a table is not monotone. -/
inductive Change : {n : Nat} → Fin n → Fin n → HF.Formula n → HF.Formula n → Prop
  | same {n : Nat} {A B : Fin n} {P : HF.Formula n} : Change A B P P
  | entry {n k : Nat} {A B x a b : Fin n} (hk : k ≤ 1) : Change A B (entryF k A x a b) (entryF k B x a b)
  | both {n : Nat} {A B : Fin n} {P Q R S : HF.Formula n} : Change A B P Q → Change A B R S →
      Change A B (andF P R) (andF Q S)
  | imp {n : Nat} {A B : Fin n} {P Q R : HF.Formula n} : Change A B P Q → Change A B (.imp R P) (.imp R Q)
  | all {n : Nat} {A B : Fin n} {p q : HF.Formula (n+1)} : Change A.succ B.succ p q → Change A B (.all p) (.all q)
  | ex {n : Nat} {A B : Fin n} {p q : HF.Formula (n+1)} : Change A.succ B.succ p q → Change A B
      (VonNeumannArithmetic.ex p) (VonNeumannArithmetic.ex q)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericScanEntries

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericScanArith
section



/-! # Preserving arithmetic and quantified child rows on table inclusion

Only positive child entries move to the larger table. The witnesses, the
stack graphs, and the arithmetic tests on the outputs are unchanged. In
particular the order comparison uses its existing dummy-extended stack.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
variable {n : Nat} {A B x y a b s z o u i e : Fin n}

/-- The second child row has the same arithmetic requirement at the two
tables, even for the signed truth tests of equality and order. -/
theorem Change.second (k : Rest.Kind) :
    Change A B (k.second A y s b u o) (k.second B y s b u o) :=
  .ex (.both (.entry (by decide : 0 ≤ 1)) .same)

/-- Addition, multiplication and the two comparisons share the same
positive shape. The argument s is arbitrary, including the stack with
a leading zero used in the order test. -/
theorem Change.two (k : Rest.Kind) :
    Change A B (k.two A x y s b o) (k.two B x y s b o) :=
  .ex (.both (.entry (by decide : 0 ≤ 1)) (.second k))

theorem Change.child :
    Change A B (Rest.child A y a i e) (Rest.child B y a i e) :=
  .ex (.both .same (.entry (by decide : 1 ≤ 1)))

theorem Change.children (every : Bool) :
    Change A B (Rest.children every A y a u e) (Rest.children every B y a u e) := by
  cases every
  · exact .ex (.both .same (.both .same .child))
  · exact .all (.imp (.imp .child))

theorem Change.signs (every : Bool) :
    Change A B (Rest.signs every A y a b z o u) (Rest.signs every B y a b z o u) :=
  .both (.imp (.children every)) (.imp (.children (!every)))

/-- Keep both stack equations and the witness for the evaluated bound,
then lift the chosen signed branch with that same bound. -/
theorem Change.bindResult (every : Bool) :
    Change A B (Rest.bindResult every A x y a b z o)
      (Rest.bindResult every B x y a b z o) :=
  .ex (.ex (.ex (.both .same (.both .same
    (.both (.entry (by decide : 0 ≤ 1)) (.signs every))))))

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericScanArith

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericScanChange
section


/-! # Changing only the child side of an evaluation law -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_ex depth_and)
open Strong (Pf K pad carry ap get extra fit)
open Row.Rejection.Trail (Fits done)
open private Line.rename_ex Line.rename_number Line.rename_and
  from Hub.ClassCost
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {W A B C x a b : Fin n} {P Q : HF.Formula n}

/-- The cost is linear in depth. Independent branches share the same
height allowance. An existential keeps the very same witness. -/
theorem Change.move (h : Change A B P Q) :
    ∀ {Γ : List (HF.Formula n)} {d e}, Included Γ A B d →
    Pf Γ P e → depth P ≤ 4000 → depth Q ≤ 4000 →
    Pf Γ Q (e+d+3200 + depth P * 80) := by
  induction h with
  | same =>
    intro Γ d e u src sa sb
    exact pad src (by omega)
  | entry hk =>
    intro Γ d e u src sa sb
    exact pad (u.liftEntry hk src) (by omega)
  | both h k ih ik =>
    intro Γ d e u src sa sb
    have a := ih u (src.left (fit sa)) (by rw [depth_and] at sa; omega)
      (by rw [depth_and] at sb; omega)
    have b := ik u (src.right (fit sa)) (by rw [depth_and] at sa; omega)
      (by rw [depth_and] at sb; omega)
    exact pad (a.andI b (fit sb)) (by rw [depth_and]; omega)
  | @imp n A B P Q R h ih =>
    intro Γ d e u src sa sb
    have arg : Pf (R::Γ) R 0 := get List.mem_cons_self
    have b := ih (u.map (Force.addContext Γ R)) (ap (extra R src) arg)
      (by rw [depth] at sa; omega) (by rw [depth] at sb; omega)
    exact b.impI.enlarge (max_le le_rfl (fit sb)) (by rw [depth]; omega)
  | @all n A B p q h ih =>
    intro Γ d e u src sa sb
    have lift : Force.extend Fin.succ Γ (Γ.map (rename Fin.succ)) :=
      fun _ t => List.mem_map_of_mem t
    have t := src.fresh.enlarge (max_le le_rfl (fit sa)) le_rfl
    have b := ih (u.map lift) t (by rw [depth] at sa; omega) (by rw [depth] at sb; omega)
    exact b.allI.enlarge (max_le le_rfl (fit sb)) (by rw [depth]; omega)
  | @ex n A B p q h ih =>
    intro Γ d e u src sa sb
    have b := ih (u.map (Strong.bind Γ p)) (e:=0) (get List.mem_cons_self)
      (by rw [depth_ex] at sa; omega) (by rw [depth_ex] at sb; omega)
    exact pad (src.exE (q:=VonNeumannArithmetic.ex q) (b.exFresh (fit sb)) (Strong.room sa) (Strong.room sb))
      (by simp only [depth_ex]; omega)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericScanChange

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericScanUnion
section



/-! # A table containing exactly the numeric addresses of two input tables

Every number belongs to the inductive container supplied by the arithmetic
context. Separating the numbered entries of either input on this container
therefore needs one predicate, independently of the two input tables.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open GraphKit (depth depth_rename)
open Strong (Pf K get ap pad fit extra carry)
open SetArithmetic (rename)
open Source.Forcing.Decoder (four four_map)
open AddAdvance (induct)
open private Line.rename_comp Line.rename_and Line.rename_number Line.rename_or
  from Hub.ClassCost
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {g : Fin n → Fin m} {N A B C i : Fin n} {Q : HF.Formula n}
    {s : Fin 6 → Fin n} {G : HF.Formula 1} {Λ : List (HF.Formula 0)}

def unionTest : HF.Formula 5 := andF (number 0) (orF (.mem 0 1) (.mem 0 2))

theorem unionTestSize : depth unionTest ≤ 210 := by decide

structure Union (Γ : List (HF.Formula n)) (A B C : Fin n) : Prop where
  left : Included Γ A C 200
  right : Included Γ B C 200
  split : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ i, AddSeed.Pf Δ (number i) 0 → Pf Δ (.mem i (f C)) 0 →
    Pf Δ (orF (.mem i (f A)) (.mem i (f B))) 200
  numeric : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ i, Pf Δ (.mem i (f C)) 0 → Pf Δ (number i) 200

theorem Union.map (h : Union Γ A B C) (e : Force.extend g Γ Δ) : Union Δ (g A) (g B) (g C) :=
  ⟨h.left.map e,h.right.map e,fun j => h.split (Force.comp e j),
    fun j => h.numeric (Force.comp e j)⟩

private abbrev row (i N A B : Fin n) :=
  andF (.mem i N) (andF (number i) (orF (.mem i A) (.mem i B)))

private abbrev law (N A B C : Fin n) := Strong.law unionTest N C (four A B A B)

private theorem atAddress (w : Pf Γ (law N A B C) 0) (i : Fin n) :
    Pf Γ ((HF.Formula.mem i C).imp (row i N A B)) 26 ∧
    Pf Γ ((row i N A B).imp (.mem i C)) 26 := by
  let σ := four A B A B
  have small := unionTestSize.trans (by decide : 210 ≤ 1000)
  have b := Strong.rowSize small N.succ C.succ (Fin.succ ∘ σ) 0
  have u := (w.allE i).enlarge (max_le le_rfl (fit (by
    change depth (.all (Strong.row unionTest N.succ C.succ (Fin.succ ∘ σ) 0)) ≤ 4000
    rw [depth];omega))) le_rfl
  rw [Strong.renameRow] at u
  have t : Pf Γ (Strong.row unionTest N C σ i) 2 := u
  have cost := fit ((Strong.rowSize small N C σ i).trans (by decide))
  have z := And.intro (t.left cost) (t.right cost)
  simp only [Strong.part,Strong.test,unionTest,Line.rename_and,Line.rename_number,
    Line.rename_or,rename] at z
  exact z

private theorem write (w : Pf Γ (law N A B C) 0) (s : Pf Γ (induct N) 0)
    (num : AddSeed.Pf Γ (number i) 0)
    (src : Pf Γ (orF (.mem i A) (.mem i B)) 16) : Pf Γ (.mem i C) 200 := by
  have t : Pf Γ (number i) 0 := num.enlarge (by decide) le_rfl
  have h : Pf Γ ((induct N).imp (.mem i N)) 2 :=
    (t.allE N).enlarge (of_decide_eq_true rfl) le_rfl
  have u := t.andI src (of_decide_eq_true rfl)
  exact pad (ap (atAddress w i).2 ((ap h s).andI u (of_decide_eq_true rfl))) (by decide)

private theorem read (w : Pf Γ (law N A B C) 0) (src : Pf Γ (.mem i C) 0) :
    Pf Γ (andF (number i) (orF (.mem i A) (.mem i B))) 51 :=
  (ap (atAddress w i).1 src).right (of_decide_eq_true rfl)

private theorem mapped (w : Pf Γ (law N A B C) 0) (e : Force.extend g Γ Δ) :
    Pf Δ (law (g N) (g A) (g B) (g C)) 0 := by
  have r := carry e w
  rw [law,Strong.renameLaw,four_map] at r
  exact r

private theorem atUnion (s : Pf Γ (induct N) 0) (w : Pf Γ (law N A B C) 0) :
    Union Γ A B C := by
  refine ⟨⟨?_⟩,⟨?_⟩,?_,?_⟩
  · intro m Δ f e i ni h
    apply write (mapped w e) (carry e s) ni
    let p := (HF.Formula.mem i (f A)).imp .bot
    have no : Pf (p::Δ) p 0 := get List.mem_cons_self
    have bad := extra ((HF.Formula.mem i (f B)).imp .bot) (ap no (extra p h))
    exact bad.impI.classical.impI.enlarge (of_decide_eq_true rfl) (by decide)
  · intro m Δ f e i ni h
    apply write (mapped w e) (carry e s) ni
    exact (extra ((HF.Formula.mem i (f A)).imp .bot) h).impI.enlarge
      (of_decide_eq_true rfl) (by decide)
  · intro m Δ f e i _ h
    exact pad ((read (mapped w e) h).right (of_decide_eq_true rfl)) (by decide)
  · intro m Δ f e i h
    exact pad ((read (mapped w e) h).left (of_decide_eq_true rfl)) (by decide)

/-- Allocate the table in the context where both input sets have been supplied. -/
theorem withUnion (h : Tag.Supplied Γ G s Λ) (paid : RawSeparate.sepF unionTest ∈ Λ)
    (A B : Fin n) (sz : depth Q ≤ 2^245)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ C, Union Δ (f A) (f B) C → Pf Δ (rename f Q) d) : Pf Γ Q (d+200) := by
  let P := induct (0 : Fin (n+1))
  let Ξ := P :: Γ.map (rename Fin.succ)
  let σ := four A.succ B.succ A.succ B.succ
  let R := Strong.law unionTest (Fin.succ (0 : Fin (n+1))) 0 (Fin.succ ∘ σ)
  let Θ := R :: Ξ.map (rename Fin.succ)
  have e := Strong.bind Γ P
  have j := Strong.bind Ξ R
  have seed : Pf Γ (ex P) 0 := get (h.basis.closed _ List.mem_cons_self)
  have q : Pf Ξ P 0 := get List.mem_cons_self
  have small := unionTestSize.trans (by decide : 210 ≤ 1000)
  have t := Strong.separate ((h.map e).laws _ paid) small 0 σ
  have u : Pf Θ (law 1 A.succ.succ B.succ.succ 0) 0 := by
    unfold Θ R σ
    rw [four_map]
    exact get List.mem_cons_self
  have v := atUnion (Strong.raise R q) u
  have b : Pf Θ (rename Fin.succ (rename Fin.succ Q)) d := by
    rw [Line.rename_comp]
    exact go (Force.comp e j) 0 v
  have a := t.exE (p:=R) (q:=rename Fin.succ Q) b
    (Strong.room ((Strong.subsetSize small 0 σ).trans (by decide)))
    (by rw [price,depth_rename]; unfold K; omega)
  exact pad (seed.exE (q:=Q) a (of_decide_eq_true rfl)
    (by unfold K price; omega)) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericScanUnion

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericScanSplit
section


/-! # Where a row of the numeric union came from

Only numeric members need to be classified. Opening the entry gives
the numerical address and the four graphs witnessing its contents.
Either branch reuses this very address.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open GraphKit (depth)
open Strong (Pf K get pad ap extra)
open Row.Rejection.Trail (done)
open private Line.rename_or from Hub.ClassCost
variable {n d e k : Nat} {Γ : List (HF.Formula n)} {W A B x a b : Fin n}

theorem splitEntry (hk : k ≤ 1)
    (split : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ i, AddSeed.Pf Δ (number i) 0 → Pf Δ (.mem i (f W)) 0 →
        Pf Δ (orF (.mem i (f A)) (.mem i (f B))) d)
    (src : Pf Γ (entryF k W x a b) e) :
    Pf Γ (orF (entryF k A x a b) (entryF k B x a b)) (e+d+3400) := by
  have size : ∀ {m} (A B x a b : Fin m),
      depth (orF (entryF k A x a b) (entryF k B x a b)) ≤ 2000 := by
    intro m A B x a b
    have l := entrySize hk A x a b
    have r := entrySize hk B x a b
    change depth (.imp (.imp (entryF k A x a b) .bot) (entryF k B x a b)) ≤ _
    simp only [depth]
    omega
  refine pad (withEntry (d:=d+400) hk src (size ..) ?_) (by omega)
  intro m Δ f j i h r w ni hit row
  rw [Line.rename_or,entryMap,entryMap]
  let N := (entryF k (f A) (f x) (f a) (f b)).imp .bot
  let M := HF.Formula.mem i (f A)
  have no : Pf (N::Δ) N 0 := get List.mem_cons_self
  have left := entered hk (row.map (Force.comp (Force.addContext Δ N) (Force.addContext _ M)))
    (get (p:=M) (d:=0) List.mem_cons_self)
  have deny : Pf (N::Δ) (M.imp .bot) 171 :=
    (ap (extra M no) left).impI.enlarge (of_decide_eq_true rfl) le_rfl
  have right := ap (extra N (split j i ni hit)) deny
  have recovered := entered hk (row.map (Force.addContext Δ N)) right
  exact pad ((done recovered).imp ((size ..).trans (by decide))) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericScanSplit

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericScanMerge
section





/-! # Combining the numerical domains and the positive row implications -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_ex depth_and)
open Strong (Pf K pad carry ap get extra fit)
open Row.Rejection.Trail (Fits done)
open private Line.rename_ex Line.rename_number Line.rename_and
  from Hub.ClassCost
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {W A B C x a b : Fin n} {P Q : HF.Formula n}

variable {s : Fin 6 → Fin n} {G : HF.Formula 1} {Λ : List (HF.Formula 0)} {R : HF.Formula n}

/-- Cut the bound into the context once, even when many subsequent
operations need to appeal to the finiteness of this table. -/
theorem withFiniteUnion (h : Tag.Supplied Γ G s Λ) (paid : RawSeparate.sepF unionTest ∈ Λ)
    (l : Pf Γ (finite A) d) (r : Pf Γ (finite B) d) (sz : depth Q ≤ 2^245)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ W, Union Δ (f A) (f B) W → Pf Δ (finite W) 0 → Pf Δ (rename f Q) e) :
    Pf Γ Q (max (d+2^225) e + 500) := by
  refine pad (withUnion (d:=max (d+2^225) e+300) h paid A B sz ?_) (by omega)
  intro m Δ f j W u
  have l' := carry j l
  have r' := carry j r
  rw [renameFinite] at l' r'
  have b := finiteOfSplit (h.basis.map j) (d:=200) u.split l' r'
  have i := Force.addContext Δ (finite W)
  have a := go (Force.comp j i) W (u.map i) (get List.mem_cons_self)
  apply (b.cut a).enlarge
  · have small : depth (finite W) ≤ 4000 := of_decide_eq_true rfl
    simp only [Function.comp_def,id_eq,price,depth,depth_rename,K]
    omega
  · omega

private theorem bySource {a b : HF.Formula n} (t : Pf Γ (orF a b) d)
    (l : Pf (a :: Γ) Q e) (r : Pf (b :: Γ) Q e)
    (ha : depth a ≤ 190) (hb : depth b ≤ 190) (hq : depth Q ≤ 4000) :
    Pf Γ Q (max d e+24) := by
  let s := Q.imp .bot
  have h : Pf (s :: Γ) s 0 := get List.mem_cons_self
  have u : Pf (a :: s :: Γ) Q e := l.weaken (by
    intro v i
    rcases List.mem_cons.mp i with rfl | j
    · exact List.mem_cons_self
    exact .tail _ (.tail _ j))
  have out := (extra s t).mp (ap (extra a h) u).impI
  have bad := h.mp ((r.impI.weaken (Θ:=s :: Γ) (fun _ i => .tail _ i)).mp out)
  apply bad.impI.classical.enlarge
  · simp only [s,price,depth,K]
    omega
  omega

/-- Split the parent before moving its children. The two old justifications
need not make the same choices of existential witnesses. -/
theorem Union.row (u : Union Γ A B W) (hk : k ≤ 1)
    (src : Pf Γ (entryF k W x a b) e)
    (left : Pf (entryF k A x a b :: Γ) P d)
    (right : Pf (entryF k B x a b :: Γ) Q d)
    (ca : Change A W P R) (cb : Change B W Q R)
    (sa : depth P ≤ 4000) (sb : depth Q ≤ 4000) (sr : depth R ≤ 4000) :
    Pf Γ R (max e d + 324000) := by
  have h := splitEntry (d:=200) hk u.split src
  have l := ca.move (u.left.map (Force.addContext Γ _)) left sa sr
  have r := cb.move (u.right.map (Force.addContext Γ _)) right sb sr
  apply pad (bySource (e:=d+323400) h (pad l (by omega)) (pad r (by omega))
    (entrySize hk ..) (entrySize hk ..) sr)
  omega

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericScanMerge

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericJoinBase
section


/-! # Union of tables under a row of universally bound guards

A row has one distinguished slot for its table. The other slots have
the same values in both source assignments and the target assignment.
The entry premise can then be split at its numerical address before
transporting the positive conclusion from the corresponding table.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and)
open Strong (Pf K pad carry ap get extra fit)
open private Line.rename_and from Hub.ClassCost
variable {n m k : Nat} {t a b x : Fin n} {p q : HF.Formula n}

def Merge (t : Fin n) (p : HF.Formula n) : Prop :=
  ∀ {m d} {Γ : List (HF.Formula m)} (f g h : Fin n → Fin m),
    (∀ i, i ≠ t → f i = h i) → (∀ i, i ≠ t → g i = h i) →
    Union Γ (f t) (g t) (h t) → depth p ≤ 4000 →
    Pf Γ (rename f p) d → Pf Γ (rename g p) d →
    Pf Γ (rename h p) (d+324010+depth p*64)

theorem Merge.imp (fixed : ∀ {m} (f g : Fin n → Fin m),
    (∀ i, i ≠ t → f i = g i) → rename f p = rename g p)
    (inside : Merge t q) : Merge t (.imp p q) := by
  intro m d Γ f g h l r u sm a b
  have cost := fit ((depth_rename h (p.imp q)).le.trans sm)
  rw [rename, fixed f h l] at a
  rw [rename, fixed g h r] at b
  rw [rename] at cost ⊢
  rw [depth] at sm ⊢
  have arg : Pf (rename h p :: Γ) (rename h p) 0 := get List.mem_cons_self
  have out := inside f g h l r (u.map (Force.addContext _ _)) (by omega)
    (ap (extra _ a) arg) (ap (extra _ b) arg)
  exact out.impI.enlarge (max_le le_rfl cost) (by omega)

theorem Merge.row (hk : k ≤ 1) (tx : x ≠ t) (ta : a ≠ t) (tb : b ≠ t)
    (chg : ∀ {m} (f g : Fin n → Fin m), (∀ i, i ≠ t → f i = g i) →
      Change (f t) (g t) (rename f q) (rename g q)) :
    Merge t ((entryF k t x a b).imp q) := by
  intro m d Γ f g h l r u sm L R
  have cost := fit ((depth_rename h ((entryF k t x a b).imp q)).le.trans sm)
  rw [rename,entryMap,l x tx,l a ta,l b tb] at L
  rw [rename,entryMap,r x tx,r a ta,r b tb] at R
  rw [rename,entryMap] at cost ⊢
  rw [depth] at sm ⊢
  let E := fun t' => entryF k t' (h x) (h a) (h b)
  have arg : Pf (E (h t) :: Γ) (E (h t)) 0 := get List.mem_cons_self
  have left : Pf (E (f t) :: E (h t) :: Γ) (rename f q) (d+1) :=
    pad (ap (extra (E (f t)) (extra (E (h t)) L)) (get (d:=0) List.mem_cons_self)) (by omega)
  have right : Pf (E (g t) :: E (h t) :: Γ) (rename g q) (d+1) :=
    pad (ap (extra (E (g t)) (extra (E (h t)) R)) (get (d:=0) List.mem_cons_self)) (by omega)
  have s (z : Fin n → Fin m) : depth (rename z q) ≤ 4000 := by rw [depth_rename]; omega
  have out := (u.map (Force.addContext Γ (E (h t)))).row hk arg left right
    (chg f h l) (chg g h r) (s f) (s g) (s h)
  exact out.impI.enlarge (max_le le_rfl cost) (by omega)

private def extendMap (f : Fin n → Fin m) : Fin (n+1) → Fin (m+1) :=
  Fin.cases 0 (Fin.succ ∘ f)

private theorem extendAway {f g : Fin n → Fin m} (v : ∀ i, i ≠ t → f i = g i) :
    ∀ i : Fin (n+1), i ≠ t.succ → extendMap f i = extendMap g i := by
  refine Fin.cases (fun _ => rfl) ?_
  intro i k
  exact congrArg Fin.succ (v i (fun a => k (congrArg Fin.succ a)))

theorem Merge.all {p : HF.Formula (n+1)} (inside : Merge t.succ p) : Merge t (.all p) := by
  intro m d Γ f g h l r u sm a b
  have lift : Force.extend Fin.succ Γ (Γ.map (rename Fin.succ)) := fun _ j => List.mem_map_of_mem j
  have s (z : Fin n → Fin m) := fit ((depth_rename z (.all p)).le.trans sm)
  have sf := s f
  have sg := s g
  have sh := s h
  rw [rename] at a b sf sg sh ⊢
  rw [depth] at sm ⊢
  have z := inside (extendMap f) (extendMap g) (extendMap h)
    (extendAway l) (extendAway r) (u.map lift) (by omega)
    (a.fresh.enlarge (max_le le_rfl sf) le_rfl) (b.fresh.enlarge (max_le le_rfl sg) le_rfl)
  exact z.allI.enlarge (max_le le_rfl sh) (by omega)

theorem Merge.block {p : HF.Formula (1+k)} (h : Merge (shiftSlots 1 k 0) p) :
    Merge (0 : Fin 1) (universals 1 k p) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [universals]
    exact ih (Merge.all h)

theorem Merge.both (hp : Merge t p) (hq : Merge t q) : Merge t (andF p q) := by
  intro m d Γ f g h l r u sm a b
  have s (z : Fin n → Fin m) := fit ((depth_rename z (andF p q)).le.trans sm)
  have sf := s f
  have sg := s g
  have sh := s h
  rw [Line.rename_and] at a b sf sg sh ⊢
  rw [depth_and] at sm ⊢
  have x := hp f g h l r u (by omega) (a.left sf) (b.left sg)
  have y := hq f g h l r u (by omega) (a.right sf) (b.right sg)
  exact pad (x.andI y sh) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericJoinBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericJoined
section




/-! # Joining the six arithmetic and bounded quantifier laws

All code-building guards mention only the operands and intermediate
results. After removing them the sole occurrence of the table in a
premise is the parent entry. Its consequences vary positively with
the table, including under the bounded universal in either sign. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open private Line.rename_pair Line.rename_num Line.rename_ex Line.rename_and
  from Hub.ClassCost
variable {n k : Nat} {t p a b x y z o s : Fin n} {P : HF.Formula n}

private def independent (t : Fin n) : Rest.Guard n → Bool
  | .lit i _ => decide (i ≠ t)
  | .pair i j h => decide (i ≠ t ∧ j ≠ t ∧ h ≠ t)

private theorem mergeGuards (gs : List (Rest.Guard n)) (ok : gs.all (independent t))
    (src : Merge t P) : Merge t (Rest.guard gs P) := by
  induction gs with
  | nil => exact src
  | cons a gs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    change Merge t (a.test.imp (Rest.guard gs P))
    refine Merge.imp ?_ (ih ok.2)
    intro m f g h
    cases a with
    | lit i j =>
      have ht : i ≠ t := of_decide_eq_true ok.1
      rw [Rest.Guard.test,Line.rename_num,Line.rename_num,h i ht]
    | pair i j r =>
      have ht : i ≠ t ∧ j ≠ t ∧ r ≠ t := of_decide_eq_true ok.1
      rw [Rest.Guard.test,Line.rename_pair,Line.rename_pair,h i ht.1,h j ht.2.1,h r ht.2.2]

private theorem mergeTwo (kind : Rest.Kind) (hk : k ≤ 1)
    (away : p ≠ t ∧ a ≠ t ∧ b ≠ t ∧ x ≠ t ∧ y ≠ t ∧ s ≠ t ∧ o ≠ t) :
    Merge t ((entryF k t p a b).imp (kind.two t x y s b o)) := by
  obtain ⟨hp,ha,hb,hx,hy,hs,ho⟩ := away
  refine Merge.row hk hp ha hb ?_
  intro m f g h
  rw [Rest.Kind.twoMap,Rest.Kind.twoMap,h x hx,h y hy,h s hs,h b hb,h o ho]
  exact Change.two kind

private theorem mergeBinder (every : Bool)
    (away : p ≠ t ∧ a ≠ t ∧ b ≠ t ∧ x ≠ t ∧ y ≠ t ∧ z ≠ t ∧ o ≠ t) :
    Merge t ((entryF 1 t p a b).imp (Rest.bindResult every t x y a b z o)) := by
  obtain ⟨hp,ha,hb,hx,hy,hz,ho⟩ := away
  refine Merge.row (by decide : 1 ≤ 1) hp ha hb ?_
  intro m f g h
  rw [Rest.bindMap,Rest.bindMap,h x hx,h y hy,h a ha,h b hb,h z hz,h o ho]
  exact Change.bindResult every

private theorem mergeAdd : Merge 0 Rest.addLaw := by
  refine Merge.block (k:=10) ?_
  unfold Rest.addBody
  refine mergeGuards _ (by decide) ?_
  apply mergeTwo <;> decide

private theorem mergeMul : Merge 0 Rest.mulLaw := by
  refine Merge.block (k:=11) ?_
  unfold Rest.mulBody
  refine mergeGuards _ (by decide) ?_
  apply mergeTwo <;> decide

private theorem mergeEq : Merge 0 Rest.eqLaw := by
  refine Merge.block (k:=10) ?_
  unfold Rest.eqBody
  refine mergeGuards _ (by decide) ?_
  apply mergeTwo <;> decide

private theorem mergeLt : Merge 0 Rest.ltLaw := by
  refine Merge.block (k:=23) ?_
  unfold Rest.ltBody
  refine mergeGuards _ (by decide) ?_
  apply mergeTwo <;> decide

private theorem byIndex (u : Fin (1+k)) (h : u = shiftSlots 1 k 0)
    (P : HF.Formula (1+k)) (a : Merge u P) : Merge (0 : Fin 1) (universals 1 k P) := by
  subst u
  exact Merge.block a

private theorem mergeSomeBody : Merge (28 : Fin 29) Rest.someBody := by
  unfold Rest.someBody
  refine mergeGuards (t:=(28 : Fin 29)) _ (by decide) ?_
  exact mergeBinder false (by decide)

private theorem mergeSome : Merge 0 Rest.someLaw :=
  byIndex (k:=28) 28 rfl Rest.someBody mergeSomeBody

private theorem mergeAllBody : Merge (29 : Fin 30) Rest.allBody := by
  unfold Rest.allBody
  refine mergeGuards (t:=(29 : Fin 30)) _ (by decide) ?_
  exact mergeBinder true (by decide)

private theorem mergeAll : Merge 0 Rest.allLaw :=
  byIndex (k:=29) 29 rfl Rest.allBody mergeAllBody

theorem mergeRest (p : HF.Formula 1) (h : p ∈ Rest.laws) : Merge 0 p := by
  simp only [Rest.laws,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact mergeAdd
  · exact mergeMul
  · exact mergeEq
  · exact mergeLt
  · exact mergeSome
  exact mergeAll

private theorem resultMap {m} (gate : GateKind) (f : Fin n → Fin m) (t x y a b o : Fin n) :
    rename f (gate.result t x y a b o) =
      gate.result (f t) (f x) (f y) (f a) (f b) (f o) := by
  simp only [GateKind.result,GateKind.second,Line.rename_ex,Line.rename_and,entryMap,
    GateKind.bit,Row.Propositional.law,GateKind.relMap,rename]
  rfl

theorem mergeGate (s : GateKind) : Merge 0 s.rowLaw := by
  refine Merge.block (k:=8) ?_
  let guards : List (Rest.Guard 9) :=
    [.lit 0 1, .lit 7 ⟨s.tag, by cases s <;> decide⟩, .pair 6 5 4, .pair 7 4 3]
  change Merge 8 (Rest.guard guards ((entryF 1 8 3 2 1).imp (s.result 8 6 5 2 1 0)))
  refine mergeGuards guards rfl ?_
  refine Merge.row (by decide : 1 ≤ 1) (by decide) (by decide) (by decide) ?_
  intro m f g h
  rw [resultMap,resultMap,h 6 (by decide),h 5 (by decide),h 2 (by decide),
    h 1 (by decide),h 0 (by decide)]
  exact .ex (.both (.entry (by decide : 1 ≤ 1))
    (.ex (.both (.entry (by decide : 1 ≤ 1)) .same)))

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericJoined

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericJoinCore
section


/-! # Merging the seven elementary numerical rows

The head, zero and constant tests have table-independent outputs.
In the other three cases the same child code, child address and
arithmetic or Boolean conclusion work in the new table.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open private Line.rename_and Line.rename_plus Line.rename_ex
  from Hub.ClassCost

variable {n m : Nat} {t x a b w : Fin n}

attribute [local irreducible] Merge entryF

private theorem mergeHead : Merge 0 headLaw := by
  refine Merge.block (k:=6) ?_
  let guards : List (Rest.Guard 7) := [.lit 2 0,.pair 2 2 1,.pair 5 4 0]
  change Merge 6 (Rest.guard guards ((entryF 0 6 1 0 3).imp (.eq 3 5)))
  refine mergeGuards guards rfl ?_
  refine Merge.row (by decide : 0 ≤ 1) (by decide) (by decide) (by decide) ?_
  intro m f g h
  rw [rename,rename,h 3 (by decide),h 5 (by decide)]
  exact .same

private theorem mergeZero : Merge 0 zeroLaw := by
  refine Merge.block (k:=5) ?_
  let guards : List (Rest.Guard 6) := [.lit 4 0,.lit 3 2,.pair 3 4 2]
  change Merge 5 (Rest.guard guards ((entryF 0 5 2 1 0).imp (.eq 0 4)))
  refine mergeGuards guards rfl ?_
  refine Merge.row (by decide : 0 ≤ 1) (by decide) (by decide) (by decide) ?_
  intro m f g h
  rw [rename,rename,h 0 (by decide),h 4 (by decide)]
  exact .same

private theorem mergeConst (v : Bool) : Merge 0 (constLaw v) := by
  refine Merge.block (k:=6) ?_
  let guards : List (Rest.Guard 7) :=
    [.lit 5 0,.lit 4 1,.lit 3 ⟨truthTag v,by cases v <;> decide⟩,.pair 3 5 2]
  change Merge 6 (Rest.guard guards ((entryF 1 6 2 1 0).imp (sign v 0 4)))
  refine mergeGuards guards rfl ?_
  refine Merge.row (by decide : 1 ≤ 1) (by decide) (by decide) (by decide) ?_
  intro m f g h
  cases v <;> simp only [sign,Bool.false_eq_true,ite_false,ite_true,rename,
    h 0 (by decide),h 4 (by decide)] <;> exact .same

theorem mergeBasic : Merge 0 basic :=
  (mergeHead.both mergeZero).both ((mergeConst true).both (mergeConst false))

theorem mergeTail : Merge 0 tailLaw := by
  refine Merge.block (k:=10) ?_
  let nums : List (Rest.Guard 11) := [.lit 9 0,.lit 8 1]
  let pairs : List (Rest.Guard 11) := [.pair 9 6 5,.pair 9 7 4,.pair 3 2 1]
  change Merge 10 (Rest.guard nums ((plus 7 8 6).imp
    (Rest.guard pairs ((entryF 0 10 5 1 0).imp (entryF 0 10 4 2 0)))))
  refine mergeGuards nums rfl ?_
  refine Merge.imp ?_ (mergeGuards pairs rfl ?_)
  · intro m f g h
    rw [Line.rename_plus,Line.rename_plus,h 7 (by decide),h 8 (by decide),h 6 (by decide)]
  refine Merge.row (by decide : 0 ≤ 1) (by decide) (by decide) (by decide) ?_
  intro m f g h
  rw [entryMap,entryMap,h 4 (by decide),h 2 (by decide),h 0 (by decide)]
  exact .entry (by decide)

theorem mergeNext : Merge 0 nextLaw := by
  refine Merge.block (k:=9) ?_
  let guards : List (Rest.Guard 10) :=
    [.lit 8 0,.lit 7 1,.lit 6 2,.pair 5 8 4,.pair 7 4 3,.pair 6 3 2]
  change Merge 9 (Rest.guard guards ((entryF 0 9 2 1 0).imp (nextResult 9 5 1 0 7)))
  refine mergeGuards guards rfl ?_
  refine Merge.row (by decide : 0 ≤ 1) (by decide) (by decide) (by decide) ?_
  intro m f g h
  rw [nextResultMap,nextResultMap,h 5 (by decide),h 1 (by decide),h 0 (by decide),h 7 (by decide)]
  exact .ex (.both (.entry (by decide : 0 ≤ 1)) .same)

private theorem negMap (g : Fin n → Fin m) :
    rename g (negResult t x a b w) = negResult (g t) (g x) (g a) (g b) (g w) := by
  simp only [negResult,Line.rename_ex,Line.rename_and,entryMap,Row.Propositional.law,rename]
  rfl

theorem mergeNeg : Merge 0 negLaw := by
  refine Merge.block (k:=6) ?_
  let guards : List (Rest.Guard 7) := [.lit 0 1,.lit 5 4,.pair 5 4 3]
  change Merge 6 (Rest.guard guards ((entryF 1 6 3 2 1).imp (negResult 6 4 2 1 0)))
  refine mergeGuards guards rfl ?_
  refine Merge.row (by decide : 1 ≤ 1) (by decide) (by decide) (by decide) ?_
  intro m f g h
  rw [negMap,negMap,h 4 (by decide),h 2 (by decide),h 1 (by decide),h 0 (by decide)]
  exact .ex (.both (.entry (by decide : 1 ≤ 1)) .same)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericJoinCore

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericJoin
section


/-! # One finite accepted table containing two accepted tables

Acceptance is the literal conjunction of the seventeen numerical
row laws. Each old justification remains available at every address.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open Strong (Pf K pad get)
variable {n d e : Nat} {Γ : List (HF.Formula n)} {A B C : Fin n} {Q : HF.Formula n}
    {s : Fin 6 → Fin n} {G : HF.Formula 1} {Λ : List (HF.Formula 0)}

private theorem mergeTrivial : Merge 0 (.imp .bot .bot : HF.Formula 1) := by
  intro m d Γ f g h l r u sm a _
  exact pad a (by omega)

theorem Merge.bundle {L : List (HF.Formula 1)} {q : HF.Formula 1}
    (h : ∀ p ∈ L, Merge 0 p) (last : Merge 0 q) : Merge 0 (Proof.bundle L q) := by
  induction L with
  | nil => exact last
  | cons p ps ih => exact Merge.both (h p List.mem_cons_self) (ih (fun t z => h t (.tail _ z)))

attribute [local irreducible] Merge in
theorem mergeSeventeen : Merge 0 (combined Rest.rest) := by
  have rest : Merge 0 Rest.rest := Merge.bundle mergeRest mergeTrivial
  refine Merge.both mergeBasic (Merge.bundle (L:=rows) ?_ rest)
  intro p h
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact mergeTail
  · exact mergeNext
  · exact mergeNeg
  · exact mergeGate _
  · exact mergeGate _
  · exact mergeGate _
  exact mergeGate _

private theorem size : depth (combined Rest.rest) ≤ 1000 :=
  combinedSize (Rest.small.trans (by decide))

attribute [local irreducible] combined Rest.rest

theorem merge (u : Union Γ A B C)
    (l : Pf Γ (accepts (combined Rest.rest) A) d)
    (r : Pf Γ (accepts (combined Rest.rest) B) d) :
    Pf Γ (accepts (combined Rest.rest) C) (d+400000) := by
  have away (i : Fin 1) (h : i ≠ 0) : False := h (Subsingleton.elim ..)
  have out := mergeSeventeen (fun _ => A) (fun _ => B) (fun _ => C)
    (fun i h => (away i h).elim) (fun i h => (away i h).elim)
    u (size.trans (by decide)) l r
  exact pad out (by have := size; omega)

theorem withMerge (h : Tag.Supplied Γ G s Λ) (paid : RawSeparate.sepF unionTest ∈ Λ)
    (fa : Pf Γ (finite A) d) (fb : Pf Γ (finite B) d)
    (l : Pf Γ (accepts (combined Rest.rest) A) d)
    (r : Pf Γ (accepts (combined Rest.rest) B) d) (sz : depth Q ≤ 2^245)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ W, Union Δ (f A) (f B) W → Pf Δ (finite W) 0 →
      Pf Δ (accepts (combined Rest.rest) W) 0 → Pf Δ (rename f Q) e) :
    Pf Γ Q (max (d+2^225) e + 1000) := by
  refine pad (withFiniteUnion (e:=max (d+400000) e + 10) h paid fa fb sz ?_) (by omega)
  intro m Δ f j W u ft
  have l' := Strong.carry j l
  have r' := Strong.carry j r
  rw [renameAccepts] at l' r'
  let law := accepts (combined Rest.rest) W
  have a := Force.addContext Δ law
  have out := go (Force.comp j a) W (u.map a) (Strong.extra law ft) (get List.mem_cons_self)
  apply ((merge u l' r').cut out).enlarge
  · have sm : depth law ≤ 1000 := by unfold law accepts; rw [depth_rename]; exact size
    change _ ≤ K
    unfold law at sm
    simp only [Function.comp_def,id_eq,price,depth,depth_rename,K]
    omega
  · omega

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericJoin

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericPolicy
section


/-! # The seventeen row tests before closure

The width counts bound slots in addition to the table. The count is
the number of implications preceding the parent entry. In particular
the child entries in the conclusion contribute to neither count.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
open Q5Bounds.Q5.Lower
open LaverWA0 CodeInduction
open private headBody from Hub.CodeSiteTagSchemeRules
open private zeroBody from Hub.CodeSiteTagSchemeRules
open private constBody from Hub.CodeSitePositiveNumeric
open private tailBody from Hub.CodeSitePositiveProofTail
open private nextBody from Hub.CodeSitePositiveProofTail
open private negBody from Hub.CodeSitePositiveProofTail
open private GateKind.rowBody from Hub.CodeSitePositiveProofTail

inductive Policy where
  | head | zero | constant (v : Bool) | tail | next | neg | gate (g : GateKind)
  | add | mul | eq | lt | some | all

namespace Policy

def width : Policy → Nat
  | .head => 6 | .zero => 5 | .constant _ => 6 | .tail => 10
  | .next => 9 | .neg => 6 | .gate _ => 8
  | .add => 10 | .mul => 11 | .eq => 10 | .lt => 23 | .some => 28 | .all => 29

def count : Policy → Nat
  | .head => 3 | .zero => 3 | .constant _ => 4 | .tail => 6
  | .next => 6 | .neg => 3 | .gate _ => 4
  | .add => 6 | .mul => 7 | .eq => 6 | .lt => 19 | .some => 24 | .all => 25

def body : (p : Policy) → HF.Formula (1+p.width)
  | .head => headBody
  | .zero => zeroBody
  | .constant v => constBody v
  | .tail => tailBody
  | .next => nextBody
  | .neg => negBody
  | .gate g => GateKind.rowBody g
  | .add => Rest.addBody
  | .mul => Rest.mulBody
  | .eq => Rest.eqBody
  | .lt => Rest.ltBody
  | .some => Rest.someBody
  | .all => Rest.allBody

def law (p : Policy) := universals 1 p.width p.body

end Policy
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericPolicy
