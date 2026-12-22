import Hub.ForcingMeasureSeed
import Hub.CodeFamilyCheckFirst
import Hub.CodeRecognizePacket
import Hub.ForcingJointSetup
import Hub.ForcingBearingPin
import Hub.CodeSetOrderPairs
import Hub.CodeGroundReflection
import Two.Theory
import Hub.ForcingMeasureRegress
import Hub.CodeDecoderExchange
import Hub.CodeJointLocalRow
import Hub.CodeSetOrderSyntax
import Hub.CodeSetNumeral

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingMeasureMonotone
section


/-! # Monotonicity from reflection and the complement slice

Suppose A ⊆ B, with both subsets of D. If A is hit and B is missed, the
complement receipt gives a hit on C = A ∖ B. Since C ⊆ A ⊆ D, reflection
produces a member of C. It lies in B by C ⊆ A ⊆ B, contradicting the
other half of the slice equation.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Seed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Superhuge (subset notF)
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_and depth_rename)
open CodeInduction
open private Line.rename_ex from Hub.ClassCost
open private parts from Hub.ForcingMeasureSeed

variable {n m : Nat} {Γ : List (HF.Formula n)} {D J s l a b c : Fin n}

private theorem mapReflects (f : Fin n → Fin m) (D J s : Fin n) :
    rename f (reflects D J s) = reflects (f D) (f J) (f s) := by
  simp only [reflects,inhabited,rename,mapSub,mapHit,Line.rename_ex]
  rfl

private theorem noPoint (inside : Pr Γ (subset c b) 106)
    (outside : Pr Γ (every .complement c b) 96) (point : Pr Γ (inhabited c) 108) :
    Pr Γ .bot 158 := by
  let Δ := HF.Formula.mem 0 c.succ :: Γ.map (rename Fin.succ)
  have x : Pr Δ (.mem 0 c.succ) 0 := take List.mem_cons_self
  have yes := inside.fresh.weaken (Θ:=Δ) (fun _ i => .tail _ i)
  have no := outside.fresh.weaken (Θ:=Δ) (fun _ i => .tail _ i)
  have bad : Pr Δ .bot 110 := ((no.mp x).mp (yes.mp x)).enlarge (by measure_bound) le_rfl
  exact point.exE (q:=.bot) bad (by measure_bound) (by measure_bound)

private theorem impossibleReceipt (r : Pr Γ (reflects D J s) 0)
    (t : Pr Γ (receipt .complement J s a b c) 0)
    (ad : Pr Γ (subset a D) 0) (ab : Pr Γ (subset a b) 0)
    (ha : Pr Γ (hit J s a) 0) (nb : Pr Γ (notF (hit J s b)) 0) :
    Pr Γ .bot 158 := by
  obtain ⟨ca,outside⟩ := parts (t.left (by measure_bound))
  have hitC := ap (ap (t.right (by measure_bound)) ha) nb
  have reflect := specialize r c (by measure_bound)
  simp only [mapSub,rename,mapHit] at reflect
  have point : Pr Γ (inhabited c) 108 := ap (ap reflect (subTrans ca ad)) hitC
  exact noPoint (subTrans ca ab) outside point

private theorem complementContradiction (r : Pr Γ (reflects D J s) 0)
    (t : Pr Γ (ex (receipt .complement J.succ s.succ a.succ b.succ 0)) 6)
    (ad : Pr Γ (subset a D) 0) (ab : Pr Γ (subset a b) 0)
    (ha : Pr Γ (hit J s a) 0) (nb : Pr Γ (notF (hit J s b)) 0) :
    Pr Γ .bot 206 := by
  let Δ := receipt .complement J.succ s.succ a.succ b.succ 0 :: Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ Δ := fun _ j => .tail _ (List.mem_map_of_mem j)
  have r' := move i r
  have ha' := move i ha
  have nb' := move i nb
  rw [mapReflects] at r'
  rw [mapHit] at ha'
  rw [notF,rename,mapHit,rename] at nb'
  have bad := impossibleReceipt (c:=0) (b:=b.succ) r' (take List.mem_cons_self)
    (move i ad) (move i ab) ha' nb'
  exact t.exE (q:=.bot) bad (by measure_bound) (by measure_bound)

/-- The two universal trace tests suffice, without a measure or any equality law. -/
theorem monotoneOfComplement (r : Pr Γ (reflects D J s) 0)
    (t : Pr Γ (slice .complement D J s l) 0) : Pr Γ (monotone D J s) 232 := by
  let Θ := (Γ.map (rename Fin.succ)).map (rename Fin.succ)
  let Δ := notF (hit J.succ.succ s.succ.succ 0) :: hit J.succ.succ s.succ.succ 1 ::
    subset 1 0 :: subset 0 D.succ.succ :: subset 1 D.succ.succ :: Θ
  have j : ∀ v ∈ Θ, v ∈ Δ := fun _ i => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ i))))
  have i : Force.extend (Fin.succ ∘ Fin.succ) Γ Δ :=
    Force.comp (f:=Fin.succ) (Δ:=Γ.map (rename Fin.succ)) (fun _ u => List.mem_map_of_mem u)
      (fun _ u => j _ (List.mem_map_of_mem u))
  have r' := move i r
  rw [mapReflects] at r'
  have ad : Pr Δ (subset 1 D.succ.succ) 0 :=
    take (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
  have bd : Pr Δ (subset 0 D.succ.succ) 0 :=
    take (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  have ab : Pr Δ (subset 1 0) 0 := take (.tail _ (.tail _ List.mem_cons_self))
  have ha : Pr Δ (hit J.succ.succ s.succ.succ 1) 0 := take (.tail _ List.mem_cons_self)
  have nb : Pr Δ (notF (hit J.succ.succ s.succ.succ 0)) 0 := take List.mem_cons_self
  have witness : Pr Δ (ex (receipt .complement J.succ.succ.succ s.succ.succ.succ 2 1 0)) 6 :=
    (((t.fresh.fresh.weaken j).mp ad).mp bd).enlarge (by measure_bound) le_rfl
  have bad := complementContradiction (a:=1) (b:=0) r' witness ad ab ha nb
  exact bad.impI.classical.impI.impI.impI.impI.allI.allI.enlarge (by measure_bound) le_rfl

end Q5Bounds.Frontend.SetProof.Measure.Seed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingMeasureMonotone

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingMeasureCardEdge
section





/-! # Forced membership of the two checked stage indices

The check of the larger index lists the smaller check with an empty
tag. At any valid condition the forced equality of the parent with
itself turns this active row into the fourth measure test.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Seed.Support
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open GraphKit (depth depth_rename)
open Force (Pf T K Site valid tr checkAt pad get)
open Atoms.EqLogic (memAt)

variable {n d e h : Nat} {Γ : List (HF.Formula n)} {w : Site n}
  {p a b x y : Fin n}

/-- Check membership needs only the two check equations and their ground
edge. Discharging the four local hypotheses by implication keeps the
heights of the incoming proofs under a maximum. -/
theorem checkMember (A : Foundation.Data Γ w) (E : Order.EqEnv Γ)
    (pair : Order.pairLaw n ∈ Γ) (zero : Pf Γ (ex (empty 0)) 512)
    (uq : Decide.CheckUnique.Small Γ) (v : Pf Γ (valid w p) T)
    (m : Pf Γ (.mem a b) d) (left : Pf Γ (checkAt x a) e) (right : Pf Γ (checkAt y b) h) :
    Pf Γ (memAt w p x y) (max (T+1313) (max d (max e h))+12) := by
  let Δ := checkAt y b :: checkAt x a :: HF.Formula.mem a b :: valid w p :: Γ
  have i : Force.extend id Γ Δ :=
    Atoms.EqLogic.keep fun _ u => .tail _ (.tail _ (.tail _ (.tail _ u)))
  have z : Pf Δ (ex (empty 0)) 512 :=
    zero.weaken fun _ u => .tail _ (.tail _ (.tail _ (.tail _ u)))
  have active : Pf Δ (Decide.child w p x y) (T+1289) :=
    Decide.Graph.realiseAt (a:=b) (b:=a) w p (E.map i)
      (.tail _ (.tail _ (.tail _ (.tail _ pair)))) z (uq.map i)
      (get List.mem_cons_self) (get (.tail _ (.tail _ List.mem_cons_self)))
      (get (.tail _ List.mem_cons_self))
  have live : Pf Δ (valid w p) 512 :=
    get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  have yes : Pf Δ (memAt w p x y) (T+1313) :=
    Decide.childMember (w:=w) (A.map i) live active
  apply ((((yes.impI.impI.impI.impI.mp v).mp m).mp left).mp right).enlarge
  · have u := Decide.checkDepth x a
    have t := Decide.checkDepth y b
    have s : depth (memAt w p x y) ≤ 86 := Atoms.Mem.memDepth ..
    simp only [price, valid, depth, K]
    omega
  · omega

theorem cardEdge (ρ : Fin 7 → Fin n) (A : Foundation.Data Γ w) (E : Order.EqEnv Γ)
    (pair : Order.pairLaw n ∈ Γ) (zero : Pf Γ (ex (empty 0)) 512)
    (uq : Decide.CheckUnique.Small Γ) (v : Pf Γ (valid w p) T)
    (m : Pf Γ (.mem a b) d) (k : Pf Γ (checkAt (ρ 1) a) e)
    (l : Pf Γ (checkAt (ρ 2) b) h) :
    Pf Γ (tr w p ρ (.mem 1 2)) (max (T+1313) (max d (max e h))+12) :=
  checkMember A E pair zero uq v m k l

open Prepared.Bearing
open SetArithmetic (rename)
open Pinned (targetSite)
open private Order.Given Order.Given.mk Order.Given.split Order.Given.pf
  Order.Given.left Order.Given.right from Hub.CodeEquationForward
open private anchorDepth from Hub.ForcingPinnedTest
open private Pin.reg from Hub.ForcingMeasureRegistryMap

private theorem firstEdge {j : Fin 8 → Fin n} (g : Pf Γ (rename j anchor) 0) :
    Pf Γ (.mem (j 1) (j 3)) 566 := by
  have t := Order.Given.mk g ((depth_rename j anchor).le.trans (anchorDepth.trans (by decide)))
  have u := Order.Given.left (Order.Given.split t)
  have stages := Order.Given.left (Order.Given.split u)
  have afterOne := Order.Given.right (Order.Given.split stages)
  have afterTwo := Order.Given.right (Order.Given.split afterOne)
  have third := Pin.reg (Order.Given.left (Order.Given.split afterTwo)) (by decide)
  have chain := Order.Given.left (Order.Given.split (Order.Given.right (Order.Given.split u)))
  have k : Pf Γ (.mem (j 1) (j 2)) 512 :=
    Force.pad (Order.Given.pf (Order.Given.left (Order.Given.split chain))) (by decide)
  have l : Pf Γ (.mem (j 2) (j 3)) 512 :=
    Force.pad (Order.Given.pf (Order.Given.left
      (Order.Given.split (Order.Given.right (Order.Given.split chain))))) (by decide)
  exact Order.Compose.trans (HeadSite.PinBuild.ordinal third) l k

/-- The anchor gives the two adjacent memberships through the intermediate
head. Transitivity of stage three puts stage one in stage three. -/
theorem groundCardEdge (Ω : List (HF.Formula 1)) :
    Pf (HeadSite.expanded Ω) (.mem 6 8) 950 := by
  let P := rename HeadSite.graphSlots anchor
  have g : Pf (HeadSite.expanded Ω) P 384 := HeadSite.asAnchor (HeadSite.full Ω)
  have edge := firstEdge (j:=HeadSite.graphSlots)
    (get (Γ:=P :: HeadSite.expanded Ω) (u:=P) (d:=0) List.mem_cons_self)
  exact edge.inlineProof g

variable {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}

/-- The equality, pairing, empty-set and check uniqueness laws are all
closed inputs of the original setup. No assumption on the relationship
of p to the two pins is required. -/
theorem cardEdgeAtHead (ρ : Fin 7 → Fin n)
    (i : Force.extend α (HeadSite.expanded (setupTheory Ω)) Γ)
    (col : Atoms.Equation.Instances Ω)
    (v : Pf Γ (valid (targetSite α) p) T)
    (k : Pf Γ (checkAt (ρ 1) (α 6)) e) (l : Pf Γ (checkAt (ρ 2) (α 8)) h) :
    Pf Γ (tr (targetSite α) p ρ (.mem 1 2)) (max (T+1313) (max e h)+12) := by
  have c := (Order.Compose.Joint.Ordinals.headClosed (setupTheory Ω)).map i
  have eqs := (orderInputs Ω).equality
  have E : Order.EqEnv Γ := ⟨c _ eqs.refl,c _ eqs.symm,c _ eqs.trans,c _ eqs.mem⟩
  have pair : Order.pairLaw n ∈ Γ := c _ (inputPairing _)
  have seed : closedAtInput NumberSetup.seed ∈ setupTheory Ω :=
    inductionKept (.tail _ (numberSeed _))
  have zero : Pf Γ (ex (empty 0)) 512 := Decide.NumberCases.obtainZero (get (c _ seed))
  have ax : closedAtInput Decide.CheckUnique.ax ∈ setupTheory Ω :=
    inductionKept (.tail _ (numbersKept List.mem_cons_self))
  have uq : Decide.CheckUnique.Small Γ :=
    Decide.CheckUnique.derive E (c _ (setupExt Ω)) (c _ ax)
  have m : Pf Γ (.mem (α 6) (α 8)) 950 := Force.carry i (groundCardEdge _)
  exact Force.pad (cardEdge ρ (Pinned.siteAt i (setupSite col)) E pair zero uq v m k l)
    (by unfold T; omega)

end Q5Bounds.Frontend.SetProof.Measure.Seed.Support
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingMeasureCardEdge

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeForceBundle
section



/-! # Citing a finite list of facts at one forcing condition

A bundle fixes the site, condition and assignment once. Its scope adds the
actual translated formulas to the ambient hypotheses. They can be cited at
height zero as often as needed. Simultaneous substitution costs the common
height once. When both sides fit the implication price, successive cuts
instead cost at most three steps per fact over the larger height.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Force
open Q5Bounds.Q5.Lower
open LaverWA0
open SetArithmetic (rename)
open GraphKit (depth)
open private renameId from Hub.CodeSetBlock
open private CodeInduction.Line.Ground.depth_bound from Hub.ClassCost

variable {n m r h d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p : Fin n} {ρ : Fin r → Fin n} {tests more : List (HF.Formula r)}
    {X : HF.Formula n} {f : Fin n → Fin m}

structure Bundle (Γ : List (HF.Formula n)) (w : Site n) (p : Fin n)
    (ρ : Fin r → Fin n) (tests : List (HF.Formula r)) (h : Nat) : Prop where
  lookup : ∀ a ∈ tests, Pf Γ (tr w p ρ a) h

namespace Bundle

def scope (Γ : List (HF.Formula n)) (w : Site n) (p : Fin n)
    (ρ : Fin r → Fin n) (tests : List (HF.Formula r)) : List (HF.Formula n) :=
  tests.map (tr w p ρ) ++ Γ

theorem enter (Γ : List (HF.Formula n)) (w : Site n) (p : Fin n)
    (ρ : Fin r → Fin n) (tests : List (HF.Formula r)) :
    extend id Γ (scope Γ w p ρ tests) := by
  intro a i
  rw [renameId]
  exact List.mem_append_right _ i

theorem assumptions (Γ : List (HF.Formula n)) (w : Site n) (p : Fin n)
    (ρ : Fin r → Fin n) (tests : List (HF.Formula r)) :
    Bundle (scope Γ w p ρ tests) w p ρ tests 0 :=
  ⟨fun _ i => get (List.mem_append_left _ (List.mem_map_of_mem (f:=tr w p ρ) i))⟩

theorem atIndex (b : Bundle Γ w p ρ tests h) (i : Fin tests.length) :
    Pf Γ (tr w p ρ (tests.get i)) h := b.lookup _ (List.get_mem tests i)

theorem append (b : Bundle Γ w p ρ tests h) (c : Bundle Γ w p ρ more e) :
    Bundle Γ w p ρ (tests ++ more) (max h e) := by
  constructor
  intro a i
  rcases List.mem_append.mp i with j | j
  · exact pad (b.lookup _ j) (le_max_left _ _)
  exact pad (c.lookup _ j) (le_max_right _ _)

theorem map (b : Bundle Γ w p ρ tests h) (i : extend f Γ Δ) :
    Bundle Δ (w.map f) (f p) (f ∘ ρ) tests h :=
  ⟨fun _ j => carryTr i (b.lookup _ j)⟩

theorem scopeMap (i : extend f Γ Δ) :
    extend f (scope Γ w p ρ tests) (scope Δ (w.map f) (f p) (f ∘ ρ) tests) := by
  intro z hz
  rcases List.mem_append.mp hz with j | j
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp j
    rw [tr,CodeInduction.Line.Ground.renameTranslate]
    exact List.mem_append_left _
      (List.mem_map_of_mem (f:=tr (w.map f) (f p) (f ∘ ρ)) hu)
  exact List.mem_append_right _ (i _ j)

/-- Discharge all citations with a single height charge, without a depth condition. -/
theorem cite (b : Bundle Γ w p ρ tests h) (body : Pf (scope Γ w p ρ tests) X d) :
    Pf Γ X (h+d) := by
  apply body.supplyAll le_rfl
  intro z hz
  rcases List.mem_append.mp hz with j | j
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp j
    exact b.lookup _ hu
  exact get j

theorem useFacts (b : Bundle Γ w p ρ tests h)
    (go : ∀ {Θ : List (HF.Formula n)}, extend id Γ Θ → Bundle Θ w p ρ tests 0 → Pf Θ X d) :
    Pf Γ X (h+d) := b.cite (go (enter Γ w p ρ tests) (assumptions Γ w p ρ tests))

theorem through (b : Bundle Γ w p ρ tests h)
    (body : Bundle (scope Γ w p ρ tests) w p ρ more d) :
    Bundle Γ w p ρ more (h+d) :=
  ⟨fun a i => b.cite (body.lookup a i)⟩

/-- A short body can be replayed below a much larger common height. -/
theorem cuts (b : Bundle Γ w p ρ tests h)
    (small : ∀ a ∈ tests, depth a ≤ B) (bound : depth X ≤ 2^253)
    (body : Pf (scope Γ w p ρ tests) X d) :
    Pf Γ X (max h d + 3*tests.length) := by
  induction tests generalizing d with
  | nil => exact pad body (by simp)
  | cons a rest ih =>
    have bs : Bundle Γ w p ρ rest h := ⟨fun z i => b.lookup z (.tail _ i)⟩
    have c : Pf (scope Γ w p ρ rest) (tr w p ρ a) h :=
      (b.lookup a List.mem_cons_self).weaken (fun _ i => List.mem_append_right _ i)
    have t : depth (tr w p ρ a) ≤ 86+4*depth a :=
      CodeInduction.Line.Ground.depth_bound a p w.carrier w.order w.names ρ
    have s := small a List.mem_cons_self
    have u : Pf (scope Γ w p ρ rest) X (max h d+3) := by
      apply (c.cut body).enlarge _ (by omega)
      simp only [price,depth,K]
      unfold B at s
      omega
    exact pad (ih bs (fun z i => small z (.tail _ i)) u) (by rw [List.length_cons]; omega)

/-- Keep the receipts for the common condition and all slots with their tests. -/
structure Ready (Γ : List (HF.Formula n)) (w : Site n) (p : Fin n)
    (ρ : Fin r → Fin n) (tests : List (HF.Formula r)) (h : Nat) : Prop
    extends Bundle Γ w p ρ tests h where
  live : Pf Γ (valid w p) T
  names : ∀ i, Pf Γ (named w (ρ i)) T

theorem Ready.map (b : Ready Γ w p ρ tests h) (i : extend f Γ Δ) :
    Ready Δ (w.map f) (f p) (f ∘ ρ) tests h :=
  ⟨b.toBundle.map i, carryValid i b.live, fun j => carry i (b.names j)⟩

theorem Ready.inScope (b : Ready Γ w p ρ tests h) :
    Ready (scope Γ w p ρ tests) w p ρ tests 0 :=
  ⟨assumptions Γ w p ρ tests, b.live.weaken (fun _ i => List.mem_append_right _ i),
    fun j => (b.names j).weaken (fun _ i => List.mem_append_right _ i)⟩

theorem Ready.force {φ : HF.Formula r} (b : Ready Γ w p ρ tests h)
    (a : Deriv tests φ k d) (room : k ≤ 4*2^220)
    (hyps : ∀ u ∈ tests, depth u ≤ 2^220) (laws : Laws Γ w) (large : 2*T ≤ h) :
    Pf Γ (tr w p ρ φ) (h+20*d) :=
  forceEquation a room hyps laws b.live b.names b.lookup large

end Bundle
end Q5Bounds.Frontend.SetProof.Force
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeForceBundle

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingMeasureComplete
section


/-! # Completeness of the seed measure

The separated set is first shown to lie in the measure by its image at
the seed. Its source equation gives a lower bound for every graph entry.
-/
noncomputable section

namespace Q5Bounds.Frontend.SetProof.Measure.Seed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Superhuge (subset both mapOn)
open SetArithmetic (rename)
open CodeInduction

variable {n m : Nat} {Γ : List (HF.Formula n)}
  {M D J s l k δ g c i a : Fin n}

private theorem underSlice (f : Pr Γ (sliced c D δ g) 24) :
    Pr (.mem 0 c.succ :: Γ.map (rename Fin.succ))
      (andF (.mem 0 D.succ) (inAll 0 δ.succ g.succ)) 51 := by
  have t := f.fresh.enlarge (show _ ≤ R by intersection_bound) le_rfl
  have u := t.left (by intersection_bound)
  exact ap (u.weaken (fun _ j => .tail _ j)) (take (d:=0) List.mem_cons_self)

private theorem fromSlice (f : Pr Γ (sliced c D δ g) 24) : Pr Γ (subset c D) 81 := by
  have t := (underSlice f).left (by intersection_bound)
  exact t.impI.allI.enlarge (by intersection_bound) le_rfl

private theorem atEntry (f : Pr Γ (sliced c D δ g) 24) (y : Pr Γ (.mem i δ) 64)
    (v : Pr Γ (entry g i a) 0) : Pr Γ (subset c a) 87 := by
  let Δ := HF.Formula.mem 0 c.succ :: Γ.map (rename Fin.succ)
  have j : Force.extend Fin.succ Γ Δ := fun _ r => .tail _ (List.mem_map_of_mem r)
  have t := (underSlice f).right (by intersection_bound)
  have u : Pr Δ (.imp (.mem i.succ δ.succ)
      (.all (.imp (entry g.succ.succ i.succ.succ 0) (.mem 1 0)))) 77 :=
    specialize t i.succ (by intersection_bound)
  have z := ap u (move j y)
  have b : Pr Δ (.imp (entry g.succ i.succ a.succ) (.mem 0 a.succ)) 80 :=
    specialize z a.succ (by intersection_bound)
  exact (ap b (move j v)).impI.allI.enlarge (by intersection_bound) le_rfl

private theorem allEntries (f : Pr Γ (sliced c D δ g) 24)
    (u : Pr Γ (indexed g δ) 48) : Pr Γ (belowEach c g) 97 := by
  let Δ := entry g.succ.succ 1 0 :: (Γ.map (rename Fin.succ)).map (rename Fin.succ)
  have e : Pr Δ (entry g.succ.succ 1 0) 0 := take List.mem_cons_self
  have s := u.fresh.fresh.enlarge (show _ ≤ R by intersection_bound) le_rfl
  have b := ap (s.weaken (fun _ j => .tail _ j)) e
  have j : Pr Δ (sliced c.succ.succ D.succ.succ δ.succ.succ g.succ.succ) 24 :=
    ((f.subst Fin.succ).subst Fin.succ).weaken (fun _ i => .tail _ i)
  have y := atEntry (i:=1) (a:=0) j (pad b (by decide)) e
  exact y.impI.allI.allI.enlarge (by intersection_bound) le_rfl

private theorem Has.toBound (h : Has Γ M D J s l)
    (u : Pr Γ (indexed g δ) 48) (t : Pr Γ (atEach g δ J s) 166)
    (f : Pr Γ (ex (traced 0 D.succ δ.succ g.succ J.succ s.succ)) 48) :
    Pr Γ (lowerBound M g) 304 := by
  let r := traced 0 D.succ δ.succ g.succ J.succ s.succ
  let Δ := r :: Γ.map (rename Fin.succ)
  have j : Force.extend Fin.succ Γ Δ := fun _ i => .tail _ (List.mem_map_of_mem i)
  have a : Pr Δ r 0 := take List.mem_cons_self
  unfold r at a
  have b := a.left (by intersection_bound)
  have z := a.right (by intersection_bound)
  have w := move j t
  rw [mapEach] at w
  have y := ap (ap z (h.map j).seed) w
  have mem := (h.map j).write (fromSlice b) y
  have ans := mem.andI (allEntries b (move j u)) (by intersection_bound)
  have out : Pr Δ (rename Fin.succ (lowerBound M g)) 256 :=
    pad (ans.exFresh (by intersection_bound)) (by decide)
  exact f.exE out (by intersection_bound) (by intersection_bound)

/-- Every genuine map to M on a member of k has a common lower bound in M. -/
theorem Has.complete (h : Has Γ M D J s l) (x : Pr Γ (intersection k M D J s) 0) :
    Pr Γ (Superhuge.complete M k) 1024 := by
  let Γ₁ := HF.Formula.mem 0 k.succ :: Γ.map (rename Fin.succ)
  have a : Pr Γ₁ (.mem 0 k.succ) 0 := take List.mem_cons_self
  have f := x.fresh.enlarge (show _ ≤ R by intersection_bound) le_rfl
  have y := ap (f.weaken (fun _ j => .tail _ j)) a
  let Γ₂ := mapOn 0 1 M.succ.succ :: Γ₁.map (rename Fin.succ)
  have b : Pr Γ₂ (mapOn 0 1 M.succ.succ) 0 := take List.mem_cons_self
  have t := y.fresh.enlarge (show _ ≤ R by intersection_bound) le_rfl
  have u := ap (t.weaken (fun _ j => .tail _ j)) b
  have v := ((h.fresh.push (.mem 0 k.succ)).fresh.push (mapOn 0 1 M.succ.succ))
  have z := v.toBound (g:=0) (δ:=1) (pad (u.left (by intersection_bound)) (by decide))
    (v.hitEach b) (pad (u.right (by intersection_bound)) (by decide))
  exact z.impI.allI.impI.allI.enlarge (by intersection_bound) (by decide)

end Q5Bounds.Frontend.SetProof.Measure.Seed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingMeasureComplete

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingMeasureCounted
section




/-! # From the indexed slice and an independent normality proof to the rank

The extra tests for normality precede the common inputs and have the
same seven slots U, k, l, M, D, trace and seed.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Seed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Superhuge (uncountableCardinal complete normal)
open Two (domain)
open GraphKit (depth)
open SetArithmetic (rename)
open CodeInduction

def cardInputs : List (HF.Formula 7) :=
  [.mem 1 2, uncountableCardinal 1, uncountableCardinal 2, domain 4 1 2]

def counted (Φ : List (HF.Formula 7)) :=
  Φ ++ (intersection 1 3 4 5 6 :: ((cardInputs ++ cutInputs) ++ laws 3 4 5 6 2))

theorem countedHas (Φ : List (HF.Formula 7)) : Has (counted Φ) 3 4 5 6 2 :=
  ⟨fun _ i => List.mem_append_right _ (.tail _ (List.mem_append_right _ i))⟩

theorem countedComplete (Φ : List (HF.Formula 7)) :
    Pr (counted Φ) (complete 3 1) 1024 :=
  (countedHas Φ).complete (take (List.mem_append_right _ List.mem_cons_self))

private theorem cardIn {v : HF.Formula 7} (i : v ∈ cardInputs) : v ∈ pairInputs :=
  List.mem_append_left [complete 3 1, normal 3 2] i

theorem countedDepth (Φ : List (HF.Formula 7))
    (sm : ∀ v ∈ Φ, depth v ≤ 512) : ∀ v ∈ counted Φ, depth v ≤ 512 := by
  intro v i
  rcases List.mem_append.mp i with h | h
  · exact sm v h
  rcases List.mem_cons.mp h with rfl | h
  · exact intersectionDepth ..
  apply traceDepth
  rcases List.mem_append.mp h with b | b
  · apply List.mem_append_left
    rcases List.mem_append.mp b with y | y
    · exact List.mem_append_left _ (cardIn y)
    exact List.mem_append_right _ y
  exact List.mem_append_right _ b

private theorem fromCounted (Φ : List (HF.Formula 7)) :
    ∀ v ∈ traceInputs, v ∈ complete 3 1 :: normal 3 2 :: counted Φ := by
  intro v i
  have main : ∀ v ∈ (cardInputs ++ cutInputs) ++ laws 3 4 5 6 2,
      v ∈ complete 3 1 :: normal 3 2 :: counted Φ :=
    fun _ j => .tail _ (.tail _ (List.mem_append_right _ (.tail _ j)))
  rcases List.mem_append.mp i with h | h
  · rcases List.mem_append.mp h with y | y
    · change v ∈ cardInputs ++ [complete 3 1, normal 3 2] at y
      rcases List.mem_append.mp y with b | b
      · exact main v (List.mem_append_left _ (List.mem_append_left _ b))
      exact List.mem_append_left (counted Φ) b
    exact main v (List.mem_append_left _ (List.mem_append_right _ y))
  exact main v (List.mem_append_right _ h)

/-- The last two measure clauses are proved separately, and each is cut
once into the ambient pair argument before forcing. -/
theorem countedAssembly (Φ : List (HF.Formula 7))
    (normality : Pr (counted Φ) (normal 3 2) 1024) :
    Pr (counted Φ) (conclusion 0) 1028 := by
  have c := (countedComplete Φ).weaken (Θ:=normal 3 2 :: counted Φ) (fun _ j => .tail _ j)
  have a := c.cut (assemble.weaken (fromCounted Φ))
  exact (normality.cut a).enlarge (by decide +kernel) (by decide)

end Q5Bounds.Frontend.SetProof.Measure.Seed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingMeasureCounted

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingMeasureNormal
section


/-! # Normality from a seed trace and graph fibers

For a large a and descending g, apply regression at s. Select the
fiber on a of the resulting index i. The transferred defining equation
puts s in the image of this fiber, so the measure test accepts it.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Seed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Superhuge (subset both mapOn)
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_and depth_rename)
open CodeInduction
open private Line.rename_and Line.rename_ex from Hub.ClassCost

variable {n m : Nat} {Γ : List (HF.Formula n)} {M D J s l a g i b : Fin n}

def fiberEquation (b a g i : Fin n) : HF.Formula n :=
  .all (both (.mem 0 b.succ) (andF (.mem 0 a.succ) (entry g.succ 0 i.succ)))

def fiberReceipt (J s a g i b : Fin n) : HF.Formula n :=
  andF (fiberEquation b a g i)
    (.imp (hit J s a) (.imp (traceIndex J s g i) (hit J s b)))

def fiber (D J s l : Fin n) : HF.Formula n :=
  .all (.all (.all (.imp (subset 2 D.succ.succ.succ)
    (.imp (mapOn 1 2 l.succ.succ.succ) (.imp (.mem 0 l.succ.succ.succ)
      (ex (fiberReceipt J.succ.succ.succ.succ s.succ.succ.succ.succ 3 2 1 0)))))))

def constantOn (b g i : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 b.succ) (entry g.succ 0 i.succ))

def hasFiber (M l a g i : Fin n) : HF.Formula n :=
  ex (andF (.mem i.succ l.succ) (andF (.mem 0 M.succ)
    (andF (subset 0 a.succ) (constantOn 0 g.succ i.succ))))

def hasIndex (M l a g : Fin n) : HF.Formula n :=
  ex (hasFiber M.succ l.succ a.succ g.succ 0)

macro "fiber_bound" : tactic =>
  `(tactic| (simp only [price,R,fiber,fiberReceipt,fiberEquation,constantOn,hasFiber,
     hasIndex,seedIndex,traceIndex,traceEntry,descends,mapOn,functional,entry,both,
     hit,subset,regOrderedDepth,depth_rename,depth_ex,depth_and,depth] <;> decide +kernel))

theorem fiberDepth (D J s l : Fin n) : depth (fiber D J s l) ≤ 512 := by
  fiber_bound

private theorem mapFiberReceipt (f : Fin n → Fin m) (J s a g i b : Fin n) :
    rename f (fiberReceipt J s a g i b) =
      fiberReceipt (f J) (f s) (f a) (f g) (f i) (f b) := by
  simp only [fiberReceipt,Line.rename_and,rename,mapHit,mapTraceIndex]
  rfl

theorem mapFiber (f : Fin n → Fin m) (D J s l : Fin n) :
    rename f (fiber D J s l) = fiber (f D) (f J) (f s) (f l) := by
  simp only [fiber,Line.rename_ex,rename,mapSub,mapOnRename,mapFiberReceipt]
  rfl

private theorem fiberAt (v : Pr Γ (fiber D J s l) 0) (ad : Pr Γ (subset a D) 51)
    (m : Pr Γ (mapOn g a l) 0) (z : Pr Γ (.mem i l) 24) :
    Pr Γ (ex (fiberReceipt J.succ s.succ a.succ g.succ i.succ 0)) 54 := by
  have x := specialize v a (by fiber_bound)
  simp only [rename,Line.rename_ex,mapSub,mapOnRename,mapFiberReceipt] at x
  have y := specialize x g (by fiber_bound)
  simp only [rename,Line.rename_ex,mapSub,mapOnRename,mapFiberReceipt] at y
  have w := specialize y i (by fiber_bound)
  simp only [rename,Line.rename_ex,mapSub,mapOnRename,mapFiberReceipt] at w
  exact ap (ap (ap w ad) m) z

private theorem fiberParts (v : Pr Γ (fiberEquation b a g i) 24) :
    Pr Γ (subset b a) 96 ∧ Pr Γ (constantOn b g i) 96 := by
  let Δ := HF.Formula.mem 0 b.succ :: Γ.map (rename Fin.succ)
  have t : Pr (Γ.map (rename Fin.succ))
      (both (.mem 0 b.succ) (andF (.mem 0 a.succ) (entry g.succ 0 i.succ))) 26 :=
    v.fresh.enlarge (by fiber_bound) le_rfl
  have x : Pr Δ (.mem 0 b.succ) 0 := take List.mem_cons_self
  have u := ap ((t.left (by fiber_bound)).weaken (fun _ h => .tail _ h)) x
  have y := u.left (by fiber_bound)
  have z := u.right (by fiber_bound)
  exact ⟨y.impI.allI.enlarge (by fiber_bound) (by decide),
    z.impI.allI.enlarge (by fiber_bound) (by decide)⟩

private theorem Has.selectFiber (h : Has Γ M D J s l) (v : Pr Γ (fiber D J s l) 0)
    (ad : Pr Γ (subset a D) 51) (m : Pr Γ (mapOn g a l) 0) (ha : Pr Γ (hit J s a) 51)
    (w : Pr Γ (andF (.mem i l) (traceIndex J s g i)) 0) :
    Pr Γ (hasFiber M l a g i) 320 := by
  have z := w.left (by fiber_bound)
  have u := fiberAt v ad m z
  let q := fiberReceipt J.succ s.succ a.succ g.succ i.succ 0
  let Δ := q :: Γ.map (rename Fin.succ)
  have e : Force.extend Fin.succ Γ Δ := fun _ t => .tail _ (List.mem_map_of_mem t)
  have r : Pr Δ q 0 := take List.mem_cons_self
  obtain ⟨ba,constant⟩ := fiberParts (r.left (by fiber_bound))
  have p := move e ha
  have x := move e (w.right (by fiber_bound))
  rw [mapHit] at p
  rw [mapTraceIndex] at x
  have hb := ap (ap (r.right (by fiber_bound)) p) x
  have bm := (h.map e).write (subTrans ba (move e ad)) hb
  have out := (move e z).andI
    (bm.andI (ba.andI constant (by fiber_bound)) (by fiber_bound)) (by fiber_bound)
  exact pad (u.exE (q:=hasFiber M l a g i)
    (out.exFresh (by fiber_bound)) (by fiber_bound) (by fiber_bound)) (by decide)

private theorem Has.selectIndex (h : Has Γ M D J s l) (r : Pr Γ (regression D J s l) 0)
    (f : Pr Γ (fiber D J s l) 0) (am : Pr Γ (.mem a M) 0)
    (m : Pr Γ (mapOn g a l) 0) (d : Pr Γ (descends g) 0) :
    Pr Γ (hasIndex M l a g) 384 := by
  obtain ⟨ad,ha⟩ := h.read am
  have x := regressionAt r ad m d ha
  let q := andF (.mem 0 l.succ) (traceIndex J.succ s.succ g.succ 0)
  let Δ := q :: Γ.map (rename Fin.succ)
  have e : Force.extend Fin.succ Γ Δ := fun _ t => .tail _ (List.mem_map_of_mem t)
  have u := move e ha
  have v := move e f
  have z := move e m
  rw [mapHit] at u
  rw [mapFiber] at v
  rw [mapOnRename] at z
  have out := (h.map e).selectFiber (i:=0) (a:=a.succ) v (move e ad) z u (take List.mem_cons_self)
  exact pad (x.exE (q:=hasIndex M l a g)
    (out.exFresh (by fiber_bound)) (by fiber_bound) (by fiber_bound)) (by decide)

/-- Normality at the same M and l used for the ultrafilter and fineness. -/
theorem Has.normal (h : Has Γ M D J s l) (r : Pr Γ (regression D J s l) 0)
    (f : Pr Γ (fiber D J s l) 0) : Pr Γ (Superhuge.normal M l) 1024 := by
  let Δ := HF.Formula.mem 0 M.succ :: Γ.map (rename Fin.succ)
  let Θ := descends 0 :: mapOn 0 1 l.succ.succ :: Δ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ Δ := fun _ t => .tail _ (List.mem_map_of_mem t)
  have j : Force.extend Fin.succ Δ Θ :=
    fun _ t => .tail _ (.tail _ (List.mem_map_of_mem t))
  have a : Pr Θ (.mem 1 M.succ.succ) 0 := take (.tail _ (.tail _ List.mem_cons_self))
  have m : Pr Θ (mapOn 0 1 l.succ.succ) 0 := take (.tail _ List.mem_cons_self)
  have d : Pr Θ (descends 0) 0 := take List.mem_cons_self
  have x := move j (move i r)
  have y := move j (move i f)
  rw [mapRegression,mapRegression] at x
  rw [mapFiber,mapFiber] at y
  have u := ((h.map i).map j).selectIndex x y a m d
  exact u.impI.impI.allI.impI.allI.enlarge (by fiber_bound) (by decide)

end Q5Bounds.Frontend.SetProof.Measure.Seed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingMeasureNormal

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingMeasureRank
section



/-! # Both measure clauses and both reflections from the fixed trace tests -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Seed
open Q5Bounds.Q5.Lower
open LaverWA0
open GraphKit (depth)

def normalTests : List (HF.Formula 7) := [regression 4 5 6 2, fiber 4 5 6 2]
def rankInputs := counted normalTests

private theorem smallNormal : ∀ v ∈ normalTests, depth v ≤ 512 := by
  intro v i
  rcases List.mem_cons.mp i with rfl | t
  · exact regressionDepth ..
  obtain rfl := List.mem_singleton.mp t
  exact fiberDepth ..

theorem rankInputsDepth : ∀ v ∈ rankInputs, depth v ≤ 512 :=
  countedDepth normalTests smallNormal

theorem rankNormal : Pr rankInputs (Superhuge.normal 3 2) 1024 :=
  (countedHas normalTests).normal (take List.mem_cons_self) (take (.tail _ List.mem_cons_self))

theorem rankAssembly : Pr rankInputs (conclusion 0) 1028 :=
  countedAssembly normalTests rankNormal

end Q5Bounds.Frontend.SetProof.Measure.Seed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingMeasureRank

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingMeasureSupport
section



/-! # The rank conclusion from the slice equation and closed equality laws

No graph support hypothesis occurs in the reduced slice.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Seed.Support
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Superhuge (mapOn)
open GraphKit (depth)
open SetArithmetic (rename)
open CodeInduction
variable {n : Nat} {Γ : List (HF.Formula n)} {k M D J s : Fin n}

def test (k M D J s : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 k.succ) (.all (.imp (mapOn 0 1 M.succ.succ)
    (ex (traced 0 D.succ.succ.succ 2 1 J.succ.succ.succ s.succ.succ.succ)))))

theorem Env.restore (h : Env Γ) (x : Pr Γ (test k M D J s) 0) :
    Pr Γ (intersection k M D J s) 751 := by
  let Δ := HF.Formula.mem 0 k.succ :: Γ.map (rename Fin.succ)
  have a : Pr Δ (.mem 0 k.succ) 0 := take List.mem_cons_self
  have f := x.fresh.enlarge (show _ ≤ R by intersection_bound) le_rfl
  have y := ap (f.weaken (fun _ j => .tail _ j)) a
  let Θ := mapOn 0 1 M.succ.succ :: Δ.map (rename Fin.succ)
  have b : Pr Θ (mapOn 0 1 M.succ.succ) 0 := take List.mem_cons_self
  have t := y.fresh.enlarge (show _ ≤ R by intersection_bound) le_rfl
  have u := ap (t.weaken (fun _ j => .tail _ j)) b
  have h' : Env Θ := (h.next (.mem 0 k.succ)).next (mapOn 0 1 M.succ.succ)
  have out := (h'.indices b).andI u (by intersection_bound)
  exact out.impI.allI.impI.allI.enlarge (by intersection_bound) le_rfl

def equality : List (HF.Formula 7) :=
  [Order.closed 7 Order.eqRefl, Order.closed 7 Order.eqSymm,
   Order.closed 7 Order.eqTrans, Order.closed 7 Order.eqMem]

def rest : List (HF.Formula 7) := (cardInputs ++ cutInputs) ++ laws 3 4 5 6 2
def reduced := equality ++ (normalTests ++ (test 1 3 4 5 6 :: rest))

theorem eqAtReduced : Env reduced :=
  ⟨List.mem_cons_self,.tail _ List.mem_cons_self,.tail _ (.tail _ List.mem_cons_self),
    .tail _ (.tail _ (.tail _ List.mem_cons_self))⟩

theorem reducedDepth : ∀ v ∈ reduced, depth v ≤ 512 := by
  intro v i
  rcases List.mem_append.mp i with e | e
  · have t : ∀ x ∈ equality, depth x ≤ 512 := by
      simp only [equality,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
        implies_true,and_true]
      decide +kernel
    exact t v e
  rcases List.mem_append.mp e with j | j
  · exact rankInputsDepth v (List.mem_append_left _ j)
  rcases List.mem_cons.mp j with rfl | b
  · unfold test
    intersection_bound
  exact rankInputsDepth v (List.mem_append_right _ (.tail _ b))

theorem reducedAssembly : Pr reduced (conclusion 0) 1031 := by
  have h := eqAtReduced.restore (k:=1) (M:=3) (D:=4) (J:=5) (s:=6)
    (take (List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)))
  have i : ∀ v ∈ rankInputs, v ∈ intersection 1 3 4 5 6 :: reduced := by
    intro v hv
    rcases List.mem_append.mp hv with e | e
    · exact .tail _ (List.mem_append_right _ (List.mem_append_left _ e))
    rcases List.mem_cons.mp e with rfl | t
    · exact List.mem_cons_self
    exact .tail _ (List.mem_append_right _ (List.mem_append_right _ (.tail _ t)))
  exact (h.cut (rankAssembly.weaken i)).enlarge (by decide +kernel) le_rfl

end Q5Bounds.Frontend.SetProof.Measure.Seed.Support
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingMeasureSupport

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingMeasureSite
section




/-! # The twenty measure tests over a site supporting forced equality

The four equality sentences in the ordinary derivation use no slots.
Their forced proofs are uniform in the seven chosen names.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Seed.Support
open Q5Bounds.Q5.Lower
open LaverWA0
open GraphKit (depth)
open Force (Pf tr T Site)
open Search.Reflection
open private Force.trRename from Hub.CodeSiteTagRank

variable {n m h : Nat} {Γ : List (HF.Formula n)} {w : Site n} {p : Fin n}

def siteTests : List (HF.Formula 7) := normalTests ++ (test 1 3 4 5 6 :: rest)

theorem siteDepth : ∀ v ∈ siteTests, depth v ≤ 512 :=
  fun v i => reducedDepth v (List.mem_append_right _ i)

section
attribute [local irreducible] Force.tr

theorem trClosed (ρ : Fin m → Fin n) (v : HF.Formula 0) :
    tr w p ρ (Order.closed m v) = tr w p Fin.elim0 v := by
  rw [Order.closed, Force.trRename,
    show ρ ∘ Fin.elim0 = (Fin.elim0 : Fin 0 → Fin n) from funext (fun i => i.elim0)]

theorem siteEqualities (ρ : Fin 7 → Fin n) (A : Foundation.Data Γ w)
    (valid : Pf Γ (Force.valid w p) T) (enough : T+712 ≤ h) :
    ∀ v ∈ equality, Pf Γ (tr w p ρ v) h := by
  intro v i
  simp only [equality,List.mem_cons,List.not_mem_nil,or_false] at i
  rcases i with rfl | rfl | rfl | rfl <;> rw [trClosed]
  · exact Force.pad (ForcedUnique.refl A valid) (le_trans (by decide) enough)
  · exact Force.pad (ForcedUnique.symm A p) (le_trans (by decide) enough)
  · exact Force.pad (ForcedUnique.trans A p) (le_trans (by decide) enough)
  · exact Force.pad (ForcedUnique.mem A p) enough

end

open SetArithmetic (rename)
open Force (Bundle)
open CodeInduction
open private Line.Ground.depth_bound from Hub.ClassCost

variable {ρ : Fin 7 → Fin n}

theorem siteTestCount : siteTests.length = 20 := by rfl

private abbrev startHeight := T+80*2^220+80

/-- Supply the four closed equality laws without any test involving a fresh slot. -/
theorem siteRankBody (A : Foundation.Data Γ w) (b : Bundle.Ready Γ w p ρ siteTests 0) :
    Pf Γ (tr w p (fun _ => ρ 0) inRank) (2*T) := by
  have inputs : ∀ v ∈ reduced, Pf Γ (tr w p ρ v) startHeight := by
    intro v i
    rcases List.mem_append.mp i with e | e
    · exact siteEqualities ρ A b.live (by decide) v e
    exact Force.pad (b.lookup v e) (Nat.zero_le _)
  have t := Force.forceFromBound (cap:=2^220) (base:=startHeight) (by decide) (by decide)
    (Force.persistBound (by decide) (by decide)) (Force.dneBound (by decide) le_rfl)
    reducedAssembly le_rfl (fun v i => (reducedDepth v i).trans (by decide))
    A.order b.live b.names inputs le_rfl
  have eq : conclusion (0 : Fin 7) = rename (fun _ : Fin 1 => 0) inRank := by
    rw [inRank,← conclusion_exact,conclusion_map]
  rw [eq,Force.tr,Line.Ground.translateRename] at t
  exact Force.pad t (by decide)

theorem siteRankByCuts (A : Foundation.Data Γ w) (b : Bundle.Ready Γ w p ρ siteTests h)
    (enough : 2*T ≤ h) :
    Pf Γ (tr w p (fun _ => ρ 0) inRank) (h+60) := by
  have a : Foundation.Data (Bundle.scope Γ w p ρ siteTests) w :=
    A.map (Bundle.enter Γ w p ρ siteTests)
  have bound : depth (tr w p (fun _ => ρ 0) inRank) ≤ 2^253 := by
    have t := Line.Ground.depth_bound inRank p w.carrier w.order w.names (fun _ => ρ 0)
    exact t.trans ((Nat.add_le_add_left (Nat.mul_le_mul_left 4 rankDepth) 86).trans (by decide))
  have c := b.toBundle.cuts (fun v i => (siteDepth v i).trans (by decide)) bound
    (siteRankBody a b.inScope)
  rw [siteTestCount, max_eq_left enough] at c
  exact c

/-- Compatibility with the original bound. Use `siteRankByCuts` for the tighter cost. -/
theorem siteRank (ρ : Fin 7 → Fin n) (A : Foundation.Data Γ w)
    (valid : Pf Γ (Force.valid w p) T) (live : ∀ i, Pf Γ (Force.named w (ρ i)) T)
    (inputs : ∀ v ∈ siteTests, Pf Γ (tr w p ρ v) h) (enough : 2*T ≤ h) :
    Pf Γ (tr w p (fun _ => ρ 0) inRank) (h+20620) :=
  Force.pad (siteRankByCuts (ρ:=ρ) (p:=p) A ⟨⟨inputs⟩, valid, live⟩ enough) (by omega)

end Q5Bounds.Frontend.SetProof.Measure.Seed.Support
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingMeasureSite

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingMeasureResidual
section





/-! # Eighteen independent tests for the rank conclusion

The head supplies the cardinal comparison on the actual two check names.
In the context of the remaining tests, derive upward closure from the
complement slice and reflection. The proofs use one condition throughout.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Seed.Support
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open GraphKit (depth)
open Force (Pf T Site tr checkAt pad Bundle)
open Pinned (targetSite)
open Prepared.Bearing CodeInduction
open private Line.Ground.depth_bound from Hub.ClassCost
open Superhuge (uncountableCardinal)
open Two (domain)

variable {n h : Nat} {Γ : List (HF.Formula n)} {w : Site n}
  {p : Fin n} {ρ : Fin 7 → Fin n} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}

def residual : List (HF.Formula 7) :=
  normalTests ++ [test 1 3 4 5 6, uncountableCardinal 1, uncountableCardinal 2, domain 4 1 2]
  ++ cutInputs ++ [defines 3 4 5 6, hit 5 6 4, reflects 4 5 6, enumerates 5 6 2,
    slice .meet 4 5 6 2, slice .complement 4 5 6 2, slice .cone 4 5 6 2]

theorem residualCount : residual.length = 18 := by rfl

private theorem cover (v : HF.Formula 7) (i : v ∈ siteTests) :
    v = .mem 1 2 ∨ v = monotone 4 5 6 ∨ v ∈ residual := by
  simp only [siteTests,rest,cardInputs,laws,residual,List.mem_append,List.mem_cons,
    List.not_mem_nil,or_false] at i ⊢
  tauto

private theorem includeTests : residual ⊆ siteTests := by
  intro v i
  simp only [siteTests,rest,cardInputs,laws,residual,List.mem_append,List.mem_cons,
    List.not_mem_nil,or_false] at i ⊢
  tauto

private theorem upward : Pr residual (monotone 4 5 6) 232 := by
  apply monotoneOfComplement (l:=2)
  · exact take (List.mem_append_right _ (.tail _ (.tail _ List.mem_cons_self)))
  exact take (List.mem_append_right _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))

private def withEdge := HF.Formula.mem 1 2 :: residual

theorem residualRank (a : Foundation.Data Γ w)
    (b : Bundle.Ready Γ w p ρ residual h) (c : Pf Γ (tr w p ρ (.mem 1 2)) h)
    (enough : 2*T+4700 ≤ h) :
    Pf Γ (tr w p (fun _ => ρ 0) inRank) (h+57) := by
  let V := Bundle.scope Γ w p ρ withEdge
  have j := Bundle.enter Γ w p ρ withEdge
  have e : Foundation.Data V w := a.map j
  have size : ∀ v ∈ residual, depth v ≤ 512 := fun v i => siteDepth v (includeTests i)
  have big : Bundle.Ready Γ w p ρ withEdge h := by
    refine ⟨⟨fun v i => ?_⟩, b.live, b.names⟩
    rcases List.mem_cons.mp i with rfl | k
    · exact c
    exact b.lookup v k
  let low : Bundle.Ready V w p ρ residual (2*T) :=
    ⟨⟨fun v i => Force.pad (big.inScope.lookup v (.tail _ i)) (Nat.zero_le _)⟩, big.inScope.live, big.inScope.names⟩
  have mon := low.force upward le_rfl (fun v i => (size v i).trans (by decide)) e.order le_rfl

  have adj : Bundle.Ready V w p ρ siteTests (2*T+4640) := by
    refine ⟨⟨fun v i => ?_⟩, low.live, low.names⟩
    rcases cover v i with rfl | rfl | k
    · exact Force.pad (big.inScope.lookup _ List.mem_cons_self) (Nat.zero_le _)
    · exact mon
    exact Force.pad (low.lookup v k) (by omega)
  have bound : depth (tr w p (fun _ => ρ 0) inRank) ≤ 2^253 := by
    have t := Line.Ground.depth_bound inRank p w.carrier w.order w.names (fun _ => ρ 0)
    exact t.trans ((Nat.add_le_add_left (Nat.mul_le_mul_left 4 rankDepth) 86).trans (by decide))
  have r := big.toBundle.cuts (by
    intro v i
    rcases List.mem_cons.mp i with rfl | k
    · exact of_decide_eq_true rfl
    exact (size v k).trans (by decide)) bound (siteRankByCuts e adj (by decide))
  rw [max_eq_left enough] at r
  exact r

theorem rankAtHead (i : Force.extend α (HeadSite.expanded (setupTheory Ω)) Γ)
    (col : Atoms.Equation.Instances Ω)
    (b : Bundle.Ready Γ (targetSite α) p ρ residual h)
    (k : Pf Γ (checkAt (ρ 1) (α 6)) (h-12)) (l : Pf Γ (checkAt (ρ 2) (α 8)) (h-12))
    (enough : 2*T+4700 ≤ h) :
    Pf Γ (tr (targetSite α) p (fun _ => ρ 0) inRank) (h+57) :=
  residualRank (Pinned.siteAt i (setupSite col)) b
    (Force.pad (cardEdgeAtHead ρ i col b.live k l) (by unfold T at *; omega)) enough

end Q5Bounds.Frontend.SetProof.Measure.Seed.Support
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingMeasureResidual

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingMeasureSelection
section




/-! # Selecting the domain and the measure from bounding levels

Separation at a level L returns a name X with the extra conjunct A ∈ L
in its membership test. If L covers the subsets of the indicated set,
that conjunct follows from the other tests. The same derivation works
for both the order-type filter and the seed filter. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Seed.Support.Pick
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open GraphKit (depth depth_and depth_rename)
open Force (Pf T Site tr Bundle)
open Search.Reflection.Operation.Forward.Joint
open SetArithmetic (rename two)
open CodeInduction
open Superhuge (both subset)
open Two (orderType domain)
open private Line.rename_and from Hub.ClassCost
open private Force.trRename from Hub.CodeSiteTagRank

def covers : HF.Formula 2 := .all (.imp (subset 0 2) (.mem 0 1))

def filterOn (Q : HF.Formula 5) : HF.Formula 5 := andF (subset 0 1) Q

private def over : HF.Formula 6 := rename (two 1 2) covers

private def inputs (Q : HF.Formula 5) : List (HF.Formula 6) :=
  [.all (Select.iffAt (filterOn Q)), over]

private def exactLaw (Q : HF.Formula 5) : HF.Formula 6 :=
  .all (both (.mem 0 1) (rename RawSeparate.indices (filterOn Q)))

private theorem smallFilter {Q : HF.Formula 5} (d : depth Q ≤ 180) :
    depth (filterOn Q) ≤ 210 := by
  simp only [filterOn, depth_and, subset, depth]
  omega

private theorem deduct {Q : HF.Formula 5} (d : depth Q ≤ 180) :
    Pr (inputs Q) (exactLaw Q) 120 := by
  let P := rename RawSeparate.indices (filterOn Q)
  let Γ := (inputs Q).map (rename Fin.succ)
  have s : depth P ≤ 210 := by unfold P; rw [depth_rename]; exact smallFilter d
  have z : price (both (.mem 0 1) (andF (.mem 0 2) P)) ≤ R := by
    apply cost; simp only [both,depth_and,depth]; omega
  have s' : price (andF (.mem 0 2) P) ≤ R := by
    apply cost; simp only [depth_and,depth]; omega
  have a : Pr (inputs Q) (.all (Select.iffAt (filterOn Q))) 0 := take List.mem_cons_self
  have b : Pr (inputs Q) (.all (.imp (subset 0 3) (.mem 0 2))) 0 :=
    take (.tail _ List.mem_cons_self)
  have t : Pr Γ (both (.mem 0 1) (andF (.mem 0 2) P)) 2 :=
    a.fresh.enlarge (max_le le_rfl (cost (by
      change depth (.all (both (.mem 0 1) (andF (.mem 0 2) P))) ≤ 1024
      simp only [both,depth_and,depth]; omega))) le_rfl
  have u : Pr Γ (.imp (subset 0 3) (.mem 0 2)) 2 :=
    b.fresh.enlarge (max_le le_rfl (cost (by decide))) le_rfl
  have l : Pr Γ (.imp (.mem 0 1) P) 53 := by
    have m : Pr (.mem 0 1 :: Γ) (.mem 0 1) 0 := take List.mem_cons_self
    have h := ap ((t.left z).weaken (fun _ i => .tail _ i)) m
    exact (h.right s').impI.enlarge (by simp only [price,depth,R]; omega) le_rfl
  have r : Pr Γ (.imp P (.mem 0 1)) 52 := by
    have h : Pr (P :: Γ) P 0 := take List.mem_cons_self
    have sub : Pr (P :: Γ) (subset 0 3) 24 := by
      have h' : Pr (P :: Γ) (andF (subset 0 3) (rename RawSeparate.indices Q)) 0 := by
        unfold P filterOn at h
        rw [Line.rename_and] at h
        exact h
      exact h'.left (by
        apply cost; rw [depth_and,depth_rename]
        simp only [subset,depth]; omega)
    have mem := ap (u.weaken (fun _ i => .tail _ i)) sub
    have c := ap ((t.right z).weaken (fun _ i => .tail _ i)) (mem.andI h s')
    exact c.impI.enlarge (by simp only [price,depth,R]; omega) le_rfl
  have bothLaw := l.andI r (cost (by simp only [depth_and,depth]; omega))
  exact bothLaw.allI.enlarge (by simp only [price,depth,depth_and,R]; omega) (by decide)

variable {n h : Nat} {Γ : List (HF.Formula n)} {w : Site n}
    {p x : Fin n} {τ : Fin 5 → Fin n} {ρ : Fin 7 → Fin n}

attribute [local irreducible] Force.tr

private theorem removeLevel {Q : HF.Formula 5} (d : depth Q ≤ 180)
    (laws : Force.Laws Γ w) (live : Pf Γ (Force.valid w p) T)
    (names : ∀ i, Pf Γ (Force.named w (Fin.cases x τ i)) T)
    (a : Pf Γ (Select.frozen w x τ (filterOn Q)) 0)
    (b : Pf Γ (tr w p (two (τ 0) (τ 1)) covers) h)
    (enough : 2*T ≤ h) :
    Pf Γ (tr w p (Fin.cases x τ) (exactLaw Q)) (h+2400) := by
  have sm := (smallFilter d).trans (show 210 ≤ 900 by decide)
  have t := Select.frozenAt sm a (Force.sameContext Γ) live
  have e : Bundle.Ready Γ w p (Fin.cases x τ) (inputs Q) h := by
    refine ⟨⟨fun u i => ?_⟩,live,names⟩
    simp only [inputs,List.mem_cons,List.not_mem_nil,or_false] at i
    rcases i with rfl | rfl
    · exact Force.pad t (le_trans (by decide) enough)
    rw [over,Force.trRename]
    have eq : Fin.cases x τ ∘ two 1 2 = two (τ 0) (τ 1) :=
      SetArithmetic.two_map ..
    rw [eq]
    exact b
  apply e.force (deduct d) le_rfl _ laws enough
  intro u i
  simp only [inputs,List.mem_cons,List.not_mem_nil,or_false] at i
  rcases i with rfl | rfl
  · have c := Select.smallIff sm
    rw [depth]
    omega
  decide

def domainQ : HF.Formula 5 := orderType 0 2
def seedQ : HF.Formula 5 := hit 2 3 0

theorem domainSmall : depth domainQ ≤ 180 := by decide +kernel
theorem seedSmall : depth seedQ ≤ 180 := (hitDepth ..).trans (by decide)

def args (L a b c : Fin n) : Fin 5 → Fin n :=
  Fin.cases L (Fin.cases a (Fin.cases b (Fin.cases c (fun _ => L))))

def domainArgs (L : Fin n) (ρ : Fin 7 → Fin n) := args L (ρ 2) (ρ 1) L
def seedArgs (L : Fin n) (ρ : Fin 7 → Fin n) := args L (ρ 4) (ρ 5) (ρ 6)

open SetArithmetic (three three_map)

private def four (a b c d : Fin n) : Fin 4 → Fin n := Fin.cases a (three b c d)

private theorem fourMap {m} (f : Fin n → Fin m) (a b c d : Fin n) :
    f ∘ four a b c d = four (f a) (f b) (f c) (f d) := by
  unfold four
  rw [← three_map]
  exact funext (Fin.cases rfl fun _ => rfl)

private theorem exactDomain :
    exactLaw domainQ = rename (three 0 3 2) (domain 0 1 2) := by rfl

private theorem exactSeed :
    exactLaw seedQ = rename (four 0 2 3 4) (defines 0 1 2 3) := by
  simp only [exactLaw,both,defines,filterOn,seedQ,Line.rename_and,rename,mapSub,mapHit]
  rfl

theorem domainAt {L : Fin n}
    (laws : Force.Laws Γ w) (live : Pf Γ (Force.valid w p) T)
    (names : ∀ i, Pf Γ (Force.named w (ρ i)) T)
    (level : Pf Γ (Force.named w L) T)
    (a : Pf Γ (Select.frozen w (ρ 4) (domainArgs L ρ) (filterOn domainQ)) 0)
    (b : Pf Γ (tr w p (two L (ρ 2)) covers) h)
    (enough : 2*T ≤ h) :
    Pf Γ (tr w p ρ (domain 4 1 2)) (h+2400) := by
  have slots : ∀ i, Pf Γ (Force.named w (Fin.cases (ρ 4) (domainArgs L ρ) i)) T :=
    Fin.cases (names 4) (Fin.cases level (Fin.cases (names 2) (Fin.cases (names 1)
      (Fin.cases level (fun _ => level)))))
  have c := removeLevel domainSmall laws live slots a b enough
  rw [exactDomain,Force.trRename,three_map] at c
  rw [show domain (4 : Fin 7) 1 2 = rename (three 4 1 2) (domain 0 1 2) from rfl,
      Force.trRename,three_map]
  exact c

theorem measureAt {L : Fin n}
    (laws : Force.Laws Γ w) (live : Pf Γ (Force.valid w p) T)
    (names : ∀ i, Pf Γ (Force.named w (ρ i)) T)
    (level : Pf Γ (Force.named w L) T)
    (a : Pf Γ (Select.frozen w (ρ 3) (seedArgs L ρ) (filterOn seedQ)) 0)
    (b : Pf Γ (tr w p (two L (ρ 4)) covers) h)
    (enough : 2*T ≤ h) :
    Pf Γ (tr w p ρ (defines 3 4 5 6)) (h+2400) := by
  have slots : ∀ i, Pf Γ (Force.named w (Fin.cases (ρ 3) (seedArgs L ρ) i)) T :=
    Fin.cases (names 3) (Fin.cases level (Fin.cases (names 4) (Fin.cases (names 5)
      (Fin.cases (names 6) (fun _ => level)))))
  have c := removeLevel seedSmall laws live slots a b enough
  rw [exactSeed,Force.trRename,fourMap] at c
  have e : defines (3 : Fin 7) 4 5 6 = rename (four 3 4 5 6) (defines 0 1 2 3) := by
    simp only [defines,both,Line.rename_and,rename,mapSub,mapHit]
    rfl
  rw [e,Force.trRename,fourMap]
  exact c

end Q5Bounds.Frontend.SetProof.Measure.Seed.Support.Pick
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingMeasureSelection

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingMeasureChosen
section



/-! # Two ground selections in the seven-name rank argument

The list below omits the domain and measure equations. Each equation
comes from a single selection made in the ground proof. Its support is
the live bounding level and a proof that the level covers all subsets
of the chosen set at the condition in question.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Seed.Support.Pick
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open GraphKit (depth)
open Force (Pf T Site tr Bundle checkAt)
open Search.Reflection.Operation
open Search.Reflection.Operation.Forward.Joint
open Prepared.Bearing
open Pinned (targetSite)
open SetArithmetic (rename two)
open Superhuge (uncountableCardinal)
open Two (domain)
open CodeInduction
open private Line.rename_comp from Hub.ClassCost


variable {n m h d : Nat} {Γ : List (HF.Formula n)} {w : Site n}
    {p L R : Fin n} {ρ : Fin 7 → Fin n} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}

def remaining : List (HF.Formula 7) :=
  normalTests ++ [test 1 3 4 5 6, uncountableCardinal 1, uncountableCardinal 2] ++ cutInputs ++
  [hit 5 6 4, reflects 4 5 6, enumerates 5 6 2,
    slice .meet 4 5 6 2, slice .complement 4 5 6 2, slice .cone 4 5 6 2]

theorem remainingCount : remaining.length = 16 := by rfl

private theorem divide (v : HF.Formula 7) (j : v ∈ residual) :
    v = domain 4 1 2 ∨ v = defines 3 4 5 6 ∨ v ∈ remaining := by
  simp only [residual,remaining,List.mem_append,List.mem_cons,
    List.not_mem_nil,or_false] at j ⊢
  tauto

/-- Both selections can be reopened after extending the context. -/
structure Selections (Γ : List (HF.Formula n)) (w : Site n) (ρ : Fin 7 → Fin n)
    (L R : Fin n) : Prop where
  left : Pf Γ (Force.named w L) T
  right : Pf Γ (Force.named w R) T
  dom : Pf Γ (Select.frozen w (ρ 4) (domainArgs L ρ) (filterOn domainQ)) 0
  measure : Pf Γ (Select.frozen w (ρ 3) (seedArgs R ρ) (filterOn seedQ)) 0

theorem argsMap (f : Fin n → Fin m) (l a b c : Fin n) :
    f ∘ args l a b c = args (f l) (f a) (f b) (f c) := by
  exact funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl))))

theorem Selections.map {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    (z : Selections Γ w ρ L R) (j : Force.extend f Γ Δ) :
    Selections Δ (w.map f) (f ∘ ρ) (f L) (f R) := by
  have a := Force.carry j z.dom
  have b := Force.carry j z.measure
  rw [Select.frozenMap,domainArgs,argsMap] at a
  rw [Select.frozenMap,seedArgs,argsMap] at b
  exact ⟨Force.carry j z.left,Force.carry j z.right,a,b⟩

attribute [local irreducible] Force.tr

theorem rankSelected (i : Force.extend α (HeadSite.expanded (setupTheory Ω)) Γ)
    (col : Atoms.Equation.Instances Ω)
    (z : Selections Γ (targetSite α) ρ L R)
    (b : Bundle.Ready Γ (targetSite α) p ρ remaining h)
    (ls : Pf Γ (tr (targetSite α) p (two L (ρ 2)) covers) h)
    (rs : Pf Γ (tr (targetSite α) p (two R (ρ 4)) covers) h)
    (k : Pf Γ (checkAt (ρ 1) (α 6)) h) (l : Pf Γ (checkAt (ρ 2) (α 8)) h)
    (enough : 2*T+4700 ≤ h) :
    Pf Γ (tr (targetSite α) p (fun _ => ρ 0) inRank) (h+2457) := by
  have order : Force.Laws Γ (targetSite α) := (Pinned.siteAt i (setupSite col)).order
  have all : Bundle.Ready Γ (targetSite α) p ρ residual (h+2400) := by
    refine ⟨⟨fun v j => ?_⟩,b.live,b.names⟩
    rcases divide v j with rfl | rfl | e
    · exact domainAt order b.live b.names z.left z.dom ls (by omega)
    · exact measureAt order b.live b.names z.right z.measure rs (by omega)
    exact Force.pad (b.lookup _ e) (by omega)
  exact rankAtHead i col all (Force.pad k (by omega)) (Force.pad l (by omega)) (by omega)

/-- Fill precisely the two slots reserved for M and D in the site tests. -/
def assign (ρ : Fin 7 → Fin n) (M D : Fin n) : Fin 7 → Fin n :=
  Fin.cases (ρ 0) (Fin.cases (ρ 1) (Fin.cases (ρ 2) (Fin.cases M
    (Fin.cases D (two (ρ 5) (ρ 6))))))

structure FilterLaws (Ω : List (HF.Formula 1)) : Prop where
  left : closedAtInput (Filter.law (filterOn domainQ)) ∈ Ω
  right : closedAtInput (Filter.law (filterOn seedQ)) ∈ Ω

private theorem argsLive {l a b c : Fin n}
    (ll : Pf Γ (Force.named w l) 512) (la : Pf Γ (Force.named w a) 512)
    (lb : Pf Γ (Force.named w b) 512) (lc : Pf Γ (Force.named w c) 512) :
    ∀ i, Pf Γ (Force.named w (args l a b c i)) 512 :=
  Fin.cases ll (Fin.cases la (Fin.cases lb (Fin.cases lc (fun _ => ll))))

/-- The first selection becomes a parameter of the second. No condition
is needed until the continuation reopens the two selected names. -/
theorem withSelections (r : Orders Ω) (law : FilterLaws Ω)
    (i : Force.extend α (HeadSite.expanded (theory (full Ω))) Γ)
    (ll : Pf Γ (Force.named (targetSite α) L) 512)
    (lr : Pf Γ (Force.named (targetSite α) R) 512)
    (k : Pf Γ (Force.named (targetSite α) (ρ 1)) 512)
    (l : Pf Γ (Force.named (targetSite α) (ρ 2)) 512)
    (j : Pf Γ (Force.named (targetSite α) (ρ 5)) 512)
    (s : Pf Γ (Force.named (targetSite α) (ρ 6)) 512)
    {u : HF.Formula n} (room : price u + 64 ≤ Force.K)
    (next : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ M D,
      Pf Δ (Force.named (targetSite (f ∘ α)) M) 512 →
      Pf Δ (Force.named (targetSite (f ∘ α)) D) 512 →
      Selections Δ (targetSite (f ∘ α)) (assign (f ∘ ρ) M D) (f L) (f R) →
      Pf Δ (rename f u) d) :
    Pf Γ u (max (55*T+10) d+96) := by
  apply Force.pad (r.withFrozenAtHead (smallFilter domainSmall) law.left i
    (domainArgs L ρ) (argsLive ll l k ll) room (d:=max (55*T+10) d+48) ?_) (by omega)
  intro m Δ f i' D ld a
  have small : price (rename f u) + 64 ≤ Force.K := by
    rwa [price,GraphKit.depth_rename]
  apply r.withFrozenAtHead (smallFilter seedSmall) law.right (Force.comp i i')
    (args (f R) D (f (ρ 5)) (f (ρ 6))) (argsLive (Force.carry i' lr) ld
      (Force.carry i' j) (Force.carry i' s)) small
  intro m' Θ g j' M lm b
  have z := Force.comp i' j'
  have a' := Force.carry j' a
  rw [Select.frozenMap,domainArgs,argsMap,argsMap] at a'
  rw [argsMap] at b
  rw [Line.rename_comp]
  exact next z M (g D) lm (Force.carry j' ld)
    ⟨Force.pad (Force.carry z ll) (by decide), Force.pad (Force.carry z lr) (by decide),a',b⟩

end Q5Bounds.Frontend.SetProof.Measure.Seed.Support.Pick
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingMeasureChosen

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingMeasureOrdinals
section





/-! # Ordinals in the lower transitive region -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Seed.Support.Pick
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open GraphKit (depth)
open Force (Pf T Site tr Bundle)
open SetArithmetic (rename two)
open Superhuge (subset both)
open Two (domain)
open CodeInduction
open Q5Bounds.Theory (ordinalFormula transitiveFormula)
open Superhuge (uncountableCardinal)

variable {n h : Nat} {Γ : List (HF.Formula n)} {w : Site n}
    {p U l : Fin n} {ρ : Fin 7 → Fin n}

/-- A single absolute assertion about the height of U. -/
def ordinals (u k : Fin n) : HF.Formula n :=
  .all ((ordinalFormula 0).imp (both (.mem 0 u.succ) (.mem 0 k.succ)))

private def transIn (u x : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 u.succ) (.imp (.mem 0 x.succ)
    (.all (.imp (.mem 0 u.succ.succ) (.imp (.mem 0 1) (.mem 0 x.succ.succ))))))

variable {u x a b k : Fin n}

private theorem transAt (t : Pr Γ (transitiveFormula u) 0) (xa : Pr Γ (.mem a u) h)
    (ba : Pr Γ (.mem b a) 0) : Pr Γ (.mem b u) (max 2 h + 4) := by
  have l := ap (specialize t a (of_decide_eq_true rfl)) xa
  have m : Pr Γ (.imp (.mem b a) (.mem b u)) (max 2 h + 3) :=
    specialize l b (of_decide_eq_true rfl)
  exact ap m ba

private theorem outerTrans (t : Pr Γ (transitiveFormula u) 0) (xu : Pr Γ (.mem x u) 8)
    (f : Pr Γ (transIn u x) 28) : Pr Γ (transitiveFormula x) 48 := by
  let Δ := HF.Formula.mem 0 x.succ :: Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ Δ := Order.added _ _
  have mx : Pr Δ (.mem 0 x.succ) 0 := take List.mem_cons_self
  have mu : Pr Δ (.mem 0 u.succ) 12 := transAt (move i t) (move i xu) mx
  have g := ap (ap ((f.fresh.weaken (Θ:=Δ) (fun _ k => .tail _ k)).enlarge
    (show _ ≤ R from of_decide_eq_true rfl) le_rfl) mu) mx
  let Θ := HF.Formula.mem 0 1 :: Δ.map (rename Fin.succ)
  have j : Force.extend Fin.succ Δ Θ := Order.added _ _
  have my : Pr Θ (.mem 0 1) 0 := take List.mem_cons_self
  have nu : Pr Θ (.mem 0 u.succ.succ) 16 := transAt (move (Force.comp i j) t) (move j mu) my
  have act : Pr Θ (.imp (.mem 0 u.succ.succ) (.imp (.mem 0 1) (.mem 0 x.succ.succ))) 34 :=
    (g.fresh.weaken (fun _ k => .tail _ k)).enlarge (of_decide_eq_true rfl) le_rfl
  exact (ap (ap act nu) my).impI.allI.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)

private theorem outerOrdinal (t : Pr Γ (transitiveFormula u) 0)
    (xu : Pr Γ (.mem x u) 0) (f : Pr Γ (ord u x) 0) :
    Pr Γ (ordinalFormula x) 80 := by
  have z : Pr Γ (andF (transIn u x) (.all (.imp (.mem 0 u.succ)
      (.imp (.mem 0 x.succ) (transIn u.succ 0))))) 0 := f
  have l := outerTrans t (pad xu (by decide)) (pad (z.left (of_decide_eq_true rfl)) (by decide))
  let Δ := HF.Formula.mem 0 x.succ :: Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ Δ := Order.added _ _
  have mx : Pr Δ (.mem 0 x.succ) 0 := take List.mem_cons_self
  have mu : Pr Δ (.mem 0 u.succ) 6 := transAt (move i t) (move i xu) mx
  have g : Pr Δ (transIn u.succ 0) 28 :=
    ap (ap (((z.right (of_decide_eq_true rfl)).fresh.weaken (fun _ k => .tail _ k)).enlarge
    (of_decide_eq_true rfl) le_rfl) mu) mx
  have r := outerTrans (move i t) (pad mu (by decide)) g
  exact pad (l.andI (r.impI.allI.enlarge (of_decide_eq_true rfl) le_rfl)
    (of_decide_eq_true rfl)) (by decide)

private theorem descends (t : Pr Γ (ordinalFormula k) 24) (xk : Pr Γ (.mem x k) 0) :
    Pr Γ (ordinalFormula x) 86 := by
  have get := t.right (of_decide_eq_true rfl)
  have l : Pr Γ (transitiveFormula x) 51 :=
    ap (specialize get x (of_decide_eq_true rfl)) xk
  let Δ := HF.Formula.mem 0 x.succ :: Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ Δ := Order.added _ _
  have mx : Pr Δ (.mem 0 x.succ) 0 := take List.mem_cons_self
  have z : Pr Δ (.imp (.mem x.succ k.succ) (.all (.imp (.mem 0 x.succ.succ)
      (.mem 0 k.succ.succ)))) 50 :=
    specialize (move i (t.left (of_decide_eq_true rfl))) x.succ (of_decide_eq_true rfl)
  have j := ap z (move i xk)
  have mk : Pr Δ (.mem 0 k.succ) 54 := ap (specialize j 0 (of_decide_eq_true rfl)) mx
  have r : Pr Δ (transitiveFormula 0) 55 :=
    ap (specialize (move i get) 0 (of_decide_eq_true rfl)) mk
  exact pad (l.andI (r.impI.allI.enlarge (of_decide_eq_true rfl) le_rfl)
    (of_decide_eq_true rfl)) (by decide)

private def rankData : List (HF.Formula 7) :=
  [transitiveFormula 0, ordinals 0 1, uncountableCardinal 1]

private theorem lower : Pr rankData (low 0 1) 120 := by
  let Δ := (HF.Formula.mem 0 2 : HF.Formula 8) :: rankData.map (rename Fin.succ)
  have o : Pr Δ (uncountableCardinal 2) 0 := take (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  have t : Pr Δ (ordinals 1 2) 0 := take (.tail _ (.tail _ List.mem_cons_self))
  have e : Pr Δ (.mem 0 2) 0 := take List.mem_cons_self
  have d := descends (o.left (of_decide_eq_true rfl)) e
  have a : Pr Δ (both (.mem 0 1) (.mem 0 2)) 87 :=
    ap (specialize t 0 (of_decide_eq_true rfl)) d
  exact (ap (a.right (of_decide_eq_true rfl)) e).impI.allI.enlarge (by decide) (by decide)

private theorem higher : Pr rankData (cut 0 1) 116 := by
  let Δ := ord (1 : Fin 8) 0 :: HF.Formula.mem 0 1 :: rankData.map (rename Fin.succ)
  have t : Pr Δ (transitiveFormula 1) 0 := take (.tail _ (.tail _ List.mem_cons_self))
  have z : Pr Δ (ordinals 1 2) 0 := take (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  have e : Pr Δ (.mem 0 1) 0 := take (.tail _ List.mem_cons_self)
  have d := outerOrdinal t e (take List.mem_cons_self)
  have a : Pr Δ (both (.mem 0 1) (.mem 0 2)) 81 :=
    ap (specialize z 0 (of_decide_eq_true rfl)) d
  exact (ap (a.left (of_decide_eq_true rfl)) e).impI.impI.allI.enlarge (by decide) (by decide)

attribute [local irreducible] Force.tr

theorem ordinalCuts (laws : Force.Laws Γ w) (v : Pf Γ (Force.valid w p) T)
    (nt : ∀ i, Pf Γ (Force.named w (ρ i)) T)
    (t : Pf Γ (tr w p ρ (transitiveFormula 0)) h)
    (o : Pf Γ (tr w p ρ (ordinals 0 1)) h)
    (k : Pf Γ (tr w p ρ (uncountableCardinal 1)) h)
    (enough : 2*T ≤ h) :
    Pf Γ (tr w p ρ (cut 0 1)) (h+2400) ∧
    Pf Γ (tr w p ρ (low 0 1)) (h+2400) := by
  have ready : Bundle.Ready Γ w p ρ rankData h := by
    refine ⟨⟨fun q iq => ?_⟩,v,nt⟩
    simp only [rankData,List.mem_cons,List.not_mem_nil,or_false] at iq
    rcases iq with rfl | rfl | rfl
    · exact t
    · exact o
    exact k
  have sm : ∀ q ∈ rankData, depth q ≤ 2^220 := by
    simp only [rankData,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
      implies_true,and_true]
    decide +kernel
  exact ⟨Force.pad (ready.force higher le_rfl sm laws enough) (by omega),
    ready.force lower le_rfl sm laws enough⟩

end Q5Bounds.Frontend.SetProof.Measure.Seed.Support.Pick
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingMeasureOrdinals

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingMeasureRankAtHeight
section




/-! # Discharge the two ordinal bounds before the trace tests -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Seed.Support.Pick
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open GraphKit (depth)
open Force (Pf T Site tr Bundle checkAt)
open Search.Reflection.Operation
open Search.Reflection.Operation.Forward.Joint
open Prepared.Bearing
open Pinned (targetSite)
open SetArithmetic (rename two)
open Superhuge (subset both)
open Two (domain)
open CodeInduction
open Q5Bounds.Theory (ordinalFormula transitiveFormula)
open Superhuge (uncountableCardinal)
open Order.Compose (level levelLaw)
open Order.Compose.Joint.Ordinals (precise)
open GraphKit.Orders (inLevelF)

variable {n h : Nat} {Γ : List (HF.Formula n)} {w : Site n}
    {p U l : Fin n} {ρ : Fin 7 → Fin n} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}

open private Force.trRename from Hub.CodeSiteTagRank
attribute [local irreducible] Force.tr Force.checkAt

def afterHeight : List (HF.Formula 7) :=
  normalTests ++ [test 1 3 4 5 6, uncountableCardinal 2,
    down 0, first 1 2, next 1 2, hit 5 6 4, reflects 4 5 6, enumerates 5 6 2,
    slice .meet 4 5 6 2, slice .complement 4 5 6 2, slice .cone 4 5 6 2]

theorem afterHeightCount : afterHeight.length = 13 := by rfl

private theorem separate (q : HF.Formula 7) (z : q ∈ remaining) :
    q = cut 0 1 ∨ q = low 0 1 ∨ q = uncountableCardinal 1 ∨ q ∈ afterHeight := by
  simp only [remaining,afterHeight,cutInputs,List.mem_append,List.mem_cons,
    List.not_mem_nil,or_false] at z ⊢
  tauto

end Q5Bounds.Frontend.SetProof.Measure.Seed.Support.Pick
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingMeasureRankAtHeight

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureResidueHit
section



/-! # The seed belongs to the image of the domain

Apply only the transferred implication into the domain at s. Its two guards say that s
is a subset of the image of λ and has order type λ. The same image
of D used in this equation witnesses a hit in the graph of the trace. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Measure (Pr take pad ap move specialize R)
open Measure.Seed
open Superhuge (subset bijective mapOn)
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf T Site tr Bundle)
open private Force.trRename from Hub.CodeSiteTagRank

variable {n h : Nat} {Γ : List (HF.Formula n)} {w : Site n} {j l s J x y p : Fin n}
    {ρ : Fin 7 → Fin n}

open Two (orderType)

def receives (D k l : Fin n) : HF.Formula n :=
  .all (.imp (andF (subset 0 l.succ) (orderType 0 k.succ)) (.mem 0 D.succ))

namespace Inclusion
variable {D' L' : Fin n}

-- Slots are the trace, D, its image, λ, the image of λ and the seed.
private def tests : List (HF.Formula 6) :=
  [entry 0 1 2,receives 2 3 4,subset 5 4,orderType 5 3]

private theorem small : ∀ q ∈ tests, depth q ≤ 1024 := by
  simp only [tests,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  decide +kernel

private theorem atSeed : Pr tests (hit 0 5 1) 100 := by
  have image : Pr tests (entry 0 1 2) 0 := take List.mem_cons_self
  have law : Pr tests (receives 2 3 4) 0 := take (List.get_mem tests (1 : Fin 4))
  have sub : Pr tests (subset 5 4) 0 := take (List.get_mem tests (2 : Fin 4))
  have otp : Pr tests (orderType 5 3) 0 := take (List.get_mem tests (3 : Fin 4))
  have test : Pr tests (.imp (andF (subset 5 4) (orderType 5 3)) (.mem 5 2)) 2 :=
    specialize law 5 (small _ (List.get_mem tests (1 : Fin 4)))
  have body := sub.andI otp (by decide +kernel)
  have mem : Pr tests (.mem 5 2) 27 := pad (ap test body) (by decide)
  let P : HF.Formula 7 := andF (entry 1 2 0) (.mem 6 0)
  have a : Pr tests (ex P) 63 :=
    Deriv.exI 2 (image.andI mem (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
  exact pad a (by decide)

attribute [local irreducible] tr

theorem domainHit {m : Fin n} (laws : Force.Laws Γ w) (vp : Pf Γ (Force.valid w p) T)
    (names : ∀ i, Pf Γ (Force.named w (ρ i)) T)
    (liveD : Pf Γ (Force.named w D') T) (liveL : Pf Γ (Force.named w L') T)
    (liveM : Pf Γ (Force.named w m) T)
    (image : Pf Γ (tr w p (three (ρ 5) (ρ 4) D') (entry 0 1 2)) h)
    (law : Pf Γ (tr w p (three D' m L') (receives 0 1 2)) h)
    (sub : Pf Γ (tr w p (two (ρ 6) L') (subset 0 1)) h)
    (otp : Pf Γ (tr w p (two (ρ 6) m) (orderType 0 1)) h)
    (room : 2*T ≤ h) : Pf Γ (tr w p ρ (hit 5 6 4)) (h+2000) := by
  let σ : Fin 6 → Fin n := Fin.cases (ρ 5) (Fin.cases (ρ 4) (Fin.cases D'
    (three m L' (ρ 6))))
  have env : Bundle.Ready Γ w p σ tests h := by
    refine ⟨⟨fun q i => ?_⟩,vp,?_⟩
    · simp only [tests,List.mem_cons,List.not_mem_nil,or_false] at i
      rcases i with rfl|rfl|rfl|rfl
      · rw [show entry (0 : Fin 6) 1 2 = rename (three 0 1 2) (entry 0 1 2)
          from rfl,Force.trRename,SetArithmetic.three_map]
        exact image
      · rw [show receives (2 : Fin 6) 3 4 = rename (three 2 3 4) (receives 0 1 2)
          from rfl,Force.trRename,SetArithmetic.three_map]
        exact law
      · rw [show subset (5 : Fin 6) 4 = rename (two 5 4) (subset 0 1) from rfl,
          Force.trRename,SetArithmetic.two_map]
        exact sub
      · rw [show orderType (5 : Fin 6) 3 = rename (two 5 3) (orderType 0 1) from rfl,
          Force.trRename,SetArithmetic.two_map]
        exact otp
    · exact Fin.cases (names 5) (Fin.cases (names 4) (Fin.cases liveD
        (Fin.cases liveM (Fin.cases liveL (fun _ => names 6)))))
  have t := env.force atSeed le_rfl (fun a i => (small a i).trans (by decide)) laws room
  rw [hit,Force.trRename,SetArithmetic.three_map] at t ⊢
  exact t

end Inclusion

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureResidueHit
