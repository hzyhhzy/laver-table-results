import Q5Bounds.Q5.Lower.GraphUniform
import Q5Bounds.Q5.Lower.GraphBasics
import Q5Bounds.Q5.Lower.NestedLaw
import Q5Bounds.Q5.Lower.PairScheme

/-! # The finite setup compiler

All tests share the five cutoffs and the graph. A test can ask for
bidirectional transfer, reflection to the right-hand cutoff, or a
scoped deduction in the public parameters. Only the first two kinds
invoke a private graph service. The subscription to the outer
restriction procedure is shared by every occurrence in the proof.
-/
namespace Q5Bounds.Q5.Lower.GraphKit
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive MoveLive.Source
open MoveEntryOwner (Tuple Obj Value Within rename)
open MovePullFunding (Base)
open MoveLiveNest (IsSmallAt guardAt small_iff)
open MoveGraphRadiusKey (key)
open ScopeSupportFibres (Position)
open GraphEntry (bare)
variable {F U : Ctx} {i : Kind} {m V d e rank : Nat} {j : Fin (V+1)}

open GraphSetup (names)
open GraphEntry (slots)
open ScopedFinite (Proof cost restriction restrictionProof subsetDescriptor)
open Replay (localLimit)
open private LaverWA0.MoveLive.Source.numeralWithin from Q5Bounds.Compiler.Induction

variable {l L : Nat}

def numbers : Form names :=
  (below (nu (.fvar .here)) (GraphSetup.critical.weakenFree Kind.num)).forallFreeTop .num

private theorem numberClaim (wide : 2 ≤ V) :
    Claim (shared j rank 1 l) numbers 3 := by
  unfold numbers
  refine Claim.all (d := 0) ?_ wide
  refine ⟨.mark (.call 1 [0]),?_⟩
  intro m x s E vs _ live _ ctx frame
  change Tuple m (.num::names) at x
  obtain ⟨_,_,p,_,_,_,_,_,_,_,_,_,_,_,_,eq⟩ := ctx
  let t : Expr (.num::names) .num := .fvar .here
  let c := GraphSetup.critical.weakenFree Kind.num
  have hit : raw x c = bare p :=
    congrArg (fun y => raw (F := names) (m := m) y GraphSetup.critical) eq
  have small : IsSmallAt V (raw x (nu t)) (raw x c) :=
    .inr ⟨p,by rw [hit]; rfl,LaverWA0.MoveLive.Source.numeralWithin x t p⟩
  obtain ⟨k,_,rfl,caller,_⟩ := frame.uncons
  change E s (.kont ((atForm m (below (nu t) c)).run x)) k at caller
  rw [read_below x _ _ (valueTerm_all _) (valueTerm_all _)] at caller
  refine Checked.mark small ((arg m c (valueTerm_all _)).live live) ?_
  intro H _ old receipt
  exact Checked.call rfl rfl (old _ _ _ caller) (.ret receipt)


/- A graph image of the left cut covers the entire public domain.
    No preimage for the right cut is required. -/
open private LaverWA0.MoveLive.valueHigher from Q5Bounds.Compiler.Operands
private abbrev plusOne := Kind.raw :: names
private abbrev plusTwo := Kind.raw :: plusOne
private def gv : Cls plusOne := GraphSetup.graph.weakenFree Kind.raw
private def lw : Raw plusOne := GraphSetup.left.weakenFree Kind.raw
private def ty : Raw plusOne := .fvar .here
private def xz : Raw plusTwo := .fvar .here
private def yz : Raw plusTwo := .fvar (.there .here)
private def rt : Raw plusTwo := (GraphSetup.right.weakenFree Kind.raw).weakenFree Kind.raw
def roof : Form names :=
  ((edge gv lw ty).imp (((below xz rt).imp (below xz yz)).forallFreeTop .raw)).forallFreeTop .raw

private theorem roof_body :
    Claim (assumeGate (lift (assumeGate (lift (shared j rank 1 l) .raw) (.link gv lw ty)) .raw)
      (.mark xz rt)) (below xz yz) 0 := by
  refine ⟨.mark (.call 1 [0]),?_⟩
  intro m x s E vs _ live _ h frame
  change Tuple m plusTwo at x
  obtain ⟨⟨⟨c,_,p,w,q,r,J,_,_,_,_,_,win,_,_,eq⟩,link⟩,small⟩ := h
  change IsSmallAt V (raw x xz) (raw x rt) at small
  let u : Tuple m plusOne := fun i => x (.there i)
  have gr : cls u gv = .graph (key (c 0) J) :=
    congrArg (fun y : (space m names).carrier => cls y GraphSetup.graph) eq
  have b : raw u lw = bare w :=
    congrArg (fun y : (space m names).carrier => raw y GraphSetup.left) eq
  have a : raw x rt = bare r :=
    congrArg (fun y : (space m names).carrier => raw y GraphSetup.right) eq
  change Graph (cls u gv) (raw u lw) (raw u ty) at link
  obtain ⟨k,hit,v⟩ := link
  have e : k = key (c 0) J := Value.graph.inj (hit.symm.trans gr)
  subst k
  rw [b] at v
  have room : (c 0).val < m := Nat.lt_of_lt_of_le win.live (Nat.le_of_lt_succ (s.coords 0).isLt)
  have z : raw x yz = bare (ScopeSupportFibres.move tables m J w) :=
    (v.redeem room (a:=J) rfl).1
  rw [a] at small
  have lt := (small_iff (show guardAt V (bare r) = some r from rfl)).mp small
  have wide : IsSmallAt V (raw x xz) (raw x yz) := by
    rw [z]
    exact .inr ⟨_,rfl,LaverWA0.MoveLive.valueHigher lt win.window.second⟩
  obtain ⟨_,_,rfl,caller,_⟩ := frame.uncons
  change E s (.kont ((atForm m (below xz yz)).run x)) _ at caller
  rw [read_below x xz yz (valueTerm_all _) (valueTerm_all _)] at caller
  refine Checked.mark wide ((arg m yz (valueTerm_all _)).live live) ?_
  intro H _ old receipt
  exact Checked.call rfl rfl (old _ _ _ caller) (.ret receipt)

theorem roofClaim (wide : 13 ≤ V) : Claim (shared j rank 1 l) roof 12 := by
  have t := roof_body (j:=j) (rank:=rank) (l:=l)
  exact (((t.guard (by exact le_trans (by decide) wide)).all (le_trans (by decide) wide)).guard
    (le_trans (by decide) wide)).all (le_trans (by decide) wide)

def restrictAtOuter : Form names := restriction GraphSetup.outer (subsetDescriptor names)

private theorem nestClaim (wide : 12 ≤ V) (large : 7 < j.val) (budget : 30 ≤ l) :
    Claim (shared j rank 1 l) restrictAtOuter 9 := by
  refine ⟨ScopedFinite.restrictionCode,?_⟩
  intro m x s E vs keep live funds ctx frame
  obtain ⟨c,_,_,_,_,_,_,_,_,u,_,_,_,entry,nest,eq⟩ := ctx
  exact restrictionProof GraphSetup.outer (subsetDescriptor names) wide large budget
    x s E vs keep live funds ⟨c 0,u,by rw [eq]; rfl,entry,nest⟩ frame

def initial : Form names := GraphSetup.basics.conj ((roof.conj numbers).conj restrictAtOuter)

theorem initialRank : formulaRank initial ≤ 12 := by
  have h := ScopedFinite.restrictionRank GraphSetup.outer (subsetDescriptor names)
  change formulaRank restrictAtOuter ≤ 1 + 11 at h
  change max (formulaRank GraphSetup.basics) (max (max (formulaRank roof) 2) (formulaRank restrictAtOuter)) ≤ 12
  rw [GraphSetup.basics_rank]
  have : formulaRank roof ≤ 12 := by decide
  omega

theorem initialClaim (wide : 13 ≤ V) (large : 7 < j.val) (budget : 30 ≤ l) :
    Claim (shared j rank 1 l) initial 24 := by
  have le := initialRank
  rw [initial,formulaRank] at le
  exact (GraphSetup.basics_claim (by omega)).both
    (((roofClaim wide).both (numberClaim (by omega)) (by exact le_trans (by decide) wide)).both
      (nestClaim (by omega) large budget) (by exact le_trans (by decide) wide))
    ((Nat.succ_le_succ initialRank).trans wide)

inductive Test where
  | pairs
  | move {U : Ctx} (p : Form U) (closed : ∀ _ : Variable U .cls, False)
  | reflect {U : Ctx} (p : Form (.raw::U)) (closed : ∀ _ : Variable U .cls, False)
  | deduction {p : Form names} (proof : Proof [] [] p)

def Test.statement : Test → Form names
  | .pairs => .fromSentence RawRelationCodes.unorderedPairs
  | .move p _ => moveTest p
  | .reflect p _ => reflectTest p
  | @Test.deduction p _ => p

def Test.amount : Test → Nat
  | .deduction h => ScopedFinite.cost h
  | .pairs => 44
  | _ => 0

def Test.size (t : Test) := t.amount + 2 * formulaRank t.statement + 10

theorem Test.claim (t : Test) (reach : j.val = rank + 2) (fit : t.size ≤ rank) :
    Claim (shared j rank 1 l) t.statement t.size := by
  cases t with
  | pairs =>
    have le : 44 ≤ Test.pairs.size := Nat.le_trans (Nat.le_add_right 44 _)
      (Nat.le_add_right _ 10)
    have bound : 44 ≤ V := le.trans (fit.trans (by omega))
    apply Claim.raise _ le
    refine ⟨PairScheme.code,?_⟩
    intro m x s E vs keep live funds _ frame
    exact liftSentence (F := names) (PairScheme.unorderedPairs bound)
      x s E vs keep live funds (fun _ _ _ _ h => nomatch h) frame
  | @move U p closed =>
    simp only [size,amount,statement] at fit ⊢
    have h := moveRank p
    exact (moveClaim p closed reach (by omega) (by omega)).raise (by omega)
  | @reflect U p closed =>
    simp only [size,amount,statement] at fit ⊢
    have h := reflectRank p
    exact (reflectClaim p closed reach (by omega) (by omega)).raise (by omega)
  | @deduction p proof =>
    simp only [size,amount,statement] at fit ⊢
    obtain ⟨code,run⟩ := ScopedFinite.compile proof
    refine ⟨code,?_⟩
    intro m x s E vs keep live funds _ frame
    have check := run m V (ScopedFinite.cost proof) (by omega) le_rfl
    exact check x s E vs keep live (funds.shorten (by omega)) (fun _ _ _ _ h => nomatch h) frame

def bundle : List Test → Form names
  | [] => initial
  | t :: ts => t.statement.conj (bundle ts)

/-- Two cuts for conjunction require the maximum of the two grades
plus at most six. The width also covers all formula ranks. -/
def size : List Test → Nat
  | [] => 24
  | t :: ts => max t.size (size ts) + 6

theorem basicSize (ts : List Test) : 24 ≤ size ts := by
  induction ts with
  | nil => exact le_rfl
  | cons t ts ih => rw [size]; omega

theorem rank_le (ts : List Test) : formulaRank (bundle ts) + 1 ≤ size ts := by
  induction ts with
  | nil => exact Nat.le_trans (Nat.succ_le_succ initialRank) (by decide)
  | cons t ts ih =>
    rw [size,Test.size,bundle,formulaRank]
    omega

theorem bundleClaim (ts : List Test) (reach : j.val = rank+2)
    (fit : size ts ≤ rank) (budget : 30 ≤ l) :
    Claim (shared j rank 1 l) (bundle ts) (size ts) := by
  induction ts with
  | nil =>
    rw [size] at fit
    exact initialClaim (by omega) (by omega) budget
  | cons t ts ih =>
    have le := rank_le (t::ts)
    rw [size] at fit
    exact ((t.claim reach (by omega)).both (ih (by omega))
      (le.trans (show size (t :: ts) ≤ V by rw [size]; omega))).raise
        (by rw [size]; unfold cutCost; omega)

def sentence (ts : List Test) := GraphSetup.close (bundle ts)

/-- No semantic assumption on any raw model or any input proof. -/
theorem install (ts : List Test) (fit : size ts + 30 ≤ localLimit L) :
    FiniteTest.Install (sentence ts) L := by
  have room := Replay.totalRoom L
  unfold cutCost at room
  have limit := Replay.localRoom L
  let j : Fin (capCost L+1) := ⟨size ts+2,by omega⟩
  obtain ⟨code,run⟩ := bundleClaim (l := cutCost (localLimit L+3) 18)
    ts (j := j) (rank := size ts) rfl le_rfl (by unfold cutCost; omega)
  exact GraphSetup.install (j := j) (rank := size ts) (child := 1) (d := size ts)
    (code := code) (bundle ts) rfl (by omega) ((rank_le ts).trans (by omega)) fit run

end Q5Bounds.Q5.Lower.GraphKit
