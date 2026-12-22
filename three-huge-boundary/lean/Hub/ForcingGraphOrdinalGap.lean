import Hub.ForcingCheckLowRules
import Hub.ForcingJointLift
import Hub.ForcingHierarchyTable
import Hub.ForcingHierarchyGuard
import Hub.CodeRecognizePacket
import Hub.CodeAddSeedBase
import Hub.CodeFamilyCheckFirst
import Hub.CodeNumericCheck
import Hub.CodeDecideChecks
import Q5Bounds.Q5.Lower.Frontend.GenericZFDCDepth
import Hub.CodePathSeparate
import Hub.CodeSetOrderPairs
import Hub.ForcingGraphIndexScope
import Hub.CodeComposeRank
import Hub.CodeUnionQuotient
import Hub.CodeSetBlock
import Hub.CodeOwnerBinary
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphDouble

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphOrdinalGap
section



/-! # Comparing ordinals without any rank computation

The inner comparison uses the induction hypothesis at members of the
second argument. Its converse uses the outer hypothesis at members of
the first. If neither ordinal belongs to the other, extensionality now
identifies them.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Simple
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost
open GraphKit.Orders (inLevelF dep_in regularF)
open Q5Bounds.Theory (ordinalFormula)
open Force (N carry)
open Line.Ground (beforeF progressiveF inductionF depth_induction)
open Foundation (close reopenAt)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z t a b c w s : Fin n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
open Ordinals (gap against comparable priorY inner renAgainst)
open private Ordinals.cross Ordinals.intoLeft from Hub.ForcingJointLift

private theorem intoRight (k : EqEnv Γ) (o : Pf Γ (ordinalFormula x) 0)
    (oy : Pf Γ (ordinalFormula y) 0) (old : Pf Γ (priorX x) 0)
    (no : Pf Γ (N (.mem y x)) 0) : Pf Γ (sub x y) 246 := by
  let P := HF.Formula.mem 0 x.succ
  have j := added P Γ
  have h := carry j old
  rw [renPriorX] at h
  have v : Pf (P :: Γ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have m : Pf (P :: Γ.map (rename Fin.succ)) (ordinalFormula x.succ) 0 := carry j o
  have z := priorAt h m (y:=0) (pad v (by decide))
  have t := z.right.atSlot y.succ
  rw [renAgainst] at t
  have cmp := t.ap (carry j oy)
  exact (done (Ordinals.cross (y:=y.succ) (k.map j) m (carry j no) v
    (pad cmp.pf (by decide)))).imp.all (of_decide_eq_true rfl)

private theorem noDirection (k : Inputs Γ) (o : Pf Γ (ordinalFormula x) 0)
    (oy : Pf Γ (ordinalFormula y) 0) (old : Pf Γ (priorX x) 0)
    (ih : Pf Γ (priorY x y) 0) (left : Pf Γ (N (.mem x y)) 0)
    (right : Pf Γ (N (.mem y x)) 0) : Pf Γ (.eq x y) 277 := by
  have l := intoRight k.equality o oy old right
  have r := Ordinals.intoLeft k.equality oy ih left
  have e := Decide.CheckUnique.extAt (get (d:=0) k.ext) x y
  have a := (Hit.mk l (of_decide_eq_true rfl)).fresh
  have b := (Hit.mk r (of_decide_eq_true rfl)).fresh
  exact ap e (((done a.pf).leftRight (done b.pf)).all (of_decide_eq_true rfl))

private theorem compareAt (k : Inputs Γ) (old : Pf Γ (priorX x) 0)
    (o : Pf Γ (ordinalFormula x) 0) (ih : Pf Γ (priorY x y) 0) :
    Goal Γ (against x y) 283 := by
  let A := ordinalFormula y
  let B := N (HF.Formula.mem x y)
  let C := N (HF.Formula.mem y x)
  let D := C :: B :: A :: Γ
  have u : Force.extend id Γ D := Force.comp (push _ A) (Force.comp (push _ B) (push _ C))
  have j : Pf D A 0 := get (.tail _ (.tail _ List.mem_cons_self))
  have l : Pf D B 0 := get (.tail _ List.mem_cons_self)
  have r : Pf D C 0 := get List.mem_cons_self
  have s := noDirection (k.map u) (extra C (extra B (extra A o))) j
    (extra C (extra B (extra A old))) (extra C (extra B (extra A ih))) l r
  exact (done s).imp.imp.imp

theorem innerAll (k : Inputs Γ) (old : Pf Γ (priorX x) 0)
    (o : Pf Γ (ordinalFormula x) 0) : Pf Γ (comparable x) 290 := by
  let P := priorY x.succ 0
  have j := added P Γ
  have h := carry j old
  rw [renPriorX] at h
  have v := compareAt (y:=0) (k.map j) h (carry j o) (get List.mem_cons_self)
  have z : Pf Γ (.all ((priorY x.succ 0).imp (against x.succ 0))) 289 :=
    v.imp.all (of_decide_eq_true rfl)
  have e := reopenAt (p:=inductionF inner) (fun _ => x) (by decide) k.right
  simp only [inductionF,progressiveF,beforeF,inner,rename,renAgainst] at e
  exact ap e z

private theorem noLoop (ih : Pf Γ (priorX x) 0)
    (o : Pf Γ (ordinalFormula x) 0) : Goal Γ (N (.mem x x)) 156 := by
  let P := HF.Formula.mem x x
  have u : Pf (P :: Γ) P 0 := get List.mem_cons_self
  have v := (priorAt (extra P ih) (extra P o) (pad u (by decide))).left
  exact (done (ap v.pf u)).imp

private theorem advance (k : Inputs Γ) (ih : Pf Γ (priorX x) 0) :
    Goal Γ (claim x) (2^100+256) := by
  let P := ordinalFormula x
  have u : Pf (P :: Γ) P 0 := get List.mem_cons_self
  have j := k.map (push Γ P)
  have m := extra P ih
  have r := (noLoop m u).leftRight (done (innerAll j m u))
  exact r.imp.raise (by decide)

theorem allOrdinals (k : Inputs Γ) : Pf Γ (.all (claim 0)) (2^110) := by
  let P := priorX (0 : Fin (n+1))
  have v := advance (x:=0) (k.map (added P Γ)) (get List.mem_cons_self)
  have h := claimDepth (0 : Fin (n+1))
  have i := priorDepth (0 : Fin (n+1))
  have z : Pf Γ (.all ((priorX 0).imp (claim 0))) (2^100+262) :=
    v.imp.all (by simp only [P,depth]; omega)
  have a : Pf Γ (closed n (inductionF outer)) 0 := get k.left
  simp only [closed,inductionF,progressiveF,beforeF,outer,rename,renClaim] at a
  have b : Pf Γ ((HF.Formula.all ((priorX 0).imp (claim 0))).imp (.all (claim 0))) 0 := a
  exact pad (ap b z) (by decide)

theorem Inputs.atOrdinal (k : Inputs Γ) (o : Pf Γ (ordinalFormula x) 512) :
    Hit Γ (andF (N (.mem x x)) (comparable x)) (2^110+3) := by
  have h := claimDepth (0 : Fin (n+1))
  have u := (Hit.mk (allOrdinals k) (by rw [depth]; omega)).atSlot x
  rw [renClaim] at u
  exact u.ap o

theorem Inputs.compare (k : Inputs Γ) (ox : Pf Γ (ordinalFormula x) 512)
    (oy : Pf Γ (ordinalFormula y) 512) : Pf Γ (gap x y) (2^110+54) := by
  have h := (k.atOrdinal ox).right.atSlot y
  rw [renAgainst] at h
  exact pad (h.ap oy).pf (by decide)

theorem Inputs.irr (k : Inputs Γ) (ox : Pf Γ (ordinalFormula x) 512) :
    Pf Γ (N (.mem x x)) (2^110+54) := by
  exact pad (k.atOrdinal ox).left.pf (by decide)

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Simple
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphOrdinalGap

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphOrdinalTransfer
section




/-! # Supplying the comparison laws at the two rank witnesses

Close the second induction over its parameter before extending the
scope. Both induction instances then cross the seven binders with no
parameters to transport.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0
open CutoffCompactness ScopeCalculus MoveLive
open CodeInduction CodeInduction.Quot
open GraphKit (ambient)
open Line.Ground (inductionF)
open Foundation (close)
open RawUnion (Idx)
open SetArithmetic (rename)
variable {n d : Nat} {Γ : List (HF.Formula n)}

namespace Order.Compose.Joint.Simple

def laws (Γ : List (HF.Formula n)) :=
  closed n (close (inductionF outer)) ::
  closed n (close (inductionF Ordinals.inner)) ::
  closed n (PureZFCore.sentence .extensionality) :: Γ

theorem inputs (eq : EqEnv Γ) : Inputs (laws Γ) :=
  ⟨((eq.push _).push _).push _, .tail _ (.tail _ (.head _)), .head _, .tail _ (.head _)⟩

end Order.Compose.Joint.Simple

namespace GraphCollect.Assemble.Gap.Early.Index
open Order.Compose.Joint.Simple (laws)
open private Stored.grow from Hub.ForcingGraphEntrySet
variable {f : Fin n → Idx frame}

theorem withOrdinals (bound : 2^253+4652 ≤ d) (init : Stored.S scope f Γ d) :
    Stored.S scope f (laws Γ) d := by
  refine ⟨init.live, ?_⟩
  intro p hp
  simp only [laws,List.mem_cons] at hp
  rcases hp with rfl|rfl|rfl|h
  · rw [Order.closed,Line.read_rename,Line.read_ambient,
      show (nm ∘ f) ∘ (Fin.elim0 : Fin 0 → Fin n) = Fin.elim0 from funext fun j => j.elim0]
    have a := GroundRules.inductionAt Order.Compose.Joint.Simple.outer (by decide)
      ((Order.Compose.Joint.Simple.claimDepth (0 : Fin 1)).trans (by decide))
    exact Stored.grow (DC.atRanks (a.enlarge (by decide) le_rfl)) ((by decide : _ ≤ 2^253+4652).trans bound)
  · rw [Order.closed,Line.read_rename,Line.read_ambient,
      show (nm ∘ f) ∘ (Fin.elim0 : Fin 0 → Fin n) = Fin.elim0 from funext fun j => j.elim0]
    have a := GroundRules.inductionAt Order.Compose.Joint.Ordinals.inner (by decide) (by decide)
    exact Stored.grow (DC.atRanks (a.enlarge (by decide) le_rfl)) bound
  · rw [Order.closed,Line.read_rename,Line.read_ambient,
      show (nm ∘ f) ∘ (Fin.elim0 : Fin 0 → Fin n) = Fin.elim0 from funext fun j => j.elim0]
    exact Stored.grow (DC.atRanks (Hierarchy.extensionality.enlarge (by decide) le_rfl))
      ((by decide : _ ≤ 2^253+4652).trans bound)
  exact init.facts p h

end GraphCollect.Assemble.Gap.Early.Index
end Q5Bounds.Frontend.SetProof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphOrdinalTransfer

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphOrdinalGround
section






/-! # Ground instances used to compare omega with the initial rank -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0
open CutoffCompactness ScopeCalculus MoveLive
open CodeInduction CodeInduction.Quot
open GraphKit (ambient)
open SetArithmetic (rename)
open Stored (D H)
open Order.Compose.Joint.Simple (laws inputs)
open Force (Pf get pad)
open Source.Forcing.Realize.Critical
open Source.Forcing.Realize.Critical.Local.Vacant (emptySet groundEmpty)
open Q5Bounds.Theory (transitiveFormula)
open VonNeumannArithmetic (ex number successor)
open private Stored.grow from Hub.ForcingGraphEntrySet
variable {n : Nat} {Γ : List (HF.Formula n)}

def extraLaws : List (HF.Formula 0) :=
  [emptySet, PureZFCore.sentence .pairing, PureZFCore.sentence .union,
    NumberSetup.separation, PathSeparate.sepF (number (0 : Fin 1)),
    PathSeparate.sepF (transitiveFormula (0 : Fin 1))]

private theorem prepared {p : HF.Formula 0} (i : p ∈ extraLaws) :
    D context (ambient p Fin.elim0) 30000 := by
  simp only [extraLaws,List.mem_cons,List.not_mem_nil,or_false] at i
  rcases i with rfl|rfl|rfl|rfl|rfl|rfl
  · exact groundEmpty.enlarge (by decide) (by decide)
  · exact Pairing.ground.enlarge (by decide) (by decide)
  · exact RawUnion.ground.enlarge (by decide) (by decide)
  · exact (RawSeparate.sepGround (P:=NumberSetup.predicate) (by decide)).enlarge
      (by decide) (by decide)
  · exact Hierarchy.numeralFilters.1.enlarge (by decide) (by decide)
  · exact (PathSeparate.sepGround (transitiveFormula (0 : Fin 1)) (by decide)
      (by decide +kernel)).enlarge (by decide) (by decide)

def allAt (x : Fin n) := rename (fun _ => x) GraphKit.Orders.both
def belowAt (x : Fin n) := rename (fun _ => x) GraphKit.Premise.aboveOmega
def groundFrame :=
  allAt (0 : Fin 1) :: (extraLaws.map (Order.closed 1) ++ Stored.theory 1)

theorem groundEq : Order.EqEnv groundFrame :=
  (Stored.env 1).weaken (fun _ i => .tail _ (List.mem_append_right _ i))

/-- Leave exactly the height of the deduction from the order laws to
the assertion that the critical ordinal contains omega. -/
abbrev SmallOrder := D scope (atGraph kappa GraphKit.Orders.both) (ceiling-2^224)

theorem withGround (o : SmallOrder) :
    Stored.S scope (fun _ : Fin 1 => kappa) (laws groundFrame) (ceiling-2^224) := by
  have a : H scope kappa (ceiling-2^224) :=
    Stored.grow ((((readRank (P:=Third.scope) (Graph.up L)).1).lift .raw).weaken
      (ranked (Graph.up Third.Y)))
  have t := Stored.init eqLaws (d:=ceiling-2^224) (by decide) (fun _ : Fin 1 => kappa)
    (fun _ => a)
  refine withOrdinals (by decide) ⟨t.live,?_⟩
  intro p hp
  rcases List.mem_cons.mp hp with rfl|h
  · rw [allAt,Line.read_ambient,Local.ambientRename]
    exact o
  rcases List.mem_append.mp h with v|v
  · obtain ⟨q,i,rfl⟩ := List.mem_map.mp v
    rw [Order.closed,Line.read_rename,Line.read_ambient,
      show (nm ∘ (fun _ : Fin 1 => kappa)) ∘ (Fin.elim0 : Fin 0 → Fin 1) =
        Fin.elim0 from funext fun i => i.elim0]
    exact Stored.grow (atRanks (prepared i))
  exact t.facts _ v

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphOrdinalGround

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphOrdinalStep
section



/-! # The empty ordinal and successor below a larger ordinal

Every member of i+1 is i or a member of i. Thus i+1 is transitive,
and if i belongs to a then every member of i+1 belongs to a. The
latter property excludes a ∈ i+1 by irreflexivity of a. Comparison
gives the required strict inequality unless i+1 = a.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Simple
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf get ap pad N carry comp)
open SetArithmetic (rename)
open Q5Bounds.Theory (ordinalFormula transitiveFormula)
open Decide.Graph (atAdjoin casesOr)
variable {n : Nat} {Γ : List (HF.Formula n)} {x y i j a : Fin n}

private theorem inside (E : EqEnv Γ) (o : Pf Γ (ordinalFormula a) 0)
    (u : Pf Γ (.mem i a) 0) (s : Pf Γ (successor i j) 0)
    (m : Pf Γ (.mem x j) 0) : Pf Γ (.mem x a) 50 := by
  let P := HF.Formula.mem x i
  let Q := HF.Formula.eq x i
  have h := (atAdjoin (g:=i) (p:=i) (h:=j) s x).left.ap m
  have l := trans (x:=x) (extra P o) (extra P u) (get (d:=0) List.mem_cons_self)
  have F := E.push Q
  have r := ap (F.mem (F.symm (get (u:=Q) (d:=0) List.mem_cons_self)) (F.refl a)) (extra Q u)
  exact casesOr h (of_decide_eq_true rfl) l r

private theorem down (E : EqEnv Γ) (o : Pf Γ (ordinalFormula i) 104)
    (s : Pf Γ (successor i j) 0)
    (m : Pf Γ (.mem x j) 0) (k : Pf Γ (.mem y x) 0) : Pf Γ (.mem y j) 181 := by
  let P := HF.Formula.mem x i
  let Q := HF.Formula.eq x i
  have h := (atAdjoin (g:=i) (p:=i) (h:=j) s x).left.ap m
  have l := trans (t:=x) (extra P o) (get (d:=0) List.mem_cons_self) (extra P k)
  have F := E.push Q
  have r := ap (F.mem (F.refl y) (get (u:=Q) (d:=0) List.mem_cons_self)) (extra Q k)
  have yi := casesOr h (of_decide_eq_true rfl) l r
  exact Decide.Graph.oldMember (g:=i) (p:=i) (h:=j) s yi

private theorem nextOrdinal (E : EqEnv Γ) (o : Pf Γ (ordinalFormula a) 0)
    (u : Pf Γ (.mem i a) 0) (s : Pf Γ (successor i j) 0) :
    Pf Γ (ordinalFormula j) 512 := by
  let P := HF.Formula.mem 0 j.succ
  let B := HF.Formula.mem (0 : Fin (n+2)) 1
  have h := added P Γ
  have k := added B (P :: Γ.map (rename Fin.succ))
  have f := comp h k
  have m : Pf (P :: Γ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have r := inside (x:=0) (j:=j.succ) (i:=i.succ) (a:=a.succ)
    (E.map h) (carry h o) (carry h u) (carry h s) m
  have l := ((Hit.mk (carry h o) (small (ordDepth a.succ))).right.atSlot 0).ap r
  have sm := down (i:=i.succ.succ) (j:=j.succ.succ) (x:=1) (y:=0) (E.map f)
    (carry f (ordinalDown o u)) (carry f s) (carry k m) (get List.mem_cons_self)
  have q : Goal Γ (transitiveFormula j) 193 := (done sm).imp.all.imp.all
  exact pad (q.leftRight (done l.pf).imp.all (small (ordDepth j))) (by decide)

private theorem emptyOrdinal (s : Pf Γ (empty j) 0) :
    Pf Γ (ordinalFormula j) 512 := by
  let P := HF.Formula.mem 0 j.succ
  let Δ := P :: Γ.map (rename Fin.succ)
  have h := (Hit.mk s (of_decide_eq_true rfl)).fresh.start
  have vacuous (q : HF.Formula (n+1)) (sz : GraphKit.depth q ≤ 430) :
      Pf Δ q 20 := by
    exact (extra (N q) h.pf).impI.classical.enlarge (by simp only [price,GraphKit.depth,Force.K]; omega) (by decide)
  have t : Goal Γ (transitiveFormula j) 26 :=
    (done (vacuous (sub 0 j.succ) (of_decide_eq_true rfl))).imp.all
  have u := vacuous (transitiveFormula 0) (of_decide_eq_true rfl)
  exact pad (t.leftRight (done u).imp.all (small (ordDepth j))) (by decide)

private theorem less (e : Inputs Γ) (o : Pf Γ (ordinalFormula a) 0)
    (u : Pf Γ (ordinalFormula j) 512) (excluded : Pf Γ (N (.mem a j)) (2^110+60))
    (h : Pf Γ (N (.eq j a)) 0) : Pf Γ (.mem j a) (2^111) := by
  let P := N (HF.Formula.mem j a)
  have k := e.compare u (pad o (by decide))
  have r := ap (ap (extra P k) (get (d:=0) List.mem_cons_self)) (extra P excluded)
  exact (ap (extra P h) r).impI.classical.enlarge (of_decide_eq_true rfl) (by decide)

theorem base (e : Inputs Γ) (o : Pf Γ (ordinalFormula a) 0)
    (s : Pf Γ (empty j) 0) (h : Pf Γ (N (.eq j a)) 0) :
    Pf Γ (.mem j a) (2^111) :=
  less e o (emptyOrdinal s)
    (pad ((Hit.mk s (of_decide_eq_true rfl)).atSlot a).pf (by decide)) h

theorem step (e : Inputs Γ) (o : Pf Γ (ordinalFormula a) 0)
    (x : Pf Γ (.mem i a) 0) (s : Pf Γ (successor i j) 0)
    (h : Pf Γ (N (.eq j a)) 0) : Pf Γ (.mem j a) (2^111) := by
  let P := HF.Formula.mem a j
  have u := inside (x:=a) (e.equality.push P) (extra P o) (extra P x)
    (extra P s) (get List.mem_cons_self)
  have bad := ap (extra P (e.irr (pad o (by decide)))) u
  exact less e o (nextOrdinal e.equality o x s)
    (pad ((done bad).imp (of_decide_eq_true rfl)) (by decide)) h

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Simple
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphOrdinalStep

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphOrdinalLimit
section



/-! # A regular ordinal cannot be a natural number

The unboundedness clause supplies a point strictly between every
member and the ordinal.  This contradicts the successor law using
only ordinal transitivity and irreflexivity. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Simple
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Force (Pf K get ap pad carry N)
open SetArithmetic (rename)
open private Line.rename_and from Hub.ClassCost
open GraphKit.Orders (regularF)
open Q5Bounds.Theory (ordinalFormula)
variable {n : Nat} {Γ : List (HF.Formula n)} {i j t a : Fin n}

private theorem noIntermediate (e : Inputs Γ)
    (oi : Pf Γ (ordinalFormula i) 512) (s : Pf Γ (successor i j) 48)
    (it : Pf Γ (.mem i t) 24) (tj : Pf Γ (.mem t j) 48) :
    Pf Γ .bot (2^110+100) := by
  have h : Hit Γ (andF ((HF.Formula.mem t j).imp (orF (.mem t i) (.eq t i)))
      ((orF (.mem t i) (.eq t i)).imp (.mem t j))) 50 :=
    (Hit.mk s (of_decide_eq_true rfl)).atSlot t
  have irr := e.irr oi
  let P := HF.Formula.mem t i
  have m : Pf (P :: Γ) P 0 := get List.mem_cons_self
  have u := trans (extra P oi) m (extra P it)
  have no : Pf Γ (N P) (2^110+57) :=
    (done (ap (extra P irr) u)).imp (of_decide_eq_true rfl)
  have eq := ap (h.left.ap tj).pf no
  exact pad (ap irr (ap (e.equality.mem (e.equality.refl i) eq) it)) (by decide)

private theorem denyAt (e : Inputs Γ) (r : Pf Γ (regularF a) 0)
    (s : Pf Γ (successor i j) 48) (x : Pf Γ (.mem i a) 24) :
    Pf Γ (N (.eq j a)) (2^111) := by
  let Q := HF.Formula.eq j a
  have h := Hit.mk r (small (regDepth ..))
  rw [regularF,GraphKit.Orders.regular,Line.rename_and] at h
  have l : Hit Γ (.all (.imp (.mem 0 a.succ)
      (ex (andF (.mem 1 0) (.mem 0 a.succ.succ))))) 72 := h.right.right.left
  let P := andF (HF.Formula.mem i.succ 0) (.mem 0 a.succ)
  have point : Hit (Q :: Γ) (ex P) 75 := ((l.atSlot i).ap x).under Q
  have k := added P (Q :: Γ)
  have eq : Pf (Q :: Γ) Q 0 := get List.mem_cons_self
  have E := (e.map (push Γ Q)).map k
  have rev := E.equality.symm (carry k eq)
  have tj := ap (E.equality.mem (E.equality.refl 0) rev) point.opened.right.pf
  have oi := ordinalDown (ordOfReg (pad r (by decide))) x
  have z := noIntermediate (t:=0) (i:=i.succ) (j:=j.succ) E
    (pad (carry k (extra Q oi)) (by decide)) (carry k (extra Q s))
    point.opened.left.pf (pad tj (by decide))
  exact ((point.elim (p:=.bot) (done z)).imp.raise (by decide)) (of_decide_eq_true rfl)

theorem denySucc (e : Inputs Γ) (r : Pf Γ (regularF a) 0)
    (s : Pf Γ (successor i j) 0) (x : Pf Γ (.mem i a) 0) :
    Pf Γ (N (.eq j a)) (2^111) :=
  denyAt e r (pad s (by decide)) (pad x (by decide))

theorem denyEmpty (e : Inputs Γ) (r : Pf Γ (regularF a) 0) (s : Pf Γ (empty j) 0) :
    Pf Γ (N (.eq j a)) (2^111) := by
  let Q := HF.Formula.eq j a
  have h := Hit.mk r (small (regDepth ..))
  rw [regularF,GraphKit.Orders.regular,Line.rename_and] at h
  let P := HF.Formula.mem 0 a.succ
  have point : Hit (Q :: Γ) (ex P) 48 := h.right.left.under Q
  have k := added P (Q :: Γ)
  have eq : Pf (Q :: Γ) Q 0 := get List.mem_cons_self
  have E := (e.equality.push Q).map k
  have rev := E.symm (carry k eq)
  have tj := ap (E.mem (E.refl 0) rev) point.opened.pf
  have b : Hit (P :: (Q :: Γ).map (rename Fin.succ)) (empty j.succ) 0 :=
    ⟨carry k (extra Q s),of_decide_eq_true rfl⟩
  have z := ap (b.atSlot 0).pf tj
  exact ((point.elim (p:=.bot) (done z)).imp.raise (by decide)) (of_decide_eq_true rfl)

theorem avoid (e : Inputs Γ) (r : Pf Γ (regularF a) 0) (S : Decide.NumberCases.Separate Γ)
    (h : Pf Γ Decide.NumberCases.seed 0) : Pf Γ (N (number a)) (2^112) := by
  let Q := number a
  have b := push Γ Q
  have E := e.map b
  have num : Pf (Q :: Γ) Q 0 := get List.mem_cons_self
  have d := Decide.NumberCases.decompose E.equality (S.map b) (extra Q h) (pad num (by decide))
  let A := empty a
  have k := E.map (push _ A)
  have no := denyEmpty (j:=a) k (extra A (extra Q r)) (get List.mem_cons_self)
  have ng : Pf (Q :: Γ) (N A) (2^111+3) :=
    (done (ap no (k.equality.refl a))).imp (of_decide_eq_true rfl)
  let P := andF (HF.Formula.mem 0 a.succ) (andF (number 0) (successor 0 a.succ))
  have prev : Hit (Q :: Γ) (ex P) (2^111+4) :=
    ⟨ap d ng,of_decide_eq_true rfl⟩
  have j := added P (Q :: Γ)
  have l := E.map j
  have den := denyAt (i:=0) (j:=a.succ) (a:=a.succ) l (carry j (extra Q r))
    prev.opened.right.right.pf prev.opened.left.pf
  have z := ap den (l.equality.refl a.succ)
  exact ((prev.elim (p:=.bot) (done z)).imp.raise (by decide)) (of_decide_eq_true rfl)

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Simple
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphOrdinalLimit

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphOrdinalSeed
section



/-! # A regular ordinal supplies the initial inductive set

Use the ordinal itself as the witness. Empty sets and successors of
members lie below it by comparison, since regularity excludes equality.
No assumption of Infinity is used to supply the seed.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Simple
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf get ap pad N carry comp)
open SetArithmetic (rename)
open Q5Bounds.Theory (ordinalFormula)
open GraphKit.Orders (regularF)
open Decide.NumberCases (baseAt nextAt closedAt induct)
variable {n : Nat} {Γ : List (HF.Formula n)} {i j a : Fin n}

private theorem initialMember (e : Inputs Γ) (r : Pf Γ (regularF a) 0)
    (s : Pf Γ (empty j) 0) : Pf Γ (.mem j a) (2^113) := by
  let O := ordinalFormula a
  let P := N (HF.Formula.eq j a)
  have ext := comp (Force.addContext Γ O) (Force.addContext (O::Γ) P)
  have q := base (a:=a) (j:=j) (e.map ext) (get (.tail _ List.mem_cons_self))
    (extra P (extra O s)) (get List.mem_cons_self)
  have d := denyEmpty e r s
  exact pad ((q.inlineProof (extra O d)).inlineProof (ordOfReg (pad r (by decide)))) (by decide)

private theorem successorMember (e : Inputs Γ) (r : Pf Γ (regularF a) 0)
    (x : Pf Γ (.mem i a) 0) (s : Pf Γ (successor i j) 0) :
    Pf Γ (.mem j a) (2^113) := by
  let O := ordinalFormula a
  let P := N (HF.Formula.eq j a)
  have ext := comp (Force.addContext Γ O) (Force.addContext (O::Γ) P)
  have q := step (a:=a) (j:=j) (e.map ext) (get (.tail _ List.mem_cons_self))
    (extra P (extra O x)) (extra P (extra O s)) (get List.mem_cons_self)
  have d := denySucc e r s x
  exact pad ((q.inlineProof (extra O d)).inlineProof (ordOfReg (pad r (by decide)))) (by decide)

private theorem startAt (e : Inputs Γ) (r : Pf Γ (regularF a) 0)
    (h : Pf Γ (ex (empty 0)) 0) : Pf Γ (baseAt a) (2^114) := by
  let P := empty (0 : Fin (n+1))
  have k := added P Γ
  have w : Pf (P :: Γ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have m := carry k r
  rw [renReg] at m
  have v := initialMember (j:=0) (e.map k) m w
  have u := w.andI v (of_decide_eq_true rfl)
  exact pad (h.exE (q:=baseAt a) (u.exFresh (of_decide_eq_true rfl))
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide)

private theorem next (e : Inputs Γ) (r : Pf Γ (regularF a) 0)
    (x : Pf Γ (.mem i a) 0) (h : Pf Γ (ex (successor i.succ 0)) 1024) :
    Pf Γ (nextAt a i) (2^114) := by
  let P := successor i.succ 0
  have k := added P Γ
  have w : Pf (P :: Γ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have m := carry k r
  rw [renReg] at m
  have v := successorMember (j:=0) (i:=i.succ) (e.map k) m (carry k x) w
  have u := w.andI v (of_decide_eq_true rfl)
  exact pad (h.exE (q:=nextAt a i) (u.exFresh (of_decide_eq_true rfl))
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide)

theorem seed (e : Inputs Γ) (empty : Pf Γ (ex (empty 0)) 0)
    (succ : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ x : Fin m, Pf Δ (ex (successor x.succ 0)) 1024)
    (r : Pf Γ (regularF a) 0) : Pf Γ Decide.NumberCases.seed (2^115) := by
  let P := HF.Formula.mem 0 a.succ
  have k := added P Γ
  have m := carry k r
  rw [renReg] at m
  have v := next (i:=0) (e.map k) m (get List.mem_cons_self) (succ k 0)
  have h : Goal Γ (closedAt a) (2^114+6) := (done v).imp.all
  have good : Goal Γ (induct a) (2^114+30) := (done (startAt e r empty)).leftRight h
  exact pad (Deriv.exI (p:=induct 0) a (good (of_decide_eq_true rfl))
    (of_decide_eq_true rfl)) (by decide)

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Simple
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphOrdinalSeed

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphOrdinalLower
section



/-! # A regular ordinal strictly below the critical point

The limit-stage hypothesis makes the critical point regular and hence
inhabited. Apply its cofinality clause to any one of these inhabitants. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Simple
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K pad)
open SetArithmetic (rename)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost
open GraphKit.Orders (limitStage regularF regular)
open Q5Bounds.Theory (ordinalFormula)
variable {n : Nat} {Γ : List (HF.Formula n)} {x : Fin n}

private theorem limit (o : Pf Γ (rename (fun _ => x) GraphKit.Orders.both) 0) :
    Hit Γ (rename (fun _ => x) limitStage) 24 := by
  have h := Source.Forcing.Realize.Critical.stageTight
  rw [Source.Forcing.Realize.dcStage,depth_and,depth_and,GraphKit.Orders.both,depth_and] at h
  rw [GraphKit.Orders.both,Line.rename_and] at o
  refine ⟨o.right ?_,?_⟩
  · simp only [price,depth_and,depth_rename,K]
    omega
  · have s := Order.regularDepth
    simp only [depth_rename,limitStage,GraphKit.Orders.above,depth_and,depth,depth_ex]
    omega

theorem isOrdinal (o : Pf Γ (rename (fun _ => x) GraphKit.Orders.both) 0) :
    Pf Γ (ordinalFormula x) 512 := by
  have h := limit o
  rw [limitStage,Line.rename_and] at h
  have s := h.left
  rw [regular,Line.rename_and] at s
  exact pad s.left.pf (by decide)

private def offer (x i y : Fin n) :=
  andF (.mem i y) (andF (.mem y x) (regularF y))

private theorem dropWitness {i : Fin n}
    (h : Hit Γ (ex (offer x.succ i.succ 0)) 51) :
    Pf Γ (ex (andF (.mem 0 x.succ) (regularF 0))) 99 := by
  have q := h.opened
  unfold offer at q
  refine h.elim (e:=36) ?_ ((show depth (ex (andF (.mem 0 x.succ) (regularF 0))) ≤ 430 by
    have a := regDepth (0 : Fin (n+1))
    rw [depth_ex,depth_and,depth]; omega))
  rw [Line.rename_ex]
  refine Goal.witness (d:=24) 0 ?_
  simp only [Line.rename_and,rename,renReg]
  exact done q.right.pf

theorem lowerReg (o : Pf Γ (rename (fun _ => x) GraphKit.Orders.both) 0) :
    Pf Γ (ex (andF (.mem 0 x.succ) (regularF 0))) 500 := by
  have h := limit o
  rw [limitStage,Line.rename_and] at h
  have s := h.left
  rw [regular,Line.rename_and] at s
  have t := s.right
  rw [Line.rename_and] at t
  have f := t.left
  rw [Line.rename_ex,rename] at f
  have p : Hit Γ (ex (.mem 0 x.succ)) 96 := f
  have b := h.right.push (.mem 0 x.succ)
  rw [Line.rename_comp] at b
  simp only [GraphKit.Orders.above,rename,Line.rename_ex,Line.rename_and,Line.rename_comp] at b
  have c := b.atSlot 0
  simp only [rename,Line.rename_ex,Line.rename_and,Line.rename_comp] at c
  have a : Hit (HF.Formula.mem 0 x.succ :: Γ.map (rename Fin.succ))
      ((HF.Formula.mem 0 x.succ).imp (ex (offer x.succ.succ 1 0))) 50 := c
  have r := dropWitness (x:=x.succ) (i:=0) (a.ap p.opened.pf)
  have sz : depth (ex (andF (.mem 0 x.succ) (regularF 0))) ≤ 430 := by
    have y := regDepth (0 : Fin (n+1))
    rw [depth_ex,depth_and,depth]; omega
  refine pad (p.elim (e:=99) ?_ sz) (by decide)
  simp only [Line.rename_ex,Line.rename_and,rename,renReg]
  exact done r

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Simple
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphOrdinalLower

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphOrdinalSupplied
section




/-! # The order laws supply an inductive set before the graph is closed -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0
open CutoffCompactness ScopeCalculus MoveLive
open CodeInduction CodeInduction.Quot
open GraphKit (ambient)
open SetArithmetic (rename)
open Stored (D H)
open Order.Compose.Joint.Simple (laws inputs)
open Force (Pf get pad)
open Source.Forcing.Realize.Critical
open Source.Forcing.Realize.Critical.Local.Vacant (emptySet groundEmpty)
open Q5Bounds.Theory (transitiveFormula)
open VonNeumannArithmetic (ex number successor)
open private Stored.grow from Hub.ForcingGraphEntrySet
variable {n : Nat} {Γ : List (HF.Formula n)}

open Order.Compose.Joint.Simple (Inputs seed)
open Q5Bounds.Frontend.SetProof.Order (closed)
open GraphKit.Orders (regularF limitStage)

open private Line.rename_and from Hub.ClassCost
open Decide.NumberCases (cutSet Separate)

theorem exclusions (h : closed n NumberSetup.separation ∈ Γ) : Separate Γ := by
  intro m Δ f i X s
  exact Foundation.reopenAt (p:=ex (cutSet (1 : Fin 6) 2 0))
    (Fin.cases X (fun _ => s)) (by decide +kernel) (i _ h)

theorem fromOrder {x : Fin n} (e : Inputs Γ)
    (empty : closed n emptySet ∈ Γ) (pair : Order.pairLaw n ∈ Γ)
    (union : Atoms.Equation.Unions Γ) (o : Pf Γ (allAt x) 0) :
    Pf Γ (closed n NumberSetup.seed) (2^116) := by
  have t := Order.Compose.Joint.Simple.limit o
  rw [limitStage,Line.rename_and] at t
  have r : Pf Γ (regularF x) 48 := t.left.pf
  let j := Force.addContext Γ (regularF x)
  have k := seed (a:=x) (e.map j) (get (j _ empty))
    (fun i y => pad (Decide.Graph.adjoinExists (e.equality.map (Force.comp j i))
      (i _ (j _ pair)) (union.map (Force.comp j i)) y y) (by decide))
    (get List.mem_cons_self)
  exact pad (k.inlineProof r) (by decide)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphOrdinalSupplied

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphOrdinalOmega
section





/-! # The exact natural numbers from an inductive set

Separate the predicate number on the seed X. For the reverse direction
of the defining equivalence, specialize the universal property of a
number at X itself.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Simple
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad)
open SetArithmetic (rename)
open private Line.rename_comp from Hub.ClassCost
open private LaverWA0.VonNeumannArithmetic.inductiveSet from Q5Bounds.Theory.VonNeumannArithmetic
variable {n : Nat} {Γ : List (HF.Formula n)} {X W x : Fin n}

private def slice (X W : Fin n) : HF.Formula n :=
  .all (iffF (.mem 0 W.succ) (andF (.mem 0 X.succ) (number 0)))

open GraphKit (depth depth_and depth_ex)
private theorem nDepth (x : Fin n) : depth (number x) = 19 := rfl
private theorem iDepth (x : Fin n) : depth (LaverWA0.VonNeumannArithmetic.inductiveSet x) = 17 := rfl
local macro "tiny" : tactic => `(tactic| (simp only [price, slice, Decide.numbers, iffF, depth_ex, depth_and, nDepth, iDepth, depth]; decide))

private theorem sliceAt (h : Pf Γ (LaverWA0.VonNeumannArithmetic.inductiveSet X) 0)
    (s : Pf Γ (slice X W) 0) (x : Fin n) :
    Pf Γ (iffF (.mem x W) (number x)) 90 := by
  have a : Pf Γ (iffF (.mem x W) (andF (.mem x X) (number x))) 2 :=
    (s.allE x).enlarge (max_le le_rfl (by tiny)) le_rfl
  have l : Pf Γ ((HF.Formula.mem x W).imp (number x)) 53 := by
    have p := ap (extra (.mem x W) (a.left (by tiny)))
      (get (d:=0) List.mem_cons_self)
    exact (p.right (by tiny)).impI.enlarge (by tiny) le_rfl
  have r : Pf Γ ((number x).imp (.mem x W)) 64 := by
    have p : Pf (number x :: Γ) (number x) 0 := get List.mem_cons_self
    have q : Pf (number x :: Γ) ((LaverWA0.VonNeumannArithmetic.inductiveSet X).imp (.mem x X)) 2 :=
      (p.allE X).enlarge (max_le le_rfl (by tiny)) le_rfl
    have b := (ap q (extra _ h)).andI p (by tiny)
    have i := ap (extra (number x) (a.right (by tiny))) b
    exact i.impI.enlarge (by tiny) (by decide)
  exact pad (l.andI r (by tiny)) (by decide)

private theorem exactSlice (h : Pf Γ (LaverWA0.VonNeumannArithmetic.inductiveSet X) 0) (s : Pf Γ (slice X W) 0) :
    Pf Γ (Decide.numbers W) 94 := by
  have i : Pf (Γ.map (rename Fin.succ)) (LaverWA0.VonNeumannArithmetic.inductiveSet X.succ) 0 := h.subst Fin.succ
  have c : Pf (Γ.map (rename Fin.succ)) (slice X.succ W.succ) 0 := s.subst Fin.succ
  exact (sliceAt i c 0).allI.enlarge (by tiny) le_rfl

private theorem fromInductive (h : Pf Γ (LaverWA0.VonNeumannArithmetic.inductiveSet X) 0)
    (s : closed n (PathSeparate.sepF (number (0 : Fin 1))) ∈ Γ) :
    Pf Γ (ex (Decide.numbers 0)) 154 := by
  have p : Pf Γ (ex (slice X.succ 0)) 2 :=
    PathSeparate.reopen (number (0 : Fin 1)) (by decide) (by decide +kernel) X Fin.elim0 s
  let Q := slice X.succ 0
  have b : Pf (Q :: Γ.map (rename Fin.succ)) (LaverWA0.VonNeumannArithmetic.inductiveSet X.succ) 0 :=
    extra Q (h.subst Fin.succ)
  have q := exactSlice (W:=0) b (get List.mem_cons_self)
  exact p.exE (q.exFresh (by tiny)) (by tiny)
    (by tiny)

theorem omegaOf (h : Pf Γ (closed n NumberSetup.seed) 0)
    (s : closed n (PathSeparate.sepF (number (0 : Fin 1))) ∈ Γ) :
    Pf Γ (ex (Decide.numbers 0)) 400 := by
  change Pf Γ (ex (LaverWA0.VonNeumannArithmetic.inductiveSet 0)) 0 at h
  let Q := LaverWA0.VonNeumannArithmetic.inductiveSet (0 : Fin (n+1))
  have i := added Q Γ
  have w := i _ s
  rw [closed,Line.rename_comp,show Fin.succ ∘ (Fin.elim0 : Fin 0 → Fin n) = Fin.elim0
    from funext (fun t => t.elim0)] at w
  have p := fromInductive (X:=0) (get List.mem_cons_self) w
  exact pad (h.exE (q:=ex (Decide.numbers 0)) (e:=154) p (by tiny)
    (by tiny)) (by decide)

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Simple
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphOrdinalOmega

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphOrdinalDown
section





/-! # Transitivity of internal numbers

The transitive members of any inductive seed form another inductive set.
Applying the defining universal property of a number to this subset gives
transitivity, without any induction on an external numeral.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Simple
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Theory (transitiveFormula)
open Force (Pf K get ap pad carry N)
open SetArithmetic (rename)
open Decide.NumberCases (induct baseAt nextAt closedAt)
variable {n : Nat} {Γ : List (HF.Formula n)} {x y z t X Y : Fin n}

private theorem throughStep (E : EqEnv Γ) (s : Pf Γ (successor x z) 24)
    (tr : Pf Γ (transitiveFormula x) 80)
    (m : Pf Γ (.mem y z) 0) (k : Pf Γ (.mem t y) 0) :
    Pf Γ (.mem t z) 200 := by
  have v : Pf Γ (Decide.Graph.adjoin x x z) 24 := s
  have split := (Decide.Graph.atAdjoin v y).left.ap m
  have first : Pf (.mem y x :: Γ) (.mem t x) 86 := by
    let H := HF.Formula.mem y x
    have l := (Hit.mk (Order.extra H tr) (of_decide_eq_true rfl)).atSlot y
    exact (((l.ap (get (d:=0) List.mem_cons_self)).atSlot t).ap (Order.extra H k)).pf
  have second : Pf (.eq y x :: Γ) (.mem t x) 13 := by
    let H := HF.Formula.eq y x
    let D := E.push H
    exact ap (D.mem (D.refl t) (get (d:=0) List.mem_cons_self)) (Order.extra H k)
  exact pad (Decide.Graph.oldMember v (Decide.Graph.casesOr split
    (of_decide_eq_true rfl) first second)) (by decide)

private theorem stepTrans (E : EqEnv Γ) (s : Pf Γ (successor x z) 24)
    (tr : Pf Γ (transitiveFormula x) 80) : Pf Γ (transitiveFormula z) 256 := by
  let Δ := HF.Formula.mem 0 z.succ :: Γ.map (rename Fin.succ)
  let Θ := HF.Formula.mem (0 : Fin (n+2)) 1 :: Δ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ Δ := Order.added _ _
  have j : Force.extend Fin.succ Δ Θ := Order.added _ _
  have v : Pf Θ (.mem 1 z.succ.succ) 0 := carry j (get (Γ:=Δ) List.mem_cons_self)
  have r := throughStep (x:=x.succ.succ) (z:=z.succ.succ) (y:=1) (t:=0) (E.map (Force.comp i j))
    (carry (Force.comp i j) s) (carry (Force.comp i j) tr) v (get List.mem_cons_self)
  exact r.impI.allI.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)

private def pick (X Y : Fin n) :=
  let q := andF (.mem 0 X.succ) (transitiveFormula 0)
  HF.Formula.all (andF ((HF.Formula.mem 0 Y.succ).imp q) (q.imp (.mem 0 Y.succ)))

private theorem readPick (c : Pf Γ (pick X Y) 0) (x : Fin n) :
    Pf Γ ((HF.Formula.mem x Y).imp (andF (.mem x X) (transitiveFormula x))) 26 ∧
    Pf Γ ((andF (.mem x X) (transitiveFormula x)).imp (.mem x Y)) 26 := by
  have l := (Hit.mk c (of_decide_eq_true rfl)).atSlot x
  exact ⟨l.left.pf,l.right.pf⟩

private theorem keepZero (c : Pf Γ (pick X Y) 0) (u : Pf Γ (baseAt X) 24) :
    Pf Γ (baseAt Y) 480 := by
  let P := andF (empty 0) (HF.Formula.mem 0 X.succ)
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=P)
  have t : Pf (P :: Γ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have e := t.left (of_decide_eq_true rfl)
  have m := t.right (of_decide_eq_true rfl)
  have tr : Pf (P :: Γ.map (rename Fin.succ)) (transitiveFormula 0) 128 := by
    let Δ := HF.Formula.mem (0 : Fin (n+2)) 1 :: (P :: Γ.map (rename Fin.succ)).map (rename Fin.succ)
    have r : Pf Δ (N (.mem 0 1)) 26 := e.fresh.weaken (fun _ h => .tail _ h)
      |>.enlarge (of_decide_eq_true rfl) le_rfl
    let B := HF.Formula.all ((HF.Formula.mem (0 : Fin (n+3)) 1).imp (.mem 0 2))
    have bad := ap r (get (d:=0) List.mem_cons_self)
    exact (Order.extra (N B) bad).impI.classical.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)
  have co : Pf (P :: Γ.map (rename Fin.succ)) (pick X.succ Y.succ) 0 := carry i c
  have k := ap (readPick co 0).2 (m.andI tr (of_decide_eq_true rfl))
  have a := e.andI k (of_decide_eq_true rfl)
  exact pad (u.exE (q:=baseAt Y) (a.exFresh (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl)) (by decide)

private theorem keepStep (E : EqEnv Γ) (c : Pf Γ (pick X Y) 0)
    (u : Pf Γ (closedAt X) 24) (m : Pf Γ (.mem x Y) 0) :
    Pf Γ (nextAt Y x) 512 := by
  have k := ap (readPick c x).1 m
  have r : Pf Γ ((HF.Formula.mem x X).imp (nextAt X x)) 26 :=
    (u.allE x).enlarge (max_le le_rfl (of_decide_eq_true rfl)) le_rfl
  have old := ap r (k.left (of_decide_eq_true rfl))
  let P := andF (successor x.succ 0) (HF.Formula.mem 0 X.succ)
  let D := P :: Γ.map (rename Fin.succ)
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=P)
  have b : Pf D P 0 := get List.mem_cons_self
  have a := b.left (of_decide_eq_true rfl)
  have v := b.right (of_decide_eq_true rfl)
  have tr : Pf D (transitiveFormula x.succ) 80 :=
    pad (carry i (k.right (of_decide_eq_true rfl))) (by decide)
  have co : Pf D (pick X.succ Y.succ) 0 := carry i c
  have l := ap (readPick co 0).2 (v.andI (stepTrans (E.map i) a tr) (of_decide_eq_true rfl))
  have z := a.andI l (of_decide_eq_true rfl)
  exact pad (old.exE (q:=nextAt Y x) (z.exFresh (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl)) (by decide)

private theorem preserve (E : EqEnv Γ) (c : Pf Γ (pick X Y) 0)
    (u : Pf Γ (induct X) 0) : Pf Γ (induct Y) 600 := by
  have z := keepZero c (u.left (of_decide_eq_true rfl))
  let p := HF.Formula.mem 0 Y.succ
  let D := p :: Γ.map (rename Fin.succ)
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=p)
  have co : Pf D (pick X.succ Y.succ) 0 := carry i c
  have old : Pf D (closedAt X.succ) 24 := carry i (u.right (of_decide_eq_true rfl))
  have t := keepStep (x:=0) (E.map i) co old (get List.mem_cons_self)
  have v : Pf Γ (closedAt Y) 518 :=
    t.impI.allI.enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (z.andI v (of_decide_eq_true rfl)) (by decide)

private theorem usingSeed (S : Inputs Γ)
    (s : Order.closed n (PathSeparate.sepF (transitiveFormula (0 : Fin 1))) ∈ Γ)
    (i : Pf Γ (induct X) 0) (num : Pf Γ (number x) 0) :
    Pf Γ (transitiveFormula x) 800 := by
  let P := pick X.succ 0
  let D := P :: Γ.map (rename Fin.succ)
  have e := Atoms.Mem.bind (Γ:=Γ) (a:=P)
  have c : Pf D P 0 := get List.mem_cons_self
  have good := preserve (X:=X.succ) (Y:=0) (S.equality.map e) c (carry e i)
  have q : Pf D (number x.succ) 0 := carry e num
  have p : Pf D ((induct 0).imp (.mem x.succ 0)) 2 :=
    (q.allE 0).enlarge (of_decide_eq_true rfl) le_rfl
  have v := (ap (readPick (X:=X.succ) (Y:=0) c x.succ).1 (ap p good)).right (of_decide_eq_true rfl)
  have sep : Pf Γ (ex P) 2 :=
    Foundation.reopenAt (p:=PathSeparate.schema (transitiveFormula (0 : Fin 1)))
      (fun _ => X) (of_decide_eq_true rfl) s
  exact pad (sep.exE (q:=transitiveFormula x) v (of_decide_eq_true rfl)
    (of_decide_eq_true rfl)) (by decide)

theorem transNumber (S : Inputs Γ)
    (s : Order.closed n (PathSeparate.sepF (transitiveFormula (0 : Fin 1))) ∈ Γ)
    (h : Pf Γ Decide.NumberCases.seed 0) (num : Pf Γ (number x) 0) :
    Pf Γ (transitiveFormula x) (2^220) := by
  let P := induct (0 : Fin (n+1))
  have e := Atoms.Mem.bind (Γ:=Γ) (a:=P)
  have l := usingSeed (X:=0) (x:=x.succ) (S.map e) (e _ s) (get List.mem_cons_self) (carry e num)
  exact pad (h.exE (q:=transitiveFormula x) l (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide)

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Simple
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphOrdinalDown

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphOrdinalAbove
section










/-! Comparison with a non-numerical member of κ puts the set of numbers in κ. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Simple
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad N carry)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp Line.rename_number
  from Hub.ClassCost
open GraphKit.Orders (regularF)
open Q5Bounds.Theory (ordinalFormula transitiveFormula)
open Decide
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z t a b c w s : Fin n} {f : Fin n → Fin m}

private theorem overNumber (e : Inputs Γ) (S : NumberCases.Separate Γ)
    (num : Pf Γ (numbers w) 0) :
    Pf Γ (transitiveFormula w) 1200 := by
  let p := HF.Formula.mem 0 w.succ
  let q := HF.Formula.mem (0 : Fin (n+2)) 1
  let B := p :: Γ.map (rename Fin.succ)
  let A := q :: B.map (rename Fin.succ)
  have lift := added q B
  have j := Force.comp (added p Γ) lift
  have l : Pf A (.mem 1 w.succ.succ) 0 := carry lift (get (u:=p) List.mem_cons_self)
  have b := carryNumbers j (pad num (by decide : 0 ≤ 48))
  have k := ap (testNumber b 1).1 l
  have d := NumberCases.memberNumber (e.map j).equality (S.map j)
    (pad k (by decide)) (b:=0) (get List.mem_cons_self)
  have h := ap (testNumber b 0).2 d
  have a : Goal Γ (transitiveFormula w) 893 := (done h).imp.all.imp.all
  exact pad (a (of_decide_eq_true rfl)) (by decide)

private theorem omegaOrd (e : Inputs Γ) (S : NumberCases.Separate Γ)
    (num : Pf Γ (numbers w) 0)
    (tn : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ x, Pf Δ (number x) 0 → Pf Δ (transitiveFormula x) (2^220)) :
    Pf Γ (ordinalFormula w) (2^221) := by
  let p := HF.Formula.mem 0 w.succ
  let B := p :: Γ.map (rename Fin.succ)
  have j := added p Γ
  have b := carryNumbers j (pad num (by decide : 0 ≤ 48))
  have k := ap (testNumber b 0).1 (get (d:=0) List.mem_cons_self)
  have h := tn (Force.comp j (push B (number 0))) 0 (get List.mem_cons_self)
  have a : Goal Γ (ordinalFormula w) (max 1200 (75+2^220+2+4)+24) :=
    (done (overNumber e S num)).leftRight (done (h.inlineProof k)).imp.all
  exact pad (a (small (ordDepth ..))) (by decide)

private theorem lowerOmega (e : Inputs Γ) (ox : Pf Γ (ordinalFormula x) 512)
    (ow : Pf Γ (ordinalFormula w) 0) (nw : Pf Γ (numbers w) 0)
    (b : Pf Γ (.mem a x) 24) (nb : Pf Γ (N (number a)) (2^112)) :
    Pf Γ (.mem w x) (2^114) := by
  let h := N (HF.Formula.mem w x)
  let p := HF.Formula.mem x w
  have ord := e.compare (pad ow (by decide)) ox
  have k := testNumber (pad nw (by decide)) a
  have m : Pf (p :: Γ) p 0 := get List.mem_cons_self
  have v := trans (extra p ow) m (extra p b)
  have deny : Pf Γ (N p) (2^112+3) := (done (ap (extra p nb) (ap (extra p k.1) v))).imp
    (of_decide_eq_true rfl)
  have r := ap (ap (extra h ord) (get (d:=0) List.mem_cons_self)) (extra h deny)
  have E := e.equality.push h
  have y := ap (E.mem (E.refl a) (E.symm r)) (extra h b)
  have u := ap (extra h nb) (ap (extra h k.1) y)
  exact u.impI.classical.enlarge (of_decide_eq_true rfl) (by decide)

private theorem memberFromLimit (e : Inputs Γ) (S : NumberCases.Separate Γ)
    (h : Pf Γ NumberCases.seed 0)
    (o : Pf Γ (rename (fun _ => x) GraphKit.Orders.both) 0)
    (nw : Pf Γ (numbers w) 0) (ow : Pf Γ (ordinalFormula w) 0) :
    Pf Γ (.mem w x) (2^115) := by
  let P := andF (HF.Formula.mem (0 : Fin (n+1)) x.succ) (regularF 0)
  let B := P :: Γ.map (rename Fin.succ)
  have j := added P Γ
  have p : Pf B P 0 := get List.mem_cons_self
  have d : depth P ≤ 210 := by
    have := regDepth (0 : Fin (n+1))
    simp only [P,depth_and,depth]; omega
  have u : price P ≤ K := by unfold K price; omega
  have b : Pf B (.mem 0 x.succ) 24 := p.left u
  have r : Pf B (regularF 0) 24 := p.right u
  have j' := Force.comp j (push B (regularF 0))
  have c := avoid (a:=0) (e.map j') (get List.mem_cons_self) (S.map j') (carry j' h)
  have v := lowerOmega (e.map j') (x:=x.succ) (w:=w.succ)
    (carry j' (isOrdinal o)) (carry j' ow) (carryNumbers j' nw) (extra _ b) c
  exact pad ((lowerReg o).exE (q:=.mem w x) (v.inlineProof r) (by
    change price (ex P) + 64 ≤ K
    rw [price,depth_ex]; unfold K; omega)
    (of_decide_eq_true rfl)) (by decide)

private def omegaBelow (x : Fin n) := ex (andF (.mem 0 x.succ) (numbers 0))

private theorem byNumbers (e : Inputs Γ) (S : NumberCases.Separate Γ)
    (h : Pf Γ NumberCases.seed 0)
    (o : Pf Γ (rename (fun _ => x) GraphKit.Orders.both) 0)
    (nw : Pf Γ (numbers w) 0) (ow : Pf Γ (ordinalFormula w) (2^221)) :
    Pf Γ (omegaBelow x) (2^222) := by
  let p := ordinalFormula w
  have j := push Γ p
  have l := memberFromLimit (e.map j) (S.map j) (extra p h) (extra p o)
    (extra p nw) (get List.mem_cons_self)
  have i := (l.inlineProof ow).andI nw (of_decide_eq_true rfl)
  exact pad (Deriv.exI (p:=andF (.mem 0 x.succ) (numbers 0)) w i (of_decide_eq_true rfl)) (by decide)

theorem above (e : Inputs Γ) (S : NumberCases.Separate Γ)
    (h : Pf Γ (closed n NumberSetup.seed) 0)
    (s : closed n (PathSeparate.sepF (number (0 : Fin 1))) ∈ Γ)
    (t : closed n (PathSeparate.sepF (transitiveFormula (0 : Fin 1))) ∈ Γ)
    (o : Pf Γ (rename (fun _ => x) GraphKit.Orders.both) 0) :
    Pf Γ (rename (fun _ => x) GraphKit.Premise.aboveOmega) (2^223) := by
  let p := numbers (0 : Fin (n+1))
  let B := p :: Γ.map (rename Fin.succ)
  have j := added p Γ
  have a : Pf B p 0 := get List.mem_cons_self
  have tn := omegaOrd (w:=0) (e.map j) (S.map j) a
    (fun k _ m => transNumber ((e.map j).map k) (k _ (j _ t)) (carry (Force.comp j k) h) m)
  have oi := carry j o
  rw [Line.rename_comp] at oi
  have b := byNumbers (w:=0) (x:=x.succ) (e.map j) (S.map j) (carry j h) oi a tn
  change Pf Γ (omegaBelow x) (2^223)
  exact pad ((omegaOf h s).exE (q:=omegaBelow x) b (of_decide_eq_true rfl)
    (of_decide_eq_true rfl)) (by decide)

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Simple
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphOrdinalAbove

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphOrdinalFinish
section



/-! # The first rank contains the natural numbers -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0
open CutoffCompactness ScopeCalculus MoveLive
open CodeInduction CodeInduction.Quot
open GraphKit (ambient)
open SetArithmetic (rename)
open Stored (D H)
open Order.Compose.Joint.Simple (laws inputs)
open Force (Pf get pad)
open Source.Forcing.Realize.Critical
open Source.Forcing.Realize.Critical.Local.Vacant (emptySet groundEmpty)
open Q5Bounds.Theory (transitiveFormula)
open VonNeumannArithmetic (ex number successor)
open private Stored.grow from Hub.ForcingGraphEntrySet
variable {n : Nat} {Γ : List (HF.Formula n)}

open Order.Compose.Joint.Simple (above)

private theorem paid {p : HF.Formula 0} (h : p ∈ extraLaws) :
    Order.closed 1 p ∈ laws groundFrame :=
  .tail _ (.tail _ (.tail _ (.tail _ (List.mem_append_left _ (List.mem_map_of_mem h)))))

/-- Use the regular ordinal itself to start the construction. In particular
the ground seed here is derived before we assume any set of all numbers. -/
theorem aboveAt : Pf (laws groundFrame) (belowAt 0) (2^224) := by
  have e := inputs groundEq
  have o : Pf (laws groundFrame) (allAt 0) 0 :=
    get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  have h := fromOrder e (paid (.head _)) (paid (.tail _ (.head _)))
    (paid (.tail _ (.tail _ (.head _)))) o
  let j := Force.addContext (laws groundFrame) (Order.closed 1 NumberSetup.seed)
  have a := above (x:=0) (e.map j)
    (exclusions (j _ (paid (.tail _ (.tail _ (.tail _ (.head _)))))))
    (get List.mem_cons_self)
    (j _ (paid (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (j _ (paid (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (Order.extra _ o)
  exact pad (a.inlineProof h) (by decide)

theorem aboveInitial (o : SmallOrder) :
    D scope (atGraph kappa GraphKit.Premise.aboveOmega) ceiling := by
  have u := aboveAt.transport le_rfl (withGround o)
  rw [belowAt,Line.read_ambient,Local.ambientRename] at u
  exact Stored.grow u

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphOrdinalFinish

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexSmaller
section




/-! A rank computation on the target supplies a rank for L below λ.
The separately chosen rank κ agrees with that value by uniqueness. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx lower)
open Uniform (inputScope)
open Graph (C up)
open GraphKit (ambient depth Clause levelFormula stageAbove boundedStage)
open ForcedFinish.Link.Accept.Natural (ambientCost)
open ForcedFinish.Link (both)
open VonNeumannArithmetic (entry andF)
open Force (K)
open Stored (H D J imageOf six)
open GraphKit.Premise (aboveOmega)
open RawCollect (guardRank)
open Source.Forcing.Realize (dcStage)
variable {F : Ctx} {Γ : Assumptions F} {d h k n : Nat}
  {a c t : Idx F}

namespace Index
open GraphKit (rankFormula)
open SetArithmetic (two)
open private Stored.guardedForall from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunction
open private Stored.grow from Hub.ForcingGraphEntrySet
variable {G : Ctx} {x y u v e b : Idx F}

open private Stored.readAll Stored.readImp from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunction
open private Stored.readMember Stored.readExists from Hub.ForcingGraphDownBase
open Measure.Pinned (binary registered)
open SetArithmetic (rename)
open Force (Pf get)

open Order.Compose.Rho (rank renRank rankSize holds holdDepth gain)
open Force (ap pad carry)
open GraphKit (depth_and depth_ex)
open private Line.rename_comp from Hub.ClassCost

private theorem sameOutput {Ξ : List (HF.Formula n)} {i j a : Fin n}
    (u : Pf Ξ (rename Fin.elim0 (univalent rankFormula)) 0)
    (left : Pf Ξ (rank a i) 24) (right : Pf Ξ (rank a j) 0) : Pf Ξ (.eq i j) 32 := by
  change Pf Ξ (rename Fin.elim0 (.all (holds 0))) 0 at u
  have z := holdDepth (0 : Fin (0+1))
  unfold holds at u z
  have b := u.specialise a (capGap (by simp only [depth] at z ⊢; omega))
  have c := b.specialise i (capGap (by simp only [depth] at z ⊢; omega))
  have f := c.specialise j (capGap (by simp only [depth] at z ⊢; omega))
  simp only [rename,renRank] at f
  have law : Pf Ξ ((rank a i).imp ((rank a j).imp (.eq i j))) 6 := f
  exact pad (ap (ap law left) right) (by decide)

theorem useGain {Ξ : List (HF.Formula n)} {i j a : Fin n}
    (e : Order.EqEnv Ξ) (u : Pf Ξ (rename Fin.elim0 (univalent rankFormula)) 0)
    (k : Pf Ξ (rank a i) 0) (g : Pf Ξ (gain a j) 256) : Pf Ξ (.mem i j) 320 := by
  let A := andF (rank a.succ 0) (.mem 0 j.succ)
  let Δ := A :: Ξ.map (rename Fin.succ)
  have ext : Force.extend Fin.succ Ξ Δ := fun _ h => .tail _ (List.mem_map_of_mem h)
  have h : Pf Δ A 0 := get List.mem_cons_self
  have s : depth A ≤ 100 := by
    have := rankSize a.succ 0
    simp only [A,depth_and,depth]; omega
  have uk := carry ext u
  rw [Line.rename_comp,show Fin.succ ∘ (Fin.elim0 : Fin 0 → Fin n) = Fin.elim0 from
    funext fun i => i.elim0] at uk
  have kk := carry ext k
  rw [renRank] at kk
  have v := sameOutput uk (h.left (capGap (s.trans (by decide)))) kk
  have r := ap ((e.next A).mem v ((e.next A).refl j.succ)) (h.right (capGap (s.trans (by decide))))
  exact pad (g.exE (q:=.mem i j) r (fitsGap (by rw [depth_ex]; change depth A + 3 ≤ _; omega))
    (of_decide_eq_true rfl)) (by decide)

private def smallerSites : Fin 4 → Idx frame :=
  Fin.cases (arrive L) (Fin.cases target (Fin.cases kappa (fun _ => lambda)))

private def smallerFacts : List (HF.Formula 4) :=
  [rename Fin.elim0 (univalent rankFormula),rank 0 2,rank 1 3,.mem 0 1]
private def smallerTheory := smallerFacts ++ Stored.theory 4

private theorem smallerInputs (u : Tight)
    (l : D scope (mem (arrive L) target) (ceiling-2000)) :
    Stored.S scope smallerSites smallerTheory (ceiling-2000) := by
  have hk := ((readRank (P:=Third.scope) (up L)).1.lift .raw).weaken (ranked (up Third.Y))
  have ht := (readRank (P:=leftCtx) (up Third.Y)).1
  have hl := (((((liveL.lift .raw).weaken Third.law).lift .raw).weaken (ranked (up L))).lift .raw
    |>.weaken (ranked (up Third.Y)))
  have hy := (((Third.live.lift .raw).weaken (ranked (up L))).lift .raw).weaken (ranked (up Third.Y))
  have live : ∀ i, H scope (smallerSites i) (ceiling-2000) :=
    Fin.cases (Stored.grow hl) (Fin.cases (Stored.grow hy)
      (Fin.cases (Stored.grow hk) (fun _ => Stored.grow ht)))
  have s := Stored.init eqLaws (d:=ceiling-2000) (by decide) smallerSites live
  refine ⟨live,?_⟩
  intro p hp
  rcases List.mem_append.mp hp with h|h
  · rw [Line.read_ambient]
    simp only [smallerFacts,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    · rw [Local.ambientRename,
        show (nm ∘ smallerSites) ∘ (Fin.elim0 : Fin 0 → Fin 4) = Fin.elim0 from funext fun i => i.elim0]
      exact u
    · rw [Order.Compose.Rho.rank,binary,Local.ambientRename,SetArithmetic.two_map]
      have h := ((readRank (P:=Third.scope) (up L)).2.lift .raw).weaken (ranked (up Third.Y))
      rw [Compose.weaken,value,binaryMap] at h
      exact Stored.grow h
    · rw [Order.Compose.Rho.rank,binary,Local.ambientRename,SetArithmetic.two_map]
      exact Stored.grow (readRank (P:=leftCtx) (up Third.Y)).2
    · exact l
  · exact s.facts _ h

theorem smallerWith (u : Tight) (l : D scope (mem (arrive L) target) (ceiling-2000)) :
    D scope (mem kappa lambda) ceiling := by
  have e : Order.EqEnv smallerTheory :=
    (Stored.env 4).weaken fun _ h => List.mem_append_right _ h
  have g := Order.Compose.Rho.lower (t:=0) (s:=1) (u:=3) e
    (get (.tail _ (.tail _ (.head _)))) (get (.tail _ (.tail _ (.tail _ (.head _)))))
  have r := useGain (i:=2) e (get (.head _)) (get (.tail _ (.head _))) g
  have t := r.transport le_rfl (smallerInputs u l)
  rw [Line.read_ambient] at t
  exact Stored.grow t

theorem smaller (u : Tight) : D scope (mem kappa lambda) ceiling :=
  smallerWith u levelMember

end Index
end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexSmaller

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexCover
section



/-! # A level computation contains every member of its argument

In a graph computing the level of s, each t ∈ s has a computation v
whose entire power set is contained in the answer. By the induction
hypothesis t ⊆ v, so t itself is in the answer. No ordinal hypothesis
and no uniqueness of the computation are needed. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Envelope
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth)
open Force (Pf K get ap pad)
open SetArithmetic (rename)
open Line.Ground (inductionF progressiveF beforeF)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {t s u : Fin n}

def holds (s : Fin n) := HF.Formula.all ((level s.succ 0).imp (sub s.succ 0))
def prior (s : Fin n) := HF.Formula.all ((HF.Formula.mem 0 s.succ).imp (holds 0))
def Q : HF.Formula 1 := holds 0

theorem renHolds (f : Fin n → Fin m) (s : Fin n) :
    rename f (holds s) = holds (f s) := by
  rw [holds,rename,rename,renLevel,renSub]
  rfl

theorem renPrior (f : Fin n → Fin m) (s : Fin n) :
    rename f (prior s) = prior (f s) := by
  rw [prior,rename,rename,rename,renHolds]
  rfl

theorem holdDepth (s : Fin n) : depth (holds s) ≤ 60 := by
  have h := levelDepth s.succ 0
  simp only [holds,sub,depth]
  omega

theorem use (p : Hit Γ (holds s) d) (r : Pf Γ (level s u) 72) :
    Pf Γ (sub s u) (max (d+2) 72+1) := by
  have a := p.atSlot u
  rw [rename,renLevel,renSub] at a
  exact (a.ap r).pf

theorem present (q : Hit Γ (holds t) 3) (a : Pf Γ (level s u) 0)
    (h : Pf Γ (.mem t s) 0) : Pf Γ (.mem t u) 180 := by
  have w := (Hit.mk a (small (levelDepth ..))).graph
  let P := record 0 s.succ u.succ
  have b := w.opened
  have c := (b.left.rowAt b.right.pf).cover (t:=t.succ) (Force.carry (added P Γ) h)
  let D := andF (entry (Fin.succ (0 : Fin (n+1))) t.succ.succ 0) (powers u.succ.succ 0)
  have g := b.left.push D
  rw [renGood] at g
  have k := levelOf g c.opened.left.pf
  have e := (q.push P).push D
  rw [renHolds,renHolds] at e
  have t' := use e (pad k (by decide))
  have p := c.opened.right.atSlot t.succ.succ
  rw [rename,renSub,rename] at p
  have r := (p.ap t').pf
  exact pad (w.elim (c.elim (done r)) (by rw [depth]; decide)) (by decide)

theorem included (i : Pf Γ (prior s) 0) (a : Pf Γ (level s u) 0) : Pf Γ (sub s u) 186 := by
  let p := HF.Formula.mem 0 s.succ
  have j : Hit Γ (prior s) 0 := ⟨i,by
    have := holdDepth (0 : Fin (n+1))
    simp only [prior,depth]; omega⟩
  have f := (j.push p)
  rw [renPrior] at f
  have k := f.atSlot 0
  rw [rename,rename,renHolds] at k
  have l := Force.carry (added p Γ) a
  rw [renLevel] at l
  have r := present (k.ap (e:=0) (get List.mem_cons_self)) l (get List.mem_cons_self)
  have g : Goal Γ (sub s u) 186 := (done r).imp.all
  exact g (of_decide_eq_true rfl)

theorem progress (Γ : List (HF.Formula n)) :
    Pf Γ (.all (.imp (prior 0) (holds 0))) 198 := by
  let i := prior (0 : Fin (n+1))
  let Δ := i :: Γ.map (rename Fin.succ)
  let p := level (Fin.succ (0 : Fin (n+1))) 0
  have b : Pf Δ i 0 := get List.mem_cons_self
  have c := Force.carry (added p Δ) b
  rw [show i = prior 0 from rfl,renPrior] at c
  have r := included (u:=0) c (get List.mem_cons_self)
  have j := holdDepth (0 : Fin (n+1))
  have k := holdDepth (0 : Fin (n+2))
  have v : Goal Γ (.all (.imp (prior 0) (holds 0))) 198 := (done r).imp.all.imp.all
  exact v (by simp only [prior,depth]; omega)

theorem general (i : closed n (inductionF Q) ∈ Γ) : Pf Γ (.all (holds 0)) 199 := by
  have a : Pf Γ (closed n (inductionF Q)) 0 := get i
  simp only [closed,inductionF,progressiveF,beforeF,Q,rename,renHolds] at a
  exact ap a (progress Γ)

end Q5Bounds.Frontend.SetProof.Order.Compose.Envelope
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexCover

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingCheckLowTags
section


/-! # Check names as a special case of the common graph recursion -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Hierarchy.FirstHead.CheckLow.Build
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open GraphKit (depth)
open Force (K checkAt)
open Source.Forcing.Realize.Critical (context)
open SetArithmetic (rename)
variable {n m : Nat}

def available (x : Fin n) := ex (checkAt 0 x.succ)

theorem renAvail (f : Fin n → Fin m) (x : Fin n) :
    rename f (available x) = available (f x) :=
  Compute.availableMap (k:=.check) f x

theorem availDepth (x : Fin n) : depth (available x) ≤ 52 := Compute.availableDepth .check x

def predicate : HF.Formula 1 := available 0
def allChecks : HF.Formula 0 := .all predicate

theorem predicateDepth : depth predicate ≤ 52 := availDepth _

theorem atSetup :
    Source.Deduction context (GraphKit.ambient allChecks Fin.elim0) K (2^253+9946) :=
  Compute.atSetup .check

end Q5Bounds.Frontend.SetProof.Hierarchy.FirstHead.CheckLow.Build
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingCheckLowTags

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingCheckLowInput
section



/-! # The check premise in the first-head argument with both order tables open -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Hierarchy.FirstHead.CheckLow.Build
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K checkAt pad get ap carry comp)
open SetArithmetic (rename two three)
open Order.Compose
open Decide
open Line.Ground (inductionF progressiveF beforeF depth_induction)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
open Atoms.Equation (join joinIntro Unions openOne forEach allIn)
variable {n m e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {S C U B g x t y z v : Fin n}

open Q5Bounds.Q5
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open RawAccessibleNames (guard)
open GraphKit (ambient)
open Source.Forcing.Realize (goodHead)
open ForcedFinish.Link (guardedScope liftInto)
open ForcedFinish.Link.Accept.Natural (shift)
open ScopeTransfer (slots)
variable {F : Ctx} {Λ : Assumptions F} {d h : Nat}

theorem atClosed (x : Fin n)
    (r : Order.closed n allChecks ∈ Γ) : Pf Γ (available x) 2 := by
  have p := Foundation.reopenAt (p:=predicate) (fun _ => x)
    (by have := predicateDepth; omega) r
  rw [predicate,renAvail] at p
  exact p

theorem checksOf {Γ : List (HF.Formula 3)} (r : Order.closed 3 allChecks ∈ Γ) :
    Pf Γ checks 10 := by
  have e : Force.extend Fin.succ Γ (Γ.map (rename Fin.succ)) := fun _ h => List.mem_map_of_mem h
  have a := atClosed 0 (DecoderArithmetic.Values.closedMap e r)
  let p := HF.Formula.mem 0 (3 : Fin 4)
  let q := GraphKit.Orders.coordinateF (0 : Fin 4)
  have b : Pf (q :: p :: Γ.map (rename Fin.succ)) (ex FirstHead.test) 2 :=
    Order.extra q (Order.extra p a)
  apply b.impI.impI.allI.enlarge _ le_rfl
  have s := checksDepth
  simp only [checks,price,K,p,q,depth] at s ⊢
  omega

theorem readChecks {σ : Fin 3 → Raw F} (live : ∀ i, Deduction Λ (guard (σ i)) K d)
    (a : Deduction Λ (ambient allChecks Fin.elim0) K h) :
    Deduction Λ (ambient checks σ) K (max d h + 10) := by
  have u : Supply Λ σ [Order.closed 3 allChecks] K (max d h) := by
    refine ⟨fun i => (live i).enlarge le_rfl (le_max_left ..),?_⟩
    intro p i
    obtain rfl := List.mem_singleton.mp i
    rw [Order.closed,Line.read_rename,Line.read_ambient,
      show σ ∘ (Fin.elim0 : Fin 0 → Fin 3) = Fin.elim0 from funext fun i => i.elim0]
    exact a.enlarge le_rfl (le_max_right ..)
  rw [← Line.read_ambient]
  exact (checksOf List.mem_cons_self).transport le_rfl u
end Q5Bounds.Frontend.SetProof.Hierarchy.FirstHead.CheckLow.Build
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingCheckLowInput

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexChecks
section



/-! # Check names for the chosen rank and its two forcing tables

The graph construction proving existence of a check name is uniform in
the object. Consequently the proof is retained through both rank choices
and through the two forcing table choices. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx lower)
open Uniform (inputScope)
open Graph (C up)
open GraphKit (ambient depth Clause levelFormula stageAbove boundedStage)
open ForcedFinish.Link.Accept.Natural (ambientCost)
open ForcedFinish.Link (both)
open VonNeumannArithmetic (entry andF)
open Force (K)
open Stored (H D J imageOf six)
open GraphKit.Premise (aboveOmega)
open RawCollect (guardRank)
open Source.Forcing.Realize (dcStage)
variable {F : Ctx} {Γ : Assumptions F} {d h k n : Nat}
  {a c t : Idx F}

namespace Index
open GraphKit (rankFormula)
open SetArithmetic (two)
open private Stored.guardedForall from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunction
open private Stored.grow from Hub.ForcingGraphEntrySet
variable {G : Ctx} {x y u v e b : Idx F}

open private DC.carryClosed DC.recordFacts
  from Hub.ForcingHierarchyTable
namespace DC
open Hierarchy.FirstHead (checks locate bad)
open Hierarchy.FirstHead.CheckLow.Build (readChecks atSetup allChecks)
open GraphKit.Orders (carrierF edgeF)

/-- Both actual tables and the chosen first rank have live guards long
before the full rank budget is needed. -/
theorem liveAtTables : ∀ i, D tables (guard (positioned i)) 24 := by
  have q := DC.recordFacts (Γ:=scope) (x:=kappa) smallR
  have p := DC.recordFacts (Γ:=firstTable) (x:=up kappa) smallC
  have e : H tables (up .here) 10 := (q.1.lift .raw).weaken _
  have t : H scope kappa 12 :=
    (((readRank (P:=Third.scope) (up L)).1).lift .raw).weaken (ranked (up Third.Y))
  have k : H tables (up (up kappa)) 16 :=
    ((((t.lift .raw).weaken (recordAt edgeF kappa)).lift .raw).weaken _)
  exact Fin.cases (Stored.grow p.1) (Fin.cases (Stored.grow e)
    (Fin.cases (Stored.grow k) fun i => i.elim0))

theorem check : D tables (ambient checks positioned) ceiling := by
  have i : D tables (ambient allChecks Fin.elim0) (2^253+9964) :=
    DC.carryClosed (DC.carryClosed (atRanks Hierarchy.FirstHead.CheckLow.Build.atSetup))
  exact Stored.grow (readChecks liveAtTables i)

theorem challenges
    (locateFailure : D tables (ambient locate positioned) ceiling)
    (noContainer : D tables (ambient ((bad 2).imp .bot) positioned) ceiling) :
    Challenges := ⟨check,locateFailure,noContainer⟩

end DC
end Index
end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexChecks

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexPending
section









/-! # Remaining rank and first-stage deductions

The first rank is a subset of its level L. Transfer the fixedness law
for L to the first rank. This uses one instance of ordinary induction,
which is supplied by the existing hierarchy frontend. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx lower)
open Uniform (inputScope)
open Graph (C up)
open GraphKit (ambient depth Clause levelFormula stageAbove boundedStage)
open ForcedFinish.Link.Accept.Natural (ambientCost)
open ForcedFinish.Link (both)
open VonNeumannArithmetic (entry andF)
open Force (K)
open Stored (H D J imageOf six)
open GraphKit.Premise (aboveOmega)
open RawCollect (guardRank)
open Source.Forcing.Realize (dcStage)
variable {F : Ctx} {Γ : Assumptions F} {d h k n : Nat}
  {a c t : Idx F}

open private Index.keepFixed from Hub.ForcingGraphIndexScope
namespace Index
open GraphKit (rankFormula)
open SetArithmetic (two)
open private Stored.guardedForall from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunction
open private Stored.grow from Hub.ForcingGraphEntrySet
variable {G : Ctx} {x y u v e b : Idx F}

open private Stored.readAll Stored.readImp from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunction
open private Stored.readMember Stored.readExists from Hub.ForcingGraphDownBase
open Measure.Pinned (binary registered)
open SetArithmetic (rename)
open Force (Pf get)

namespace DC
open Order.Compose (Hit Goal done sub level renSub small levelDepth)
open Order.Compose.Envelope (holdDepth holds renHolds)
open Line.Ground (inductionF)
open Hierarchy.FirstHead (locate bad)
open GraphKit.Orders (carrierF edgeF)
open ForcedFinish.Link.Accept.Natural (shift)
open VonNeumannArithmetic (ex)
open Source.Forcing.Realize.Critical (container)

private def statements : List (HF.Formula 3) :=
  [Order.closed 3 (inductionF Order.Compose.Envelope.Q),level 1 2,fixedOn 0 2]

private theorem derive : Pf statements (fixedOn 0 1) 256 := by
  have m := Order.Compose.Envelope.general (Γ:=statements) (.head _)
  have u : Hit statements (.all (holds 0)) 199 :=
    ⟨m,by rw [depth]; have := holdDepth (0 : Fin 4); omega⟩
  have t := u.atSlot 1
  rw [renHolds] at t
  have a : Pf statements (level 1 2) 72 := get (.tail _ (.head _))
  have l : Pf statements (sub 1 2) 204 := Order.Compose.Envelope.use t a
  have f : Pf statements (fixedOn 0 2) 0 := get (.tail _ (.tail _ (.head _)))
  let p := HF.Formula.mem (0 : Fin 4) 2
  have j := (Hit.mk l (of_decide_eq_true rfl)).push p
  rw [renSub] at j
  have z := (j.atSlot 0).ap (e:=0) (get List.mem_cons_self)
  have y : Hit statements (fixedOn 0 2) 0 := ⟨f,by decide⟩
  have b : Hit (p :: statements.map (rename Fin.succ)) (fixedOn 1 3) 0 := y.push p
  have r := (b.atSlot 0).ap z.pf
  have g : Order.Compose.Goal statements (fixedOn 0 1) 214 := (Order.Compose.done r.pf).imp.all
  exact Force.pad (g (by decide)) (by decide)

abbrev LevelAt : Prop := D scope (levelLaw (arrive L) kappa) (ceiling-1000)

private def sites : Fin 3 → Idx frame := SetArithmetic.three (arrive E) kappa (arrive L)
private theorem proofInputs (l : LevelAt) : Stored.S scope sites statements (ceiling-1000) := by
  have hk : H scope kappa 12 :=
    (((readRank (P:=Third.scope) (up L)).1).lift .raw).weaken (ranked (up Third.Y))
  have hl : H scope (arrive L) 206 :=
    (((((liveL.lift .raw).weaken Third.law).lift .raw).weaken (ranked (up L))).lift .raw
      |>.weaken (ranked (up Third.Y)))
  have f : D scope (fixedLaw (arrive E) (arrive L)) 50506 :=
    Index.keepFixed (Index.keepFixed (Index.keepFixed firstFixed))
  have live : ∀ i, H scope (sites i) (ceiling-1000) :=
    Fin.cases (Stored.grow prior.graph) (Fin.cases (Stored.grow hk)
      (Fin.cases (Stored.grow hl) fun i => i.elim0))
  refine ⟨live,?_⟩
  intro p hp
  rw [Line.read_ambient]
  simp only [statements,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl
  · rw [Order.closed,Local.ambientRename,
      show (nm ∘ sites) ∘ (Fin.elim0 : Fin 0 → Fin 3) = Fin.elim0 from funext fun i => i.elim0]
    have h := Hierarchy.inductionGround Order.Compose.Envelope.Q
      ((holdDepth _).trans (by decide))
    exact Stored.grow (atRanks (h.enlarge (by decide) le_rfl))
  · rw [level,Local.ambientRename,SetArithmetic.two_map]; exact l
  · rw [fixedOn,Stored.readAll,Stored.readImp,Stored.readMember,Stored.readEntry]
    exact Stored.grow f

theorem fixedOfLevel (l : LevelAt) :
    D scope (fixedLaw (arrive E) kappa) ceiling := by
  have v := derive.transport le_rfl (proofInputs l)
  rw [Line.read_ambient,fixedOn,Stored.readAll,Stored.readImp,Stored.readMember,Stored.readEntry] at v
  exact Stored.grow v

/-- Compare the outputs of two computations at each child, then apply
extensionality and ground induction. No rank existence premise is needed. -/
theorem rankUnique : Tight := tightOf Order.Compose.Rho.inclusion

theorem strictGrowth : D scope (mem kappa lambda) ceiling := smaller rankUnique

end DC
end Index
end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexPending

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexClosed
section



/-! # Closure at the fixed section

A registered single-valued operation takes fixed arguments to fixed
outputs. Read membership backwards along both section edges to recover
a member of the original section. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit
open SetArithmetic (rename two)
open Measure.Pinned (binary registered image renBinary)
open Force (Pf K pad ap get carry comp)
open Order.Compose (Hit Goal done sub renSub)
open private renameId from Hub.CodeSetBlock
open private Line.rename_comp from Hub.ClassCost
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {E W R L Y x u : Fin n} {P : HF.Formula 2}

def closedAt (P : HF.Formula 2) (L : Fin n) := HF.Formula.all (.all
  (.imp (.mem 1 L.succ.succ) (.imp (binary P 0 1) (.mem 0 L.succ.succ))))

theorem closedMap (f : Fin n → Fin m) (P : HF.Formula 2) (L : Fin n) :
    rename f (closedAt P L) = closedAt P (f L) := by
  simp only [closedAt,rename,renBinary]; rfl

theorem closedSize (h : depth P ≤ 300) (L : Fin n) : depth (closedAt P L) ≤ 320 := by
  simp only [closedAt,depth,binary,depth_rename]; omega

theorem applyClosed (h : depth P ≤ 300) (rule : Pf Γ (closedAt P L) 0)
    (a : Pf Γ (.mem x L) d) (b : Pf Γ (binary P u x) d) : Pf Γ (.mem u L) (d+6) := by
  have c : Hit Γ (closedAt P L) 0 := ⟨rule,(closedSize h _).trans (by decide)⟩
  have t := c.atSlot x
  simp only [rename,renBinary] at t
  have m := t.atSlot u
  simp only [rename,renBinary] at m
  exact pad ((m.ap a).ap b).pf (by omega)

structure Section (Γ : List (HF.Formula n)) (E W R L Y : Fin n) : Prop where
  back : Pf Γ (covered E R) 0
  test : Pf Γ (registered E (.move (.mem 0 1 : HF.Formula 2))) 0
  wr : Pf Γ (canopy E W R) 0
  ly : Pf Γ (threeStep E L Y) 0
  includeW : Pf Γ (sub W Y) 0
  fixed : Pf Γ (fixedOn E L) 0

theorem Section.map (s : Section Γ E W R L Y) (i : Force.extend f Γ Δ) :
    Section Δ (f E) (f W) (f R) (f L) (f Y) :=
  ⟨carry i s.back,renLaw _ i s.test,carry i s.wr,carry i s.ly,carry i s.includeW,carry i s.fixed⟩

private theorem Section.fixedPoint (s : Section Γ E W R L Y)
    (uu : Pf Γ (entry E u u) 1203) : Pf Γ (.mem u L) 1500 := by
  have img : Pf Γ (image E u) 1215 :=
    Deriv.exI (p:=entry E.succ u.succ 0) u uu (of_decide_eq_true rfl)
  have high : Pf Γ (.mem u R) 1216 :=
    ap (u:=image E u) (v:=.mem u R)
      ((s.back.allE u).enlarge (of_decide_eq_true rfl) le_rfl) img
  let p := entry E u u
  have body := canopyPull (Order.extra p s.test)
    (show Pf (p :: Γ) (entry E u u) 0 from get (.head _)) (Order.extra p s.wr)
  have wr : Pf Γ ((HF.Formula.mem u R).imp (.mem u W)) 1327 :=
    pad (ap (body.impI.enlarge (of_decide_eq_true rfl) le_rfl) uu) (by decide)
  have inc : Pf Γ ((HF.Formula.mem u W).imp (.mem u Y)) 2 :=
    (s.includeW.allE u).enlarge (of_decide_eq_true rfl) le_rfl
  exact fixedBefore s.test s.ly uu (pad (ap inc (ap wr high)) (by decide))

theorem Section.close (s : Section Γ E W R L Y) (a : FunctionAt Γ E P)
    (mx : Pf Γ (.mem x L) 0) (b : Pf Γ (binary P u x) 0) : Pf Γ (.mem u L) 1500 := by
  have c : Pf Γ (entry E x x) 3 := ap (u:=.mem x L) (v:=entry E x x)
    ((s.fixed.allE x).enlarge (of_decide_eq_true rfl) le_rfl) mx
  let j := entry E x x
  have i : Force.extend id Γ (j :: Γ) := by
    intro p hp
    rw [renameId]
    exact .tail _ hp
  have z := (a.map i).arrow (x:=x) (y:=x) (u:=u) (v:=u)
    (get List.mem_cons_self) (Order.extra _ b) (Order.extra _ b)
  exact s.fixedPoint (z.inlineProof c)

theorem Section.closure (s : Section Γ E W R L Y) (a : FunctionAt Γ E P)
    (small : depth P ≤ 300) : Pf Γ (closedAt P L) 1512 := by
  let p := HF.Formula.mem (1 : Fin (n+2)) L.succ.succ
  let q := binary P (0 : Fin (n+2)) 1
  let Ω := q :: p :: (Γ.map (rename Fin.succ)).map (rename Fin.succ)
  have j : Force.extend (Fin.succ ∘ Fin.succ) Γ Ω := by
    intro r hr
    rw [← Line.rename_comp]
    exact .tail _ (.tail _ (List.mem_map_of_mem (List.mem_map_of_mem hr)))
  have t := (s.map j).close (x:=1) (u:=0) (a.map j)
    (get (.tail _ (.head _))) (get (.head _))
  have y : Order.Compose.Goal Γ (closedAt P L) 1512 := (done t).imp.imp.all.all
  exact y ((closedSize small _).trans (by decide))

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexClosed
