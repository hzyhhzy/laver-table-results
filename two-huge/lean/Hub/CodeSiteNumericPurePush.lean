import Hub.CodeSiteNumericEmitRequests
import Hub.CodeSiteNumericEmitRules
import Hub.CodeSiteNumericEmitPush
import Hub.CodeSiteNumericProject
import Hub.CodeInitialHistoryEarlier
import Hub.CodeSitePowerCommonRead
import Hub.CodeHeadSpace
import Hub.CodeSiteTagReport

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericPurePush
section


/-! # Reading variables in the scope of a fresh quantifier -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename three)
open Strong (Pf K pad carry ap get extra fit room)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open GraphKit (depth depth_rename depth_and depth_ex)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.MP.Witness.Reach (Base)
open Row.MP (sat satDepth satMap)
open Row.Rejection.Trail (Fits done)
open HistoryAgreement.Graph (Ground)
open private Line.rename_plus Line.rename_number Line.rename_num Line.rename_pair
  from Hub.ClassCost
variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {N H U D a b u v w t i j x y z o p q σ : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}

open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Source.Forcing.Arithmetic.Test (tagged)
open GuardRewrite (Bi)
open Row.MP.Tag (mapPair mapTag mapLit)
open Row.Rejection.Term (tripleMap)
open Least (someIn)
variable {τ T h c l r R Y Z : Fin n}

open MatrixEval (E)
open Index.Emit (Value)
open Q5Bounds.Choice.Relativize (rel)
open private MatrixEval.RejectRoot.Numeric.Emit.pure
  MatrixEval.RejectRoot.Numeric.Emit.shift
  from Hub.RootLink
variable {η : Nat → Fin n} {ρ : Fin k → E} {μ : Fin k → Fin n}
  {α β : E} {e : Nat}

private theorem pushHead (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem τ (s 2)) 0) (arg : Pf Γ (.mem x (s 2)) 0)
    (ord : Pf Γ (ordered x τ σ) 0) (fresh : Pf Γ (.mem σ (s 2)) 0)
    (v : Value Γ (s 2) η (.lit 0) j) :
    Pf Γ (variableValue (s 2) (s 4) σ j x) (2^234+13200) := by
  have nj : Pf Γ (number j) 0 := v.num.enlarge (by decide) le_rfl
  refine Row.Unary.Alignment.withTagZero B.basis (pad nj (by decide)) (by rw [valueSize];decide) ?_
  intro m Δ f e c nc tag
  have o := carry e ord
  rw [Order.renameOrdered] at o
  have t := newestValue (B.map e) add (carry e live) (carry e arg) o
    (carry e fresh) (mapLit e (k:=0) (x:=j) v.val) tag
  rw [valueMap]
  exact valueOfTriple (B.map e) nc tag t

private theorem pushTail (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem τ (s 2)) 0) (arg : Pf Γ (.mem x (s 2)) 0)
    (ord : Pf Γ (ordered x τ σ) 0) (fresh : Pf Γ (.mem σ (s 2)) 0)
    (lo : 2^234 ≤ d) (nz : Pf Γ (number z) 0)
    (one : Pf Γ (numeralF b 1) 0) (sum : Pf Γ (plus z b j) 0)
    (nj : Pf Γ (number j) 0) (old : Pf Γ (variableValue (s 2) (s 4) τ z y) d) :
    Pf Γ (variableValue (s 2) (s 4) σ j y) (d+15000) := by
  let P := variableValue (s 2) (s 4) τ z y
  let Q := variableValue (s 2) (s 4) σ j y
  have a : Pf (P::Γ) Q (2^234+13200) := by
    refine Row.Unary.Alignment.withTagZero (B.basis.map (Force.addContext Γ P))
      (pad (extra P nj) (by decide)) (by unfold Q;rw [valueSize];decide) ?_
    intro m Δ f e c nc tag
    let h := Force.comp (Force.addContext Γ P) e
    have o := carry h ord
    have p := carry h sum
    have k := carry e (get (Γ:=P::Γ) (d:=0) List.mem_cons_self)
    rw [Order.renameOrdered] at o
    rw [Line.rename_plus] at p
    unfold P at k
    rw [valueMap] at k
    have t := shiftedValue (B.map h) add (carry h live) (carry h arg) o (carry h fresh)
      (Row.MP.numMap h nz) (mapLit h one) p tag k
    unfold Q
    rw [valueMap]
    exact valueOfTriple (B.map h) nc tag t
  exact (old.cut a).enlarge (by simp only [Q,K,price,depth,valueSize];decide) (by omega)

theorem Aligned.pushAt (h : Aligned Γ (s 2) (s 4) τ η ρ μ d)
    (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem τ (s 2)) 0) (arg : Pf Γ (.mem x (s 2)) 0)
    (ord : Pf Γ (ordered x τ σ) 0) (fresh : Pf Γ (.mem σ (s 2)) 0)
    (lo : 2^234 ≤ d) :
    Aligned Γ (s 2) (s 4) σ η (MatrixEval.RejectRoot.Numeric.Emit.shift ρ)
      (Fin.cases x μ) (d+20000) := by
  intro m Δ f e i
  have o := carry e ord
  rw [Order.renameOrdered] at o
  refine Fin.cases ?_ ?_ i
  · intro j v
    exact pad (pushHead (B.map e) add (carry e live) (carry e arg) o (carry e fresh) v)
      (by omega)
  intro a j v
  let Q := variableValue (f (s 2)) (f (s 4)) (f σ) j (f (μ a))
  let N := Q.imp .bot
  let k := Force.addContext Δ N
  have bad : Pf (N::Δ) .bot (d+16000) := by
    refine pad (Value.openBinary (d:=d+15001) (op:=.add) (α:=ρ a) (β:=.lit 1)
      (v.map k) ?_) (by omega)
    intro r Ω g i u b a' b' sum
    let p := Force.comp e (Force.comp k i)
    have t := carry p ord
    rw [Order.renameOrdered] at t
    have old := h p a u a'
    have y := pushTail (B.map p) add (carry p live) (carry p arg) t (carry p fresh)
      lo (a'.num.enlarge (by decide) le_rfl) (b:=b) b'.val sum
      ((v.map (Force.comp k i)).num.enlarge (by decide) le_rfl) old
    have no := carry i (get (Γ:=N::Δ) (p:=N) (d:=0) List.mem_cons_self)
    unfold N Q at no
    rw [rename,valueMap] at no
    exact ap no y
  change Pf Δ Q _
  exact bad.impI.classical.enlarge
    (by simp only [N,Q,K,price,depth,valueSize];decide) (by omega)

theorem Aligned.push (h : Aligned Γ (s 2) (s 4) τ η ρ μ (2^234))
    (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem τ (s 2)) 0) (arg : Pf Γ (.mem x (s 2)) 0)
    (ord : Pf Γ (ordered x τ σ) 0) (fresh : Pf Γ (.mem σ (s 2)) 0) :
    Aligned Γ (s 2) (s 4) σ η (MatrixEval.RejectRoot.Numeric.Emit.shift ρ)
      (Fin.cases x μ) (2^234+20000) :=
  h.pushAt B add live arg ord fresh le_rfl

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericPurePush

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackSuccAlign
section



/-! # Alignment for the emitted target slot -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename three)
open Strong (Pf K pad carry ap get extra)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open GraphKit (depth depth_rename)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.Rejection.Trail (Fits done)
open private Line.rename_plus Line.rename_number Line.rename_num Line.rename_pair Line.rename_ex Line.rename_and
  from Hub.ClassCost
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {a u v w t i j x y z o r W N H D A R U T p b c σ τ τ' h j' r' z' u' : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
open Least (someIn)
open Row.MP (sat satMap satDepth)
open Row.MP.Witness.Reach (Base)
open Row.MP.Tag (mapPair mapLit)
open GraphKit (depth_and depth_ex)
open GuardRewrite (Bi)
open private Line.rename_comp from Hub.ClassCost
variable {Q : HF.Formula n}

open Source.Forcing.Decoder (four)
open MatrixEval (E)
variable {η : Nat → Fin n}

theorem retarget (A : Base Γ) (l : Pf Γ (.eq z j) (2^230))
    (v : Pf Γ (variableValue U T τ z y) 0) :
    Pf Γ (variableValue U T τ j y) (2^234) := by
  let f : Fin 5 → Fin n := Fin.cases U (four T τ z y)
  let g : Fin 5 → Fin n := Fin.cases U (four T τ j y)
  have r (x : Fin n) := Order.AtRank.refl (k:=K) (by decide) A.eq x
  have a : Order.AtRank.Agree K Γ f g (2^230+8) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))))
    · exact ⟨pad (r U) (by decide),pad (r U) (by decide)⟩
    · exact ⟨pad (r T) (by decide),pad (r T) (by decide)⟩
    · exact ⟨pad (r τ) (by decide),pad (r τ) (by decide)⟩
    · exact ⟨pad l (by decide),pad (Order.AtRank.symm (by decide) A.eq l) (by decide)⟩
    · exact ⟨pad (r y) (by decide),pad (r y) (by decide)⟩
  have p := Order.AtRank.congr A.eq (variableValue 0 1 2 3 4)
    (by rw [valueSize];decide) _ _ a (by decide)
  rw [valueMap,valueMap,valueSize] at p
  exact pad (ap p v) (by decide)

theorem alignedTarget (A : Base Γ) (target : Pf Γ (.eq (η 20) z) (2^229))
    (v : Pf Γ (variableValue U T τ z y) 0) :
    Aligned Γ U T τ η (fun _ : Fin 1 => E.var 20) (fun _ => y) (2^234) := by
  intro m Δ f e _ j arg
  have eq : Pf Δ (.eq (f (η 20)) j) 0 := arg.val
  have l := Order.AtRank.symm (by decide) (A.map e).eq (carry e target)
  have w := carry e v
  rw [valueMap] at w
  exact retarget (A.map e) (pad (Order.AtRank.trans (by decide) (A.map e).eq l eq)
    (by decide)) w

theorem alignedChild (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem τ (s 2)) 0) (arg : Pf Γ (.mem x (s 2)) 0)
    (ord : Pf Γ (ordered x τ τ') 0) (fresh : Pf Γ (.mem τ' (s 2)) 0)
    (target : Pf Γ (.eq (η 20) z) (2^229))
    (v : Pf Γ (variableValue (s 2) (s 4) τ z y) 0) :
    Aligned Γ (s 2) (s 4) τ' η
      (SetArithmetic.two (.lit 0) (MatrixEval.Table.plus (.var 20) (.lit 1)))
      (SetArithmetic.two x y) (2^234+40000) := by
  exact Aligned.raise (Aligned.push (alignedTarget B.basis target v) B add live arg ord fresh) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackSuccAlign

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericVariableGraph
section





/-! # Every actual variable emission tests exactly the tracked result -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic CodeInduction
open Source.Forcing.Arithmetic.Test (tagged)
open Source.Forcing.Decoder (four)
open SetArithmetic (rename two three)
open GraphKit (depth depth_ex depth_and depth_rename)
open HistoryAgreement.Graph (Ground)
open Row.Rejection.Term (tripleMap)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Fits done)
open Strong (Pf K carry pad get ap extra room fit)
open Least (someIn)
open private Line.rename_number Line.rename_comp Line.rename_num Line.rename_pair Line.rename_plus
  Line.rename_and Line.rename_ex from Hub.ClassCost
open private Row.MP.parts from Hub.CodeRowMPContext
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {U T D H σ τ x y i j k z a N h p b w r u v : Fin n}
  {good : HF.Formula 1} {Q : HF.Formula n}

open Source.Forcing.Arithmetic.Test (numeralF pairF)
open Index.Emit (operator)
variable {G : HF.Formula 1} {Λ : List (HF.Formula 0)}
  {s : Fin 6 → Fin n} {R c t b' : Fin n}

theorem context (B : Tag.Supplied Γ G s Λ) (live : Pf Γ (.mem σ (s 2)) 0) :
    Env Γ (s 2) (s 4) σ :=
  ⟨B.basis,B.ground,pad B.terms (by decide),pad live (by decide)⟩

private theorem atComparison (B : Tag.Supplied Γ G s Λ)
    (live : Pf Γ (.mem τ (s 2)) 0)
    (np : Pf Γ (number p) 0)
    (tb : Pf Γ (tagged 0 b z) 0) (tc : Pf Γ (tagged 0 c k) 0)
    (t3 : Pf Γ (numeralF t 3) 0) (outer : Pf Γ (pairF t b' p) 0)
    (inner : Pf Γ (pairF b c b') 0)
    (val : Pf Γ (variableValue (s 2) (s 4) τ k u) (2^231+549000)) :
    Pf Γ (agreement (s 2) (s 4) (s 3) p τ z u) (2^235+2^232) := by
  let P := variableValue (s 2) (s 4) τ k u
  have e := Force.addContext Γ P
  have h := variableEq (u:=u) (B.map e) (extra P live) (extra P np) (extra P tb)
    (extra P tc) (extra P t3) (extra P outer) (extra P inner) (get List.mem_cons_self)
  exact pad (h.inlineProof val) (by decide)

theorem variableAgreement (B : Tag.Supplied Γ G s Λ)
    (fixed : Least.Fixed Γ operator R (s 2) (s 2) (s 2) H)
    (live : Pf Γ (.mem σ (s 2)) 0)
    (li : Pf Γ (.mem i (s 2)) 8192) (m : Pf Γ (.mem i N) 0)
    (sum : Pf Γ (plus i w j) 0) (tx : Pf Γ (tagged 0 x j) 0)
    (v : Pf Γ (variableValue (s 2) (s 4) σ i u) 3200)
    (lt : Pf Γ (.mem τ (s 2)) 0) (np : Pf Γ (number p) 0)
    (rz : Pf Γ (pairF r z h) 0) (row : Pf Γ (entryF 0 H h x p) 0)
    (tr : Pf Γ (Tracks (s 2) (s 4) σ τ N w r) 0) :
    Pf Γ (agreement (s 2) (s 4) (s 3) p τ z u) (2^236) := by
  let L := agreement (s 2) (s 4) (s 3) p τ z u
  let P := L.imp .bot
  have l : depth L ≤ 500 := by
    simp only [L,agreement,depth_and,Row.MP.satDepth,valueSize,depth]
    decide
  have e := Force.addContext Γ P
  have bad : Pf (P::Γ) .bot (2^235+2^233) := by
    refine pad (Index.Emit.variableRow (d:=2^235+2^232+1) (B.basis.map e) (fixed.map e)
      (extra P tx) (extra P rz) (extra P row) ?_) (by decide)
    intro o Θ g ext k b c t q _ second tb tc t3 outer inner
    have f := Force.comp e ext
    have a := carry f sum
    have b' := carry f v
    have c' := carry f tr
    rw [Line.rename_plus] at a
    rw [valueMap] at b'
    rw [tracksMap] at c'
    have vv := trackedValue ((context B live).map f) c' (carry f m) (carry f li)
      (pad a (by decide)) (pad second (by decide)) b'
    have eq := atComparison (B.map f) (carry f lt) (Row.MP.numMap f np) tb tc t3 outer inner vv
    have no := carry ext (get (Γ:=P::Γ) (p:=P) (d:=0) List.mem_cons_self)
    unfold P L at no
    rw [rename,agreementMap] at no
    exact ap no eq
  exact bad.impI.classical.enlarge (by simp only [P,K,price,depth];omega) (by decide)

theorem variableEmission (B : Tag.Supplied Γ G s Λ)
    (fixed : Least.Fixed Γ operator R (s 2) (s 2) (s 2) H)
    (live : Pf Γ (.mem σ (s 2)) 0)
    (ni : Pf Γ (number i) 0) (m : Pf Γ (.mem i N) 0)
    (sum : Pf Γ (plus i w j) 0) (tx : Pf Γ (tagged 0 x j) 0)
    (v : Pf Γ (variableValue (s 2) (s 4) σ i u) 3200) :
    Pf Γ (emission H (s 2) (s 4) (s 3) σ N w x u) (2^236+256) := by
  have li := Row.Rejection.Term.inRegion B.ground (pad ni (by decide))
  apply makeEmission
  intro o Θ g e τ r z p h lt _ _ np _ rz row tr
  have a := carry e sum
  have b := carry e v
  rw [Line.rename_plus] at a
  rw [valueMap] at b
  exact variableAgreement (B.map e) (fixed.map e) (carry e live)
    (pad (carry e li) (by decide)) (carry e m) a (Row.MP.Tag.mapTag e tx)
    b lt np rz row tr

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericVariableGraph

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePowerFullRoster
section




/-! # Answering the full history demand at a low cut

The projected condition supplies the common lower bound and its
roster. The history identifies the dense sets indexed below it.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done bounded)
open Force (Pf K Site get ap pad carry comp edge carryEdge carryValid)
open Decide
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {U W M x y c p j q a l H s t r v u θ β : Fin n} {α : Fin 19 → Fin n}

variable {b g z h i σ : Fin n}
variable {C R κ X D B T : Fin n}
open GraphKit.Orders (cutF)
open Order.Compose (small)
open HeadForcing.Dependent.Transition (mapTable)
open GraphCollect.Assemble.Gap.Early.Index.DC.First (chainJoin)
attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

theorem DensePast.map {w W : Site n} (a : DensePast Γ w W u σ y i z v)
    (j : Force.extend f Γ Δ) :
    DensePast Δ (w.map f) (W.map f) (f u) (f σ) (f y) (f i) (f z) (f v) :=
  fun k => a (comp j k)

theorem Query.reply (h : Query Ω Γ α θ H u β M t y σ C R κ p X D)
    (vv : Pf Γ (.mem v C) 512) (vz : Pf Γ (Force.valid (targetSite α) z) 512)
    (cut : Pf Γ (cutF z θ v) 512) (first : Pf Γ (edge (targetSite α) z t) (2^244))
    (past : DensePast Γ ⟨C,R,α 16⟩ (targetSite α) u σ y σ z v)
    (answer : AtLength Γ (targetSite α) u H σ t y (2^248+1)) :
    Pf Γ .bot (2^248+2^112) := by
  let L := cutF z θ v
  have l := Force.addContext Γ L
  have k := h.map l
  have a : LowTag.Cut (L :: Γ) z θ H v :=
    ⟨k.zone.lo,⟨get List.mem_cons_self,small (GraphKit.Orders.dep_cut ..)⟩,k.start.cut.incl⟩
  obtain ⟨mv,lv,link⟩ := a.projects (w:=targetSite α) k.zone.hi k.zone.lt
    k.zone.table k.zone.pair (carryValid l vz)
  let P := HF.Formula.mem v H
  let V := Force.valid (targetSite α) v
  let E := edge (targetSite α) z v
  let D' := edge (targetSite α) z t
  have i : Force.extend id (L :: Γ) (D' :: E :: V :: P :: L :: Γ) := Atoms.EqLogic.keep fun _ e =>
    .tail _ (.tail _ (.tail _ (.tail _ e)))
  have j := comp l i
  have c := h.map j
  have h₁ : Pf (D' :: E :: V :: P :: L :: Γ) V 512 :=
    get (.tail _ (.tail _ List.mem_cons_self))
  have h₂ : Indexed (D' :: E :: V :: P :: L :: Γ) (targetSite α) u H σ y z v :=
    c.indexed (carry j vv) (v:=v) h₁ (DensePast.map past j)
  have done := answer j z v (get List.mem_cons_self) ⟨carryValid j vz,h₁,
    get (.tail _ (.tail _ (.tail _ List.mem_cons_self))),get (.tail _ List.mem_cons_self),
    c.agreement,c.roster,h₂⟩
  have k₁ := Order.Compose.Joint.GuardRow.cutHere (P:=D')
    (Order.extra E (Order.extra V (Order.extra P (Order.extra L first))))
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) done
  have k₂ := k₁.inlineProof (Order.extra V (Order.extra P link))
  exact pad (((k₂.inlineProof (Order.extra P lv)).inlineProof mv).inlineProof cut) (by decide)

theorem HistoryClosure.full (hc : HistoryClosure Ω) (ok : GoodRun Ω) : FullClosure Ω := by
  intro n Γ α θ H u β M t y σ C R κ p X D U B T h names m Δ f i q bound r s vq qp tbl run ans
  have k := h.map i
  refine pad (HeadForcing.Dependent.parts (κ:=f κ) (X:=f X) (R:=r) (u:=s)
    (e:=2^248+2^244+2^112) k.order (pad vq (by decide)) run ?_) (by unfold returnBudget; decide)
  intro k' Θ g j v vv vq' seq law
  have e := comp i j
  have a := h.map e
  have b := names.map e
  have vc : Pf Θ (.mem v (g (f C))) 512 := pad vv (by decide)
  have vp := chainJoin a.order a.start.low (carry j (pad vq (by decide : 0 ≤ 512)))
    vc vq' (carryEdge (w:=⟨f C,f R,f (α 16)⟩) j qp)
  have vp' : Pf Θ (entry (g (f R)) v (g (f p))) (2^239+18) := pad vp (by decide)
  rw [show (g ∘ Fin.cases s (three r (f X) (f κ))) =
      Fin.cases (g s) (three (g r) (g (f X)) (g (f κ))) from
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun k => k.elim0))))] at law
  have table := mapTable (w:=⟨f C,f R,f (α 16)⟩) (κ:=f κ) (X:=f X)
    (U:=f U) (B:=f B) (T:=f T) (t:=f D) tbl j
  have yes := ok a b v (g bound) (g r) (g s) vc vp' table seq law
  refine pad (hc (e:=2^248+2^112) a b _ _ _ _ (.inr rfl) a.slice.choice.input vc vp'
    (pad seq (by decide)) yes ?_) (by unfold moveBudget; decide)
  intro o Ξ l z₁ z lower past
  exact (a.map z₁).reply (carry z₁ vc) lower.valid lower.project lower.first past
    (AtLength.map ans (comp j z₁))

theorem HistoryClosure.byRows (hc : HistoryClosure Ω) (ok : GoodRun Ω) : ByRows Ω :=
  byClosure hc.short (hc.full ok)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePowerFullRoster

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackZeroRead
section





/-! # Reading the formula emitted for zero -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename three)
open Strong (Pf K pad carry ap get extra fit room)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open GraphKit (depth depth_rename depth_and depth_ex)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.MP.Witness.Reach (Base)
open Row.MP (sat satDepth satMap)
open Row.Rejection.Trail (Fits done)
open HistoryAgreement.Graph (Ground)
open private Line.rename_number Line.rename_num Line.rename_pair
  from Hub.ClassCost
variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {N H U D a b u v w t i j x y z o p q σ : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}

open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Source.Forcing.Arithmetic.Test (tagged)
open GuardRewrite (Bi)
open Row.MP.Tag (mapPair mapTag mapLit)
open Row.Rejection.Term (tripleMap)
open Least (someIn)
variable {τ T h c l r R Y Z E : Fin n}
variable {ta body ti j₀ mem bot i₀ k₀ z₀ z' j₁ bt bv : Fin n}

theorem readZero (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem τ (s 2)) 0) (nz : Pf Γ (number z) 0) (np : Pf Γ (number p) 0)
    (fields : Index.Emit.ZeroFields Γ z p ta body ti j₀ mem bot i₀ k₀ z₀ z' j₁ bt bv)
    (v : Pf Γ (variableValue (s 2) (s 4) τ z y) 0) :
    Bi Γ (sat (s 2) (s 3) p τ) (.all (.imp (.mem 0 (s 2).succ) (.imp (.mem 0 y.succ) .bot)))
      K (2^236) := by
  refine (Tag.atAll (d:=2^235+200) (p:=.imp (.mem 0 y.succ) .bot)
    B live np fields.nta fields.nbody fields.allTag fields.allPair (of_decide_eq_true rfl) ?_).pad (by decide)
  intro Δ e arg ord live'
  let C := B.map e
  let F := fields.map e
  have va := carry e v
  rw [valueMap] at va
  have left := newestValue C add (carry e live) arg ord live' F.zero F.left
  have right := shiftedValue C add (carry e live) arg ord live' (Row.MP.numMap e nz)
    F.one F.sum F.right va
  have test := Tag.atom C live' (.inl rfl) F.atom (pad F.left (by decide)) (pad F.right (by decide))
    left right
  have a := Tag.toBi test (by rw [satDepth]; decide)
    (by rw [Row.Rejection.Probe.Logic.Special.Alignment.relSize]; decide)
  have b := Tag.atFalse C live' F.nbot F.nbt F.nbv F.botTag F.botPair F.botValue
  exact (Tag.atImp C live' F.nbody F.nmem F.nbot F.impTag F.impPair F.parts
    (by rw [Row.Rejection.Probe.Logic.Special.Alignment.relSize]; decide) (of_decide_eq_true rfl)
    a b).pad (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackZeroRead
