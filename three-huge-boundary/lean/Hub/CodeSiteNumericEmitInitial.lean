import Hub.CodeSiteNumericEmitPush
import Hub.CodeSiteNumericProjectInput
import Hub.CodeSiteNumericArithmeticIntro
import Hub.CodeSiteNumericEmitRequests
import Hub.CodeSiteNumericEmitRules
import Hub.CodeSiteNumericPureCases
import Hub.CodeSiteNumericPurePush
import Hub.CodeSiteNumericEmptyBase
import Hub.CodeRowDecoderWitness
import Hub.CodeSiteTagSchemeGeneralize

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmitInitial
section




/-! # Starting a tracked assignment and opening the common equality binder

The two zeroes may have been obtained independently. At the fresh binder
we use the particular empty predecessor supplied by the numeral one.
-/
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
attribute [local irreducible] combined Rest.rest
open Least (someIn)
open Row.MP (sat satMap satDepth)
open Row.MP.Witness.Reach (Base)
open Row.MP.Tag (mapPair mapLit)
open GraphKit (depth_and depth_ex)
open GuardRewrite (Bi)
open private Line.rename_comp from Hub.ClassCost
variable {Q : HF.Formula n}

open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open private Row.MP.parts from Hub.CodeRowMPContext
open private Least.liveNum from Hub.CodeSiteNumericEmitRules
open private withTrackAt from Hub.CodeSiteNumericEmitRules

private theorem initialSum (B : Base Γ) (ni : Pf Γ (number i) 3224)
    (zero : Pf Γ (numeralF z 0) 0) : Pf Γ (plus i z i) 7322 := by
  rw [numeralF] at zero
  let j := Force.addContext Γ (number i)
  have s := DecoderArithmetic.Unpair.sumZero (x:=i) (i:=z) (B.map j).facts.data.basis.env
    (AddSeed.get List.mem_cons_self) (extra (number i) zero).arithmetic
  exact (s.enlarge (show AddSeed.K ≤ K by decide) le_rfl).inlineProof ni

private theorem initialEntry (B : Tag.Supplied Γ G s Λ)
    (zero : Pf Γ (numeralF w 0) 0) (zero' : Pf Γ (numeralF z 0) 0)
    (li : Pf Γ (.mem i (s 2)) 0)
    (row : Pf Γ (assignRow (combined Rest.rest) (s 4) σ w W i v x y j) 0) :
    Pf Γ (trackEntry (s 2) (s 4) σ σ i w z) 9000 := by
  obtain ⟨_,lv,val,sum,_⟩ := sampleValue B.ground (Prefix.sizeGood.trans (by decide)) row
  have h : Pf Γ (AddAdvance.graph i w j) 3200 := sum
  have sm : depth (AddAdvance.graph i w j) ≤ 4000 := by rw [AddAdvance.graphDepth];decide
  have ni := h.left (Strong.fit sm)
  have l := initialSum B.basis ni zero
  have r := initialSum B.basis ni zero'
  have out : Fits Γ (trackEntry (s 2) (s 4) σ σ i w z) 9000 := by
    unfold trackEntry Least.someIn
    apply Fits.pad (d:=_)
    · apply Fits.some i
      simp only [Line.rename_and,Line.rename_ex,trackAtMap,rename]
      apply Fits.and (done li)
      apply Fits.some i
      simp only [Line.rename_and,Line.rename_ex,trackAtMap,rename]
      apply Fits.and (done li)
      apply Fits.some v
      simp only [Line.rename_and,trackAtMap,rename]
      exact (done lv).and ((done ni).and ((done ni).and ((done l).and
        ((done r).and ((done val).and (done val))))))
    · decide
  exact out ((trackEntrySize ..).trans (by decide))

theorem initialTracks (B : Tag.Supplied Γ G s Λ)
    (zero : Pf Γ (numeralF w 0) 0) (zero' : Pf Γ (numeralF z 0) 0)
    (assigned : Pf Γ (Assigned (combined Rest.rest) (s 4) σ N w W) 0) :
    Pf Γ (Tracks (s 2) (s 4) σ σ N w z) 10000 := by
  let L := HF.Formula.mem (0 : Fin (n+1)) (s 2).succ
  let M := HF.Formula.mem (0 : Fin (n+1)) N.succ
  let f := Force.comp (Strong.bind Γ L) (Force.addContext (L :: Γ.map (rename Fin.succ)) M)
  let Δ := M :: L :: Γ.map (rename Fin.succ)
  suffices h : Pf Δ (trackEntry (s 2).succ (s 4).succ σ.succ σ.succ 0 w.succ z.succ) 9400 by
    have k : Fits Γ (Tracks (s 2) (s 4) σ σ N w z) 9408 := (done h).imp.imp.all
    exact k.pad (by decide) ((tracksSize ..).trans (by decide))
  have t := carry f assigned
  rw [assignedMap] at t
  refine sample (i:=0) (d:=9000) (Prefix.sizeGood.trans (by decide)) t
    (get List.mem_cons_self) ((trackEntrySize ..).trans (by decide)) ?_
  intro m Θ g e v x y j row
  let l := Force.comp f e
  have li : Pf Δ L 0 := get (.tail _ List.mem_cons_self)
  rw [trackEntryMap]
  exact initialEntry (B.map l) (mapLit e (mapLit f zero)) (mapLit e (mapLit f zero')) (carry e li) row

theorem firstPush (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem σ (s 2)) 0) (arg : Pf Γ (.mem a (s 2)) 0)
    (ord : Pf Γ (ordered a σ τ) 0) (fresh : Pf Γ (.mem τ (s 2)) 0)
    (zero : Pf Γ (numeralF w 0) 0) (one : Pf Γ (numeralF o 1) 0)
    (assigned : Pf Γ (Assigned (combined Rest.rest) (s 4) σ N w W) 0) :
    Pf Γ (Tracks (s 2) (s 4) σ τ N w o) (2^235+20000) := by
  rw [numeralF,numeralF] at one
  refine pad (Row.Unary.Alignment.takeBoth (d:=2^235+10000) one (of_decide_eq_true rfl)
    ((tracksSize ..).trans (by decide)) ?_) (by decide)
  intro Δ e empty step
  have z : Pf Δ (numeralF 0 0) 0 := by rw [numeralF]; exact empty
  have q := carry e assigned
  have r := carry e ord
  rw [assignedMap] at q
  rw [Order.renameOrdered] at r
  have t := initialTracks (B.map e) (mapLit e zero) z q
  let P := Tracks (s 2).succ (s 4).succ σ.succ σ.succ N.succ w.succ 0
  let j := Force.comp e (Force.addContext Δ P)
  have k := pushTracks (B.map j) add (carry j live) (carry j arg) (extra P r)
    (carry j fresh) (σ:=σ.succ) (N:=N.succ) (w:=w.succ)
    (get List.mem_cons_self) (extra P step)
  rw [tracksMap]
  exact k.inlineProof t

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmitInitial

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEqualitySlots
section




/-! # Reading both terms after introducing the same witness -/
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
attribute [local irreducible] combined Rest.rest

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

open private MatrixEval.RejectRoot.Numeric.Emit.ex MatrixEval.RejectRoot.Numeric.Emit.conj
  from Hub.RootLink
open private Line.rename_and from Hub.ClassCost
variable {w' x' h' o' z' r' u' τ' : Fin n}

open Index.Emit (AtOne)
open private renameId from Hub.CodeSetBlock

theorem trackOne (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem σ (s 2)) 0) (arg : Pf Γ (.mem a (s 2)) 0)
    (ord : Pf Γ (ordered a σ τ) 0) (fresh : Pf Γ (.mem τ (s 2)) 0)
    (zero : Pf Γ (numeralF w 0) 0) (one : Pf Γ (numeralF o 1) 0)
    (assigned : Pf Γ (Assigned (combined Rest.rest) (s 4) σ N w y) 0) :
    Pf Γ (Tracks (s 2) (s 4) σ τ N w o) (2^235+10100) := by
  rw [numeralF,numeralF] at one
  refine pad (Row.Unary.Alignment.takeBoth (d:=2^235+10000) one (of_decide_eq_true rfl)
    ((tracksSize ..).trans (by decide)) ?_) (by decide)
  intro Δ e nil step
  have ord' := carry e ord
  have asn := carry e assigned
  rw [Order.renameOrdered] at ord'
  rw [assignedMap] at asn
  have z : Pf Δ (numeralF 0 0) 0 := by rw [numeralF];exact nil
  have init := initialTracks (B.map e) (mapLit e zero) z asn
  let R := Tracks (s 2).succ (s 4).succ σ.succ σ.succ N.succ w.succ 0
  let C := B.map (Force.comp e (Force.addContext Δ R))
  have t := pushTracks C add (extra R (carry e live)) (extra R (carry e arg)) (extra R ord')
    (extra R (carry e fresh)) (σ:=σ.succ) (N:=N.succ) (w:=w.succ)
    (get List.mem_cons_self) (extra R step)
  rw [tracksMap]
  exact pad (t.inlineProof init) (by decide)

theorem oneSlot (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem σ (s 2)) 0) (arg : Pf Γ (.mem a (s 2)) 0)
    (ord : Pf Γ (ordered a σ τ) 0) (fresh : Pf Γ (.mem τ (s 2)) 0)
    (zero : Pf Γ (numeralF w 0) 0)
    (assigned : Pf Γ (Assigned (combined Rest.rest) (s 4) σ N w y) 0)
    (child : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w x u) 0)
    (row : AtOne Γ H x (η k) o z h) :
    Meaning Γ (s 2) (s 3) τ η (.var k) (.eq a u) (2^236) := by
  have tr := trackOne B add live arg ord fresh zero row.one assigned
  have val := headValue B add live arg ord fresh row.nz row.zero
  exact (slotAnswer (η:=η) (k:=k) B child fresh row.no' row.nz row.np row.nh row.pr row.row tr val).raise
    (by decide)

theorem equalStatus (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem σ (s 2)) 0) (lu : Pf Γ (.mem u (s 2)) 0)
    (zw : Pf Γ (numeralF w 0) 0) (zw' : Pf Γ (numeralF w' 0) 0)
    (asn : Pf Γ (Assigned (combined Rest.rest) (s 4) σ N w y) 0)
    (asn' : Pf Γ (Assigned (combined Rest.rest) (s 4) σ N w' y) 0)
    (child : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w x u) 0)
    (child' : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w' x' v) 0)
    (l : AtOne Γ H x (η 18) o z h) (r : AtOne Γ H x' (η 19) o' z' h')
    (val : Value Γ (s 2) η Index.Emit.equalCode p) (eq : Pf Γ (.eq p b) (2^228)) :
    Bi Γ (sat (s 2) (s 3) b σ) (.eq u v) K (2^236+20000) := by
  have both := equalMeaning (η:=η) (α:=.var 18) (β:=.var 19) (d:=2^236)
      (v:=v) B live lu (by
    intro m Δ f e a τ arg ord fresh
    have va := carry e asn
    have va' := carry e asn'
    have t := carry e child
    have t' := carry e child'
    rw [assignedMap] at va va'
    rw [emissionMap] at t t'
    exact ⟨oneSlot (η:=f ∘ η) (k:=18) (B.map e) add (carry e live) arg ord fresh
        (mapLit e zw) va t (l.map e),
      oneSlot (η:=f ∘ η) (k:=19) (B.map e) add (carry e live) arg ord fresh
        (mapLit e zw') va' t' (r.map e)⟩)
  have a := both.read (Force.sameContext Γ) val (of_decide_eq_true rfl)
  rw [renameId] at a
  have h := satCong (D:=s 3) (U:=s 2) (σ:=σ) B.basis (pad eq (by decide))
  exact (Tag.bridge h.symm a (by rw [satDepth];decide)
    (by rw [satDepth];decide) (of_decide_eq_true rfl)).pad (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEqualitySlots

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEqualityAt
section



/-! # Initial tracking from the actual lookup table

An arbitrary live stack need not itself denote a numerical stack. The
term table nevertheless gives every numerical index a live value, which
can occupy both sides of the tracking relation.
-/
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
attribute [local irreducible] combined Rest.rest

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

open private MatrixEval.RejectRoot.Numeric.Emit.ex MatrixEval.RejectRoot.Numeric.Emit.conj
  from Hub.RootLink
open private Line.rename_and from Hub.ClassCost
variable {w' x' h' o' z' r' u' τ' : Fin n}


open private Line.rename_ex from Hub.ClassCost

private theorem atZero (B : Tag.Supplied Γ G s Λ)
    (zero : Pf Γ (numeralF w 0) 0) (zero' : Pf Γ (numeralF z 0) 0)
    (li : Pf Γ (.mem i (s 2)) 0) (ni : Pf Γ (number i) 0)
    (lv : Pf Γ (.mem v (s 2)) 0) (val : Pf Γ (variableValue (s 2) (s 4) σ i v) 0) :
    Pf Γ (trackEntry (s 2) (s 4) σ σ i w z) 9000 := by
  have l := initialSum B.basis (pad ni (by decide)) zero
  have r := initialSum B.basis (pad ni (by decide)) zero'
  have out : Fits Γ (trackEntry (s 2) (s 4) σ σ i w z) 9000 := by
    unfold trackEntry Least.someIn
    apply Fits.pad (d:=_)
    · apply Fits.some i
      simp only [Line.rename_and,Line.rename_ex,trackAtMap,rename]
      apply Fits.and (done li)
      apply Fits.some i
      simp only [Line.rename_and,Line.rename_ex,trackAtMap,rename]
      apply Fits.and (done li)
      apply Fits.some v
      simp only [Line.rename_and,trackAtMap,rename]
      exact (done lv).and ((done ni).and ((done ni).and ((done l).and
        ((done r).and ((done val).and (done val))))))
    · decide
  exact out ((trackEntrySize ..).trans (by decide))

theorem startTracks (B : Tag.Supplied Γ G s Λ) (paid : Row.Rejection.Term.law ∈ Λ)
    (live : Pf Γ (.mem σ (s 2)) 0) (nN : Pf Γ (number N) 0)
    (zero : Pf Γ (numeralF w 0) 0) (zero' : Pf Γ (numeralF z 0) 0) :
    Pf Γ (Tracks (s 2) (s 4) σ σ N w z) (2^233) := by
  let L := HF.Formula.mem (0 : Fin (n+1)) (s 2).succ
  let M := HF.Formula.mem (0 : Fin (n+1)) N.succ
  let f := Force.comp (Strong.bind Γ L) (Force.addContext (L :: Γ.map (rename Fin.succ)) M)
  let Δ := M :: L :: Γ.map (rename Fin.succ)
  let R := trackEntry (s 2).succ (s 4).succ σ.succ σ.succ 0 w.succ z.succ
  have q : Pf Δ M 0 := get List.mem_cons_self
  have ni := (B.map f).ground.childNumber (pad (Row.MP.numMap f nN) (by decide))
    (pad q (by decide))
  let P := number (0 : Fin (n+1))
  let h := Force.comp f (Force.addContext Δ P)
  have nx : Pf (P::Δ) P 0 := get List.mem_cons_self
  have l : Pf (P::Δ) L 0 := get (.tail _ (.tail _ List.mem_cons_self))
  have t : Pf (P::Δ) R (max 9000 (2^232)+2^230+20000) := by
    apply withVariable (B.map h) paid (carry h live) nx ((trackEntrySize ..).trans (by decide))
    intro m Θ g e v lv val
    rw [trackEntryMap]
    let r := Force.comp h e
    have lz := mapLit r zero
    have rz := mapLit r zero'
    exact atZero (B.map r) lz rz (carry e l)
      (Row.MP.numMap e nx) lv val
  exact pad ((done (t.inlineProof ni)).imp.imp.all ((tracksSize ..).trans (by decide))) (by decide)

open Index.Emit (AtOne)
open private renameId from Hub.CodeSetBlock

theorem trackOneAt (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ) (paid : Row.Rejection.Term.law ∈ Λ)
    (live : Pf Γ (.mem σ (s 2)) 0) (arg : Pf Γ (.mem a (s 2)) 0)
    (ord : Pf Γ (ordered a σ τ) 0) (fresh : Pf Γ (.mem τ (s 2)) 0)
    (zero : Pf Γ (numeralF w 0) 0) (one : Pf Γ (numeralF o 1) 0)
    (nN : Pf Γ (number N) 0) :
    Pf Γ (Tracks (s 2) (s 4) σ τ N w o) (2^235+2^233+100) := by
  rw [numeralF,numeralF] at one
  refine pad (Row.Unary.Alignment.takeBoth (d:=2^235+2^233) one (of_decide_eq_true rfl)
    ((tracksSize ..).trans (by decide)) ?_) (by decide)
  intro Δ e nil step
  have ord' := carry e ord
  rw [Order.renameOrdered] at ord'
  have z : Pf Δ (numeralF 0 0) 0 := by rw [numeralF];exact nil
  have init := startTracks (B.map e) paid (carry e live) (Row.MP.numMap e nN) (mapLit e zero) z
  let R := Tracks (s 2).succ (s 4).succ σ.succ σ.succ N.succ w.succ 0
  let C := B.map (Force.comp e (Force.addContext Δ R))
  have t := pushTracks C add (extra R (carry e live)) (extra R (carry e arg)) (extra R ord')
    (extra R (carry e fresh)) (σ:=σ.succ) (N:=N.succ) (w:=w.succ)
    (get List.mem_cons_self) (extra R step)
  rw [tracksMap]
  exact pad (t.inlineProof init) (by decide)

theorem oneSlotAt (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ) (paid : Row.Rejection.Term.law ∈ Λ)
    (live : Pf Γ (.mem σ (s 2)) 0) (arg : Pf Γ (.mem a (s 2)) 0)
    (ord : Pf Γ (ordered a σ τ) 0) (fresh : Pf Γ (.mem τ (s 2)) 0)
    (zero : Pf Γ (numeralF w 0) 0)
    (nN : Pf Γ (number N) 0)
    (child : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w x u) 0)
    (row : AtOne Γ H x (η k) o z h) :
    Meaning Γ (s 2) (s 3) τ η (.var k) (.eq a u) (2^236) := by
  have tr := trackOneAt B add paid live arg ord fresh zero row.one nN
  have val := headValue B add live arg ord fresh row.nz row.zero
  exact (slotAnswer (η:=η) (k:=k) B child fresh row.no' row.nz row.np row.nh row.pr row.row tr val).raise
    (by decide)

theorem equalStatusAt (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ) (paid : Row.Rejection.Term.law ∈ Λ)
    (live : Pf Γ (.mem σ (s 2)) 0) (lu : Pf Γ (.mem u (s 2)) 0)
    (zw : Pf Γ (numeralF w 0) 0) (zw' : Pf Γ (numeralF w' 0) 0)
    (nN : Pf Γ (number N) 0)
    (child : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w x u) 0)
    (child' : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w' x' v) 0)
    (l : AtOne Γ H x (η 18) o z h) (r : AtOne Γ H x' (η 19) o' z' h')
    (val : Value Γ (s 2) η Index.Emit.equalCode p) (eq : Pf Γ (.eq p b) (2^228)) :
    Bi Γ (sat (s 2) (s 3) b σ) (.eq u v) K (2^236+20000) := by
  have both := equalMeaning (η:=η) (α:=.var 18) (β:=.var 19) (d:=2^236)
      (v:=v) B live lu (by
    intro m Δ f e a τ arg ord fresh
    have nn := Row.MP.numMap e nN
    have t := carry e child
    have t' := carry e child'
    rw [emissionMap] at t t'
    exact ⟨oneSlotAt (η:=f ∘ η) (k:=18) (B.map e) add paid (carry e live) arg ord fresh
        (mapLit e zw) nn t (l.map e),
      oneSlotAt (η:=f ∘ η) (k:=19) (B.map e) add paid (carry e live) arg ord fresh
        (mapLit e zw') nn t' (r.map e)⟩)
  have a := both.read (Force.sameContext Γ) val (of_decide_eq_true rfl)
  rw [renameId] at a
  have h := satCong (D:=s 3) (U:=s 2) (σ:=σ) B.basis (pad eq (by decide))
  exact (Tag.bridge h.symm a (by rw [satDepth];decide)
    (by rw [satDepth];decide) (of_decide_eq_true rfl)).pad (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEqualityAt

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLessShift
section


/-! # Transferring one successor between the two addends of a displaced lookup -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename three)
open AddSeed (Pf get pad ap extra)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open GraphKit (depth depth_rename)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.Rejection.Trail (Fits done)
open private Line.rename_plus Line.rename_number Line.rename_num Line.rename_pair Line.rename_ex Line.rename_and
  from Hub.ClassCost
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {a u v w t i j x y z o r W N H D A R U T p b c σ τ τ' h j' r' z' u' : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
attribute [local irreducible] combined Rest.rest
open Least (someIn)
open Row.MP (sat satMap satDepth)
open Row.MP.Witness.Reach (Base)
open Row.MP.Tag (mapPair mapLit)
open GraphKit (depth_and depth_ex)
open GuardRewrite (Bi)
open private Line.rename_comp from Hub.ClassCost
variable {Q : HF.Formula n}

open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open private Row.MP.parts from Hub.CodeRowMPContext
open private Least.liveNum from Hub.CodeSiteNumericEmitRules
open private withTrackAt from Hub.CodeSiteNumericEmitRules
variable {w' N' σ' i' : Fin n}

open DecoderArithmetic
open private Unpair.plusDepth from Hub.CodeAddSeedMul
namespace Rebase

theorem shift (A : Base Γ) (ni : Pf Γ (number i) 512)
    (si : Pf Γ (successor i i') 24) (sw : Pf Γ (successor w w') 24)
    (h : Pf Γ (plus i' w j) 48) : Pf Γ (plus i w' j) 68000 := by
  have pick := A.facts.data.sum ni (Difference.guards h).2
  refine pad (Values.pick (p:=plus i w' j) (e:=67000) Values.addSize pick
    (by rw [Unpair.plusDepth];decide) ?_) (by decide)
  intro m Δ f e z nz sum
  have s : Pf Δ (plus (f i) (f w) z) 24 := sum
  rw [Line.rename_plus]
  refine pad (Values.pickSucc (p:=plus (f i) (f w') (f j)) (e:=66000) (A.map e).facts.data
    (pad nz (by decide)) (by rw [Unpair.plusDepth];decide) ?_) (by decide)
  intro l Θ g a t _ step
  rw [Line.rename_plus]
  let u := Force.comp e a
  have F := (A.map u).facts
  have sr := Unpair.plusMap a s
  have b := Unpair.advanceSum F.data (pad sr (by decide)) (Values.succMap a (Values.succMap e sw)) step
  have c := Unpair.LeftProof.leftAddSmall F.data F.compare F.addInd
    (Values.succMap a (Values.succMap e si)) step (pad sr (by decide))
  let P := plus (g (f i')) (g (f w)) t
  let Q := plus (g (f i)) (g (f w')) t
  have G := F.map (Force.addContext Θ P)
  have eq := Unpair.LeftProof.sameAdd (x:=g (f i')) (y:=g (f w)) (u:=t) G.data G.compare
    (get List.mem_cons_self) (extra P (Unpair.plusMap a (Unpair.plusMap e h)))
  have H := G.map (Force.addContext (P::Θ) Q)
  have j' := Unpair.LeftProof.moveOutput (x:=t) (i:=g (f i)) (j:=g (f w'))
    H.data.basis.env (extra Q (pad eq (by decide))) (get List.mem_cons_self)
  exact pad ((j'.inlineProof (extra P b)).inlineProof c) (by decide)

theorem below (A : Base Γ) (nN : Pf Γ (number N) 512)
    (step : Pf Γ (successor N N') 24) (si : Pf Γ (successor i i') 24)
    (lt : Pf Γ (.mem i N) 24) : Pf Γ (.mem i' N') 2800 := by
  have r := Unpair.successorBelow A.facts.data (Row.MP.Witness.Reach.Grow.comparisons A) si nN lt
  exact pad (ap (AddAdvance.successorTest (pad step (by decide)) i').2 r) (by decide)

end Rebase

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLessShift

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLessMove
section


/-! # Retrieving the original source index from the pushed variable row -/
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
attribute [local irreducible] combined Rest.rest
open Least (someIn)
open Row.MP (sat satMap satDepth)
open Row.MP.Witness.Reach (Base)
open Row.MP.Tag (mapPair mapLit)
open GraphKit (depth_and depth_ex)
open GuardRewrite (Bi)
open private Line.rename_comp from Hub.ClassCost
variable {Q : HF.Formula n}

open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open private Row.MP.parts from Hub.CodeRowMPContext
open private Least.liveNum from Hub.CodeSiteNumericEmitRules
open private withTrackAt from Hub.CodeSiteNumericEmitRules
variable {w' N' σ' i' : Fin n}

open Row.Unary.Alignment (withTagZero readAgree equalUse)
open Source.Forcing.Arithmetic.Test (tagged)
open Row.MP.Tag (mapTag)
namespace Rebase

private theorem recover (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem σ (s 2)) 0) (ord : Pf Γ (ordered a σ σ') 0)
    (fresh : Pf Γ (.mem σ' (s 2)) 0) (ni : Pf Γ (number i) 0)
    (step : Pf Γ (successor i i') 0)
    (val : Pf Γ (variableValue (s 2) (s 4) σ' i' v) 160) :
    Pf Γ (andF (.mem v (s 2)) (variableValue (s 2) (s 4) σ i v)) (2^233) := by
  refine pad (withTagZero (d:=2^232+2^230+6000)
    B.basis (pad ni (by decide)) (by rw [depth_and,depth,valueSize]; decide) ?_) (by decide)
  intro m Δ f e c nc tag
  have v₀ := carry e val
  rw [valueMap] at v₀
  refine pad (withValue (d:=2^232+2^230+5000) v₀ (by rw [depth_rename,depth_and,depth,valueSize];decide) ?_) (by decide)
  intro o Θ g j y _ ty t
  let l := Force.comp e j
  let C := B.map l
  have h := carry l ord
  rw [Order.renameOrdered] at h
  have tg := mapTag j tag
  have paths : Row.Rejection.Term.SameLookup Θ (g (f σ')) (g (f σ)) y (g c) :=
    Row.Unary.Lookup.boundTail C.basis C.ground (pad h (by decide))
      (C.laws _ add) (Row.MP.numMap l ni) (j:=g (f i')) (carry l step) ty tg
  have eq := readAgree C.basis C.ground (pad C.terms (by decide))
    (pad (carry l fresh) (by decide)) (pad (carry l live) (by decide)) (by decide) ty tg paths
  have g₀ := equalUse eq t

  let P := tripleF (g (f (s 4))) (g c) (g (f σ)) (g (f v))
  let a := C.map (Force.addContext Θ P)
  have z : Pf (P::Θ) P 0 := get List.mem_cons_self
  have nc' := Row.MP.numMap j nc
  have ly := liveTriple (y:=g (f v)) a (extra P (carry l live)) (extra P nc') z
  have out := valueIntro (pad (Least.liveNum a.ground (extra P nc')) (by decide))
    (pad (extra P nc') (by decide)) (pad (extra P tg) (by decide)) (pad z (by decide))
  rw [Line.rename_comp,Line.rename_and,rename,valueMap]
  have q := ly.andI out (Strong.fit (by rw [depth_and,depth,valueSize];decide))
  exact pad (q.inlineProof g₀) (by decide)

theorem entry (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem σ (s 2)) 0) (ord : Pf Γ (ordered a σ σ') 0)
    (fresh : Pf Γ (.mem σ' (s 2)) 0) (ni : Pf Γ (number i) 0)
    (si : Pf Γ (successor i i') 0) (sw : Pf Γ (successor w w') 0)
    (tr : Pf Γ (trackAt (s 2) (s 4) σ' τ i' w r x y v) 24) :
    Pf Γ (trackEntry (s 2) (s 4) σ τ i w' r) (2^233+600) := by
  obtain ⟨nx,h,_,sz⟩ := Row.MP.parts tr ((trackAtSize ..).trans (by decide))
  obtain ⟨ny,h,_,sz⟩ := Row.MP.parts h sz
  obtain ⟨left,h,_,sz⟩ := Row.MP.parts h sz
  obtain ⟨right,h,_,sz⟩ := Row.MP.parts h sz
  obtain ⟨vs,vt,_⟩ := Row.MP.parts h sz
  have b := recover B add live ord fresh ni si (pad vs (by decide))
  let P := plus i' w x
  have sum := shift (i:=i) (i':=i') (w:=w) (j:=x)
    (B.map (Force.addContext Γ P)).basis (extra P ni).arithmetic
    (extra P si).arithmetic
    (extra P sw).arithmetic (AddSeed.get List.mem_cons_self)
  have l := (sum.enlarge (show AddSeed.K ≤ K by decide) le_rfl).inlineProof left
  obtain ⟨lv,va,_⟩ := Row.MP.parts b (by rw [depth_and,depth,valueSize];decide)
  have lx := Least.liveNum B.ground nx
  have ly := Least.liveNum B.ground ny
  have out : Fits Γ (trackEntry (s 2) (s 4) σ τ i w' r) (2^233+600) := by
    unfold trackEntry Least.someIn
    apply Fits.pad (d:=_)
    · apply Fits.some x
      simp only [Line.rename_and,Line.rename_ex,trackAtMap,rename]
      apply Fits.and (done lx)
      apply Fits.some y
      simp only [Line.rename_and,Line.rename_ex,trackAtMap,rename]
      apply Fits.and (done ly)
      apply Fits.some v
      simp only [Line.rename_and,trackAtMap,rename]
      exact (done lv).and ((done nx).and ((done ny).and ((done l).and
        ((done right).and ((done va).and (done vt))))))
    · decide
  exact out ((trackEntrySize ..).trans (by decide))

end Rebase

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLessMove

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLessRebase
section




/-! # Pushing a numerical head into the source stack while consuming one displacement -/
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
attribute [local irreducible] combined Rest.rest
open Least (someIn)
open Row.MP (sat satMap satDepth)
open Row.MP.Witness.Reach (Base)
open Row.MP.Tag (mapPair mapLit)
open GraphKit (depth_and depth_ex)
open GuardRewrite (Bi)
open private Line.rename_comp from Hub.ClassCost
variable {Q : HF.Formula n}

open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open private Row.MP.parts from Hub.CodeRowMPContext
open private Least.liveNum from Hub.CodeSiteNumericEmitRules
open private withTrackAt from Hub.CodeSiteNumericEmitRules
variable {w' N' σ' i' : Fin n}

private theorem shiftedEntry (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem σ (s 2)) 0) (ord : Pf Γ (ordered a σ σ') 0)
    (fresh : Pf Γ (.mem σ' (s 2)) 0) (nN : Pf Γ (number N) 0)
    (sn : Pf Γ (successor N N') 0) (sw : Pf Γ (successor w w') 0)
    (tr : Pf Γ (Tracks (s 2) (s 4) σ' τ N' w r) 0)
    (m : Pf Γ (.mem i N) 0) (ni : Pf Γ (number i) 0) :
    Pf Γ (trackEntry (s 2) (s 4) σ τ i w' r) (2^234) := by
  refine pad (withSuccAt (d:=2^233+20000) B.basis ni
    ((trackEntrySize ..).trans (by decide)) ?_) (by decide)
  intro Δ e ni' si
  rw [trackEntryMap]
  have l := Rebase.below (N':=N'.succ) (i:=i.succ) (i':=0) (B.map e).basis (Row.MP.numMap e nN).arithmetic
    (carry e sn).arithmetic si.arithmetic (carry e m).arithmetic
  let P := HF.Formula.mem (0 : Fin (n+1)) N'.succ
  let j := Force.addContext Δ P
  let a := Force.comp e j
  suffices out : Pf (P::Δ) (trackEntry (s 2).succ (s 4).succ σ.succ τ.succ
      i.succ w'.succ r.succ) (2^233+10000) by
    exact pad (out.inlineProof (l.enlarge (show AddSeed.K ≤ K by decide) le_rfl)) (by decide)
  have t := carry a tr
  rw [tracksMap] at t
  refine withTrackAt (i:=0) (d:=2^233+1000) t (get List.mem_cons_self)
    (pad (Least.liveNum (B.map a).ground (extra P ni')) (by decide))
    ((trackEntrySize ..).trans (by decide)) ?_
  intro l Θ g b x y v row
  let c := Force.comp a b
  have o := carry c ord
  rw [Order.renameOrdered] at o
  rw [trackEntryMap]
  exact pad (Rebase.entry (i:=g i.succ) (i':=g 0) (w:=g w.succ) (w':=g w'.succ) (B.map c) add (carry c live) o (carry c fresh)
    (Row.MP.numMap (f:=g ∘ id ∘ Fin.succ) c ni) (carry b (extra P si)) (carry c sw) row) (by decide)

theorem rebaseTracks (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem σ (s 2)) 0) (ord : Pf Γ (ordered a σ σ') 0)
    (fresh : Pf Γ (.mem σ' (s 2)) 0) (nN : Pf Γ (number N) 0)
    (sn : Pf Γ (successor N N') 0) (sw : Pf Γ (successor w w') 0)
    (tr : Pf Γ (Tracks (s 2) (s 4) σ' τ N' w r) 0) :
    Pf Γ (Tracks (s 2) (s 4) σ τ N w' r) (2^235) := by
  let L := HF.Formula.mem (0 : Fin (n+1)) (s 2).succ
  let M := HF.Formula.mem (0 : Fin (n+1)) N.succ
  let f := Force.comp (Strong.bind Γ L) (Force.addContext (L :: Γ.map (rename Fin.succ)) M)
  let Δ := M :: L :: Γ.map (rename Fin.succ)
  suffices h : Pf Δ (trackEntry (s 2).succ (s 4).succ σ.succ τ.succ 0 w'.succ r.succ)
      (2^234+10000) by
    have k : Fits Γ (Tracks (s 2) (s 4) σ τ N w' r) (2^234+10008) :=
      (done h).imp.imp.all
    exact k.pad (by decide) ((tracksSize ..).trans (by decide))
  have m : Pf Δ M 0 := get List.mem_cons_self
  let C := B.map f
  have ni := C.ground.childNumber (pad (Row.MP.numMap f nN) (by decide))
    (pad m (by decide))
  let P := number (0 : Fin (n+1))
  let a := Force.comp f (Force.addContext Δ P)
  have o := carry a ord
  have t := carry a tr
  rw [Order.renameOrdered] at o
  rw [tracksMap] at t
  have out := shiftedEntry (N':=N'.succ) (w:=w.succ) (w':=w'.succ) (B.map a) add (carry a live) o (carry a fresh)
    (Row.MP.numMap a nN) (carry a sn) (carry a sw) t (extra P m) (get List.mem_cons_self)
  exact pad (out.inlineProof ni) (by decide)

theorem rebaseEmission (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem σ (s 2)) 0) (ord : Pf Γ (ordered a σ σ') 0)
    (fresh : Pf Γ (.mem σ' (s 2)) 0) (nN : Pf Γ (number N) 0)
    (sn : Pf Γ (successor N N') 0) (sw : Pf Γ (successor w w') 0)
    (child : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w' x u) 0) :
    Pf Γ (emission H (s 2) (s 4) (s 3) σ' N' w x u) (2^235+10000) := by
  refine pad (makeEmission (d:=2^235+9000) ?_) (by decide)
  intro m Δ f e τ r z p h lt nr nz np nh rz row tr
  have o := carry e ord
  have t := carry e child
  rw [Order.renameOrdered] at o
  rw [emissionMap] at t
  have H := rebaseTracks (B.map e) add (carry e live) o (carry e fresh)
    (Row.MP.numMap e nN) (carry e sn) (carry e sw) tr
  have j := useEmission (B.map e) t lt nr nz np nh rz row H
  exact pad (Tag.fromBi j (by rw [satDepth];decide) (by rw [valueSize];decide)) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLessRebase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericQuantMeaningHead
section



/-! # Satisfaction on an assignment extended by one particular head

The ordered stack can be introduced independently by the decoder and
by the answer table. Extensionality gives the same value on both.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open Strong (Pf K pad carry ap get extra fit room)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open GraphKit (depth depth_rename depth_and depth_ex)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.MP.Witness.Reach (Base)
open Row.MP (sat satDepth satMap numMap)
open Row.Rejection.Trail (Fits done)
open HistoryAgreement.Graph (Ground)
open GuardRewrite (Bi)
open Row.MP.Tag (mapPair mapLit)
open private Line.rename_number Line.rename_num Line.rename_pair Line.rename_and
  from Hub.ClassCost
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {N H U D a b u v w t i j x y z o p q σ τ A S T h l c r : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
  {η : Nat → Fin n} {all value : Bool}
attribute [local irreducible] combined Rest.rest

open Source.Forcing.Decoder (four)
open private Row.Rejection.compareStack from Hub.CodeRowGateRejectKey

def onHead (U D p σ i : Fin n) : HF.Formula n :=
  .all (.imp (ordered i.succ σ.succ 0) (sat U.succ D.succ p.succ 0))

theorem onHeadMap (f : Fin n → Fin m) :
    rename f (onHead U D p σ i) = onHead (f U) (f D) (f p) (f σ) (f i) := by
  rw [onHead,rename,rename,Order.renameOrdered,satMap]
  rfl

theorem onHeadSize (U D p σ i : Fin n) : depth (onHead U D p σ i) ≤ 200 := by
  rw [onHead,depth,depth,DecoderLookup.orderedDepth,satDepth]
  decide

private theorem satStack (B : Ground Γ U)
    (left : Pf Γ (ordered i σ τ) 0) (right : Pf Γ (ordered i σ t) 0) :
    Pf Γ ((sat U D p τ).imp (sat U D p t)) 10000 := by
  have E := B.env.toEqEnv
  have eq := Row.Rejection.compareStack B.env (pad left (by decide)) right
  have l (v : Fin n) := pad (Order.AtRank.refl (k:=K) (by decide) E v)
    (show 2 ≤ 1000 by decide)
  have agree : Order.AtRank.Agree K Γ (four U D p τ) (four U D p t) 1000 := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)))
    · exact ⟨l U,l U⟩
    · exact ⟨l D,l D⟩
    · exact ⟨l p,l p⟩
    · exact ⟨pad eq (by decide),pad (Order.AtRank.symm (by decide) E eq) (by decide)⟩
  have h := Order.AtRank.congr E (sat 0 1 2 3)
    (by rw [satDepth];decide) _ _ agree (by decide)
  rw [satMap,satMap,satDepth] at h
  exact pad h (by decide)

theorem satOnHead (B : Ground Γ U) (ord : Pf Γ (ordered i σ τ) 0) :
    Bi Γ (sat U D p τ) (onHead U D p σ i) K 11000 := by
  let P := sat U D p τ
  let R := ordered i.succ σ.succ 0
  let Q := onHead U D p σ i
  have h := onHeadSize U D p σ i
  apply Bi.ofProofs
  · let j := Force.comp (Force.addContext Γ P) (Strong.bind (P::Γ) R)
    have o := carry j ord
    rw [Order.renameOrdered] at o
    have b := satStack (D:=D.succ) (p:=p.succ) (t:=0) (B.map j) o
      (get List.mem_cons_self)
    have t := carry (Strong.bind (P::Γ) R) (get (Γ:=P::Γ) (p:=P) (d:=0) List.mem_cons_self)
    unfold P at t
    rw [satMap] at t
    exact (ap b t).impI.allI.impI.enlarge
      (by simp only [price,K,depth,R,P,DecoderLookup.orderedDepth,satDepth];decide) (by decide)
  · have t : Pf (Q::Γ) Q 0 := get List.mem_cons_self
    have l := (t.allE τ).enlarge (max_le le_rfl (fit (h.trans (by decide)))) le_rfl
    rw [rename,Order.renameOrdered,satMap] at l
    exact (ap l (extra Q ord)).impI.enlarge
      (by simp only [price,K,depth,Q,satDepth];omega) (by decide)

theorem headMeaning (B : Tag.Supplied Γ G s Λ) (ord : Pf Γ (ordered i σ τ) 0) :
    Meaning Γ (s 2) (s 3) τ η (.var 18) (onHead (s 2) (s 3) (η 18) σ i) (2^233+10) := by
  constructor
  intro m Δ g e b v _
  have l := (Meaning.slot (η:=η) (U:=s 2) (D:=s 3) (σ:=τ) B.basis 18).read e v
    (by rw [satDepth];decide)
  have o := carry e ord
  rw [Order.renameOrdered] at o
  rw [satMap] at l
  rw [onHeadMap]
  exact (Tag.bridge l (satOnHead (B.ground.map e) o) (by rw [satDepth];decide)
    (by rw [satDepth];decide) ((onHeadSize ..).trans (by decide))).pad (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericQuantMeaningHead

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericQuantMeaningDomain
section



/-! # The domain and body tests of the translated quantifier

At a live extension the emitted domain test reads the new head. The
body may use any ordered representative of the resulting assignment.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open Strong (Pf K pad carry ap get extra fit room)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open GraphKit (depth depth_rename depth_and depth_ex)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.MP.Witness.Reach (Base)
open Row.MP (sat satDepth satMap numMap)
open Row.Rejection.Trail (Fits done)
open HistoryAgreement.Graph (Ground)
open GuardRewrite (Bi)
open Row.MP.Tag (mapPair mapLit)
open private Line.rename_number Line.rename_num Line.rename_pair Line.rename_and
  from Hub.ClassCost
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {N H U D a b u v w t i j x y z o p q σ τ A S T h l c r : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
  {η : Nat → Fin n} {all value : Bool}
attribute [local irreducible] combined Rest.rest

open Q5Bounds.Choice.Relativize (rel)
open Index.Emit (Value domCode quantCode)
open private renameId from Hub.CodeSetBlock
open private MatrixEval.RejectRoot.Numeric.Emit.arr MatrixEval.RejectRoot.Numeric.Emit.conj
  from Hub.RootLink

theorem domainMeaning (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem σ (s 2)) 0) (arg : Pf Γ (.mem i (s 2)) 0)
    (ord : Pf Γ (ordered i σ τ) 0) (fresh : Pf Γ (.mem τ (s 2)) 0) :
    Meaning Γ (s 2) (s 3) τ η domCode (number i) (2^236+10) := by
  have h : Aligned Γ (s 2) (s 4) τ η (fun _ : Fin 1 => .lit 0)
      (fun _ => i) (2^234+40000) := by
    intro m Δ f e _ j v
    have o := carry e ord
    rw [Order.renameOrdered] at o
    exact pad (headValue (B.map e) add (carry e live) (carry e arg) o (carry e fresh)
      (v.num.enlarge (by decide) le_rfl) v.val) (by decide)
  have R := readPure B add fresh (number (0 : Fin 1)) h
  constructor
  intro m Δ f e b v _
  have t := R.read e v (of_decide_eq_true rfl)
  rw [Tag.renameRel] at t
  rw [Line.rename_number]
  exact (Tag.bridge t (Arithmetic.numberRead (B.ground.map e) (f i)).symm
    (by rw [satDepth];decide) (of_decide_eq_true rfl) (by rw [DecoderLookup.numberDepth];decide)).pad
    (by decide)

def quantified (all : Bool) (U D p σ : Fin n) : HF.Formula n :=
  let P := onHead U.succ D.succ p.succ σ.succ 0
  if all then each U ((number 0).imp P)
  else Least.refuteAll U (andF (number 0) P)

theorem quantifiedMap (f : Fin n → Fin m) :
    rename f (quantified all U D p σ) = quantified all (f U) (f D) (f p) (f σ) := by
  cases all <;>
    simp only [quantified,each,Least.refuteAll,GuardRewrite.neg,↓reduceIte,
      Bool.false_eq_true,rename,Line.rename_number,Line.rename_and,onHeadMap] <;> rfl

theorem quantifiedSize (all : Bool) (U D p σ : Fin n) :
    depth (quantified all U D p σ) ≤ 220 := by
  have h := onHeadSize U.succ D.succ p.succ σ.succ 0
  cases all <;>
    simp only [quantified,each,Least.refuteAll,GuardRewrite.neg,↓reduceIte,
      Bool.false_eq_true,depth,depth_and,DecoderLookup.numberDepth] <;> omega

theorem quantMeaning (all : Bool) (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem σ (s 2)) 0) :
    Meaning Γ (s 2) (s 3) σ η (quantCode all)
      (quantified all (s 2) (s 3) (η 18) σ) (2^236+20000) := by
  let P := onHead (s 2).succ (s 3).succ (η 18).succ σ.succ 0
  cases all
  · refine (meaningSome (η:=η) (d:=2^236+5000)
      (α:=MatrixEval.RejectRoot.Numeric.Emit.conj domCode (.var 18))
      B live (andF (number 0) P) ?_).raise (by decide)
    intro m Δ f e i τ arg ord fresh
    unfold P
    rw [Line.rename_and,Line.rename_number,onHeadMap]
    exact (meaningAnd (B.map e) fresh (domainMeaning (B.map e) add (carry e live) arg ord fresh)
      (headMeaning (B.map e) ord)).raise (by decide)
  · refine (meaningAll (η:=η) (d:=2^236+5000)
      (α:=MatrixEval.RejectRoot.Numeric.Emit.arr domCode (.var 18))
      B live ((number 0).imp P) ?_).raise (by decide)
    intro m Δ f e i τ arg ord fresh
    unfold P
    rw [rename,Line.rename_number,onHeadMap]
    exact (Meaning.arrow (B.map e).basis (B.map e).ground fresh
      (domainMeaning (B.map e) add (carry e live) arg ord fresh)
      (headMeaning (B.map e) ord)).raise (by decide)

theorem quantStatus (all : Bool) (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem σ (s 2)) 0)
    (v : Value Γ (s 2) η (quantCode all) x) (eq : Pf Γ (.eq x p) (2^228)) :
    Bi Γ (sat (s 2) (s 3) p σ) (quantified all (s 2) (s 3) (η 18) σ) K (2^236+20020) := by
  have t := (quantMeaning (η:=η) all B add live).read (Force.sameContext Γ) v
    ((quantifiedSize ..).trans (by decide))
  rw [renameId] at t
  have l := satCong (D:=s 3) (U:=s 2) (σ:=σ) B.basis (pad eq (by decide))
  exact (Tag.bridge l.symm t (by rw [satDepth];decide)
    (by rw [satDepth];decide) ((quantifiedSize ..).trans (by decide))).pad (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericQuantMeaningDomain

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericQuantMeaningSign
section


/-! # Extracting the signed instance of a bounded quantifier

For equal quantifier and truth bits, specialise at an arbitrary number.
For opposite bits, introduce a fresh number inside a refutation. The
latter rule covers the negation of a universal without a choice function.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open Strong (Pf K pad carry ap get extra fit room)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open GraphKit (depth depth_rename depth_and depth_ex)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.MP.Witness.Reach (Base)
open Row.MP (sat satDepth satMap numMap)
open Row.Rejection.Trail (Fits done)
open HistoryAgreement.Graph (Ground)
open GuardRewrite (Bi)
open Row.MP.Tag (mapPair mapLit)
open private Line.rename_number Line.rename_num Line.rename_pair Line.rename_and
  from Hub.ClassCost
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {N H U D a b u v w t i j x y z o p q σ τ A S T h l c r : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
  {η : Nat → Fin n} {all value : Bool}
attribute [local irreducible] combined Rest.rest

local notation "sign" => Row.Propositional.signed
open GuardRewrite (neg)

theorem withQuantHead (value : Bool)
    (src : Pf Γ (sign value (quantified (!value) U D p σ)) d)
    (next : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ i, Pf Δ (.mem i (f U)) 0 → Pf Δ (number i) 0 →
        Pf Δ (sign value (onHead (f U) (f D) (f p) (f σ) i)) 0 → Pf Δ .bot e) :
    Pf Γ .bot (max d e+200) := by
  let L := HF.Formula.mem 0 U.succ
  let N := number (0 : Fin (n+1))
  let R := onHead U.succ D.succ p.succ σ.succ 0
  let T := L :: Γ.map (rename Fin.succ)
  have h : depth R ≤ 200 := onHeadSize ..
  have j := Strong.bind Γ L
  cases value
  · have k := Force.comp j (Force.comp (Force.addContext T N)
      (Force.addContext (N::T) (R.imp .bot)))
    have no := next k 0 (get (.tail _ (.tail _ List.mem_cons_self)))
      (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
    have t : Pf Γ (quantified true U D p σ) (e+20) :=
      no.impI.classical.impI.impI.allI.enlarge
        (by simp only [price,K,depth,N,L,DecoderLookup.numberDepth];omega) (by omega)
    exact pad (ap src t) (by omega)
  · let H := andF N R
    have k := Force.comp j (Force.comp (Force.addContext T H)
      (Force.comp (Force.addContext _ N) (Force.addContext _ R)))
    have no := next k 0 (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
      (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
    have a : Pf (H::T) H 0 := get List.mem_cons_self
    have sm : price H ≤ K := by
      simp only [price,K,H,N,depth_and,DecoderLookup.numberDepth];omega
    have y := (no.inlineProof (extra N (a.right sm))).inlineProof (a.left sm)
    have t : Pf Γ (each U (neg H)) (e+100) :=
      y.impI.impI.allI.enlarge
        (by simp only [price,K,depth,L,H,N,depth_and,DecoderLookup.numberDepth];omega) (by omega)
    exact pad (ap src t) (by omega)

theorem quantHeadAt (value : Bool)
    (src : Pf Γ (sign value (quantified value U D p σ)) d)
    (li : Pf Γ (.mem i U) 0) (ni : Pf Γ (number i) 0) :
    Pf Γ (sign value (onHead U D p σ i)) (d+100) := by
  let P := onHead U.succ D.succ p.succ σ.succ 0
  let R := onHead U D p σ i
  have h : depth P ≤ 200 := onHeadSize ..
  have u : depth R ≤ 200 := onHeadSize ..
  cases value
  · let H := andF (number 0) P
    have sm : price (each U (neg H)) ≤ K := by
      simp only [price,K,depth,H,each,neg,depth_and,DecoderLookup.numberDepth];omega
    have t : Pf Γ (each U (neg H)) (d+8) :=
      src.classical.enlarge (max_le le_rfl sm) (by omega)
    have app := (t.allE i).enlarge (max_le le_rfl sm) le_rfl
    unfold neg H P at app
    rw [rename,rename,rename,Line.rename_and,Line.rename_number,onHeadMap] at app
    have no : Pf Γ ((andF (number i) R).imp .bot) (d+11) := ap app li
    have witness : Pf (R::Γ) (andF (number i) R) 24 :=
      (extra R ni).andI (get List.mem_cons_self)
        (by simp only [price,K,depth_and,DecoderLookup.numberDepth];omega)
    exact (ap (extra R no) witness).impI.enlarge
      (by simp only [price,K,depth];omega) (by omega)
  · have t : Pf Γ (each U ((number 0).imp P)) d := src
    have app := (t.allE i).enlarge (max_le le_rfl
      (fit ((quantifiedSize true U D p σ).trans (by decide)))) le_rfl
    unfold P at app
    rw [rename,rename,rename,Line.rename_number,onHeadMap] at app
    exact pad (ap (ap app li) ni) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericQuantMeaningSign

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLessCode
section


/-! # The thirteen pairing equations of the strict order guard -/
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
attribute [local irreducible] combined Rest.rest
open Least (someIn)
open Row.MP (sat satMap satDepth)
open Row.MP.Witness.Reach (Base)
open Row.MP.Tag (mapPair mapLit)
open GraphKit (depth_and depth_ex)
open GuardRewrite (Bi)
open private Line.rename_comp from Hub.ClassCost
variable {Q : HF.Formula n}

open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open private Row.MP.parts from Hub.CodeRowMPContext
open private Least.liveNum from Hub.CodeSiteNumericEmitRules
open private withTrackAt from Hub.CodeSiteNumericEmitRules
variable {w' N' σ' i' : Fin n}
def LessCode (Γ : List (HF.Formula n)) (x y v : Fin n) :=
  ∃ z o two three ten h i j k l m p q r s t u,
    Pf Γ (numeralF z 0) 0 ∧
    Pf Γ (numeralF o 1) 0 ∧
    Pf Γ (numeralF two 2) 0 ∧
    Pf Γ (numeralF three 3) 0 ∧
    Pf Γ (numeralF ten 10) 0 ∧
    Pf Γ (pairF z z h) 0 ∧
    Pf Γ (pairF h z i) 0 ∧
    Pf Γ (pairF o i j) 0 ∧
    Pf Γ (pairF two j k) 0 ∧
    Pf Γ (pairF k z l) 0 ∧
    Pf Γ (pairF x l m) 0 ∧
    Pf Γ (pairF two m p) 0 ∧
    Pf Γ (pairF two p q) 0 ∧
    Pf Γ (pairF q y r) 0 ∧
    Pf Γ (pairF z r s) 0 ∧
    Pf Γ (pairF three s t) 0 ∧
    Pf Γ (pairF z t u) 0 ∧
    Pf Γ (pairF ten u v) 0

theorem LessCode.map (v₀ : LessCode Γ x y v) (e : Force.extend g Γ Δ) :
    LessCode Δ (g x) (g y) (g v) := by
  obtain ⟨z,o,two,three,ten,h,i,j,k,l,m,p,q,r,s,t,u,z0,o1,t2,t3,t10,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13⟩ := v₀
  exact ⟨g z,g o,g two,g three,g ten,g h,g i,g j,g k,g l,g m,g p,g q,g r,g s,g t,g u,
    mapLit e z0,mapLit e o1,mapLit e t2,mapLit e t3,mapLit e t10,
    mapPair e a1,mapPair e a2,mapPair e a3,mapPair e a4,mapPair e a5,mapPair e a6,
    mapPair e a7,mapPair e a8,mapPair e a9,mapPair e a10,mapPair e a11,mapPair e a12,mapPair e a13⟩

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLessCode

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLessHead
section






/-! # The variable selected by the new stack head, at displacement zero or one -/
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
attribute [local irreducible] combined Rest.rest
open Least (someIn)
open Row.MP (sat satMap satDepth)
open Row.MP.Witness.Reach (Base)
open Row.MP.Tag (mapPair mapLit)
open GraphKit (depth_and depth_ex)
open GuardRewrite (Bi)
open private Line.rename_comp from Hub.ClassCost
variable {Q : HF.Formula n}

open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open private Row.MP.parts from Hub.CodeRowMPContext
open private Least.liveNum from Hub.CodeSiteNumericEmitRules
open private withTrackAt from Hub.CodeSiteNumericEmitRules
variable {w' N' σ' i' : Fin n}

open Row.Rejection.Probe (literalNumber literalSizeAll)
open Source.Forcing.Arithmetic.Test (tagged)
open DecoderArithmetic
namespace Rebase

theorem cut {P Q : HF.Formula n} (h : Pf Γ P d) (sp : depth P ≤ 2000)
    (sq : depth Q ≤ 2000) (body : Pf (P::Γ) Q e) :
    Pf Γ Q (max (e+2) d+1) :=
  (h.cut body).enlarge (by simp only [price,depth,K];omega) le_rfl

theorem nextLit (A : Base Γ) (hk : k ≤ 1) (u : Pf Γ (numeralF x k) 0)
    (v : Pf Γ (numeralF y (k+1)) 0) : Pf Γ (successor x y) 73000 := by
  have sm := literalSizeAll y (k+1)
  rw [numeralF] at v sm
  refine pad (Row.Unary.Alignment.takeBoth (d:=72000) v (by omega)
    (of_decide_eq_true rfl) ?_) (by decide)
  intro Δ f h succ
  let P := HF.Formula.eq 0 x.succ
  let E := (A.map (Force.comp f (Force.addContext Δ P))).facts.data.basis.env
  have eq := Policy.sameLit (A.map f) (by omega) h (mapLit f u)
  have b := Unpair.shiftSucc (x:=0) (y:=x.succ) E
    (AddSeed.get List.mem_cons_self) (extra P succ).arithmetic
  exact pad ((b.enlarge (show AddSeed.K ≤ K by decide) le_rfl).inlineProof eq) (by decide)

private theorem plusLeft (A : Base Γ) (hk : k ≤ 1) (w₀ : Pf Γ (numeralF w k) 0)
    (zero : Pf Γ (numeralF z 0) 0) : Pf Γ (plus z w w) (2^219+6000) := by
  rw [numeralF] at zero
  have nw := literalNumber A.facts (by omega : k ≤ 31) w₀.arithmetic
  have t := Unpair.sumZero A.facts.data.basis.env (AddSeed.pad nw (by omega)) zero.arithmetic
  let P := plus w z w
  have v := Row.MP.Ring.commute (x:=w) (y:=z) (z:=w)
    (A.map (Force.addContext Γ P)).facts (AddSeed.get List.mem_cons_self)
  exact (v.inlineProof t).enlarge (by decide) (by decide)

theorem headEmission (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (fixed : Least.Fixed Γ Index.Emit.operator R (s 2) (s 2) (s 2) H)
    (live : Pf Γ (.mem σ (s 2)) 0) (arg : Pf Γ (.mem a (s 2)) 0)
    (ord : Pf Γ (ordered a σ σ') 0) (fresh : Pf Γ (.mem σ' (s 2)) 0)
    (nN : Pf Γ (number N) 0) (sn : Pf Γ (successor N N') 0)
    (hk : k ≤ 1) (zero : Pf Γ (numeralF z 0) 0) (lit : Pf Γ (numeralF w k) 0)
    (tag : Pf Γ (pairF z w x) 0) :
    Pf Γ (emission H (s 2) (s 4) (s 3) σ' N' w x a) (2^236+2^220) := by
  have nz := literalNumber B.basis.facts (by decide : 0 ≤ 31) zero.arithmetic
  let P := number z
  let i := Force.addContext Γ P
  let V := variableValue (s 2) (s 4) σ' z a
  have h := headValue (B.map i) add (extra P live) (extra P arg) (extra P ord)
    (extra P fresh) (z:=z) (get List.mem_cons_self) (extra P zero)
  have A := B.basis
  have m := Unpair.emptyBelow A.facts.data (Row.MP.Witness.Reach.Grow.comparisons A)
    (a:=z) (by have zz := zero; rw [numeralF] at zz; exact zz.arithmetic)
    nN.arithmetic sn.arithmetic
  have su := plusLeft A hk lit zero
  have tx := Row.Rejection.Gate.taggedAt (by decide : 0 ≤ 28) zero tag

  let M := HF.Formula.mem z N'
  let L := plus z w w
  let T := tagged 0 x w
  let j := Force.comp (Force.addContext (P::Γ) V) (Force.addContext _ M)
  let n := Force.comp j (Force.comp (Force.addContext _ L) (Force.addContext _ T))
  have v := variableEmission (i:=z) (w:=w) (N:=N') (x:=x) (u:=a) (j:=w)
    (B.map (Force.comp i n)) (fixed.map (Force.comp i n))
    (extra T (extra L (extra M (extra V (extra P fresh)))))
    (get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
    (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
    (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
  have b := v.inlineProof (extra L (extra M (extra V (extra P tx))))
  have c := b.inlineProof (extra M (extra V (extra P su)))
  have t := c.inlineProof (extra V (extra P (m.enlarge (show AddSeed.K ≤ K by decide) le_rfl)))
  have s := cut h (by rw [valueSize]; decide) ((emissionSize ..).trans (by decide)) t
  exact pad (s.inlineProof (nz.enlarge (show AddSeed.K ≤ K by decide) le_rfl)) (by decide)
end Rebase

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLessHead

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLessAtHead
section






set_option pp.maxSteps 460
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
attribute [local irreducible] combined Rest.rest
open Least (someIn)
open Row.MP (sat satMap satDepth)
open Row.MP.Witness.Reach (Base)
open Row.MP.Tag (mapPair mapLit)
open GraphKit (depth_and depth_ex)
open GuardRewrite (Bi)
open private Line.rename_comp from Hub.ClassCost
variable {Q : HF.Formula n}

open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open private Row.MP.parts from Hub.CodeRowMPContext
open private Least.liveNum from Hub.CodeSiteNumericEmitRules
open private withTrackAt from Hub.CodeSiteNumericEmitRules
variable {w' N' σ' i' : Fin n}
/-! # Turning guarded equality of an addition into strict arithmetic order

The forward direction reads the actual existential witness. The converse
opens the numerical gap and reuses its sum with the right endpoint itself.
The test is needed only at numerical heads and their actual successor. -/
open Row.Propositional (law)
section
open DecoderArithmetic
open HistoryAgreement.Graph (Ground)
namespace Rebase
open private Unpair.plusDepth from Hub.CodeAddSeedMul

abbrev Checks (Γ : List (HF.Formula n)) (U D σ p u v : Fin n) :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ i j w τ, Pf Δ (number i) 0 → Pf Δ (number j) 0 → Pf Δ (number w) 0 →
    Pf Δ (successor i j) 0 → Pf Δ (plus (f u) j w) 0 →
    Pf Δ (.mem i (f U)) 0 → Pf Δ (ordered i (f σ) τ) 0 → Pf Δ (.mem τ (f U)) 0 →
    Bi Δ (sat (f U) (f D) (f p) τ) (.eq w (f v)) K (2^238)

theorem Checks.map (h : Checks Γ U D σ p u v) (a : Force.extend g Γ Δ) :
    Checks Δ (g U) (g D) (g σ) (g p) (g u) (g v) :=
  fun j => h (Force.comp a j)

theorem atHead (B : Ground Γ U) (live : Pf Γ (.mem σ U) 0)
    (ni : Pf Γ (number i) 0) (nj : Pf Γ (number j) 0) (nw : Pf Γ (number w) 0)
    (suc : Pf Γ (successor i j) 0) (sum : Pf Γ (plus u j w) 0)
    (hi : Pf Γ (.mem i U) 0) (h : Checks Γ U D σ p u v) :
    Bi Γ (onHead U D p σ i) (.eq w v) K (2^238+300) := by
  have sa := onHeadSize U D p σ i
  refine (Tag.toBi (d:=2^238+240) ?_ (sa.trans (by decide)) (by rw [depth]; decide)).pad (by decide)
  refine pad (Tag.Scheme.withLivePair (Q:=law (onHead U D p σ i) (.eq w v)) (d:=2^238+40) B hi live (by
    simp only [law,depth_and,depth]; omega) ?_) (by decide)
  intro l Θ f e τ fresh ord
  have b := carry e sum
  rw [Line.rename_plus] at b
  have t := h e (f i) (f j) (f w) τ (Row.MP.numMap e ni) (Row.MP.numMap e nj)
    (Row.MP.numMap e nw) (carry e suc) b (carry e hi) ord fresh
  have a := onHeadSize (f U) (f D) (f p) (f σ) (f i)
  have r := Tag.bridge (satOnHead (D:=f D) (p:=f p) (B.map e) ord).symm t (a.trans (by decide))
    (by rw [satDepth];decide) (by rw [depth];decide)
  rw [show rename f (law (onHead U D p σ i) (.eq w v)) =
      law (onHead (f U) (f D) (f p) (f σ) (f i)) (.eq (f w) (f v)) by
    simp only [law,Line.rename_and,rename,onHeadMap]]
  exact pad (Tag.fromBi r (a.trans (by decide)) (by rw [depth];decide)) (by decide)

end Rebase
end

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLessAtHead

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericQuantMeaningGuard
section






/-! # Evaluating the equality row inside the strict-order test -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open Strong (Pf K pad carry ap get extra)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open GraphKit (depth)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open private Line.rename_plus Line.rename_and
  from Hub.ClassCost
variable {n k : Nat} {Γ : List (HF.Formula n)}
  {a u v w t x y z o r W N H R p b c σ h z' : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
attribute [local irreducible] combined Rest.rest
open Row.MP (sat satMap satDepth)
open Row.MP.Tag (mapPair mapLit)
open GraphKit (depth_and)
open GuardRewrite (Bi)

open private Least.liveNum from Hub.CodeSiteNumericEmitRules
variable {w' N' σ' : Fin n}

open Row.Propositional (law)
namespace Rebase

theorem rebaseLit (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem σ (s 2)) 0) (ord : Pf Γ (ordered a σ σ') 0)
    (fresh : Pf Γ (.mem σ' (s 2)) 0) (nN : Pf Γ (number N) 0)
    (sn : Pf Γ (successor N N') 0) (hk : k ≤ 1)
    (low : Pf Γ (numeralF w k) 0) (high : Pf Γ (numeralF w' (k+1)) 0)
    (child : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w' x u) 0) :
    Pf Γ (emission H (s 2) (s 4) (s 3) σ' N' w x u) (2^235+83000) := by
  let P := successor w w'
  have t := rebaseEmission (w:=w) (B.map (Force.addContext Γ P)) add
    (extra P live) (extra P ord) (extra P fresh) (extra P nN) (extra P sn)
    (get List.mem_cons_self) (extra P child)
  exact t.inlineProof (nextLit B.basis hk low high)

variable {l q t' a' b' c' : Fin n}

private theorem sumAt (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (paid : Row.Rejection.Term.law ∈ Λ)
    (fixed : Least.Fixed Γ Index.Emit.operator R (s 2) (s 2) (s 2) H)
    (fees : ∀ m, RawSeparate.sepF (Arithmetic.clause m) ∈ Λ)
    (code : DoubleCode Γ false x y l z t' t a b c)
    (left : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w x u) (2^235+83000))
    (right : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w y v) (2^237+300))
    (nu : Pf Γ (number u) 0) (nv : Pf Γ (number v) 0)
    (sum : Pf Γ (plus u v W) 0) :
    Pf Γ (emission H (s 2) (s 4) (s 3) σ N w l W) (2^237+2000) := by
  let L := emission H (s 2) (s 4) (s 3) σ N w x u
  let Y := emission H (s 2) (s 4) (s 3) σ N w y v
  let U := HF.Formula.mem u (s 2)
  let V := HF.Formula.mem v (s 2)
  let i := Force.comp (Force.addContext Γ L) (Force.comp (Force.addContext _ Y)
    (Force.comp (Force.addContext _ U) (Force.addContext _ V)))
  have q := doubleEmission (σ:=σ) (N:=N) (w:=w) (u:=u) (v:=v) (W:=W)
    (B.map i) add paid (fixed.map i) fees (code.map i)
    (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self) (extra V (extra U (extra Y (extra L sum))))

  have r := q.inlineProof (extra U (extra Y (extra L (Least.liveNum B.ground nv))))
  have a := r.inlineProof (extra Y (extra L (Least.liveNum B.ground nu)))
  have j := cut (extra L right) ((emissionSize ..).trans (by decide))
    ((emissionSize ..).trans (by decide)) a
  exact pad (cut left ((emissionSize ..).trans (by decide))
    ((emissionSize ..).trans (by decide)) j) (by decide)

private theorem succAt (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (paid : Row.Rejection.Term.law ∈ Λ)
    (fixed : Least.Fixed Γ Index.Emit.operator R (s 2) (s 2) (s 2) H)
    (code : SuccCode Γ x y z o t a b)
    (child : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w x u) (2^236+2^220))
    (lu : Pf Γ (.mem u (s 2)) 0) (step : Pf Γ (successor u v) 0) :
    Pf Γ (emission H (s 2) (s 4) (s 3) σ N w y v) (2^237+300) := by
  let P := emission H (s 2) (s 4) (s 3) σ N w x u
  let i := Force.addContext Γ P
  have out := succEmission (σ:=σ) (N:=N) (w:=w) (B.map i) add paid (fixed.map i)
    (code.map i) (get List.mem_cons_self) (extra P lu) (extra P step)
  exact pad (cut child ((emissionSize ..).trans (by decide))
    ((emissionSize ..).trans (by decide)) out) (by decide)

private theorem equalAt (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (paid : Row.Rejection.Term.law ∈ Λ)
    (fixed : Least.Fixed Γ Index.Emit.operator R (s 2) (s 2) (s 2) H)
    (live : Pf Γ (.mem σ (s 2)) 0) (nu : Pf Γ (number u) 0) (nN : Pf Γ (number N) 0)
    (left : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w x u) (2^237+2000))
    (right : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w y v) (2^235+83000))
    (zero : Pf Γ (numeralF w 0) 0) (tag : Pf Γ (numeralF t 3) 0)
    (outer : Pf Γ (pairF t h a) 0) (inner : Pf Γ (pairF w l h) 0)
    (args : Pf Γ (pairF x y l) 0) (row : Pf Γ (entryF 1 H z a b) 0) :
    Bi Γ (sat (s 2) (s 3) b σ) (.eq u v) K (2^237+10000) := by
  let P := law (sat (s 2) (s 3) b σ) (.eq u v)
  have sp : depth P ≤ 2000 := by simp only [P,law,depth_and,depth,satDepth];decide
  let L := emission H (s 2) (s 4) (s 3) σ N w x u
  let Y := emission H (s 2) (s 4) (s 3) σ N w y v
  let M := HF.Formula.mem u (s 2)
  let X := P.imp .bot
  let e := Force.comp (Force.addContext Γ L) (Force.comp (Force.addContext _ Y)
    (Force.comp (Force.addContext _ M) (Force.addContext _ X)))
  let Θ := X::M::Y::L::Γ
  have src : Pf Θ X 0 := get List.mem_cons_self

  have fail : Pf Θ .bot (2^236+110000) := by
    let ext {P : HF.Formula n} (a : Pf Γ P 0) :=
      extra X (extra M (extra Y (extra L a)))
    refine pad (Index.Emit.equal (d:=2^236+40000) (B.basis.map e) (fixed.map e)
      (ext tag) (ext zero) (ext outer) (ext inner) (ext args) (ext row) ?_) (by decide)
    intro m Δ g j η k o z₁ h₁ o' z₂ h₂ l r val eq
    have a₀ : Pf Θ L 0 := get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
    have b₀ : Pf Θ Y 0 := get (.tail _ (.tail _ List.mem_cons_self))
    have lu : Pf Θ M 0 := get (.tail _ List.mem_cons_self)
    have aa := carry j a₀
    have bb := carry j b₀
    unfold L at aa
    unfold Y at bb
    rw [emissionMap] at aa bb
    have ok := equalStatusAt (η:=η) (B.map (Force.comp e j)) add paid (carry j (ext live))
      (carry j lu) (mapLit j (ext zero)) (mapLit j (ext zero))
      (Row.MP.numMap j (ext nN)) aa bb l r val eq
    have no := carry j src
    simp only [X,P,law,rename,Line.rename_and,satMap] at no
    exact pad (ap no (Tag.fromBi ok (by rw [satDepth];decide) (by rw [depth];decide))) (by decide)
  have v₀ : Pf (M::Y::L::Γ) P (2^236+110010) :=
    fail.impI.classical.enlarge (by simp only [price,K,depth,X];omega) (by decide)
  have t := v₀.inlineProof (extra Y (extra L (Least.liveNum B.ground nu)))
  have q := cut (extra L right) ((emissionSize ..).trans (by decide)) sp t
  have out := cut left ((emissionSize ..).trans (by decide)) sp q
  exact (Tag.toBi out (by rw [satDepth];decide) (by rw [depth];decide)).pad (by decide)

theorem rowLaw (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (paid : Row.Rejection.Term.law ∈ Λ)
    (fixed : Least.Fixed Γ Index.Emit.operator R (s 2) (s 2) (s 2) H)
    (fees : ∀ m, RawSeparate.sepF (Arithmetic.clause m) ∈ Λ)
    (live : Pf Γ (.mem σ (s 2)) 0) (nN : Pf Γ (number N) 0)
    (nu : Pf Γ (number u) 0) (one : Pf Γ (numeralF w 1) 0) (one' : Pf Γ (numeralF w' 1) 0)
    (left : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w x u) 0)
    (right : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w' y v) 0)
    (head : Pf Γ (pairF z z h) 0) (succ : SuccCode Γ h l z o t a b)
    (db : DoubleCode Γ false x l q z t t a' b' c')
    (tag : Pf Γ (numeralF t' 3) 0) (outer : Pf Γ (pairF t' p c) 0)
    (inner : Pf Γ (pairF z r p) 0) (args : Pf Γ (pairF q y r) 0)
    (row : Pf Γ (entryF 1 H z' c W) 0) :
    Checks Γ (s 2) (s 3) σ W u v := by
  intro m Δ f e i j k τ _ nj nk si sum li ord fresh
  let P := law (sat (f (s 2)) (f (s 3)) (f W) τ) (.eq k (f v))
  have sp : depth P ≤ 2000 := by simp only [P,law,depth_and,depth,satDepth];decide
  refine (Tag.toBi (d:=2^237+20000) ?_ (by rw [satDepth];decide)
    (by rw [depth];decide)).pad (by decide)

  refine pad (withSuccAt (Q:=P) (d:=2^237+11000) (B.map e).basis (Row.MP.numMap e nN)
    sp ?_) (by decide)
  intro Θ a nN' sn
  let k' := Force.comp e a
  let C := B.map k'
  have oo := carry a ord
  rw [Order.renameOrdered] at oo
  have A := carry k' left
  have Y := carry k' right
  rw [emissionMap] at A Y
  have z₀ := mapLit k' succ.zero
  have x' := rebaseLit C add (carry k' live) oo (carry a fresh) (Row.MP.numMap k' nN)
    sn (by decide) z₀ (mapLit k' one) A
  have y' := rebaseLit C add (carry k' live) oo (carry a fresh) (Row.MP.numMap k' nN)
    sn (by decide) z₀ (mapLit k' one') Y
  have v₀ := headEmission C add (fixed.map k') (carry k' live) (carry a li) oo
    (carry a fresh) (Row.MP.numMap k' nN) sn (by decide) z₀ z₀ (mapPair k' head)
  have v₁ := succAt (v:=j.succ) C add paid (fixed.map k') (succ.map k') v₀ (carry a li)
    (carry a si)
  have plus' := carry a sum
  rw [Line.rename_plus] at plus'
  have plus₀ := sumAt C add paid (fixed.map k') fees (db.map k') x' v₁ (Row.MP.numMap k' nu)
    (Row.MP.numMap a nj) plus'
  have r := carry k' row
  rw [entryMap] at r
  have y₀ := equalAt C add paid (fixed.map k') (carry a fresh) (Row.MP.numMap a nk) nN'
    plus₀ y' z₀ (mapLit k' tag) (mapPair k' outer) (mapPair k' inner) (mapPair k' args) r
  simp only [P,law,Line.rename_and,rename,satMap]
  exact pad (Tag.fromBi y₀ (by rw [satDepth];decide) (by rw [depth];decide)) (by decide)

end Rebase

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericQuantMeaningGuard

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLessArithmetic
section

set_option pp.maxSteps 460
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
attribute [local irreducible] combined Rest.rest
open Least (someIn)
open Row.MP (sat satMap satDepth)
open Row.MP.Witness.Reach (Base)
open Row.MP.Tag (mapPair mapLit)
open GraphKit (depth_and depth_ex)
open GuardRewrite (Bi)
open private Line.rename_comp from Hub.ClassCost
variable {Q : HF.Formula n}

open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open private Row.MP.parts from Hub.CodeRowMPContext
open private Least.liveNum from Hub.CodeSiteNumericEmitRules
open private withTrackAt from Hub.CodeSiteNumericEmitRules
variable {w' N' σ' i' : Fin n}
/-! # Turning guarded equality of an addition into strict arithmetic order

The forward direction reads the actual existential witness. The converse
opens the numerical gap and reuses its sum with the right endpoint itself.
The test is needed only at numerical heads and their actual successor. -/
open Row.Propositional (law)
section
open DecoderArithmetic
open HistoryAgreement.Graph (Ground)
namespace Rebase
open private Unpair.plusDepth from Hub.CodeAddSeedMul

private theorem smaller (A : Base Γ)
    (ni : Pf Γ (number i) 0) (suc : Pf Γ (successor i j) 0)
    (sum : Pf Γ (plus u j w) 0) (eq : Pf Γ (.eq w v) 0) :
    Pf Γ (.mem u v) 52000 := by
  have C := A.facts
  have h := Difference.reverseSmall C.data C.compare C.difference
    ni.arithmetic suc.arithmetic sum.arithmetic
  let E := C.data.basis.env
  exact (AddSeed.ap (E.mem (E.refl u) (eq.arithmetic (e:=0))) h).enlarge (by decide) (by decide)

theorem forward (A : Base Γ) (B : Ground Γ U)
    (live : Pf Γ (.mem σ U) 0) (nu : Pf Γ (number u) 0)
    (h : Checks Γ U D σ p u v) (src : Pf Γ (quantified false U D p σ) 0)
    (no : Pf Γ ((HF.Formula.mem u v).imp .bot) 0) :
    Pf Γ .bot (2^238+80000) := by
  refine pad (withQuantHead (U:=U) (D:=D) (σ:=σ) (p:=p) (d:=0) true (e:=2^238+79000) src ?_) (by decide)
  intro l Θ g e i li ni t
  refine pad (withSuccAt (Q:=.bot) (d:=2^238+78000) (A.map e) ni (by rw [depth]; decide) ?_) (by decide)
  intro Δ a nj succ
  refine pad (withDoubleAt (Q:=.bot) (d:=2^238+74000) (A.map (Force.comp e a)) false
    (Row.MP.numMap (Force.comp e a) nu) nj (by rw [depth]; decide) ?_) (by decide)
  intro Ξ b nw sum
  let k := Force.comp a b
  let r := Force.comp e k
  have si : Pf Ξ (successor i.succ.succ (0 : Fin (l+1)).succ) 0 := carry b succ
  have tx := carry k (show Pf Θ (onHead (g U) (g D) (g p) (g σ) i) 0 from t)
  rw [onHeadMap] at tx

  have sum₀ : Pf Ξ (plus (g u).succ.succ (0 : Fin (l+1)).succ 0) 0 := sum
  have bridge := atHead (u:=(g u).succ.succ) (v:=(g v).succ.succ) (B.map r) (carry r live) (Row.MP.numMap k ni) (Row.MP.numMap b nj)
    nw si sum₀ (carry k li) (h.map r)
  have sa := onHeadSize (g U).succ.succ (g D).succ.succ (g p).succ.succ (g σ).succ.succ i.succ.succ
  have eq := bridge.use tx (by
    change price ((onHead (g U).succ.succ (g D).succ.succ (g p).succ.succ (g σ).succ.succ
      i.succ.succ).imp (.eq 0 (g v).succ.succ)) ≤ K
    simp only [price,K,depth];omega)
  let P := HF.Formula.eq (0 : Fin (l+1+1)) (g v).succ.succ
  have z := smaller (v:=(g v).succ.succ) (u:=(g u).succ.succ)
    (j:=(0 : Fin (l+1)).succ) (w:=0)
    ((A.map r).map (Force.addContext Ξ P)) (extra P (Row.MP.numMap k ni)) (extra P si)
    (extra P sum₀) (get List.mem_cons_self)
  have hh : Pf Ξ ((HF.Formula.mem (g u).succ.succ (g v).succ.succ).imp .bot) 0 := carry r no
  exact pad (ap hh (z.inlineProof eq)) (by decide)

theorem backward (A : Base Γ) (B : Ground Γ U)
    (live : Pf Γ (.mem σ U) 0) (nu : Pf Γ (number u) 0) (nv : Pf Γ (number v) 0)
    (h : Checks Γ U D σ p u v) (src : Pf Γ (.mem u v) 0)
    (no : Pf Γ ((quantified false U D p σ).imp .bot) 0) :
    Pf Γ .bot (2^238+80000) := by
  have F := A.facts
  have t := Difference.forward F.data F.difference nu.arithmetic nv.arithmetic src.arithmetic
  refine pad (Row.Unary.Alignment.takeBoth (Q:=.bot) (d:=2^238+13000)
    (t.enlarge (show AddSeed.K ≤ K by decide) le_rfl)
    ((Difference.gapSize ..).trans (by decide)) (by rw [depth]; decide) ?_) (by decide)
  intro Δ a ni tail
  refine pad (Row.Unary.Alignment.takeBoth (Q:=.bot) (d:=2^238+12000) tail
    (by rw [depth_ex,depth_and,AddAdvance.succDepth,Unpair.plusDepth];decide) (by rw [depth]; decide) ?_) (by decide)
  intro Θ b suc s
  let j := Force.comp a b
  let i := (0 : Fin (n+1)).succ

  have nt := (Difference.guards (s.arithmetic (e:=48))).2
  have li := Least.liveNum (B.map j) (Row.MP.numMap b ni)
  let L := HF.Formula.mem i U.succ.succ
  let M := number (0 : Fin (n+1+1))
  let e := Force.comp (Force.addContext Θ L) (Force.addContext _ M)
  have fail : Pf (M::L::Θ) .bot (2^238+9000) := by
    let k := Force.comp j e
    have n' := extra M (extra L (Row.MP.numMap b ni))
    have l' : Pf (M::L::Θ) L 0 := get (.tail _ List.mem_cons_self)
    have minus := carry k no
    rw [rename,rename,quantifiedMap] at minus
    have y := quantHeadAt (U:=U.succ.succ) (D:=D.succ.succ) (p:=p.succ.succ) (σ:=σ.succ.succ) (d:=0) false minus l' n'
    have out := atHead (B.map k) (carry k live) n' (j:=0) (get List.mem_cons_self)
      (Row.MP.numMap k nv) (extra M (extra L suc)) (extra M (extra L s)) l' (h.map k)
    have eq := Order.AtRank.refl (k:=K) (by decide) (A.map k).eq v.succ.succ
    have r := out.symm.use eq (by
      change price ((HF.Formula.eq v.succ.succ v.succ.succ).imp
        (onHead U.succ.succ D.succ.succ p.succ.succ σ.succ.succ (0 : Fin (n+1)).succ)) ≤ K
      have q := onHeadSize U.succ.succ D.succ.succ p.succ.succ σ.succ.succ (0 : Fin (n+1)).succ
      simp only [price,K,depth];omega)
    exact pad (ap y r) (by decide)
  exact pad ((fail.inlineProof (extra L (nt.enlarge (show AddSeed.K ≤ K by decide) le_rfl))).inlineProof li)
    (by decide)

end Rebase
end

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLessArithmetic

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLessCore
section


/-! # Composing the two directions of the arithmetic test -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth.Rebase
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Strong (Pf K extra get)
open GraphKit (depth)
open Row.MP.Witness.Reach (Base)
open HistoryAgreement.Graph (Ground)
open GuardRewrite (Bi)
variable {n : Nat} {Γ : List (HF.Formula n)} {U D σ p u v : Fin n}

private theorem discharge {P Q : HF.Formula n} (a : depth P ≤ 220) (b : depth Q ≤ 220)
    (t : Pf (Q.imp .bot :: P :: Γ) .bot (2^238+80000)) :
    Pf Γ (P.imp Q) (2^238+81000) :=
  t.impI.classical.impI.enlarge (by simp only [price,K,depth];omega) (by decide)

theorem quantify (A : Base Γ) (B : Ground Γ U)
    (live : Pf Γ (.mem σ U) 0) (nu : Pf Γ (number u) 0) (nv : Pf Γ (number v) 0)
    (h : Checks Γ U D σ p u v) :
    Bi Γ (quantified false U D p σ) (.mem u v) K (2^238+81000) := by
  let P := quantified false U D p σ
  let Q := HF.Formula.mem u v
  have sp : depth P ≤ 220 := quantifiedSize false U D p σ
  have sq : depth Q ≤ 220 := by unfold Q; rw [depth];decide
  refine Bi.ofProofs (discharge sp sq ?_) (discharge sq sp ?_)
  · let a := Force.comp (Force.addContext Γ P) (Force.addContext _ (Q.imp .bot))
    exact forward (D:=D) (p:=p) (σ:=σ) (u:=u) (v:=v) (A.map a) (B.map a)
      (extra _ (extra _ live)) (extra _ (extra _ nu)) (Checks.map h a)
      (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  · let a := Force.comp (Force.addContext Γ Q) (Force.addContext _ (P.imp .bot))
    exact backward (D:=D) (p:=p) (σ:=σ) (u:=u) (v:=v) (A.map a) (B.map a)
      (extra _ (extra _ live)) (extra _ (extra _ nu)) (extra _ (extra _ nv)) (Checks.map h a)
      (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth.Rebase
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLessCore
