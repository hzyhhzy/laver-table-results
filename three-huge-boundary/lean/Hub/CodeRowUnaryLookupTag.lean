import Hub.CodeRowUnaryLookupBase
import Hub.CodeRowLogicReflCode
import Hub.CodeRowLogicMultipleConflict
import Hub.CodeRowLogicSpecial
import Hub.CodeRowGateRejectKey
import Hub.CodeRowLogicReflMatrix
import Hub.CodeRowReportRequest
import Hub.CodeRowMPReachModulusOpen
import Hub.CodeRowFlagCompare
import Hub.CodeRowTrailProof

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupTag
section


/-! # Reading the index of a variable from its tag -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Lookup
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf get pad carry fit room ap extra)
open HistoryAgreement.Graph (Ground)
open GuardRewrite.Lookup (raw rawDepth)
open Rejection.Trail (Fits done)
open private Line.rename_and Line.rename_or Line.rename_ex Line.rename_comp
  from Hub.ClassCost
open Search.Reflection.Operation.Forward.Joint (adjoinF insertAt)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {U g x a b s h t p v l : Fin n} {P Q R : HF.Formula n}
open DecoderLookup (entryDepth orderedDepth)
open Rejection.Trail.Native (casesAt)
open Source.Forcing.Arithmetic.Test (tagged pairF numeralF)
open MP.Tag (openTag mapTag)
open Rejection.Gate (Label)
open MP.Witness.Reach (Base)
open private Line.rename_pair Line.rename_num from Hub.ClassCost
open private Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.Terms.nextVar
  Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.Terms.initial
  from Hub.ClassCost
variable {i j : Fin n}

open private MP.Tag.changeOutput from Hub.CodeDecoderMonotoneRows
theorem context (A : Base Γ) (G : Ground Γ U) : MP.Context Γ U :=
  ⟨A.facts,A.closed _ (.tail _ List.mem_cons_self),pad G.site.region (by decide),
    fun p hp => A.closed p (.tail _ hp)⟩

theorem cancelTag {k : Nat} (C : MP.Context Γ U) (small : k ≤ 28)
    (p : Pf Γ (tagged k a i) 0) (q : Pf Γ (tagged k b j) 24)
    (eq : Pf Γ (.eq a b) 24) : Pf Γ (.eq i j) (2^225) := by
  refine pad (openTag (p:=.eq i j) (e:=2^224+4000) small p
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f h x _ l
  rw [rename]
  refine pad (openTag (p:=.eq (f i) (f j)) (e:=2^224+3000) small (mapTag h q)
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m' Δ' g h' y _ r
  have d := Force.comp h h'
  have t := carry d eq
  rw [rename] at t
  have u := MP.Tag.changeOutput (C.map d) (pad t (by decide)) (MP.Tag.mapPair (f:=g) h' l)
  rw [rename]
  exact pad (MP.Tag.cancel MP.Tag.Shell.injective (C.map d) u r).2 (by decide)

theorem sameTag (A : Base Γ) (G : Ground Γ U) (p : Pf Γ (tagged 1 a i) 0)
    (q : Pf Γ (tagged 1 b j) 0) (eq : Pf Γ (.eq a b) 24) :
    Pf Γ (.eq i j) (2^234) :=
  pad (cancelTag (context A G) (by decide) p (pad q (by decide)) eq) (by decide)
end Q5Bounds.Frontend.SetProof.Row.Unary.Lookup
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupTag

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupTopZero
section




/-! # Index zero cannot select a variable in the tail -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Lookup
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf get pad carry fit room ap extra)
open HistoryAgreement.Graph (Ground)
open GuardRewrite.Lookup (raw rawDepth)
open Rejection.Trail (Fits done)
open private Line.rename_and Line.rename_or Line.rename_ex Line.rename_comp
  from Hub.ClassCost
open Search.Reflection.Operation.Forward.Joint (adjoinF insertAt)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {U g x a b s h t p v l : Fin n} {P Q R : HF.Formula n}
open DecoderLookup (entryDepth orderedDepth)
open Rejection.Trail.Native (casesAt)
open Source.Forcing.Arithmetic.Test (tagged pairF numeralF)
open MP.Tag (openTag mapTag)
open Rejection.Gate (Label)
open MP.Witness.Reach (Base)
open private Line.rename_pair Line.rename_num from Hub.ClassCost
open private Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.Terms.nextVar
  Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.Terms.initial
  from Hub.ClassCost
variable {i j : Fin n}

open private eitherSize from Hub.CodeRowUnaryLookupBase
open private HistoryAgreement.member from Hub.CodeRowLogicSpecialDiv

private theorem notSucc (C : MP.Context Γ U) (u : Pf Γ (tagged 0 a i) 0)
    (z : Pf Γ (empty i) 0) (k : Pf Γ (successor j x) 24)
    (v : Pf Γ (tagged 0 a x) 24) : Pf Γ .bot (2^225+24) := by
  have r := Order.AtRank.refl (k:=Strong.K) (by decide) C.env a
  have q := cancelTag C (by decide) u v (pad r (by decide))
  have m := Order.AtRank.mem (by decide) C.env
    (Order.AtRank.refl (by decide) C.env j) (Order.AtRank.symm (by decide) C.env q)
  have e : Pf Γ ((HF.Formula.mem j i).imp .bot) 2 :=
    (z.allE j).enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (ap e (ap m (HistoryAgreement.member C.env k))) (by decide)

private theorem noLater (C : MP.Context Γ U) (u : Pf Γ (tagged 0 a i) 0)
    (z : Pf Γ (empty i) 0) (w : Pf Γ (successorTag a j) 24) :
    Pf Γ .bot (2^225+72) := by
  let R := andF (successor j.succ 0) (tagged 0 a.succ 0)
  have t : Pf (R :: Γ.map (rename Fin.succ)) R 0 := get List.mem_cons_self
  have r : depth R ≤ 1000 := by
    have p := MP.Tag.tagSize (k:=0) (by decide) a.succ 0
    unfold R
    rw [depth_and,show depth (successor j.succ 0) = 7 from rfl]
    omega
  have b := Strong.bind Γ R
  exact w.exE (q:=.bot) (notSucc (j:=j.succ) (x:=0) (C.map b) (mapTag b u) (carry b z)
    (t.left (fit (r.trans (by decide)))) (t.right (fit (r.trans (by decide)))))
    (room (by change depth (ex R) ≤ _; rw [depth_ex]; omega)) (of_decide_eq_true rfl)

private theorem noEither (C : MP.Context Γ U) (u : Pf Γ (tagged 0 a i) 0)
    (z : Pf Γ (empty i) 0) (w : Pf Γ (eitherMove a b j) 0) :
    Pf Γ .bot (2^225+124) := by
  have s := eitherSize a b j
  unfold eitherMove at s w
  have sz := Rejection.Trail.Native.orSize (s.trans (by decide))
  refine casesAt (d:=2^225+100) w (s.trans (by decide)) (of_decide_eq_true rfl) ?_ ?_
  · let P := freeMove a b j
    have t : Pf (P :: Γ) P 0 := get List.mem_cons_self
    exact Rejection.Term.tagConflict (C.map (Force.addContext Γ P)) (extra P u)
      (t.left (fit (sz.1.trans (by decide)))) (by decide) (by decide) (by decide)
  · let P := boundMove a b j
    have t : Pf (P :: Γ) P 0 := get List.mem_cons_self
    exact pad (noLater (j:=j) (C.map (Force.addContext Γ P)) (extra P u) (extra P z)
      (t.right (fit (sz.2.trans (by decide))))) (by decide)

theorem noNext (C : MP.Context Γ U) (u : Pf Γ (tagged 0 a i) 0)
    (z : Pf Γ (empty i) 0) (w : Pf Γ (next a b) 24) :
    Pf Γ .bot (2^226) := by
  have s : depth (next a b) ≤ 500 := by lookupSize
  rw [nextEq] at s w
  let P := andF (number 0) (eitherMove a.succ b.succ 0)
  have t : Pf (P :: Γ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have c : price P ≤ Strong.K := fit (by unfold P; rw [depth_ex] at s;omega)
  have j := Force.comp (Strong.bind Γ P) (Force.addContext _ (eitherMove a.succ b.succ 0))
  have p := noEither (b:=b.succ) (j:=0) (C.map j) (mapTag j u) (carry j z)
    (get (Γ:=eitherMove a.succ b.succ 0 :: P :: Γ.map (rename Fin.succ)) List.mem_cons_self)
  exact pad (w.exE (q:=.bot) (p.inlineProof (t.right c))
    (room (s.trans (by decide))) (of_decide_eq_true rfl)) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Unary.Lookup
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupTopZero

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupTop
section


/-! # The value at bound index zero in a nonempty stack

The head is admissible by a one-row lookup history. Every other history
at index zero gives the same value because advancing to the tail would
require a successor equation with output zero.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Lookup
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf get pad carry fit room ap extra)
open HistoryAgreement.Graph (Ground)
open GuardRewrite.Lookup (raw rawDepth)
open Rejection.Trail (Fits done)
open private Line.rename_and Line.rename_or Line.rename_ex Line.rename_comp
  from Hub.ClassCost
open Search.Reflection.Operation.Forward.Joint (adjoinF insertAt)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {U g x a b s h t p v l : Fin n} {P Q R : HF.Formula n}
open DecoderLookup (entryDepth orderedDepth)
open Rejection.Trail.Native (casesAt)
open Source.Forcing.Arithmetic.Test (tagged pairF numeralF)
open MP.Tag (openTag mapTag)
open Rejection.Gate (Label)
open MP.Witness.Reach (Base)
open private Line.rename_pair Line.rename_num from Hub.ClassCost
open private Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.Terms.nextVar
  Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.Terms.initial
  from Hub.ClassCost
variable {i j : Fin n}

open GuardRewrite.Lookup (originalOnly originalOnlyDepth)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
variable {T : Fin n}

private theorem headRead (A : Base Γ) (paid : Order.closed n adjoinF ∈ Γ)
    (o : Pf Γ (ordered h t s) 0) (v : Pf Γ (tagged 0 a i) 0)
    (z : Pf Γ (empty i) 0) : Pf Γ (raw s a h) 90100 := by
  have f : Pf Γ (first a) 36 := by
    have small : depth (first a) ≤ 500 := by lookupSize
    rw [firstEq] at small ⊢
    apply Fits.some i _ (small.trans (by decide))
    rw [Line.rename_and,tagMap]
    exact (done z).and (done v)
  let R := response h a h t
  have r : Pf Γ R 73 := by
    have l := Order.AtRank.refl (k:=Strong.K) (by decide) A.eq h
    exact Fits.left _ ((done l).and (done f)) (by lookupSize)
  have b := assemble (x:=h) (a:=a) (A.map (Force.addContext Γ R)) (.tail _ paid)
    (extra R (pad o (by decide))) (get List.mem_cons_self)
  exact pad (b.inlineProof r) (by decide)

private theorem extractHead (C : MP.Context Γ U) (v : Pf Γ (tagged 0 a i) 0)
    (z : Pf Γ (empty i) 0) (r : Pf Γ (response x a h t) 0) :
    Pf Γ (.eq x h) (2^226+124) := by
  refine casesAt (P:=head x a h) (R:=tailOut x a t) (d:=2^226+100)
    r (by lookupSize) (of_decide_eq_true rfl) ?_ ?_
  · let P := head x a h
    have k : Pf (P :: Γ) P 0 := get List.mem_cons_self
    exact pad (k.left (fit (by lookupSize))) (by decide)
  · let P := tailOut x a t
    let R := andF (next a.succ 0) (raw t.succ 0 x.succ)
    have k : Pf (P :: Γ) P 0 := get List.mem_cons_self
    have u : Pf (R :: (P :: Γ).map (rename Fin.succ)) R 0 := get List.mem_cons_self
    have b := Force.comp (Force.addContext Γ P) (Strong.bind _ R)
    have w := noNext (b:=0) (C.map b) (mapTag b v) (carry b z)
      (u.left (fit (by lookupSize)))
    have no := k.exE (q:=.bot) w (room (by lookupSize)) (of_decide_eq_true rfl)
    exact (extra ((HF.Formula.eq x h).imp .bot) no).impI.classical.enlarge
      (of_decide_eq_true rfl) (by decide)

private theorem onlyHead (A : Base Γ) (G : Ground Γ U) (paid : Order.closed n adjoinF ∈ Γ)
    (l : Pf Γ (.mem h U) 0) (o : Pf Γ (ordered h t s) 0) (v : Pf Γ (tagged 0 a i) 0)
    (z : Pf Γ (empty i) 0) : Pf Γ (originalOnly U s a h) (2^227) := by
  let P := raw s.succ a.succ 0
  let Q := HF.Formula.mem 0 U.succ
  have b := Force.comp (Strong.bind Γ Q) (Force.addContext _ P)
  have o' := carry b o
  rw [Order.renameOrdered] at o'
  have r := inspect (x:=0) (a:=a.succ) (envMap G.env b)
    (pad o' (by decide)) (get List.mem_cons_self)
  let R := response 0 a.succ h.succ t.succ
  have d := Force.comp b (Force.addContext _ R)
  have u := extractHead (x:=0) (h:=h.succ) (t:=t.succ)
    ((context A G).map d) (mapTag d v) (carry d z) (get List.mem_cons_self)
  have e := u.inlineProof r
  have hs := headRead A paid o v z
  have hq : Fits Γ (originalOnly U s a h) (2^226+124+60000+2+2+4+24+24) :=
    (done l).and ((done hs).and (Fits.all (Fits.imp (Fits.imp (done e)))))
  exact pad (hq (by rw [originalOnlyDepth];decide)) (by decide)

theorem top (A : Base Γ) (G : Ground Γ U) (paid : Order.closed n adjoinF ∈ Γ)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (live : Pf Γ (.mem s U) 8192) (head : Pf Γ (.mem h U) 0)
    (stack : Pf Γ (ordered h t s) 0) (na : Pf Γ (number a) 512)
    (tag : Pf Γ (tagged 0 a i) 0) (zero : Pf Γ (empty i) 0) :
    Pf Γ (tripleF T a s h) (2^231+2^230) := by
  let R := originalOnly U s a h
  have e := Force.addContext Γ R
  have b := Rejection.Term.fromUnique (x:=h) (A.map e) (G.map e)
    (extra R terms) (extra R live) (extra R na) (extra R tag) (by decide)
    (get List.mem_cons_self)
  exact pad (b.inlineProof (onlyHead A G paid head stack tag zero)) (by decide)
end Q5Bounds.Frontend.SetProof.Row.Unary.Lookup
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupTop

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflRows
section



/-! # Common use of the term and formula rows at depth zero -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open MatrixEval.RejectPath (Pattern)
open Strong (Pf pad fit get carry extra ap)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open Recognize (site)
open Children (up bindSlots)
open DecoderArithmetic (Build done)
open MP (Move sat satDepth)
open MP.Tag (mapPair mapLit openCode cancel)
open MP.Tag.Shell (injective)
open private MP.parts from Hub.CodeRowMPContext
open private Line.rename_number Line.rename_comp Line.rename_and Line.rename_ex Line.rename_or
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {X Y Z W a t r x y i j k u v U T D σ : Fin n}
  {f : Fin 17 → Fin n} {g : Fin n → Fin m} {p q : HF.Formula n}

open Source.Forcing.Arithmetic.Test (tagged)
open Propositional (law)
open Term (tripleMap)
open GraphKit (depth_ex)
open private Line.rename_num Line.rename_pair
  from Hub.ClassCost
variable {A B C L M s z b τ : Fin n} {insert form : Bool}

open MatrixEval.RejectPath
variable {ps : List (HF.Formula 5)}

theorem tested (rule : Head) (rows : CertifiedRows ps)
    (e : Force.extend f seeded Γ) (paid : Paid Γ ps) (test : Tester Inst.bad Γ f)
    (q : Query Γ f 0 x x x) (p : Query Γ f 1 x a b)
    (nx : Pf Γ (number x) 512) (na : Pf Γ (number a) 512) (nb : Pf Γ (number b) 512)
    (val : Pf Γ (tripleF (f (site 4)) x (f 9) v) 0)
    (head : Pf Γ (.mem v (f (site 2))) 0) (stack : Pf Γ (ordered v (f 9) s) 24)
    (live : Pf Γ (.mem s (f (site 2))) 24)
    (nz : Pf Γ (number z) 0) (zero : Pf Γ (empty z) 0) :
    Pf Γ (law (sat (f (site 2)) (f (site 3)) a s)
      (sat (f (site 2)) (f (site 3)) b (f 9))) (rowCost+8458) := by
  have u := rows e paid test q q nx nx nx nz zero
  have r := rows e paid test q p nx na nb nz zero
  have eq := rootAlignment rule Vac.explicitTail
    (lookupBase.map e) (decoderGround.map e) paid.adjoin (Refl.terms e)
    (pad live (by decide)) (carry e liveAssignment) head stack zero val u
  exact rowUse (insert:=true) (form:=true) r eq

theorem fromRows (rows : CertifiedRows ps) : Substitute ps := by
  have rule : Head := by
    intro m Θ U T v t s a z A G paid terms live head stack na tag zero
    exact Unary.Lookup.top A G paid terms live head stack na tag zero
  intro n Γ f e paid test x a b v s q p nx na nb val head stack live
  let U := f (site 2)
  let D := f (site 3)
  let Q := law (sat U D a s) (sat U D b (f 9))
  have sz : depth Q ≤ 194 := by simp only [Q,law,depth_and,depth,satDepth];decide
  let N := number (0 : Fin (n+1))
  let E := empty (0 : Fin (n+1))
  let P := andF N E
  let Δ := P :: Γ.map (rename Fin.succ)
  have i := Force.comp (Strong.bind Γ P)
    (Force.comp (Force.addContext Δ N) (Force.addContext (N :: Δ) E))
  have tr := carry i val
  rw [tripleMap] at tr
  have ord := carry i stack
  rw [Order.renameOrdered] at ord
  have w := tested rule rows (Force.comp e i) (paid.map i) (test.map i)
    (q.map i) (p.map i) (MP.numMap i nx) (MP.numMap i na) (MP.numMap i nb)
    tr (carry i head) ord (carry i live) (z:=0) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  have z : Pf Δ P 0 := get List.mem_cons_self
  have c : price P ≤ Strong.K := of_decide_eq_true rfl
  have t : Pf Δ (rename Fin.succ Q) (rowCost+8600) := by
    simp only [Q,law,Line.rename_and,rename,MP.satMap]
    exact pad ((w.inlineProof (extra N (z.right c))).inlineProof (z.left c)) (by decide)
  have exz := (DecoderArithmetic.Values.zero (lookupBase.map e).facts.data).enlarge
    (show AddSeed.K ≤ Strong.K by decide) le_rfl
  have result := exz.exE (q:=Q) t (of_decide_eq_true rfl) (Strong.room (sz.trans (by decide)))
  exact ⟨pad (result.left (fit (sz.trans (by decide)))) (by decide),
    pad (result.right (fit (sz.trans (by decide)))) (by decide)⟩

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflRows

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagScheme
section


/-! # A single finite test for ZF schema bodies and sentences

The first tag selects a transfer row or a validity row. Inside a
transfer row, the key encodes the parameter count, the binder depth
and whether the right argument list contains an extra variable. The
universal alignment test mentions only the latter two. The parameter
bound is needed by the arithmetic scanner, not by the test itself. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row Row.Rejection
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K fit pad carry get extra ap)
open SetArithmetic (rename)
open Row.MP (sat satMap satDepth)
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Source.Forcing.Decoder (four four_map)
open MP.Witness.Reach (Base)
open Probe.Logic.Special.Alignment (bound boundMap boundSize same sameMap sameSize
  payload payloadMap payloadSize tagSmall index indexMap indexSize Address)
open private Line.rename_and Line.rename_ex Line.rename_number Line.rename_pair
  Line.rename_num Line.rename_comp from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {P Q : HF.Formula n}
    {U D T s t i j h x y a b z r w p q u v l M : Fin n} {k form : Bool}

def shift (k : Bool) (i j : Fin n) : HF.Formula n :=
  if k then successor i j else .eq i j

def pairOf (T s t i j : Fin n) : HF.Formula n :=
  .all (.all (.imp (number 1) (.imp (number 0)
    (.imp (tagged 0 1 i.succ.succ) (.imp (tagged 0 0 j.succ.succ)
      (same T.succ.succ s.succ.succ t.succ.succ 1 0))))))

def far (k : Bool) (T s t z : Fin n) : HF.Formula n :=
  .all (.all (.imp (number 1) (.imp ((HF.Formula.mem 1 z.succ.succ).imp .bot)
    (.imp (shift k 1 0) (pairOf T.succ.succ s.succ.succ t.succ.succ 1 0)))))

def halves (k : Bool) (T s t i j h : Fin n) :=
  andF (bound T s t (if k then j else i)) (far k T s t h)

def window (k : Bool) (T s t z : Fin n) : HF.Formula n :=
  .all (.all (.all (.imp (successor z.succ.succ.succ 2) (.imp (successor 2 1)
    (.imp (successor 1 0)
      (halves k T.succ.succ.succ s.succ.succ.succ t.succ.succ.succ 2 1 0))))))

def agrees (k : Bool) (U T s t z : Fin n) :=
  andF (.mem s U) (andF (.mem t U) (window k T s t z))

def body (k : Bool) (U T D z a b : Fin n) : HF.Formula n :=
  .all (.all (.imp (agrees k U.succ.succ T.succ.succ 1 0 z.succ.succ)
    (payload true U.succ.succ T.succ.succ D.succ.succ 1 0 a.succ.succ b.succ.succ)))

def branch (k : Bool) (U T D z a b : Fin n) : HF.Formula n :=
  .all (.all (.imp (MP.Tag.binary (if k then 1 else 0) z.succ.succ 1 0)
    (body k U.succ.succ T.succ.succ D.succ.succ 0 a.succ.succ b.succ.succ)))

def valid (U D a : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 U.succ) (sat U.succ D.succ a.succ 0))

def row (form : Bool) (U T D z a b : Fin n) :=
  if form then valid U D a
  else andF (branch false U T D z a b) (branch true U T D z a b)

def onIndex (form : Bool) (i U T D : Fin n) : HF.Formula n :=
  .all (.all (.all (.imp (Probe.Logic.Special.Alignment.index (if form then 1 else 0) i.succ.succ.succ 2 1 0)
    (row form U.succ.succ.succ T.succ.succ.succ D.succ.succ.succ 2 1 0))))

def member (i U T D : Fin n) := andF (onIndex false i U T D) (onIndex true i U T D)

def code : HF.Formula 5 := member 0 1 2 3

theorem pairOfSize (T s t i j : Fin n) : depth (pairOf T s t i j) ≤ 156 := by
  have x := tagSmall 0 (by decide) 1 i.succ.succ
  have y := tagSmall 0 (by decide) 0 j.succ.succ
  simp only [pairOf,depth,sameSize,DecoderLookup.numberDepth]
  omega

theorem farSize (k : Bool) (T s t z : Fin n) : depth (far k T s t z) ≤ 161 := by
  have x := pairOfSize T.succ.succ s.succ.succ t.succ.succ 1 0
  have h : depth (shift k (1 : Fin (n+2)) 0) ≤ 7 := by cases k <;> exact of_decide_eq_true rfl
  simp only [far,depth,DecoderLookup.numberDepth]
  omega

theorem halvesSize (k : Bool) (T s t i j h : Fin n) : depth (halves k T s t i j h) ≤ 164 := by
  have := boundSize T s t (if k then j else i)
  have := farSize k T s t h
  rw [halves,depth_and]
  omega

theorem windowSize (k : Bool) (T s t z : Fin n) : depth (window k T s t z) ≤ 170 := by
  have := halvesSize k T.succ.succ.succ s.succ.succ.succ t.succ.succ.succ 2 1 0
  have ss {m} (i j : Fin m) : depth (successor i j) = 7 := rfl
  simp only [window,depth,ss]
  omega

theorem agreesSize (k : Bool) (U T s t z : Fin n) : depth (agrees k U T s t z) ≤ 176 := by
  have := windowSize k T s t z
  simp only [agrees,depth_and,depth]
  omega

theorem bodySize (k : Bool) (U T D z a b : Fin n) : depth (body k U T D z a b) ≤ 197 := by
  have := agreesSize k U.succ.succ T.succ.succ 1 0 z.succ.succ
  have := payloadSize true U.succ.succ T.succ.succ D.succ.succ 1 0 a.succ.succ b.succ.succ
  simp only [body,depth]
  omega

theorem binarySize (k : Bool) (z x y : Fin n) :
    depth (MP.Tag.binary (if k then 1 else 0) z x y) ≤ 160 := by
  have := tagSmall (if k then 1 else 0) (by split <;> decide) z.succ 0
  rw [MP.Tag.binary,depth_ex,depth_and,MP.Tag.size]
  omega

theorem branchSize (k : Bool) (U T D z a b : Fin n) : depth (branch k U T D z a b) ≤ 200 := by
  have := bodySize k U.succ.succ T.succ.succ D.succ.succ 0 a.succ.succ b.succ.succ
  have := binarySize k z.succ.succ 1 0
  simp only [branch,depth]
  omega

theorem validSize (U D a : Fin n) : depth (valid U D a) = 191 := by
  simp only [valid,depth,satDepth]
  rfl

theorem rowSize (form : Bool) (U T D z a b : Fin n) : depth (row form U T D z a b) ≤ 203 := by
  have := branchSize true U T D z a b
  have := branchSize false U T D z a b
  cases form <;> simp only [row,↓reduceIte,Bool.false_eq_true,validSize,depth_and] <;> omega

theorem onIndexSize (form : Bool) (i U T D : Fin n) : depth (onIndex form i U T D) ≤ 207 := by
  have := indexSize (j:=if form then 1 else 0) (by split <;> decide) i.succ.succ.succ 2 1 0
  have := rowSize form U.succ.succ.succ T.succ.succ.succ D.succ.succ.succ 2 1 0
  simp only [onIndex,depth]
  omega

theorem memberSize (i U T D : Fin n) : depth (member i U T D) ≤ 210 := by
  have := onIndexSize true i U T D
  have := onIndexSize false i U T D
  rw [member,depth_and]
  omega

theorem codeSize : depth code ≤ 210 := memberSize ..

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagScheme

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteComparisonPacked
section


/-! # Coding an arbitrary semantic predicate on a finite address segment

Each address below the declared length names one factor. First separate
the addresses satisfying the predicate. Then take the internally coded
product of precisely the selected factors. Each lookup uses the same
modulus and product chosen by that construction.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Row.MP.Witness.Reach (Base)
open Row.MP.Witness.Reach.Pure (Mod Div)
open Row.Rejection.Probe.Logic
open Row.Rejection.Probe.Logic.Finite (Stage Bit)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename)
open Strong (Pf pad get ap carry fit room)
open HistoryAgreement.Graph (Ground)
open private Line.rename_comp from Hub.ClassCost
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {q : HF.Formula n}
    {P : HF.Formula 5} {σ : Fin 4 → Fin n} {U B M l H i s u v : Fin n}

structure Packed (Γ : List (HF.Formula n)) (P : HF.Formula 5) (σ : Fin 4 → Fin n)
    (l M v : Fin n) : Prop where
  small : depth P ≤ 1000
  coded : ∃ H, Pf Γ (Strong.law P l H σ) 0 ∧ AddSeed.Pf Γ (Stage l M H l v) 0

theorem Packed.map (c : Packed Γ P σ l M v) (e : Force.extend f Γ Δ) :
    Packed Δ P (f ∘ σ) (f l) (f M) (f v) := by
  obtain ⟨H,t,b⟩ := c.coded
  have p := carry e t
  have q := Values.carry e b
  rw [Strong.renameLaw] at p
  rw [Stage.map] at q
  exact ⟨c.small,f H,p,q⟩

private theorem select (small : depth P ≤ 1000)
    (law : Pf Γ (Strong.law P l H σ) 0) (i : Fin n) :
    Pf Γ ((HF.Formula.mem i H).imp (Strong.part P l σ i)) 26 ∧
    Pf Γ ((Strong.part P l σ i).imp (.mem i H)) 26 := by
  have b := Strong.rowSize small l.succ H.succ (Fin.succ ∘ σ) 0
  have t := (law.allE i).enlarge (max_le le_rfl (fit (by
    change depth (.all (Strong.row P l.succ H.succ (Fin.succ ∘ σ) 0)) ≤ 4000
    rw [depth]; omega))) le_rfl
  rw [Strong.renameRow] at t
  have r := fit ((Strong.rowSize small l H σ i).trans (by decide))
  have a : Pf Γ (Strong.row P l H σ i) 2 := t
  exact ⟨a.left r,a.right r⟩

theorem Packed.read (c : Packed Γ P σ l M v)
    (m : Mod Γ M i s u B) (il : AddSeed.Pf Γ (.mem i l) 0)
    (src : Pf Γ (Div B v) d) : Pf Γ (Strong.test P σ i) (max d 1024+100) := by
  obtain ⟨H,t,g⟩ := c.coded
  have b : Pf Γ (Bit B H i l v) 1000 :=
    (Finite.Stage.hit g m il).enlarge (by decide) le_rfl
  have p := ap (b.left (fit ((Bit.size ..).trans (by decide)))) src
  have a := ap (select c.small t i).1 (p.right (of_decide_eq_true rfl))
  exact pad (a.right (fit ((Strong.partSize c.small l σ i).trans (by decide)))) (by omega)

theorem Packed.write (c : Packed Γ P σ l M v)
    (m : Mod Γ M i s u B) (il : AddSeed.Pf Γ (.mem i l) 0)
    (src : Pf Γ (Strong.test P σ i) d) : Pf Γ (Div B v) (max d 1024+100) := by
  obtain ⟨H,t,g⟩ := c.coded
  have y : Pf Γ (.mem i l) 0 := il.enlarge (by decide) le_rfl
  have u := ap (select c.small t i).2
    (y.andI src (fit ((Strong.partSize c.small l σ i).trans (by decide))))
  have b : Pf Γ (Bit B H i l v) 1000 :=
    (Finite.Stage.hit g m il).enlarge (by decide) le_rfl
  exact pad (ap (b.right (fit ((Bit.size ..).trans (by decide))))
    (y.andI u (of_decide_eq_true rfl))) (by omega)

theorem withPacked (A : Base Γ) (G : Ground Γ U)
    (pay₁ : Order.closed n (RawSeparate.sepF Finite.multipleTest) ∈ Γ)
    (pay₂ : Order.closed n (RawSeparate.sepF Finite.productTest) ∈ Γ)
    (pay₃ : Order.closed n (RawSeparate.sepF P) ∈ Γ)
    (small : depth P ≤ 1000) (nl : AddSeed.Pf Γ (number l) 512)
    (σ : Fin 4 → Fin n) (sq : depth q ≤ 2^245)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ M v, AddSeed.Pf Δ (number M) 0 → AddSeed.Pf Δ (number v) 0 →
        Packed Δ P (f ∘ σ) (f l) M v → Pf Δ (rename f q) d) :
    Pf Γ q (max d (2^232+2^230)+10100) := by
  let H := Strong.law P l.succ 0 (Fin.succ ∘ σ)
  let Θ := H :: Γ.map (rename Fin.succ)
  let j := Strong.bind Γ H
  have y := Strong.separate pay₃ small l σ
  have result : Pf Θ (rename Fin.succ q) (max d (2^232+2^230)+10000) := by
    refine Finite.build (d:=d) (A.map j) (G.map j) (Values.closedMap j pay₁)
      (Values.closedMap j pay₂) (Values.num j nl) 0 (by rw [depth_rename];exact sq) ?_
    intro m Δ g e M v nm nv s
    have t := carry e (get (Γ:=Θ) (p:=H) (d:=0) List.mem_cons_self)
    unfold H at t
    rw [Strong.renameLaw] at t
    rw [Line.rename_comp]
    exact body (Force.comp j e) M v nm nv ⟨small,g 0,t,s⟩
  exact pad (y.exE (p:=H) (q:=q) result
    (room ((Strong.subsetSize small l σ).trans (by decide)))
    (by unfold price Strong.K;omega)) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteComparisonPacked

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeAddress
section




/-! # Stability and physical addressing of the schema table -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row Row.Rejection
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K fit pad carry get extra ap)
open SetArithmetic (rename)
open Row.MP (sat satMap satDepth)
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Source.Forcing.Decoder (four four_map)
open MP.Witness.Reach (Base)
open Probe.Logic.Special.Alignment (bound boundMap boundSize same sameMap sameSize
  payload payloadMap payloadSize tagSmall index indexMap indexSize Address)
open private Line.rename_and Line.rename_ex Line.rename_number Line.rename_pair
  Line.rename_num Line.rename_comp from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {P Q : HF.Formula n}
    {U D T s t i j h x y a b z r w p q u v l M : Fin n} {k form : Bool}

theorem shiftMap (f : Fin n → Fin m) :
    rename f (shift k i j) = shift k (f i) (f j) := by
  cases k <;> rfl

theorem pairOfMap (f : Fin n → Fin m) :
    rename f (pairOf T s t i j) = pairOf (f T) (f s) (f t) (f i) (f j) := by
  simp only [pairOf,rename,Line.rename_number,tagged,Line.rename_ex,Line.rename_and,
    Line.rename_num,Line.rename_pair,sameMap]
  rfl

theorem farMap (f : Fin n → Fin m) :
    rename f (far k T s t z) = far k (f T) (f s) (f t) (f z) := by
  simp only [far,rename,Line.rename_number,shiftMap,pairOfMap]
  rfl

theorem halvesMap (f : Fin n → Fin m) :
    rename f (halves k T s t i j h) = halves k (f T) (f s) (f t) (f i) (f j) (f h) := by
  cases k <;> simp only [halves,Line.rename_and,boundMap,farMap,↓reduceIte,Bool.false_eq_true]

theorem windowMap (f : Fin n → Fin m) :
    rename f (window k T s t z) = window k (f T) (f s) (f t) (f z) := by
  simp only [window,rename,halvesMap]
  rfl

theorem agreesMap (f : Fin n → Fin m) :
    rename f (agrees k U T s t z) = agrees k (f U) (f T) (f s) (f t) (f z) := by
  simp only [agrees,Line.rename_and,rename,windowMap]

theorem bodyMap (f : Fin n → Fin m) :
    rename f (body k U T D z a b) = body k (f U) (f T) (f D) (f z) (f a) (f b) := by
  simp only [body,rename,agreesMap,payloadMap]
  rfl

theorem binaryMap (f : Fin n → Fin m) (j : Nat) :
    rename f (MP.Tag.binary j z a b) = MP.Tag.binary j (f z) (f a) (f b) := by
  simp only [MP.Tag.binary,tagged,Line.rename_ex,Line.rename_and,Line.rename_num,Line.rename_pair]
  rfl

theorem branchMap (f : Fin n → Fin m) :
    rename f (branch k U T D z a b) = branch k (f U) (f T) (f D) (f z) (f a) (f b) := by
  simp only [branch,rename,binaryMap,bodyMap]
  rfl

theorem validMap (f : Fin n → Fin m) :
    rename f (valid U D a) = valid (f U) (f D) (f a) := by
  simp only [valid,rename,satMap]
  rfl

theorem rowMap (f : Fin n → Fin m) :
    rename f (row form U T D z a b) = row form (f U) (f T) (f D) (f z) (f a) (f b) := by
  cases form <;> simp only [row,↓reduceIte,Bool.false_eq_true,validMap,Line.rename_and,branchMap]

theorem onIndexMap (f : Fin n → Fin m) :
    rename f (onIndex form i U T D) = onIndex form (f i) (f U) (f T) (f D) := by
  simp only [onIndex,rename,indexMap,rowMap]
  rfl

theorem memberMap (f : Fin n → Fin m) :
    rename f (member i U T D) = member (f i) (f U) (f T) (f D) := by
  simp only [member,Line.rename_and,onIndexMap]

theorem testCode (i U T D : Fin n) :
    Strong.test code (four U T D U) i = member i U T D := by
  rw [Strong.test,code,memberMap]
  rfl

open Probe.Logic.Special.Alignment (withAddress)
open MP.Tag (mapPair mapLit cancel)
variable {z' a' b' : Fin n}

theorem readAt (q : Address Γ (if form then 1 else 0) i z a b h r w)
    (src : Pf Γ (member i U T D) d) :
    Pf Γ (row form U T D z a b) (d+200) := by
  have v : Pf Γ (onIndex form i U T D) (d+24) := by
    have s := fit ((memberSize i U T D).trans (by decide))
    cases form
    · exact src.left s
    · exact src.right s
  have sz := onIndexSize form i U T D
  have u := (v.allE z).enlarge (max_le le_rfl (fit (sz.trans (by decide)))) le_rfl
  rw [rename] at u
  simp only [onIndex,depth] at sz
  have v' := (u.allE a).enlarge (max_le le_rfl (fit (by
    simp only [depth,depth_rename]
    omega))) le_rfl
  rw [Line.rename_comp,rename] at v'
  have e := (v'.allE b).enlarge (max_le le_rfl (fit (by
    simp only [depth,depth_rename]
    omega))) le_rfl
  rw [Line.rename_comp,rename,indexMap,rowMap] at e
  exact pad (ap e (q.read (by split <;> decide))) (by omega)

private def six (U T D z a b : Fin n) : Fin 6 → Fin n :=
  Fin.cases U (Fin.cases T (Fin.cases D (SetArithmetic.three z a b)))

theorem changeRow (C : MP.Context Γ U) (p : Pf Γ (row form U T D z a b) d)
    (ez : Pf Γ (.eq z z') (2^225)) (ea : Pf Γ (.eq a a') (2^225))
    (eb : Pf Γ (.eq b b') (2^225)) :
    Pf Γ (row form U T D z' a' b') (max d (2^225)+3000) := by
  have e (z : Fin n) : Pf Γ (.eq z z) (2^225+5) :=
    pad (Order.AtRank.refl (by decide) C.env z) (by decide)
  have w : Order.AtRank.Agree Strong.K Γ (six U T D z a b) (six U T D z' a' b') (2^225+5) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_
      (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)))))
    · exact ⟨e _,e _⟩
    · exact ⟨e _,e _⟩
    · exact ⟨e _,e _⟩
    · exact ⟨pad ez (by decide),Order.AtRank.symm (by decide) C.env ez⟩
    · exact ⟨pad ea (by decide),Order.AtRank.symm (by decide) C.env ea⟩
    · exact ⟨pad eb (by decide),Order.AtRank.symm (by decide) C.env eb⟩
  have sz := rowSize form (0 : Fin 6) 1 2 3 4 5
  have l := Order.AtRank.congr C.env (row form 0 1 2 3 4 5)
    (by unfold Strong.K;omega) _ _ w (by decide)
  rw [rowMap,rowMap] at l
  exact pad (ap l p) (by omega)

private theorem atIntro (body : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → ∀ z a b, Pf Δ (Probe.Logic.Special.Alignment.index (if form then 1 else 0) (g i) z a b) 0 →
    Pf Δ (row form (g U) (g T) (g D) z a b) d) :
    Pf Γ (onIndex form i U T D) (d+14) := by
  let P := Probe.Logic.Special.Alignment.index (if form then 1 else 0) i.succ.succ.succ 2 1 0
  let H := Γ.map (rename Fin.succ)
  let Θ := H.map (rename Fin.succ)
  have j : Force.extend Fin.succ Γ H := fun _ h => List.mem_map_of_mem h
  have k : Force.extend Fin.succ H Θ := fun _ h => List.mem_map_of_mem h
  have e := Force.comp j (Force.comp k (Strong.bind Θ P))
  have u := body e 2 1 0 (get List.mem_cons_self)
  have sz := onIndexSize form i U T D
  apply u.impI.allI.allI.allI.enlarge _ le_rfl
  simp only [price,max_le_iff]
  simp only [onIndex,depth] at sz
  simp only [depth,P,Function.comp_apply] at sz ⊢
  unfold Strong.K
  omega

private theorem atCase (q : Address Γ (if form then 1 else 0) i z a b h r w)
    (C : MP.Context Γ U) (src : Pf Γ (row form U T D z a b) d) (k : Bool) :
    Pf Γ (onIndex k i U T D) (max d (2^225)+3214) := by
  refine atIntro (d:=max d (2^225)+3200) ?_
  intro m Δ g e z' a' b' t
  apply withAddress t (by split <;> decide) ((rowSize ..).trans (by decide))
  intro l Θ f j' h' r' w' t'
  rw [rowMap]
  have E := Force.comp e j'
  have Q := q.map E
  have C' := C.map E
  by_cases same : k = form
  · subst k
    have w := carry E src
    rw [rowMap] at w
    obtain ⟨ez,ea,eb⟩ := Q.equal t' C'
    exact changeRow C' w ez ea eb
  · have ne : (if k then 1 else 0) ≠ (if form then 1 else 0 : Nat) := by
      cases k <;> cases form <;> first | exact (same rfl).elim | decide
    have L := Gate.Label.ofPair C' (pad Q.label (by decide)) (pad Q.outer (by decide))
      (by split <;> decide)
    have o := L.deny (Force.sameContext Θ) ne (by split <;> decide) t'.label t'.outer
    let R := row k (f (g U)) (f (g T)) (f (g D)) (f z') (f a') (f b')
    have sz : depth R ≤ 203 := rowSize ..
    apply (extra (R.imp .bot) o).impI.classical.enlarge _ (by omega)
    simp only [Strong.K,price,depth]
    omega

theorem writeAt (q : Address Γ (if form then 1 else 0) i z a b h r w)
    (C : MP.Context Γ U) (src : Pf Γ (row form U T D z a b) d) :
    Pf Γ (member i U T D) (max d (2^225)+3300) := by
  have sm := fit ((memberSize i U T D).trans (by decide))
  exact pad ((atCase q C src false).andI (atCase q C src true) sm) (by omega)

open MP.Witness.Reach.Pure (Mod Div)
variable {B : Fin n}

def Table (Γ : List (HF.Formula n)) (U T D l M v : Fin n) :=
  Comparison.Packed Γ code (four U T D U) l M v

theorem Table.map (src : Table Γ U T D l M v) (e : Force.extend f Γ Δ) :
    Table Δ (f U) (f T) (f D) (f l) (f M) (f v) := by
  have p := Comparison.Packed.map src e
  rw [four_map] at p
  exact p

theorem Table.read (c : Table Γ U T D l M v)
    (q : Address Γ (if form then 1 else 0) i z a b h r w)
    (m : Mod Γ M i s u B) (il : AddSeed.Pf Γ (.mem i l) 0)
    (src : Pf Γ (Div B v) d) : Pf Γ (row form U T D z a b) (max d 1024+300) := by
  have t := Comparison.Packed.read c m il src
  rw [testCode] at t
  exact readAt q t

theorem Table.write (c : Table Γ U T D l M v)
    (q : Address Γ (if form then 1 else 0) i z a b h r w)
    (C : MP.Context Γ U) (m : Mod Γ M i s u B) (il : AddSeed.Pf Γ (.mem i l) 0)
    (src : Pf Γ (row form U T D z a b) d) :
    Pf Γ (Div B v) (max d (2^225)+3500) := by
  have j := writeAt q C src
  rw [← testCode] at j
  exact pad (Comparison.Packed.write c m il j) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeAddress

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeBody
section


/-! # Reading a statement or a body transfer from a semantic row -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row Row.Rejection
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K fit pad carry get extra ap)
open SetArithmetic (rename)
open Row.MP (sat satMap satDepth)
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Source.Forcing.Decoder (four four_map)
open MP.Witness.Reach (Base)
open Probe.Logic.Special.Alignment (bound boundMap boundSize same sameMap sameSize
  payload payloadMap payloadSize tagSmall index indexMap indexSize Address)
open private Line.rename_and Line.rename_ex Line.rename_number Line.rename_pair
  Line.rename_num Line.rename_comp from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {P Q : HF.Formula n}
    {U D T s t i j h x y a b z r w p q u v l M : Fin n} {k form : Bool}

theorem bodyUse (h : Pf Γ (body k U T D z a b) d)
    (w : Pf Γ (agrees k U T s t z) e) :
    Pf Γ (payload true U T D s t a b) (max d e+10) := by
  have sz := bodySize k U T D z a b
  have u := (h.allE s).enlarge (max_le le_rfl (fit (sz.trans (by decide)))) le_rfl
  rw [rename] at u
  rw [body,depth] at sz
  have v := (u.allE t).enlarge (max_le le_rfl (fit (by
    rw [depth,depth_rename]
    rw [depth] at sz
    omega))) le_rfl
  rw [Line.rename_comp,rename,agreesMap,payloadMap] at v
  exact pad (ap v w) (by omega)

private theorem twoSlots {P Q : HF.Formula (n+2)}
    (h : Pf (P :: (Γ.map (rename Fin.succ)).map (rename Fin.succ)) Q d)
    (sm : depth (.all (.all (.imp P Q))) ≤ 200) :
    Pf Γ (.all (.all (.imp P Q))) (d+10) := by
  apply h.impI.allI.allI.enlarge _ le_rfl
  simp only [price,depth,Strong.K] at sm ⊢
  omega

theorem bodyIntro (action : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → ∀ s t,
    Pf Δ (agrees k (g U) (g T) s t (g z)) 0 →
    Pf Δ (payload true (g U) (g T) (g D) s t (g a) (g b)) d) :
    Pf Γ (body k U T D z a b) (d+10) := by
  let P := agrees k U.succ.succ T.succ.succ 1 0 z.succ.succ
  let H := Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ H := fun _ h => List.mem_map_of_mem h
  have j := Force.comp i (Strong.bind H P)
  have a₁ := action j 1 0 (get List.mem_cons_self)
  exact twoSlots a₁ ((bodySize k U T D z a b).trans (by decide))

theorem validUse (h : Pf Γ (valid U D a) d) (live : Pf Γ (.mem s U) e) :
    Pf Γ (sat U D a s) (max d e + 4) := by
  have v := (h.allE s).enlarge (max_le le_rfl (fit ((validSize ..).le.trans (by decide)))) le_rfl
  rw [rename,rename,satMap] at v
  exact pad (ap v live) (by omega)

theorem validIntro (action : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → ∀ s, Pf Δ (.mem s (g U)) 0 → Pf Δ (sat (g U) (g D) (g a) s) d) :
    Pf Γ (valid U D a) (d+8) := by
  let P := HF.Formula.mem 0 U.succ
  have p := action (Strong.bind Γ P) 0 (get List.mem_cons_self)
  apply p.impI.allI.enlarge _ (by omega)
  simp only [price,P,max_le_iff,depth,satDepth,Strong.K]
  decide

theorem unpack (u : Pf Γ (agrees k U T s t z) 0) :
    Pf Γ (.mem s U) 24 ∧ Pf Γ (.mem t U) 48 ∧ Pf Γ (window k T s t z) 48 := by
  have sz := windowSize k T s t z
  have v := u.right (fit ((agreesSize ..).trans (by decide)))
  have sm := fit (show depth (andF (.mem t U) (window k T s t z)) ≤ 4000 by
    rw [depth_and,depth];omega)
  exact ⟨u.left (fit ((agreesSize ..).trans (by decide))), v.left sm,v.right sm⟩

theorem branchUse (u : Pf Γ (row false U T D z a b) d)
    (tag : Pf Γ (MP.Tag.binary (if k then 1 else 0) z i j) e) :
    Pf Γ (body k U T D j a b) (max d e + 40) := by
  have w : Pf Γ (branch k U T D z a b) (d+24) := by
    have sz := fit ((rowSize false U T D z a b).trans (by decide))
    cases k
    · exact u.left sz
    · exact u.right sz
  have sz := branchSize k U T D z a b
  have p := (w.allE i).enlarge (max_le le_rfl (fit (sz.trans (by decide)))) le_rfl
  rw [rename] at p
  have q := (p.allE j).enlarge (max_le le_rfl (fit (by
    simp only [depth,depth_rename]
    simp only [branch,depth] at sz
    omega))) le_rfl
  rw [Line.rename_comp,rename,binaryMap,bodyMap] at q
  exact pad (ap q tag) (by omega)

theorem branchIntro (action : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → ∀ i j, Pf Δ (MP.Tag.binary (if k then 1 else 0) (g z) i j) 0 →
      Pf Δ (body k (g U) (g T) (g D) j (g a) (g b)) d) :
    Pf Γ (branch k U T D z a b) (d+10) := by
  let P := MP.Tag.binary (if k then 1 else 0) z.succ.succ 1 0
  let H := Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ H := fun _ h => List.mem_map_of_mem h
  have j := Force.comp i (Strong.bind H P)
  have r := action j 1 0 (get List.mem_cons_self)
  exact twoSlots r (branchSize k U T D z a b)

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeBody

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialApp
section





/-! # The child of a coded unary term is present and unique -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Term
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (tagged numeralF pairF)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K pad get ap extra carry fit room bind)
open GuardRewrite (Bi)
open GuardRewrite.Lookup (raw original originalOnly originalDepth originalOnlyDepth tripleDepth rawDepth)
open DecoderLookup (iffF iffDepth child childDepth)
open HistoryAgreement.Graph (Ground originalView originalViewDepth)
open MP.Witness.Reach (Base)
open private Line.rename_and Line.rename_or Line.rename_comp Line.rename_number Line.rename_ex
  Line.rename_num Line.rename_pair from Hub.ClassCost
variable {n m d e i j : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {p q : HF.Formula n}
    {U L T x y z a b r s σ τ u v : Fin n}

open private Source.Forcing.Arithmetic.Test.Terms.nextF
  from Hub.ClassCost
open private smallerTagged from Hub.CodeRowGateRejectKey
open private MP.Tag.changeOutput from Hub.CodeDecoderMonotoneRows
open MP.Tag (mapPair mapTag openTag cancel)
open MP.Tag.Shell (injective)
open Trail (Fits done)

private theorem lessTag (A : Base Γ) (nr : Pf Γ (number r) 512)
    (tag : Pf Γ (tagged 2 a r) 0) : Pf Γ (.mem r a) (2^225) := by
  refine pad (openTag (p:=.mem r a) (e:=2^224+600) (by decide) tag (of_decide_eq_true rfl) ?_)
    (by decide)
  intro m Δ f h i num pair
  let N := number (f r)
  let P := pairF i (f r) (f a)
  let Q := numeralF i 2
  let e := Force.comp (Force.addContext Δ N) (Force.comp (Force.addContext (N::Δ) P)
    (Force.addContext (P::N::Δ) Q))
  have k := smallerTagged (t:=i) (y:=f r) (a:=f a) (j:=1) (by decide) ((A.map h).map e)
    (AddSeed.get (.tail _ (.tail _ List.mem_cons_self))) (AddSeed.get List.mem_cons_self)
    (AddSeed.get (.tail _ List.mem_cons_self))
  have p := k.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
  exact pad (((p.inlineProof (extra P (extra N num))).inlineProof
    (extra N pair)).inlineProof (MP.numMap h nr)) (by decide)

private theorem lessChild (A : Base Γ) (na : Pf Γ (number a) 512) (nr : Pf Γ (number r) 512)
    (tag : Pf Γ (tagged 2 a r) 0) (zero : Pf Γ (empty z) 0) (eq : Pf Γ (pairF b z r) 0) :
    Pf Γ (.mem b a) (2^226) := by
  let N := number a
  let M := number r
  let P := HF.Formula.mem r a
  let e := Force.comp (Force.addContext Γ N) (Force.comp (Force.addContext (N::Γ) M)
    (Force.addContext (M::N::Γ) P))
  have B := (A.map e).facts
  have nz := DecoderArithmetic.Commutative.emptyNumber B.data.basis.env (carry e zero).arithmetic
  have q := (DecoderArithmetic.Commutative.pair B (AddSeed.pad nz (by decide))
    (mapPair e eq).arithmetic).1
  have l := MP.Strict.weakStrict (z:=a) B (AddSeed.get (.tail _ List.mem_cons_self))
    (AddSeed.get (.tail _ (.tail _ List.mem_cons_self))) q (AddSeed.get (d:=0) List.mem_cons_self)
  have p := l.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
  exact pad (((p.inlineProof (extra M (extra N (lessTag A nr tag)))).inlineProof
    (extra N nr)).inlineProof na) (by decide)

private def appRows (a b : Fin n) :=
  ex (ex (andF (empty 1) (andF (pairF b.succ.succ 1 0) (tagged 2 a.succ.succ 0))))

private theorem childSyntax (a b : Fin n) :
    rename (two a b) child = andF (.mem b a) (andF (number b) (appRows a b)) := by
  simp only [DecoderLookup.child,Source.Forcing.Arithmetic.Test.Terms.nextF,Line.rename_and,Line.rename_ex,
    Line.rename_number,Line.rename_pair,tagged,Line.rename_num,rename]
  rfl

theorem appChild (A : Base Γ)
    (na : Pf Γ (number a) 512) (nb : Pf Γ (number b) 512) (nr : Pf Γ (number r) 512)
    (tag : Pf Γ (tagged 2 a r) 0) (zero : Pf Γ (empty z) 0) (eq : Pf Γ (pairF b z r) 0) :
    Pf Γ (hasChild a) (2^227) := by
  have s : depth (hasChild a) ≤ 200 := by rw [hasChild,depth_ex,depth_rename,childDepth]; decide
  have vars : Fits Γ (appRows a b) 72 := by
    apply Fits.some z
    rw [Line.rename_ex]
    apply Fits.some r
    rw [Line.rename_comp,Line.rename_and,Line.rename_and,Line.rename_pair]
    simp only [tagged,Line.rename_ex,Line.rename_and,Line.rename_num,Line.rename_pair]
    exact (done zero).and ((done eq).and (done tag))
  have out := (done (lessChild A na nr tag zero eq)).and ((done nb).and vars)
  have h : Fits Γ (hasChild a) (2^226+36) := by
    unfold hasChild
    apply Fits.some b
    rw [Line.rename_comp,SetArithmetic.two_map,childSyntax]
    exact out
  exact pad (h (s.trans (by decide))) (by decide)

private theorem cancelApp (C : MP.Context Γ U)
    (left : Pf Γ (tagged 2 a s) 48) (right : Pf Γ (tagged 2 a r) 0)
    (l : Pf Γ (pairF u v s) 48) (h : Pf Γ (pairF b z r) 0) :
    Pf Γ (.eq u b) (2^225) := by
  refine pad (openTag (p:=.eq u b) (e:=2^224+3000) (by decide) left (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f e _ _ p
  refine pad (openTag (p:=.eq (f u) (f b)) (e:=2^224+2100) (by decide) (mapTag e right)
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m' Δ' g i _ _ q
  have B := C.map (Force.comp e i)
  have a := (cancel injective B (mapPair i p) q).2
  let R := pairF (g (f u)) (g (f v)) (g (f s))
  have p' := MP.Tag.changeOutput (x:=g (f u)) (y:=g (f v)) (B.map (Force.addContext Δ' R)) (extra R a) (get List.mem_cons_self)
  have ll := mapPair (Force.comp e i) l
  have moved := p'.inlineProof ll
  have hh := mapPair (Force.comp e i) h
  exact pad (cancel injective B moved hh).1 (by decide)

theorem childUnique (C : MP.Context Γ U)
    (tag : Pf Γ (tagged 2 a r) 0) (eq : Pf Γ (pairF b z r) 0)
    (h : Pf Γ (rename (two a u) child) 24) : Pf Γ (.eq u b) (2^226) := by
  let P := andF (empty (1 : Fin (n+2))) (andF (pairF u.succ.succ 1 0) (tagged 2 a.succ.succ 0))
  rw [childSyntax] at h
  change Pf Γ (andF (.mem u a) (andF (number u) (ex (ex P)))) 24 at h
  have dP : depth P ≤ 900 := by
    have := MP.Tag.tagSize (k:=2) (by decide) a.succ.succ 0
    simp only [P,depth_and,MP.Tag.size,show depth (empty (1 : Fin (n+2))) = 2 by rfl]
    omega
  have t := h.right (fit (by
    simp only [depth_and,depth,DecoderLookup.numberDepth,depth_ex]; omega))
  have w := t.right (fit (by
    simp only [depth_and,DecoderLookup.numberDepth,depth_ex]; omega))
  let Ω := ex P :: Γ.map (rename Fin.succ)
  let Θ := P :: Ω.map (rename Fin.succ)
  have e := Force.comp (bind Γ (ex P)) (bind Ω P)
  have y : Pf Θ P 0 := get List.mem_cons_self
  have f := y.right (fit (dP.trans (by decide)))
  have k := Strong.fit (p:=andF (pairF u.succ.succ 1 0) (tagged 2 a.succ.succ 0))
    (by unfold P at dP; rw [depth_and] at dP; omega)
  have q₁ := mapTag e tag
  have q₂ := mapPair e eq
  have got := cancelApp (C.map e) (f.right k) q₁ (f.left k) q₂
  have v : Pf Ω (ex P) 0 := get List.mem_cons_self
  have q := v.exE (p:=P) (q:=.eq u.succ b.succ) got
    (room (by rw [depth_ex];omega)) (of_decide_eq_true rfl)
  exact pad (w.exE (p:=ex P) (q:=.eq u b) q
    (room (by rw [depth_ex,depth_ex];omega)) (of_decide_eq_true rfl)) (by decide)

open private MP.parts from Hub.CodeRowMPContext

private def recursionAt (U σ a x : Fin n) : HF.Formula (n+1) :=
  andF (rename (two a.succ 0) child) (original.satF U.succ σ.succ 0 x.succ)

private theorem sizeAt (U σ a x : Fin n) : depth (recursionAt U σ a x) ≤ 500 := by
  simp only [recursionAt,depth_and,depth_rename,childDepth,originalDepth]
  decide

private theorem descend (val : Pf Γ (originalView U σ a x) (2^229+25))
    (yes : Pf Γ (hasChild a) (2^227)) :
    Pf Γ (ex (recursionAt U σ a x)) (2^230) := by
  let Q := ex (recursionAt U σ a x)
  let N := Q.imp .bot
  have v := (extra N val).right (fit ((originalViewDepth ..).trans (by decide)))
  have t := ap v (get (d:=0) List.mem_cons_self)
  have b := t.left (fit (by
    change depth (andF ((hasChild a).imp .bot) (choice U σ a x)) ≤ _
    have := choiceShort U σ a x
    simp only [depth_and,depth,hasChild,depth_ex,depth_rename,childDepth]
    omega))
  have bad := ap b (extra N yes)
  apply bad.impI.classical.enlarge
  · have s := sizeAt U σ a x
    simp only [N,Q,price,depth,depth_ex,Strong.K]
    omega
  · decide

private theorem toChild (C : MP.Context Γ U)
    (h : Pf Γ (rename (two U T) Line.termsF) 8192) (live : Pf Γ (.mem σ U) 8192)
    (tag : Pf Γ (tagged 2 a r) 0) (eq : Pf Γ (pairF b z r) 0)
    (t : Pf Γ (ex (recursionAt U σ a x)) (2^230)) :
    Pf Γ (tripleF T b σ x) (2^231) := by
  let P := recursionAt U σ a x
  let Δ := P :: Γ.map (rename Fin.succ)
  let e := bind Γ P
  have p : Pf Δ P 0 := get List.mem_cons_self
  have k := fit ((sizeAt U σ a x).trans (by decide))
  have i := p.left k
  have v := p.right k
  have C' := C.map e
  have h' := carry e h
  rw [Line.rename_comp,SetArithmetic.two_map] at h'
  have ta := MP.Tag.mapTag e tag
  have pa := MP.Tag.mapPair e eq
  have y := childUnique C' ta pa i
  have num : Pf Δ (number 0) 512 := by
    have v := i
    rw [childSyntax] at v
    obtain ⟨_,s,_,w⟩ := MP.parts v (by rw [← childSyntax,depth_rename,childDepth]; decide)
    exact pad (MP.parts s w).1 (by decide)
  have read := extracted h' (carry e live) num x.succ
  have got := ap (read.right (fit (by simp only [depth_and,depth,tripleDepth,originalDepth]; decide))) v
  let R := tripleF T.succ 0 σ.succ x.succ
  have B := C'.map (Force.addContext Δ R)
  have refl : Pf (R::Δ) (.eq x.succ x.succ) (2^226+200) :=
    pad (Order.AtRank.refl (by decide) B.env _) (by decide)
  have out := Probe.Logic.Equal.moveRow (i:=0) (T:=T.succ) (σ:=σ.succ) B.env
    (pad (extra R y) (by decide)) refl (get List.mem_cons_self)
  exact pad (t.exE (p:=P) (q:=tripleF T b σ x) (out.inlineProof got)
    (room (by rw [depth_ex]; have := sizeAt U σ a x; unfold P; omega))
    (room (by rw [tripleDepth];decide))) (by decide)

theorem childTriple (A : Base Γ) (G : Ground Γ U)
    (h : Pf Γ (rename (two U T) Line.termsF) 8192) (live : Pf Γ (.mem σ U) 8192)
    (na : Pf Γ (number a) 512) (nb : Pf Γ (number b) 512) (nr : Pf Γ (number r) 512)
    (tag : Pf Γ (tagged 2 a r) 0) (zero : Pf Γ (empty z) 0) (eq : Pf Γ (pairF b z r) 0)
    (row : Pf Γ (tripleF T a σ x) 0) : Pf Γ (tripleF T b σ x) (2^232) := by
  have w : LookupRules := ⟨fun g a h => readLookup g a h,
    fun g a b u v h => writeLookup g a b u v h⟩
  refine pad (withLookup (d:=2^231) w G (by rw [tripleDepth];decide) ?_) (by decide)
  intro m Δ f e L tb
  have h' := carry e h
  rw [Line.rename_comp,SetArithmetic.two_map] at h'
  have live' := carry e live
  have y := equation (A.map e) (G.map e) tb h' live' (MP.numMap e na) (f x)
  have row' := carry e row
  rw [tripleMap] at row'
  have v := ap (y.left (fit (by
    simp only [depth_and,depth,tripleDepth]; have := originalViewDepth (f U) (f σ) (f a) (f x); omega)))
    row'
  have k := carry e (appChild A na nb nr tag zero eq)
  rw [nextMap] at k
  rw [tripleMap]
  exact toChild (Gate.baseContext (A.map e) (G.map e)) h' live'
    (MP.Tag.mapTag e tag) (MP.Tag.mapPair e eq) (descend v k)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Term
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialApp

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflStep
section



/-! # Closure of the term comparison rows under the substitution rules -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open MatrixEval.RejectPath (Pattern)
open Strong (Pf pad fit get carry extra ap)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open Recognize (site)
open Children (up bindSlots)
open DecoderArithmetic (Build done)
open MP (Move sat satDepth)
open MP.Tag (mapPair mapLit openCode cancel)
open MP.Tag.Shell (injective)
open private MP.parts from Hub.CodeRowMPContext
open private Line.rename_number Line.rename_comp Line.rename_and Line.rename_ex Line.rename_or
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {X Y Z W a t r x y i j k u v U T D σ : Fin n}
  {f : Fin 17 → Fin n} {g : Fin n → Fin m} {p q : HF.Formula n}

open Source.Forcing.Arithmetic.Test (tagged)
open Propositional (law)
open Term (tripleMap)
open GraphKit (depth_ex)
open private Line.rename_num Line.rename_pair
  from Hub.ClassCost
variable {A B C L M s z b τ : Fin n} {insert form : Bool}

open MP.Witness.Reach (Base)
open HistoryAgreement.Graph (Ground)

theorem unpack (h : Pf Γ (aligned insert U T x z s t) 0) :
    Pf Γ (.mem s U) 24 ∧ Pf Γ (.mem t U) 48 ∧ Pf Γ (free T s t) 72 ∧
    Pf Γ (bound T s t z) 96 ∧ Pf Γ (hole insert T s t z x) 96 := by
  have a := freeSize T s t
  have b := boundSize T s t z
  have c := holeSize insert T s t z x
  have u := h.right (fit ((alignedSize ..).trans (by decide)))
  have v := u.right (fit (by simp only [depth_and,depth];omega))
  have w := v.right (fit (by simp only [depth_and];omega))
  exact ⟨h.left (fit ((alignedSize ..).trans (by decide))),
    u.left (fit (by simp only [depth_and,depth];omega)),
    v.left (fit (by simp only [depth_and];omega)),
    w.left (fit (by simp only [depth_and];omega)),w.right (fit (by simp only [depth_and];omega))⟩

private theorem tagMap (g : Fin n → Fin m) (j : Nat) :
    rename g (tagged j a i) = tagged j (g a) (g i) := by
  rw [tagged,Line.rename_ex,Line.rename_and,Line.rename_num,Line.rename_pair]
  rfl

theorem atVar {j : Nat} (hj : j ≤ 1)
    (h : Pf Γ (variableAt j T s t i) d) (na : Pf Γ (number a) 0)
    (tag : Pf Γ (tagged j a i) 0) : Pf Γ (same T s t a a) (d+4) := by
  have w := (h.allE a).enlarge (max_le le_rfl (fit ((varSize j hj T s t i).trans (by decide)))) le_rfl
  rw [rename,Line.rename_number,rename,tagMap,sameMap] at w
  exact pad (ap (ap w na) tag) (by omega)

theorem atBound (h : Pf Γ (bound T s t z) d) (lt : Pf Γ (.mem i z) 0)
    (na : Pf Γ (number a) 0) (tag : Pf Γ (tagged 0 a i) 0) :
    Pf Γ (same T s t a a) (d+7) := by
  have w := (h.allE i).enlarge (max_le le_rfl (fit ((boundSize T s t z).trans (by decide)))) le_rfl
  rw [rename,rename,variableMap] at w
  exact pad (atVar (by decide) (ap w lt) na tag) (by omega)

theorem atFree (h : Pf Γ (free T s t) d) (ni : Pf Γ (number i) 0)
    (na : Pf Γ (number a) 0) (tag : Pf Γ (tagged 1 a i) 0) :
    Pf Γ (same T s t a a) (d+7) := by
  have w := (h.allE i).enlarge (max_le le_rfl (fit ((freeSize T s t).trans (by decide)))) le_rfl
  rw [rename,Line.rename_number,variableMap] at w
  exact pad (atVar (by decide) (ap w ni) na tag) (by omega)

theorem atHole (h : Pf Γ (hole true T s t z x) d)
    (na : Pf Γ (number a) 0) (tag : Pf Γ (tagged 0 a z) 0) :
    Pf Γ (same T s t a x) (d+4) := by
  have sz := holeSize true T s t z x
  have w := (h.allE a).enlarge (max_le le_rfl (fit (sz.trans (by decide)))) le_rfl
  rw [rename,Line.rename_number,rename,tagMap,sameMap] at w
  exact pad (ap (ap w na) tag) (by omega)

theorem stepBound (lt : Pf Γ (.mem i z) 0)
    (na : Pf Γ (number a) 0) (tag : Pf Γ (tagged 0 a i) 0) :
    Pf Γ (row insert false U T D x z a a) 113 := by
  refine rowIntro (d:=103) ?_
  intro m Δ g e s t h
  exact atBound (unpack h).2.2.2.1 (carry e lt) (MP.numMap e na) (MP.Tag.mapTag e tag)

theorem stepFree (ni : Pf Γ (number i) 0)
    (na : Pf Γ (number a) 0) (tag : Pf Γ (tagged 1 a i) 0) :
    Pf Γ (row insert false U T D x z a a) 89 := by
  refine rowIntro (d:=79) ?_
  intro m Δ g e s t h
  exact atFree (unpack h).2.2.1 (MP.numMap e ni) (MP.numMap e na) (MP.Tag.mapTag e tag)

theorem stepInsert (na : Pf Γ (number a) 0) (tag : Pf Γ (tagged 0 a z) 0) :
    Pf Γ (row true false U T D x z a x) 110 := by
  refine rowIntro (d:=100) ?_
  intro m Δ g e s t h
  exact atHole (unpack h).2.2.2.2 (MP.numMap e na) (MP.Tag.mapTag e tag)

/-- The source has only one unary function. Its interpretation is the
identity, so each returned output is an output of the child. -/
def Application (Γ : List (HF.Formula n)) (a b : Fin n) : Prop :=
  ∃ r o, Pf Γ (number a) 512 ∧ Pf Γ (number b) 512 ∧ Pf Γ (number r) 512 ∧
    Pf Γ (tagged 2 a r) 0 ∧ Pf Γ (empty o) 0 ∧ Pf Γ (pairF b o r) 0

theorem Application.map (h : Application Γ a b) (e : Force.extend g Γ Δ) :
    Application Δ (g a) (g b) := by
  obtain ⟨r,o,na,nb,nr,tag,zero,eq⟩ := h
  exact ⟨g r,g o,MP.numMap e na,MP.numMap e nb,MP.numMap e nr,MP.Tag.mapTag e tag,
    carry e zero,MP.Tag.mapPair e eq⟩

theorem Application.out (h : Application Γ a b) (A : Base Γ) (G : Ground Γ U)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (l : Pf Γ (.mem s U) 8192) (lu : Pf Γ (tripleF T a s u) 0) :
    Pf Γ (tripleF T b s u) (2^232) := by
  obtain ⟨r,o,na,nb,nr,tag,zero,eq⟩ := h
  exact Term.childTriple A G terms l na nb nr tag zero eq lu

theorem stepApplication (A : Base Γ) (G : Ground Γ U)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (left : Application Γ a i) (right : Application Γ b j)
    (child : Pf Γ (row insert false U T D x z i j) d) :
    Pf Γ (row insert false U T D x z a b) (max d (2^232) + 50) := by
  refine rowIntro (d:=max d (2^232)+40) ?_
  intro m Δ g e s t h
  have c := carry e child
  rw [rowMap] at c
  have w : Pf Δ (same (g T) s t (g i) (g j)) (max d 0+10) := rowUse c h
  refine pad (sameIntro (d:=max d (2^232)+20) ?_) (by omega)
  intro m' Θ g' e' u v pu pv
  obtain ⟨ls,lt,_⟩ := unpack h
  have ee := Force.comp e e'
  have ht := carry ee terms
  rw [Line.rename_comp,SetArithmetic.two_map] at ht
  have tr := carry e' w
  rw [sameMap] at tr
  have lu := (left.map ee).out (A.map ee) (G.map ee) ht (pad (carry e' ls) (by decide)) pu
  have rv := (right.map ee).out (A.map ee) (G.map ee) ht (pad (carry e' lt) (by decide)) pv
  exact pad (sameUse tr lu rv) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflStep

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupBoundTag
section




/-! # The tag of a bound variable determines its predecessor index -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Lookup
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf get pad carry fit room ap extra)
open HistoryAgreement.Graph (Ground)
open GuardRewrite.Lookup (raw rawDepth)
open Rejection.Trail (Fits done)
open private Line.rename_and Line.rename_or Line.rename_ex Line.rename_comp
  from Hub.ClassCost
open Search.Reflection.Operation.Forward.Joint (adjoinF insertAt)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {U g x a b s h t p v l : Fin n} {P Q R : HF.Formula n}
open DecoderLookup (entryDepth orderedDepth)
open Rejection.Trail.Native (casesAt)
open Source.Forcing.Arithmetic.Test (tagged pairF numeralF)
open MP.Tag (openTag mapTag)
open Rejection.Gate (Label)
open MP.Witness.Reach (Base)
open private Line.rename_pair Line.rename_num from Hub.ClassCost
open private Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.Terms.nextVar
  Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.Terms.initial
  from Hub.ClassCost
variable {i j : Fin n}

variable {k y : Fin n}
open MP.Witness.Reach.Pure (pairFunctional zeroUnique)

private theorem bindPair (A : Base Γ) (r : Pf Γ (numeralF x 0) 24)
    (s : Pf Γ (numeralF y 0) 24) (p : Pf Γ (pairF x i a) 24)
    (q : Pf Γ (pairF y j b) 24) (e : Pf Γ (.eq i j) d) :
    Pf Γ (.eq a b) (d+500000) := by
  let P := numeralF x 0
  let Q := numeralF y 0
  let R := pairF x i a
  let S := pairF y j b
  let Z := HF.Formula.eq i j
  have z := Force.comp (Force.addContext Γ P) (Force.addContext (P::Γ) Q)
  have w := Force.comp (Force.addContext (Q::P::Γ) R) (Force.addContext (R::Q::P::Γ) S)
  have B := A.map (Force.comp z (Force.comp w (Force.addContext (S::R::Q::P::Γ) Z)))
  have u := zeroUnique (x:=x) (y:=y) B
    (AddSeed.get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
    (AddSeed.get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
  have h := pairFunctional (z:=a) (w:=b) (y:=i) (j:=j) B u (AddSeed.get List.mem_cons_self)
    (AddSeed.get (.tail _ (.tail _ List.mem_cons_self))) (AddSeed.get (.tail _ List.mem_cons_self))
  have t := (h.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof
    (extra S (extra R (extra Q (extra P e))))
  have t' := (t.inlineProof (extra R (extra Q (extra P q)))).inlineProof
    (extra Q (extra P p))
  exact pad ((t'.inlineProof (extra P s)).inlineProof r) (by omega)

theorem boundCodeSame (A : Base Γ) (p : Pf Γ (tagged 0 a i) 0)
    (q : Pf Γ (tagged 0 b j) 24) (e : Pf Γ (.eq i j) d) : Pf Γ (.eq a b) (d+501000) := by
  refine pad (openTag (p:=.eq a b) (e:=d+500100) (by decide) p
    (of_decide_eq_true rfl) ?_) (by omega)
  intro m Δ f h x u l
  rw [rename]
  refine pad (openTag (p:=.eq (f a) (f b)) (e:=d+500000) (by decide) (mapTag h q)
    (of_decide_eq_true rfl) ?_) (by omega)
  intro m' Δ' g k y v r
  exact bindPair (A.map (Force.comp h k)) (MP.Tag.mapLit k u) v
    (MP.Tag.mapPair k l) r (carry (Force.comp h k) e)

private theorem earlier (A : Base Γ) (C : MP.Context Γ U)
    (s : Pf Γ (successor i j) 0) (u : Pf Γ (tagged 0 a j) 0)
    (t : Pf Γ (successor l k) 24) (v : Pf Γ (tagged 0 a k) 24) :
    Pf Γ (.eq i l) (2^225+2000) := by
  have c := Order.AtRank.refl (k:=Strong.K) (by decide) A.eq
  have eq := cancelTag C (by decide) u v (pad (c a) (by decide))
  have m : Order.AtRank.Agree Strong.K Γ (two i j) (two i k) (2^225+5) := by
    refine Fin.cases ?_ (Fin.cases ?_ fun j => j.elim0)
    · exact ⟨pad (c i) (by decide),pad (c i) (by decide)⟩
    · exact ⟨pad eq (by decide),Order.AtRank.symm (by decide) A.eq eq⟩
  have r := Order.AtRank.congr A.eq (successor 0 1) (of_decide_eq_true rfl) _ _ m (by decide)
  have w : Pf Γ (successor i k) (2^225+280) := pad (ap r s) (of_decide_eq_true rfl)
  let P := successor i k
  have z := Rejection.Flag.samePred (x:=i) (A.map (Force.addContext Γ P))
    (get List.mem_cons_self) (extra P (pad t (by decide)))
  exact pad (z.inlineProof w) (by decide)

theorem earlierIndex (A : Base Γ) (C : MP.Context Γ U)
    (s : Pf Γ (successor i j) 0) (v : Pf Γ (tagged 0 a j) 0)
    (w : Pf Γ (successorTag a l) 24) : Pf Γ (.eq i l) (2^225+2048) := by
  let R := andF (successor l.succ 0) (tagged 0 a.succ 0)
  have t : Pf (R :: Γ.map (rename Fin.succ)) R 0 := get List.mem_cons_self
  have r : depth R ≤ 1000 := by
    have p := MP.Tag.tagSize (k:=0) (by decide) a.succ 0
    unfold R
    rw [depth_and,show depth (successor l.succ 0) = 7 from rfl]
    omega
  have b := Strong.bind Γ R
  exact w.exE (q:=.eq i l) (earlier (i:=i.succ) (j:=j.succ) (l:=l.succ) (k:=0)
    (A.map b) (C.map b) (carry b s) (mapTag b v)
    (t.left (fit (r.trans (by decide)))) (t.right (fit (r.trans (by decide)))))
    (room (by change depth (ex R) ≤ _; rw [depth_ex]; omega)) (of_decide_eq_true rfl)

end Q5Bounds.Frontend.SetProof.Row.Unary.Lookup
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupBoundTag

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupBoundRead
section


/-! # The next bound variable is the slot at the predecessor -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Lookup
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf get pad carry fit room ap extra)
open HistoryAgreement.Graph (Ground)
open GuardRewrite.Lookup (raw rawDepth)
open Rejection.Trail (Fits done)
open private Line.rename_and Line.rename_or Line.rename_ex Line.rename_comp
  from Hub.ClassCost
open Search.Reflection.Operation.Forward.Joint (adjoinF insertAt)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {U g x a b s h t p v l : Fin n} {P Q R : HF.Formula n}
open DecoderLookup (entryDepth orderedDepth)
open Rejection.Trail.Native (casesAt)
open Source.Forcing.Arithmetic.Test (tagged pairF numeralF)
open MP.Tag (openTag mapTag)
open Rejection.Gate (Label)
open MP.Witness.Reach (Base)
open private Line.rename_pair Line.rename_num from Hub.ClassCost
open private Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.Terms.nextVar
  Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.Terms.initial
  from Hub.ClassCost
variable {i j : Fin n}

open private Line.rename_number from Hub.ClassCost
open private eitherSize from Hub.CodeRowUnaryLookupBase


theorem nextBound (nu : Pf Γ (number i) 0) (s : Pf Γ (successor i j) 0)
    (u : Pf Γ (tagged 0 a j) 0) (v : Pf Γ (tagged 0 b i) 0) : Pf Γ (next a b) 98 := by
  have f : Fits Γ (successorTag a i) 36 := by
    unfold successorTag
    apply Fits.some j
    rw [Line.rename_and,tagMap]
    exact (done s).and (done u)
  have small : depth (next a b) ≤ 500 := by lookupSize
  rw [nextEq] at small ⊢
  apply Fits.some i _ (small.trans (by decide))
  rw [Line.rename_and,Line.rename_number,eitherMap]
  exact (done nu).and (Fits.right _ ((done v).and f))

theorem noFirstSucc (C : MP.Context Γ U) (s : Pf Γ (successor i j) 0)
    (u : Pf Γ (tagged 0 a j) 0) (w : Pf Γ (first a) 24) :
    Pf Γ .bot (2^225+124) := by
  rw [firstEq] at w
  let R := andF (empty 0) (tagged 0 a.succ 0)
  have r : depth R ≤ 1000 := by
    have p := MP.Tag.tagSize (k:=0) (by decide) a.succ 0
    unfold R
    rw [depth_and,show depth (empty (0 : Fin (n+1))) = 2 from rfl]
    omega
  have t : Pf (R :: Γ.map (rename Fin.succ)) R 0 := get List.mem_cons_self
  let P := tagged 0 a.succ 0
  let Q := empty (0 : Fin (n+1))
  have k := Force.comp (Strong.bind Γ R) (Force.comp (Force.addContext _ P)
    (Force.addContext _ Q))
  have d := notSucc (j:=i.succ) (x:=j.succ) (i:=0) (C.map k)
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
    (pad (carry k s) (by decide)) (pad (mapTag k u) (by decide))
  have c := fit (r.trans (by decide))
  have b := (d.inlineProof (extra P (t.left c))).inlineProof (t.right c)
  exact pad (w.exE (q:=.bot) b
    (room (by change depth (ex R) ≤ _; rw [depth_ex]; omega)) (of_decide_eq_true rfl)) (by decide)

private theorem movePred (A : Base Γ) (C : MP.Context Γ U) (s : Pf Γ (successor i j) 0)
    (u : Pf Γ (tagged 0 a j) 0) (v : Pf Γ (tagged 0 b i) 0)
    (w : Pf Γ (eitherMove a x l) 0) :
    Pf Γ (.eq b x) (2^225+510024) := by
  have h := eitherSize a x l
  unfold eitherMove at h w
  have sz := Rejection.Trail.Native.orSize (h.trans (by decide))
  refine casesAt (d:=2^225+510000) w (h.trans (by decide)) (of_decide_eq_true rfl) ?_ ?_
  · let P := freeMove a x l
    have t : Pf (P :: Γ) P 0 := get List.mem_cons_self
    have no := Rejection.Term.tagConflict (C.map (Force.addContext Γ P)) (extra P u)
      (t.left (fit (sz.1.trans (by decide)))) (by decide) (by decide) (by decide)
    exact (extra ((HF.Formula.eq b x).imp .bot) no).impI.classical.enlarge
      (of_decide_eq_true rfl) (by decide)
  · let P := boundMove a x l
    have t : Pf (P :: Γ) P 0 := get List.mem_cons_self
    have k := Force.addContext Γ P
    have e := earlierIndex (l:=l) (A.map k) (C.map k) (extra P s) (extra P u)
      (t.right (fit (sz.2.trans (by decide))))
    exact pad (boundCodeSame (A.map k) (extra P v)
      (t.left (fit (sz.2.trans (by decide)))) e) (by decide)

theorem nextEqBound (A : Base Γ) (C : MP.Context Γ U) (s : Pf Γ (successor i j) 0)
    (u : Pf Γ (tagged 0 a j) 0) (v : Pf Γ (tagged 0 b i) 0)
    (w : Pf Γ (next a x) 24) : Pf Γ (.eq b x) (2^226) := by
  have h : depth (next a x) ≤ 500 := by lookupSize
  rw [nextEq] at h w
  let P := andF (number 0) (eitherMove a.succ x.succ 0)
  have t : Pf (P :: Γ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have c : price P ≤ Strong.K := fit (by unfold P; rw [depth_ex] at h;omega)
  have k := Force.comp (Strong.bind Γ P) (Force.addContext _ (eitherMove a.succ x.succ 0))
  have p := movePred (i:=i.succ) (j:=j.succ) (x:=x.succ) (l:=0)
    (A.map k) (C.map k) (carry k s) (mapTag k u) (mapTag k v)
    (get List.mem_cons_self)
  exact pad (w.exE (q:=.eq b x) (p.inlineProof (t.right c))
    (room (h.trans (by decide))) (of_decide_eq_true rfl)) (by decide)
end Q5Bounds.Frontend.SetProof.Row.Unary.Lookup
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupBoundRead

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupBound
section



/-! # Bound lookup after pushing a head

Dropping a head and replacing a successor index by its predecessor
preserves both successful lookups and failure of uniqueness.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Lookup
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf get pad carry fit room ap extra)
open HistoryAgreement.Graph (Ground)
open GuardRewrite.Lookup (raw rawDepth)
open Rejection.Trail (Fits done)
open private Line.rename_and Line.rename_or Line.rename_ex Line.rename_comp
  from Hub.ClassCost
open Search.Reflection.Operation.Forward.Joint (adjoinF insertAt)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {U g x a b s h t p v l : Fin n} {P Q R : HF.Formula n}
open DecoderLookup (entryDepth orderedDepth)
open Rejection.Trail.Native (casesAt)
open Source.Forcing.Arithmetic.Test (tagged pairF numeralF)
open MP.Tag (openTag mapTag)
open Rejection.Gate (Label)
open MP.Witness.Reach (Base)
open private Line.rename_pair Line.rename_num from Hub.ClassCost
open private Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.Terms.nextVar
  Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.Terms.initial
  from Hub.ClassCost
variable {i j : Fin n}

open GuardRewrite (Bi)

private theorem dropHead (A : Base Γ) (C : MP.Context Γ U)
    (step : Pf Γ (successor i j) 0) (u : Pf Γ (tagged 0 a j) 0)
    (v : Pf Γ (tagged 0 b i) 0) (z : Pf Γ (tailOut x a t) 0) :
    Pf Γ (raw t b x) (2^226+5048) := by
  let B := andF (next a.succ 0) (raw t.succ 0 x.succ)
  have e := Strong.bind Γ B
  have y : Pf (B :: Γ.map (rename Fin.succ)) B 0 := get List.mem_cons_self
  have c : price B ≤ Strong.K := fit (by unfold B; lookupSize)
  have eq := nextEqBound (x:=0) (i:=i.succ) (j:=j.succ) (A.map e) (C.map e)
    (carry e step) (mapTag e u) (mapTag e v) (y.left c)
  refine z.exE (q:=raw t b x) (e:=2^226+5000) ?_
    (room (by lookupSize)) (room (by lookupSize))
  rw [rawMap]
  exact rewriteRaw (A.eq.map e) eq (y.right c)

private theorem lowerLookup (A : Base Γ) (C : MP.Context Γ U)
    (step : Pf Γ (successor i j) 0) (u : Pf Γ (tagged 0 a j) 0)
    (v : Pf Γ (tagged 0 b i) 0) (r : Pf Γ (response x a h t) 0) :
    Pf Γ (raw t b x) (2^226+6024) := by
  refine casesAt (P:=head x a h) (R:=tailOut x a t) (d:=2^226+6000)
    r (by lookupSize) (room (by lookupSize)) ?_ ?_
  · let D := head x a h
    have k : Pf (D :: Γ) D 0 := get List.mem_cons_self
    have no := noFirstSucc (C.map (Force.addContext Γ D)) (extra D step) (extra D u)
      (k.right (fit (by lookupSize)))
    exact (extra ((raw t b x).imp .bot) no).impI.classical.enlarge
      (by simp only [price,Strong.K,rawDepth,depth];decide) (by decide)
  · let P := tailOut x a t
    have e := Force.addContext Γ P
    exact pad (dropHead (x:=x) (t:=t) (A.map e) (C.map e)
      (extra P step) (extra P u) (extra P v) (get List.mem_cons_self)) (by decide)

private theorem pushBound (A : Base Γ) (paid : Order.closed n adjoinF ∈ Γ)
    (o : Pf Γ (ordered h t s) 24) (nu : Pf Γ (number i) 0)
    (step : Pf Γ (successor i j) 0) (u : Pf Γ (tagged 0 a j) 0)
    (v : Pf Γ (tagged 0 b i) 0) (k : Pf Γ (raw t b x) 0) :
    Pf Γ (raw s a x) 90136 := by
  have p : Pf Γ (tailOut x a t) 134 := by
    apply Fits.some b _ (by lookupSize)
    rw [Line.rename_and,nextMap,rawMap]
    exact (done (nextBound nu step u v)).and (done k)
  let P := response x a h t
  have q := assemble (x:=x) (a:=a) (A.map (Force.addContext Γ P)) (.tail _ paid)
    (extra P o) (get List.mem_cons_self)
  exact q.inlineProof (Fits.right _ (done p) (by lookupSize))

theorem boundTail (A : Base Γ) (G : Ground Γ U) (o : Pf Γ (ordered h t s) 24)
    (paid : Order.closed n adjoinF ∈ Γ) (ni : Pf Γ (number i) 0)
    (step : Pf Γ (successor i j) 0) (u : Pf Γ (tagged 0 a j) 0)
    (v : Pf Γ (tagged 0 b i) 0) : Rejection.Term.SameLookup Γ s t a b := by
  intro m Δ f e x
  have o' := carry e o
  rw [Order.renameOrdered] at o'
  have step' : Pf Δ (successor (f i) (f j)) 0 := carry e step
  let P := raw (f s) (f a) x
  let Q := raw (f t) (f b) x
  apply Bi.ofProofs
  · have c := Force.comp e (Force.addContext Δ P)
    have r := inspect (x:=x) (a:=f a) (envMap G.env c) (extra P o') (get List.mem_cons_self)
    have d := Force.comp c (Force.addContext _ (response x (f a) (f h) (f t)))
    have w := lowerLookup (x:=x) (h:=f h) (t:=f t) (A.map d) ((context A G).map d)
      (extra _ (extra P step')) (mapTag d u) (mapTag d v) (get List.mem_cons_self)
    exact (w.inlineProof r).impI.enlarge
      (max_le le_rfl (fit (by change depth (P.imp Q) ≤ _; unfold P Q; lookupSize))) (by decide)
  · have c := Force.comp e (Force.addContext Δ Q)
    have w := pushBound (x:=x) (A.map c) (DecoderArithmetic.Values.closedMap c paid)
      (extra Q o') (MP.numMap c ni) (extra Q step') (mapTag c u) (mapTag c v)
      (get List.mem_cons_self)
    exact w.impI.enlarge (max_le le_rfl (fit (by change depth (Q.imp P) ≤ _; unfold Q P; lookupSize)))
      (by decide)
end Q5Bounds.Frontend.SetProof.Row.Unary.Lookup
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupBound

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignPort
section



/-! # Reducing the agreement of two ports to a single open lookup -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K get pad extra carry fit room ap bind)
open HistoryAgreement.Graph (Ground)
open DecoderLookup (orderedDepth)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)}
    {f : Fin n → Fin m} {p q : HF.Formula n} {R : HF.Formula (n+2)} {formula : Bool}
    {U D a b c i j r s x y u v L T w z N t l h : Fin n}

open Propositional (law)
open MP (sat satMap satDepth)
open Rejection.Term (tripleMap)
open Source.Forcing.Arithmetic.Test (tagged numeralF pairF)
open MP.Witness.Reach (Base)
open DecoderLookup (entryDepth iffF iffDepth)
open Rejection.Trail (Fits done)
open private Line.rename_num Line.rename_pair Line.rename_number
  from Hub.ClassCost
variable {Δ : List (HF.Formula m)} {P : HF.Formula n}

theorem portIntro {k l : Nat} (hk : k ≤ 28) (hl : l ≤ 28)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ a b x, Pf Δ (tagged k a (f i)) 0 → Pf Δ (tagged l b (f j)) 0 →
      Pf Δ (tripleF (f T) a (f s) x) 0 → Pf Δ (tripleF (f T) b (f t) x) d) :
    Pf Γ (port k l T s t i j) (d+18) := by
  let P := tagged k 1 i.succ.succ
  let Q := tagged l 0 j.succ.succ
  let H := (Γ.map (rename Fin.succ)).map (rename Fin.succ)
  let X := tripleF T.succ.succ.succ 2 s.succ.succ.succ 0
  have e₁ : Force.extend Fin.succ Γ (Γ.map (rename Fin.succ)) := fun _ h => List.mem_map_of_mem h
  have e₂ : Force.extend Fin.succ (Γ.map (rename Fin.succ)) H := fun _ h => List.mem_map_of_mem h
  have e := Force.comp e₁ e₂
  have m := Force.comp (Force.addContext H P) (Force.addContext (P::H) Q)
  have g := bind (Q::P::H) X
  have a : Pf (Q::P::H) P 0 := get (.tail _ List.mem_cons_self)
  have b : Pf (Q::P::H) Q 0 := get List.mem_cons_self
  have z := body (Force.comp e (Force.comp m g)) 2 1 0 (MP.Tag.mapTag (c:=1) (x:=i.succ.succ) g a)
    (MP.Tag.mapTag (c:=0) (x:=j.succ.succ) g b) (get List.mem_cons_self)
  have r : Fits Γ (port k l T s t i j) (d+18) := by
    apply Fits.all
    apply Fits.all
    apply Fits.imp
    apply Fits.imp
    apply Fits.all
    apply Fits.imp
    exact done z
  exact r ((portDepth hk hl ..).trans (by decide))

theorem freeIntro
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ i j, Pf Δ (number j) 0 → Pf Δ (successor j i) 0 →
      Pf Δ (.mem i (f N)) 0 → Pf Δ (port 1 1 (f T) (f s) (f t) i j) d) :
    Pf Γ (oldFree T s t N) (d+14) := by
  let R := number (0 : Fin (n+1))
  let P := successor (1 : Fin (n+2)) 0
  let Q := HF.Formula.mem 0 N.succ.succ
  let H := R :: Γ.map (rename Fin.succ)
  have g := Force.comp (bind H P) (Force.addContext (P::H.map (rename Fin.succ)) Q)
  have x : Pf H R 0 := get List.mem_cons_self
  have v := body (Force.comp (bind Γ R) g) 0 1 (carry g x)
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have sm := matchSize N T N N s t
  simp only [matchAt,depth_and] at sm
  have small : depth (oldFree T s t N) ≤ 2^245 := by omega
  exact (Fits.all (Fits.imp (Fits.all (Fits.imp (Fits.imp (done v)))))) small

theorem headIntro
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ i, Pf Δ (empty i) 0 → Pf Δ (port 1 0 (f T) (f s) (f t) i (f z)) d) :
    Pf Γ (oldHead T s t z) (d+6) := by
  have v := body (bind Γ (empty 0)) 0 (get List.mem_cons_self)
  have sm := matchSize z T z z s t
  simp only [matchAt,depth_and] at sm
  have small : depth (oldHead T s t z) ≤ 2^245 := by omega
  exact (Fits.all (Fits.imp (done v))) small

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignPort
