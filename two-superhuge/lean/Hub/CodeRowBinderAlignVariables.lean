import Hub.CodeRowBinderAlignPush
import Hub.CodeRowShiftRead
import Hub.CodeRowLogicVacuous
import Hub.CodeRowUnaryLookupTag
import Hub.CodeRowUnarySubstDecode
import Hub.CodeRowDecoderWitness
import Hub.CodeRowLogicMissingIndex
import Hub.CodeRowTrailEnter
import Hub.CodeRowReportAssemble
import Hub.CodeRowReportRequest
import Hub.CodeRowLogicSpecialKind
import Hub.CodeRowTheory

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignVariables
section



/-! # Initial variable rows of the two binder scans

A strengthening reverses the two printed columns of the table. This
puts the extra slot on the same side of the semantic comparison for
both rules. In that case the arity in the parent is one less than
the bound governing the comparison.
-/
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

theorem boundRow {head : Bool} (lt : Pf Γ (.mem i z) 0) (ta : Pf Γ (tagged 0 a i) 0) :
    Pf Γ (scanned head false U T D N z a a) 250 := by
  have p (b : Bool) : Pf Γ (matching b false U T D N z a a) 250 := by
    refine matchingIntro (d:=240) ?_
    intro m Δ f e s t p
    have r := oldBoundUse (matchingParts p).2.2.2.1 (i:=f i) (carry e lt)
    have u := MP.Tag.mapTag e ta
    exact pad (portUse (by decide) (by decide) r u u) (by decide)
  cases head
  · exact p false
  · exact p true

theorem headRow (ei : Pf Γ (empty i) 0) (ta : Pf Γ (tagged 1 a i) 0)
    (tb : Pf Γ (tagged 0 b z) 0) :
    Pf Γ (scanned true false U T D N z a b) 250 := by
  refine matchingIntro (head:=true) (d:=240) ?_
  intro m Δ f e s t p
  have r := oldHeadUse (z:=f z) (matchingParts p).2.2.2.2 (i:=f i) (carry e ei)
  exact pad (portUse (by decide) (by decide) r (MP.Tag.mapTag e ta) (MP.Tag.mapTag e tb))
    (by decide)

theorem freeRow {head : Bool} (nj : Pf Γ (number j) 0)
    (step : Pf Γ (successor j i) 0) (lt : Pf Γ (.mem i N) 0)
    (ta : Pf Γ (tagged 1 a i) 0) (tb : Pf Γ (tagged 1 b j) 0) :
    Pf Γ (matching head false U T D N z a b) 250 := by
  refine matchingIntro (d:=240) ?_
  intro m Δ f e s t p
  have r := oldFreeUse (matchingParts p).2.2.1 (MP.numMap e nj)
    (i:=f i) (carry e step) (carry e lt)
  exact pad (portUse (by decide) (by decide) r (MP.Tag.mapTag e ta) (MP.Tag.mapTag e tb))
    (by decide)

theorem generalFree (nj : Pf Γ (number j) 0)
    (step : Pf Γ (successor j i) 0) (lt : Pf Γ (.mem i N) 0)
    (ta : Pf Γ (tagged 1 a i) 0) (tb : Pf Γ (tagged 1 b j) 0) :
    Pf Γ (scanned true false U T D N z a b) 250 :=
  freeRow (head:=true) nj step lt ta tb

theorem raiseIndex (A : Base Γ) (nl : Pf Γ (number L) 512)
    (p : Pf Γ (successor L N) 0) (step : Pf Γ (successor j i) 0)
    (lt : Pf Γ (.mem j L) 0) : Pf Γ (.mem i N) 4500 := by
  let Q := number L
  let R := successor j i
  let S := HF.Formula.mem j L
  let k := Force.comp (Force.addContext Γ Q)
    (Force.comp (Force.addContext (Q::Γ) R) (Force.addContext (R::Q::Γ) S))
  have C := A.map k
  have b := DecoderArithmetic.Unpair.successorBelow C.facts.data
    (MP.Witness.Reach.Grow.comparisons C) (x:=j) (a:=i) (y:=L)
    (AddSeed.get (.tail _ List.mem_cons_self))
    (AddSeed.get (.tail _ (.tail _ List.mem_cons_self))) (AddSeed.get List.mem_cons_self)
  have h := b.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
  have w := ((h.inlineProof (extra R (extra Q lt))).inlineProof (extra Q step)).inlineProof nl
  have a := (AddAdvance.successorTest (Γ:=successor L N :: Γ) (a:=L) (b:=N)
    (AddSeed.get List.mem_cons_self) i).2
  exact pad (ap ((a.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof p) w)
    (by decide)

theorem weakenFree (A : Base Γ) (nl : Pf Γ (number L) 512) (p : Pf Γ (successor L N) 0)
    (nj : Pf Γ (number j) 0) (step : Pf Γ (successor j i) 0) (lt : Pf Γ (.mem j L) 0)
    (ta : Pf Γ (tagged 1 a j) 0) (tb : Pf Γ (tagged 1 b i) 0) :
    Pf Γ (scanned false false U T D N z a b) 4750 := by
  let S := HF.Formula.mem i N
  have b := freeRow (U:=U) (D:=D) (T:=T) (N:=N) (z:=z) (head:=false)
    (extra S nj) (extra S step) (get List.mem_cons_self) (extra S tb) (extra S ta)
  exact b.inlineProof (raiseIndex A nl p step lt)

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignVariables

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTableVarIssue
section







/-! # Issuing an unchanged bound-variable comparison below the current binder -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open MP.Witness.Reach (Base)
open HistoryAgreement.Graph (Ground)
open Source.Forcing.Arithmetic.Test (tagged)
open Strong (Pf pad carry)
open Row.Unary.Alignment (boundRow scannedVariables scannedBothMap)
open Alignment (stepBound entryTerm entryMap)
variable {n : Nat} {Γ : List (HF.Formula n)} {U T D l M v a i z : Fin n}

theorem Contents.variableIssue (src : Contents Γ U T D l M v) (C : MP.Context Γ U)
    (A : Base Γ) (G : Ground Γ U) (paid : Order.closed n Term.law ∈ Γ)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (na : AddSeed.Pf Γ (number a) 0) (tag : Pf Γ (tagged 0 a i) 0)
    (lt : Pf Γ (.mem i z) 0) (h : Fin n) :
    Issue Γ 0 z a a h l M v (2^232+12000) := by
  have num : Pf Γ (number a) 0 := na.enlarge (by decide) le_rfl
  cases src with
  | @one head N data =>
    have fwd := boundRow (head:=head) (U:=U) (T:=T) (D:=D) (N:=N) lt tag
    have n₁ := pad num (show 0 ≤ 512 by decide)
    have both := scannedVariables A G paid terms n₁ n₁ tag tag (by decide) (by decide) fwd
    intro m Δ g e idx u w s y b addr md il
    have t := carry e both
    rw [scannedBothMap] at t
    exact pad ((data.map e).write (form:=false) addr (C.map e) md il t) (by decide)
  | @inst erase insert x p q data =>
    have row := stepBound (insert:=insert) (x:=x) (U:=U) (T:=T) (D:=D) lt num tag
    have out := entryTerm (erase:=erase) (p:=p) (c:=q) row
    intro m Δ g e idx u w s y b addr md il
    have t := carry e out
    rw [entryMap] at t
    exact pad ((data.map e).write (form:=false) addr (C.map e) md il t) (by decide)
  | @subst N V data =>
    have r := Row.Unary.Subst.stepBound (N:=N) (V:=V) (U:=U) (T:=T) (D:=D) lt num tag
    intro m Δ g e idx u w k y b addr md il
    have t := carry e r
    rw [Row.Unary.Subst.compareMap] at t
    exact pad ((data.map e).write (op:=0) (by decide) addr (C.map e) md il t) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTableVarIssue

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTableBoundGuard
section



/-! # Reading a table index guard before replaying its consequent -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction
open MatrixEval (P)
open Trail (Stage Fits)
open Calc (Tree)
open Strong (Pf pad ap extra get)
open GraphKit (depth)
variable {B : SortContext sig} {n m d : Nat} {Γ : List (HF.Formula n)}
  {t : Stage B m} {f : Fin m → Fin n} {L R i z : Fin n} {q : P}

/-- Keep the arithmetic index proof as a hypothesis in the body, then
discharge it by applying the body to the decoded comparison. -/
theorem Surface.index (src : Surface Γ t f L R z) (p : Tree Γ t.slots f t.reg (.var 16) i 3)
    (run : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ → Pf Δ (.mem i z) 0 →
      Fits Δ (t.view f q) d) :
    Fits Γ (t.view f (.imp (.lt (.var 16) (.var 15)) q)) (max d (2^231)+24) := by
  obtain ⟨_,_,_,_,_,_,_,out,_⟩ := src.data
  let r := t.view f (.lt (.var 16) (.var 15))
  let e := Force.addContext Γ r
  let a := HF.Formula.mem i z
  have body := run (Force.addContext Γ a) (get List.mem_cons_self)
  intro sm
  change depth (.imp r (t.view f q)) ≤ _ at sm
  have h := sm
  rw [depth] at h
  have low : Pf (r::Γ) a (2^231) :=
    Tree.readLess (t:=t) (f:=f) (out.A.map e) (p.map e) (src.pos.map e)
      (get List.mem_cons_self) (by change depth r ≤ _; omega)
  have act := body.imp (by rw [depth]; unfold a; rw [depth]; omega)
  exact (ap (extra r act) low).impI.enlarge (max_le le_rfl
    (by unfold price Strong.K; omega)) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTableBoundGuard

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTableBoundCode
section


/-! # The code for a bound variable in the current scanner row

Pair the literal zero with the live index. The same pairing witness
both proves the semantic tag and builds its evaluated arithmetic tree.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction
open MP.Witness.Reach (Base)
open Trail (Stage)
open Calc (Tree)
open Strong (Pf pad)
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open SetArithmetic (rename)
open GraphKit (depth)
open DecoderArithmetic.Values (carry num)
open private Line.rename_num from Hub.ClassCost
variable {B : SortContext sig} {n m d : Nat} {Γ : List (HF.Formula n)}
  {t : Stage B m} {f : Fin m → Fin n} {i : Fin n} {Q : HF.Formula n}

theorem atBoundCode (A : Base Γ) (arg : Tree Γ t.slots f t.reg (.var 16) i 3)
    (size : depth Q ≤ 2^245)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ h a, AddSeed.Pf Δ (number h) 0 →
      AddSeed.Pf Δ (numeralF h 0) 0 → AddSeed.Pf Δ (number a) 0 →
      Pf Δ (tagged 0 a (g i)) 0 →
      Tree Δ t.slots (g ∘ f) t.reg (Trail.Stage.Clause.bnd (.var 16)) a 3 →
      Pf Δ (rename g Q) d) : Pf Γ Q (d+50000) := by
  have ni : AddSeed.Pf Γ (number i) 512 := by cases arg with | reg _ nx => exact nx
  have index : Tree Γ t.slots f t.reg (.var 16) i 2 := by
    cases arg with | reg h nx => exact .reg h nx
  let neg := Q.imp .bot
  have s := Force.addContext Γ neg
  have no : Pf (neg::Γ) .bot (d+49000) := by
    refine pad (chooseLabel (j:=0) (d:=d+47000) (Q:=.bot) (A.map s) (by decide)
      (of_decide_eq_true rfl) ?_) (by omega)
    intro u Δ g e h nh zero
    let se := Force.comp s e
    change Pf Δ .bot _
    refine pad (join (d:=d+100) (A.map se) (AddSeed.pad nh (by decide)) (num se ni) ?_)
      (by omega)
    intro Θ j na pair
    have z := carry j zero
    rw [Line.rename_num] at z
    let P := tagged 0 0 (g i).succ
    have tag := Rejection.Gate.taggedAt (k:=0) (t:=h.succ) (by decide)
      (z.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl)
      (pair.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl)
    have c := Force.addContext Θ P
    have l := Force.comp e (Force.comp j c)
    have k := Force.comp s l
    have nh' := AddSeed.extra P (num j nh)
    have na' := AddSeed.extra P na
    have z' := AddSeed.extra P z
    have code := body k h.succ 0 nh' z' na' (Strong.get List.mem_cons_self)
      (Tree.node (AddSeed.pad na' (by decide)) (AddSeed.pad (AddSeed.extra P pair) (by decide))
        (.lit (AddSeed.pad nh' (by decide)) (by decide) (AddSeed.pad z' (by decide)))
        (index.map k))
    have nn := Strong.carry l (Strong.get (Γ:=neg::Γ) (p:=neg) (d:=0) List.mem_cons_self)
    unfold neg at nn
    rw [rename,rename] at nn
    exact pad ((Strong.ap nn code).inlineProof tag) (by omega)
  apply no.impI.classical.enlarge _ (by omega)
  simp only [price,Strong.K,neg,depth]
  omega

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTableBoundCode

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTableBound
section







/-! # The bound-variable clause of all three scans

At depth z a lower index i has the identical code on the two sides.
The guard supplies i < z. The address writer uses the semantic fact
proved at the very pair chosen as the numerical code.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction
open MatrixEval (P E)
open MatrixEval.Table (row plus)
open MatrixEval.Coding (pair)
open MP.Witness.Reach (Base)
open Trail (Stage Fits)
open Calc (Tree avoids)
open Strong (Pf pad)
open HistoryAgreement.Graph (Ground)
open Alignment (Directory)
open Row.Unary.Alignment.Finite (Compressed)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open private Line.rename_comp from Hub.ClassCost
variable {B : SortContext sig} {n m j k d e : Nat} {Γ : List (HF.Formula n)}
  {t : Stage B m} {f : Fin m → Fin n} {L R a b x y z : Fin n}
  {α β γ : E} {p q : P}
  {u : Nat} {Δ : List (HF.Formula u)} {g : Fin n → Fin u}
variable {U T D N l M c v h i : Fin n}

open Recognize (site)
variable {ρ : Fin 17 → Fin n}

theorem contextAt {f : Fin 17 → Fin n} (i : Force.extend f seeded Γ) :
    MP.Context Γ (f (Recognize.site 2)) := by
  have A := lookupBase.map i
  have G := decoderGround.map i
  exact ⟨A.facts,A.closed _ (.tail _ List.mem_cons_self),pad G.site.region (by decide),
     fun q h => A.closed q (.tail _ h)⟩

theorem boundUsing (scope : Force.extend ρ seeded Γ) (paid : Paid Γ additional)
    (out : Output Γ t f L R l M c v) (pos : Tree Γ t.slots f t.reg (.var 15) z 3)
    (radius : Tree Γ t.slots f t.reg (.var 14) R 3)
    (arg : Tree Γ t.slots f t.reg (.var 16) i 3)
    (src : Contents Γ (ρ (site 2)) (ρ (site 4)) (ρ (site 3)) l M v) :
    Fits Γ (t.view f Stage.Clause.bound) remainingPrice := by
  have surf : Surface Γ t f L R z :=
    ⟨pos,radius,l,M,c,v,_,_,_,out,contextAt scope,decoderGround.map scope,src⟩
  refine Fits.pad (surf.index (d:=max (2^232+12000) (2^231)+2^224+2^220+50000)
    arg ?_) (by unfold remainingPrice; decide)
  intro Δ ext lt size
  refine atBoundCode (d:=max (2^232+12000) (2^231)+2^224+2^220)
    (out.A.map ext) (arg.map ext) size ?_
  intro w Θ g e h a nh label na tag tree
  let whole : Force.extend g Γ Θ := Force.comp ext e
  have j := Force.comp scope whole
  have active := out.map whole
  have issue : Issue Θ 0 (g z) a a h (g l) (g M) (g v) (2^232+12000) :=
    (src.map whole).variableIssue (contextAt j) active.A (decoderGround.map j)
      ((paid.map whole).tests _ List.mem_cons_self) (Refl.terms j) na tag (Strong.carry e lt) h
  have safe : avoids 11 (Stage.Clause.bnd (.var 16)) := ⟨trivial, show 16 ≠ (11:Nat) by decide⟩
  have step := active.hit (j:=0) (by decide) (AddSeed.pad nh (by decide))
    (AddSeed.pad label (by decide)) (pos.map whole) tree tree safe safe (radius.map whole) issue
  rw [Stage.view,Line.rename_comp]
  exact step (by rw [Stage.view,depth_rename] at size ⊢; exact size)

theorem boundRule (scope : Force.extend ρ seeded Γ) (paid : Paid Γ additional)
    (out : Output Γ t f L R l M c v) (radius : Tree Γ t.slots f t.reg (.var 14) R 3)
    (src : Contents Γ (ρ (site 2)) (ρ (site 4)) (ρ (site 3)) l M v) :
    Stage.Test Γ t f L Stage.Clause.bound remainingPrice := by
  intro w Δ g e z a b x y k hz ha _ _ _ _
  have j := Force.comp scope e
  have surf := atSix (out.map e) (radius.map e) (contextAt j) (decoderGround.map j)
    (src.map e) z a b x y k hz
  refine boundUsing j (paid.map e) ((out.map e).six z a b x y k) surf.pos
    surf.radius (i:=a) ?_ (src.map e)
  exact .reg ⟨.there (.there (.there (.there .here))),rfl,rfl⟩ ha.num.arithmetic

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTableBound

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTableConstantCode
section


/-! # Choosing the label, operand and code of a Boolean constant

Build the complete numerical packet before testing the bound on its
address. In particular the two occurrences of the same constant share
the very same numerical witness.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction
open MatrixEval (P E)
open MatrixEval.Table (row plus)
open MatrixEval.Coding (pair)
open MP.Witness.Reach (Base)
open Trail (Stage Fits)
open Calc (Tree avoids)
open Strong (Pf pad)
open HistoryAgreement.Graph (Ground)
open Alignment (Directory)
open Row.Unary.Alignment.Finite (Compressed)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open private Line.rename_comp from Hub.ClassCost
variable {B : SortContext sig} {n m j k d e : Nat} {Γ : List (HF.Formula n)}
  {t : Stage B m} {f : Fin m → Fin n} {L R a b x y z : Fin n}
  {α β γ : E} {p q : P}
  {u : Nat} {Δ : List (HF.Formula u)} {g : Fin n → Fin u}
variable {U T D N l M c v h i : Fin n}

open DecoderArithmetic.Values (num carry)
open private Line.rename_num from Hub.ClassCost
variable {Q : HF.Formula n}

def label (flag : Bool) : Nat := if flag then 1 else 0

def constantExpr (flag : Bool) := pair (.lit (label flag) : E) (.lit 0)

structure Constant (Γ : List (HF.Formula n)) (flag : Bool) (h i a : Fin n) : Prop where
  head : AddSeed.Pf Γ (number h) 0
  zero : AddSeed.Pf Γ (number i) 0
  result : AddSeed.Pf Γ (number a) 0
  tag : AddSeed.Pf Γ (numeralF h (label flag)) 0
  nil : AddSeed.Pf Γ (numeralF i 0) 0
  build : AddSeed.Pf Γ (pairF h i a) 0

theorem Constant.tree {flag : Bool} (p : Constant Γ flag h i a) :
    Tree Γ t.slots f t.reg (constantExpr flag) a 3 :=
  Tree.node (AddSeed.pad p.result (by decide)) (AddSeed.pad p.build (by decide))
    (.lit (AddSeed.pad p.head (by decide)) (by cases flag <;> decide) (AddSeed.pad p.tag (by decide)))
    (.lit (AddSeed.pad p.zero (by decide)) (by decide) (AddSeed.pad p.nil (by decide)))

theorem atConstant (A : Base Γ) (flag : Bool) (size : depth Q ≤ 2^245)
    (body : ∀ {r : Nat} {Δ : List (HF.Formula r)} {g : Fin n → Fin r},
      Force.extend g Γ Δ → ∀ tag h i a, AddSeed.Pf Δ (number tag) 0 →
      AddSeed.Pf Δ (numeralF tag 1) 0 → Constant Δ flag h i a →
      Pf Δ (rename g Q) d) :
    Pf Γ Q (d+12000) := by
  let neg := Q.imp .bot
  have s := Force.addContext Γ neg
  have no : Pf (neg::Γ) .bot (d+11900) := by
    refine pad (chooseLabel (j:=1) (d:=d+9300) (Q:=.bot) (A.map s) (by decide)
      (of_decide_eq_true rfl) ?_) (by omega)
    intro u Δ g j tag nt one
    let sj := Force.comp s j
    change Pf Δ .bot _
    refine pad (chooseLabel (j:=label flag) (d:=d+6600) (Q:=.bot) (A.map sj)
      (by cases flag <;> decide) (of_decide_eq_true rfl) ?_)
      (by cases flag <;> unfold label <;> simp)
    intro w Θ p e h nh lab
    let se := Force.comp sj e
    change Pf Θ .bot _
    refine pad (chooseLabel (j:=0) (d:=d+5300) (Q:=.bot) (A.map se) (by decide)
      (of_decide_eq_true rfl) ?_) (by omega)
    intro r Ξ k u i ni ze
    let su := Force.comp se u
    change Pf Ξ .bot _
    refine pad (join (d:=d+2) (A.map su) (AddSeed.pad (num u nh) (by decide))
      (AddSeed.pad ni (by decide)) ?_) (by omega)
    intro Λ r₀ na eq
    have last := Force.comp u r₀
    have rest := Force.comp e last
    have all := Force.comp j rest
    have l := carry last lab
    have m := carry rest one
    have w := carry r₀ ze
    rw [Line.rename_num] at l m w
    have c : Constant Λ flag (k h).succ i.succ 0 :=
      ⟨num r₀ (num u nh),num r₀ ni,na,l,w,eq⟩
    have hit := body (Force.comp s all) (k (p tag)).succ _ _ _ (num r₀ (num u (num e nt))) m c
    have n := Strong.carry all (Strong.get (Γ:=neg::Γ) (p:=neg) (d:=0) List.mem_cons_self)
    unfold neg at n
    rw [rename,rename] at n
    exact pad (Strong.ap n hit) (by omega)
  apply no.impI.classical.enlarge _ (by omega)
  simp only [price,Strong.K,neg,depth]
  omega

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTableConstantCode

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowShiftProp
section



/-! # Lifting propositional agreement through the unary comparison rows -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_ex depth_and depth_rename)
open Strong (Pf pad ap fit room get)
open DecoderLookup (orderedDepth entryDepth iffF)
open Source.Forcing.Arithmetic.Test (tagged)
open Rejection.Term (tripleMap)
open private Line.rename_number Line.rename_and Line.rename_comp Line.rename_ex Line.rename_or
  Line.rename_pair Line.rename_num from Hub.ClassCost

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {i T N a z x U D b s t : Fin n}
    {head formula : Bool}

open HistoryAgreement.Graph (Ground)
open MP.Witness.Reach (Base)
open MP (sat satDepth)
open MP.Tag (mapLit mapPair)
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open Propositional (law)
open Strong (carry)
open GuardRewrite (Bi)
open Row.Rejection
open Rejection.Probe.Logic.Special.Alignment (linkage paired)
open private Row.Rejection.Probe.Logic.Special.Alignment.constantTo
  from Hub.CodeRowBinderAlignPush
variable {Δ : List (HF.Formula m)} {g : Fin n → Fin m}
    {h w j i' j' r τ : Fin n}

theorem belowMatching {s t : Fin m} (g₁ : Force.extend g Γ Δ) (w : Pf Δ (matchingAt head (g U) (g T) (g N) (g z) s t) 0)
    (child : Pf Γ (matching head true U T D N z a b) d) :
    Bi Δ (sat (g U) (g D) (g a) s) (sat (g U) (g D) (g b) t) Strong.K (d+34) := by
  have c := carry g₁ child
  rw [matchingMap] at c
  have u : Pf Δ (law (sat (g U) (g D) (g a) s) (sat (g U) (g D) (g b) t)) (d+10) :=
    pad (matchingUse c w) (by omega)
  have h := fit (p:=law (sat (g U) (g D) (g a) s) (sat (g U) (g D) (g b) t))
    (by simp only [law,depth_and,depth,satDepth];decide)
  exact Bi.ofProofs (u.left h) (u.right h)

theorem matchingBinary {op : Nat} (hop : op ∈ [5,6,7,8]) (A : Base Γ) (G : Ground Γ U)
    (na : Pf Γ (number a) 512) (ni : Pf Γ (number i) 512) (nj : Pf Γ (number j) 512)
    (label : Pf Γ (numeralF h op) 0) (outer : Pf Γ (pairF h r a) 0) (inner : Pf Γ (pairF i j r) 0)
    (nb : Pf Γ (number b) 512) (ni' : Pf Γ (number i') 512) (nj' : Pf Γ (number j') 512)
    (label' : Pf Γ (numeralF w op) 0) (outer' : Pf Γ (pairF w τ b) 0) (inner' : Pf Γ (pairF i' j' τ) 0)
    (child₁ : Pf Γ (matching head true U T D N z i i') d)
    (child₂ : Pf Γ (matching head true U T D N z j j') d) :
    Pf Γ (matching head true U T D N z a b) (max d (2^232)+2400) := by
  refine matchingIntro (d:=max d (2^232)+2390) ?_
  intro m Δ g e s t u
  obtain ⟨l,r,_⟩ := matchingParts u
  have p := Gate.binaryShort (D:=g D) op hop (A.map e) (G.map e) (pad l (by decide))
    (MP.numMap e na) (MP.numMap e ni) (MP.numMap e nj)
    (mapLit e label) (mapPair e outer) (mapPair e inner)
  have q := Gate.binaryShort (D:=g D) op hop (A.map e) (G.map e) (pad r (by decide))
    (MP.numMap e nb) (MP.numMap e ni') (MP.numMap e nj')
    (mapLit e label') (mapPair e outer') (mapPair e inner')
  have k := paired hop (belowMatching e u child₁) (belowMatching e u child₂)
  exact pad (linkage ((Gate.satCombineSize ..).trans (by decide))
    ((Gate.satCombineSize ..).trans (by decide)) p q k) (by omega)

theorem matchingNeg (A : Base Γ) (G : Ground Γ U)
    (na : Pf Γ (number a) 512) (nh : Pf Γ (number h) 512) (ni : Pf Γ (number i) 512)
    (label : Pf Γ (numeralF h 4) 0) (outer : Pf Γ (pairF h i a) 0)
    (nb : Pf Γ (number b) 512) (nw : Pf Γ (number w) 512) (nj : Pf Γ (number j) 512)
    (label' : Pf Γ (numeralF w 4) 0) (outer' : Pf Γ (pairF w j b) 0)
    (child : Pf Γ (matching head true U T D N z i j) d) :
    Pf Γ (matching head true U T D N z a b) (max d (2^232)+2400) := by
  refine matchingIntro (d:=max d (2^232)+2390) ?_
  intro m Δ g e s t u
  obtain ⟨l,r,_⟩ := matchingParts u
  have p := Gate.negShort (D:=g D) (A.map e) (G.map e) (pad l (by decide))
    (MP.numMap e na) (MP.numMap e nh) (MP.numMap e ni) (mapLit e label) (mapPair e outer)
  have q := Gate.negShort (D:=g D) (A.map e) (G.map e) (pad r (by decide))
    (MP.numMap e nb) (MP.numMap e nw) (MP.numMap e nj) (mapLit e label') (mapPair e outer')
  exact pad (linkage (by rw [depth,satDepth,depth];decide)
    (by rw [depth,satDepth,depth];decide) p q (belowMatching e u child).not) (by omega)

theorem matchingConstant (v : Bool) (A : Base Γ) (G : Ground Γ U)
    (na : Pf Γ (number a) 512) (nh : Pf Γ (number h) 512) (ni : Pf Γ (number i) 512)
    (label : Pf Γ (numeralF h (if v then 1 else 0)) 0) (outer : Pf Γ (pairF h i a) 0)
    (zero : Pf Γ (numeralF i 0) 0) :
    Pf Γ (matching head true U T D N z a a) (2^232+2400) := by
  refine matchingIntro (d:=2^232+2390) ?_
  intro m Δ g e s t u
  obtain ⟨l,r,_⟩ := matchingParts u
  have p := Gate.constantShort (D:=g D) v (A.map e) (G.map e) (pad l (by decide))
    (MP.numMap e na) (MP.numMap e nh) (MP.numMap e ni) (mapLit e label) (mapPair e outer)
    (mapLit e zero)
  have q := Gate.constantShort (D:=g D) v (A.map e) (G.map e) (pad r (by decide))
    (MP.numMap e na) (MP.numMap e nh) (MP.numMap e ni) (mapLit e label) (mapPair e outer)
    (mapLit e zero)
  exact pad ((Row.Rejection.Probe.Logic.Special.Alignment.constantTo p q).andI (Row.Rejection.Probe.Logic.Special.Alignment.constantTo q p)
    (fit (by simp only [depth_and,depth,satDepth];decide))) (by decide)

theorem scannedBinary {op : Nat} (hop : op ∈ [5,6,7,8]) (A : Base Γ) (G : Ground Γ U)
    (na : Pf Γ (number a) 512) (ni : Pf Γ (number i) 512) (nj : Pf Γ (number j) 512)
    (label : Pf Γ (numeralF h op) 0) (outer : Pf Γ (pairF h r a) 0) (inner : Pf Γ (pairF i j r) 0)
    (nb : Pf Γ (number b) 512) (ni' : Pf Γ (number i') 512) (nj' : Pf Γ (number j') 512)
    (label' : Pf Γ (numeralF w op) 0) (outer' : Pf Γ (pairF w τ b) 0) (inner' : Pf Γ (pairF i' j' τ) 0)
    (child₁ : Pf Γ (scanned head true U T D N z i i') d)
    (child₂ : Pf Γ (scanned head true U T D N z j j') d) :
    Pf Γ (scanned head true U T D N z a b) (max d (2^232)+2400) := by
  cases head
  · exact matchingBinary (head:=false) hop A G nb ni' nj' label' outer' inner'
      na ni nj label outer inner child₁ child₂
  exact matchingBinary (head:=true) hop A G na ni nj label outer inner
    nb ni' nj' label' outer' inner' child₁ child₂

theorem scannedNeg (A : Base Γ) (G : Ground Γ U)
    (na : Pf Γ (number a) 512) (nh : Pf Γ (number h) 512) (ni : Pf Γ (number i) 512)
    (label : Pf Γ (numeralF h 4) 0) (outer : Pf Γ (pairF h i a) 0)
    (nb : Pf Γ (number b) 512) (nw : Pf Γ (number w) 512) (nj : Pf Γ (number j) 512)
    (label' : Pf Γ (numeralF w 4) 0) (outer' : Pf Γ (pairF w j b) 0)
    (child : Pf Γ (scanned head true U T D N z i j) d) :
    Pf Γ (scanned head true U T D N z a b) (max d (2^232)+2400) := by
  cases head
  · exact matchingNeg (head:=false) A G nb nw nj label' outer'
      na nh ni label outer child
  exact matchingNeg (head:=true) A G na nh ni label outer nb nw nj label' outer' child

theorem scannedConstant (v : Bool) (A : Base Γ) (G : Ground Γ U)
    (na : Pf Γ (number a) 512) (nh : Pf Γ (number h) 512) (ni : Pf Γ (number i) 512)
    (label : Pf Γ (numeralF h (if v then 1 else 0)) 0) (outer : Pf Γ (pairF h i a) 0)
    (zero : Pf Γ (numeralF i 0) 0) :
    Pf Γ (scanned head true U T D N z a a) (2^232+2400) := by
  cases head
  · exact matchingConstant (head:=false) v A G na nh ni label outer zero
  exact matchingConstant (head:=true) v A G na nh ni label outer zero

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowShiftProp

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTableConstants
section






/-! # Constant comparisons in the common table interface

The constant tag excludes the two implication rows removed in the
vacuity construction. The same comparison can therefore be written
in every kind of table, independently of the current binder depth.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open MP.Witness.Reach (Base)
open HistoryAgreement.Graph (Ground)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Strong (Pf pad carry)
open Row.Unary.Alignment (scannedConstant scannedMap)
open Alignment (entryMap stepConstant)
variable {n : Nat} {Γ : List (HF.Formula n)} {U T D l M v a i h : Fin n}

theorem Contents.constant (src : Contents Γ U T D l M v) (C : MP.Context Γ U)
    (A : Base Γ) (G : Ground Γ U) (flag : Bool)
    (na : AddSeed.Pf Γ (number a) 0) (nh : AddSeed.Pf Γ (number h) 0)
    (ni : AddSeed.Pf Γ (number i) 0)
    (lab : AddSeed.Pf Γ (numeralF h (if flag then 1 else 0)) 0)
    (outer : AddSeed.Pf Γ (pairF h i a) 0) (zero : AddSeed.Pf Γ (numeralF i 0) 0)
    (z tag : Fin n) :
    Issue Γ 1 z a a tag l M v (2^232+12000) := by
  have lift : AddSeed.K ≤ Strong.K := by decide
  have n₁ : Pf Γ (number a) 512 := na.enlarge lift (by decide)
  have n₂ : Pf Γ (number h) 512 := nh.enlarge lift (by decide)
  have n₃ : Pf Γ (number i) 512 := ni.enlarge lift (by decide)
  have v₁ := lab.enlarge lift le_rfl
  have v₂ := outer.enlarge lift le_rfl
  have v₃ := zero.enlarge lift le_rfl
  cases src with
  | @one head N data =>
    have r := scannedConstant (head:=head) (N:=N) (T:=T) (D:=D) (z:=z)
      flag A G n₁ n₂ n₃ v₁ v₂ v₃
    intro m Δ g e idx u w s y b addr md il
    have t := carry e r
    rw [scannedMap] at t
    exact pad ((data.map e).write (form:=true) addr (C.map e) md il t) (by decide)
  | @inst erase insert x p q data =>
    have r := stepConstant (insert:=insert) (x:=x) (T:=T) (D:=D) (z:=z)
      flag A G n₁ n₂ n₃ v₁ v₂ v₃
    have s := data.noTag C (k:=if flag then 1 else 0) (by split <;> decide)
      (by split <;> decide) v₁ v₂ r
    intro m Δ g e idx u w k y b addr md il
    have t := carry e s
    rw [entryMap] at t
    exact pad ((data.map e).write (form:=true) addr (C.map e) md il t) (by decide)
  | @subst N V data =>
    have r := Row.Unary.Subst.stepConstant (N:=N) (V:=V) (T:=T) (D:=D) (z:=z)
      flag A G n₁ n₂ n₃ v₁ v₂ v₃
    intro m Δ g e idx u w k y b addr md il
    have t := carry e r
    rw [Row.Unary.Subst.compareMap] at t
    exact pad ((data.map e).write (op:=1) (by decide) addr (C.map e) md il t) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTableConstants

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTableBoolean
section




/-! # Writing the two atomic formula constants at an arbitrary stack depth

Both logical substitution and unary comparison test the same pair of
codes. The proof chooses the two numerical labels and uses the semantic
entry of the actual table, including the deletion guard for vacuity.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction
open MatrixEval (P E)
open MatrixEval.Table (row plus)
open MatrixEval.Coding (pair)
open MP.Witness.Reach (Base)
open Trail (Stage Fits)
open Calc (Tree avoids)
open Strong (Pf pad)
open HistoryAgreement.Graph (Ground)
open Alignment (Directory)
open Row.Unary.Alignment.Finite (Compressed)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open private Line.rename_comp from Hub.ClassCost
variable {B : SortContext sig} {n m j k d e : Nat} {Γ : List (HF.Formula n)}
  {t : Stage B m} {f : Fin m → Fin n} {L R a b x y z : Fin n}
  {α β γ : E} {p q : P}
  {u : Nat} {Δ : List (HF.Formula u)} {g : Fin n → Fin u}
variable {U T D N l M c v h i : Fin n}

theorem Surface.constant (flag : Bool) (src : Surface Γ t f L R z) :
    Fits Γ (t.view f (Trail.Stage.Clause.hit 1 (constantExpr flag) (constantExpr flag)))
      remainingPrice := by
  intro size
  obtain ⟨_,_,_,_,_,_,_,out,_,_⟩ := src.data
  refine pad (atConstant (d:=max (2^232+12000) (2^231)+2^224+2^220)
    out.A flag size ?_) (by unfold remainingPrice; decide)
  intro m Δ g e tag h i a nt lab code
  have active := src.map e
  obtain ⟨l,M,c,v,U,T,D,o,C,G,data⟩ := active.data
  have issue : Issue Δ 1 (g z) a a tag l M v (2^232+12000) := data.constant C o.A G flag code.result code.head code.zero
    code.tag code.build code.nil (g z) tag
  have safe : avoids 11 (constantExpr flag) := ⟨trivial,trivial⟩
  have tree := code.tree (t:=t) (f:=g ∘ f)
  have w := o.hit (j:=1) (by decide) (AddSeed.pad nt (by decide)) (AddSeed.pad lab (by decide))
    active.pos tree tree safe safe active.radius issue
  rw [Stage.view, Line.rename_comp]
  exact w (by rw [Stage.view,depth_rename] at size ⊢; exact size)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTableBoolean

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTableLive
section





/-! # Reading and writing the same comparison table -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction
open MatrixEval (P E)
open MatrixEval.Table (row plus)
open MatrixEval.Coding (pair)
open MP.Witness.Reach (Base)
open Trail (Stage Fits)
open Calc (Tree avoids)
open Strong (Pf pad)
open HistoryAgreement.Graph (Ground)
open Alignment (Directory)
open Row.Unary.Alignment.Finite (Compressed)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open private Line.rename_comp from Hub.ClassCost
variable {B : SortContext sig} {n m j k d e : Nat} {Γ : List (HF.Formula n)}
  {t : Stage B m} {f : Fin m → Fin n} {L R a b x y z : Fin n}
  {α β γ : E} {p q : P}
  {u : Nat} {Δ : List (HF.Formula u)} {g : Fin n → Fin u}
variable {U T D N l M c v h i : Fin n}

open Recognize (site)
open Strong (ap get carry extra)
variable {ρ : Fin 17 → Fin n} {form : Bool} {w r : Fin n}

/-- The decoder fixes a particular comparison when it chooses the
product. Both tests for a compound formula refer to that comparison. -/
inductive Mode (n : Nat)
  | subst (N V : Fin n)
  | one (head : Bool) (N : Fin n)
  | inst (erase insert : Bool) (x p c : Fin n)

namespace Mode
variable {μ : Mode n}

def lift (g : Fin n → Fin u) : Mode n → Mode u
  | .subst N V => .subst (g N) (g V)
  | .one head N => .one head (g N)
  | .inst e k x p c => .inst e k (g x) (g p) (g c)

@[simp] theorem liftId (μ : Mode n) : lift id μ = μ := by cases μ <;> rfl

def cell (μ : Mode n) (ρ : Fin 17 → Fin n) (form : Bool) (z a b : Fin n) :=
  match μ with
  | .subst N V => Row.Unary.Subst.compare form
      (ρ (site 2)) (ρ (site 4)) (ρ (site 3)) N V z a b
  | .one head N => Row.Unary.Alignment.scannedRow head form
      (ρ (site 2)) (ρ (site 4)) (ρ (site 3)) N z a b
  | .inst e k x p c => Alignment.entry e k form
      (ρ (site 2)) (ρ (site 4)) (ρ (site 3)) x p c z a b

theorem cellMap (g : Fin n → Fin u) :
    rename g (μ.cell ρ form z a b) = (μ.lift g).cell (g ∘ ρ) form (g z) (g a) (g b) := by
  cases μ with
  | subst => exact Row.Unary.Subst.compareMap g
  | one => exact Row.Unary.Alignment.scannedRowMap g
  | inst => exact Alignment.entryMap g

theorem cellBound (μ : Mode n) (ρ : Fin 17 → Fin n) (form : Bool) (z a b : Fin n) :
    depth (μ.cell ρ form z a b) ≤ 201 := by
  cases μ with
  | subst => exact (Row.Unary.Subst.compareSize ..).trans (by decide)
  | one => exact Row.Unary.Alignment.scannedRowSize ..
  | inst => exact Alignment.entrySize ..

def Holds (μ : Mode n) (Γ : List (HF.Formula n)) (ρ : Fin 17 → Fin n) (l M v : Fin n) : Prop :=
  match μ with
  | .subst N V => Row.Unary.Subst.Finite.Compressed Γ (ρ (site 2)) (ρ (site 4)) (ρ (site 3)) N V l M v
  | .one head N => Compressed Γ head (ρ (site 2)) (ρ (site 4)) (ρ (site 3)) N l M v
  | .inst e k x p c => Directory Γ e k (ρ (site 2)) (ρ (site 4)) (ρ (site 3)) x p c l M v

theorem Holds.map (data : μ.Holds Γ ρ l M v) (e : Force.extend g Γ Δ) :
    (μ.lift g).Holds Δ (g ∘ ρ) (g l) (g M) (g v) := by
  cases μ with
  | subst => exact Row.Unary.Subst.Finite.Compressed.map data e
  | one => exact Compressed.map data e
  | inst => exact Directory.map data e

theorem Holds.write (data : μ.Holds Γ ρ l M v) (scope : Force.extend ρ seeded Γ)
    (src : Pf Γ (μ.cell ρ form z a b) d) (h : Fin n) :
    Issue Γ (if form then 1 else 0) z a b h l M v (max d (2^225)+3600) := by
  intro m Δ g e idx r w s u B addr md il
  have t := carry e src
  rw [cellMap] at t
  have C := (contextAt scope).map e
  cases μ with
  | subst =>
    have kept := Row.Unary.Subst.Finite.Compressed.map data e
    cases form <;> exact kept.write (by decide) addr C md il t
  | one => exact pad ((Compressed.map data e).write (form:=form) addr C md il t) (by omega)
  | inst => exact (Directory.map data e).write (form:=form) addr C md il t

end Mode

variable {μ : Mode n}

structure Live (Γ : List (HF.Formula n)) (t : Stage B m) (f : Fin m → Fin n)
    (ρ : Fin 17 → Fin n) (μ : Mode n) (z : Fin n) : Prop where
  scope : Force.extend ρ seeded Γ
  paid : Paid Γ additional
  pos : Tree Γ t.slots f t.reg (.var 15) z 3
  table : ∃ L R l M c v, Output Γ t f L R l M c v ∧
    Tree Γ t.slots f t.reg (.var 14) R 3 ∧ μ.Holds Γ ρ l M v

theorem Live.map (run : Live Γ t f ρ μ z) (e : Force.extend g Γ Δ) :
    Live Δ t (g ∘ f) (g ∘ ρ) (μ.lift g) (g z) := by
  obtain ⟨L,R,l,M,c,v,out,rad,data⟩ := run.table
  exact ⟨Force.comp run.scope e, run.paid.map e, run.pos.map e,
    g L,g R,g l,g M,g c,g v,out.map e,rad.map e,data.map e⟩

theorem Live.keep {Δ : List (HF.Formula n)} (run : Live Γ t f ρ μ z) (e : Force.extend id Γ Δ) :
    Live Δ t f ρ μ z := by
  have r := run.map e
  rw [Mode.liftId] at r
  exact r

theorem Live.base (run : Live Γ t f ρ μ z) : Base Γ := lookupBase.map run.scope

theorem Live.ground (run : Live Γ t f ρ μ z) : Ground Γ (ρ (site 2)) :=
  decoderGround.map run.scope

theorem Live.frame (run : Live Γ t f ρ μ z) : Children.Frame Γ (ρ ∘ site) :=
  (atRow (rowOf lookupLaws)).map (fun _ h => run.scope _ (.tail _ h))

theorem Live.hit (run : Live Γ t f ρ μ z) (va : Tree Γ t.slots f t.reg α a 3)
    (vb : Tree Γ t.slots f t.reg β b 3) (ha : avoids 11 α) (hb : avoids 11 β)
    (ok : Pf Γ (μ.cell ρ form z a b) d) :
    Fits Γ (t.view f (Stage.Clause.hit (if form then 1 else 0) α β))
      (max d (2^231)+2^224+2^220+12000) := by
  intro sz
  obtain ⟨L,R,l,M,c,v,out,rad,data⟩ := run.table
  refine pad (chooseLabel (j:=if form then 1 else 0)
    (d:=max (max d (2^225)+3600) (2^231)+2^224+2^220) out.A (by split <;> decide)
    sz ?_) (by split <;> omega)
  intro u Δ g e h nh label
  have p := carry e ok
  rw [Mode.cellMap] at p
  have fwd := (out.map e).hit (j:=if form then 1 else 0) (by split <;> decide)
    (AddSeed.pad nh (by decide)) (AddSeed.pad label (by decide))
    (run.pos.map e) (va.map e) (vb.map e) ha hb (rad.map e)
    ((data.map e).write (Force.comp run.scope e) p h)
  rw [Stage.view,Line.rename_comp]
  exact fwd (by rw [Stage.view,depth_rename] at sz ⊢; exact sz)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTableLive

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTableRead
section


/-! # Decoding an actual premise at its computed address -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction
open MatrixEval (P E)
open MatrixEval.Table (row plus)
open MatrixEval.Coding (pair)
open MP.Witness.Reach (Base)
open Trail (Stage Fits)
open Calc (Tree avoids)
open Strong (Pf pad)
open HistoryAgreement.Graph (Ground)
open Alignment (Directory)
open Row.Unary.Alignment.Finite (Compressed)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open private Line.rename_comp from Hub.ClassCost
variable {B : SortContext sig} {n m j k d e : Nat} {Γ : List (HF.Formula n)}
  {t : Stage B m} {f : Fin m → Fin n} {L R a b x y z : Fin n}
  {α β γ : E} {p q : P}
  {u : Nat} {Δ : List (HF.Formula u)} {g : Fin n → Fin u}
variable {U T D N l M c v h i : Fin n}

open Recognize (site)
open Strong (ap get carry extra)
variable {ρ : Fin 17 → Fin n} {form : Bool} {w r : Fin n}

open DecoderArithmetic.Values (num)
variable {μ : Mode n}

structure Input (Γ : List (HF.Formula n)) (t : Stage B m) (f : Fin m → Fin n)
    (a : E) (x : Fin n) : Prop where
  nat : AddSeed.Pf Γ (number x) 512
  point : ∀ {r : Nat} {Δ : List (HF.Formula r)} {g : Fin n → Fin r},
    Force.extend g Γ Δ → Coordinate Δ t (g ∘ f) a (g x)

theorem Input.reg (r : Tree Γ t.slots f t.reg (.var j) x 3) (safe : j ≠ 11) :
    Input Γ t f (.var j) x := by
  refine ⟨r.numeric,?_⟩
  intro u Δ g e
  cases r.map e with
  | reg h _ => exact Coordinate.reg h safe

theorem Input.next (r : Tree Γ t.slots f t.reg (.var 15) z 3)
    (nw : AddSeed.Pf Γ (number w) 512) (step : Pf Γ (successor z w) 0) :
    Input Γ t f (plus (.var 15) (.lit 1)) w := by
  refine ⟨nw,?_⟩
  intro u Δ g e
  cases r.map e with
  | reg h _ =>
    have tr : Pf Δ (successor (g z) (g w)) 0 := carry e step
    exact Coordinate.next h (by decide) (pad tr (by decide))

theorem Mode.Holds.readAt (data : μ.Holds Γ ρ l M v)
    (out : Output Γ t f L R l M c v)
    (addr : Alignment.Address Γ (if form then 1 else 0) i z a b h r w)
    {s X Y : Fin n} (md : MP.Witness.Reach.Pure.Mod Γ M i s X Y)
    (cz : Coordinate Γ t f α z) (ca : Coordinate Γ t f β a) (cb : Coordinate Γ t f γ b)
    (src : Pf Γ (t.view f (row (if form then 1 else 0) α β γ)) 0)
    (sm : depth (t.view f (row (if form then 1 else 0) α β γ)) ≤ 2^245) :
    Pf Γ (μ.cell ρ form z a b) (2^232) := by
  cases μ with
  | subst =>
    cases form <;>
      exact One.Counter.Sub.readEntry out.A data out.succ (by decide) addr md
        out.len out.val out.factor cz ca cb src sm
  | one =>
    exact One.Counter.readEntry (form:=form) out.A data out.succ addr md
      out.len out.val out.factor cz ca cb src sm
  | inst =>
    exact readEntry (form:=form) out.A data out.succ addr md
      out.len out.val out.factor cz ca cb src sm

theorem Live.fromRow (run : Live Γ t f ρ μ z) (flag : Bool)
    (cw : Input Γ t f α w) (ca : Input Γ t f β a) (cb : Input Γ t f γ b)
    (sm : depth (t.view f (row (if flag then 1 else 0) α β γ)) ≤ 2^245) :
    Pf (t.view f (row (if flag then 1 else 0) α β γ) :: Γ) (μ.cell ρ flag w a b)
      (2^232+25000) := by
  obtain ⟨L,R,l,M,c,v,out,rad,data⟩ := run.table
  let H := t.view f (row (if flag then 1 else 0) α β γ)
  let D := μ.cell ρ flag w a b
  let N := D.imp .bot
  let i := Force.comp (Force.addContext Γ H) (Force.addContext (H::Γ) N)
  have bad : Pf (N::H::Γ) .bot (2^232+24000) := by
    refine pad (chooseLabel (Q:=.bot) (j:=if flag then 1 else 0)
      (d:=2^232+15500) (out.A.map i) (by split <;> decide) (of_decide_eq_true rfl) ?_)
      (by split <;> decide)
    intro u Δ g e label nl tag
    let j := Force.comp i e
    change Pf Δ .bot _
    refine pad (locate (k:=if flag then 1 else 0) (d:=2^232+2) (out.A.map j)
      (num j out.nfactor) (AddSeed.pad nl (by decide)) (AddSeed.pad tag (by decide))
      (num j cw.nat) (num j ca.nat) (num j cb.nat) ?_) (by decide)
    intro m Θ h k idx r w₀ s X Y addr md
    let tr := Force.comp e k
    let ex := Force.comp i tr
    have has := carry tr (get (Γ:=N::H::Γ) (p:=H) (d:=0) (.tail _ List.mem_cons_self))
    have no := carry tr (get (Γ:=N::H::Γ) (p:=N) (d:=0) List.mem_cons_self)
    unfold H Stage.view at has
    rw [Line.rename_comp] at has
    unfold N D at no
    rw [rename,rename,Mode.cellMap] at no
    have ht := (data.map ex).readAt (form:=flag) (out.map ex) addr md
      (cw.point ex) (ca.point ex) (cb.point ex) has
      (by rw [Stage.view,depth_rename] at sm ⊢; exact sm)
    exact pad (ap no ht) (by decide)
  have s : depth D ≤ 201 := Mode.cellBound ..
  apply bad.impI.classical.enlarge _ (by decide)
  simp only [price,Strong.K,N,depth]
  omega

theorem Live.premise (run : Live Γ t f ρ μ z) (flag : Bool)
    (cw : Input Γ t f α w) (ca : Input Γ t f β a) (cb : Input Γ t f γ b)
    (body : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      Pf Δ (μ.cell ρ flag w a b) 0 → Fits Δ (t.view f p) d) :
    Fits Γ (t.view f (.imp (row (if flag then 1 else 0) α β γ) p))
      (max d (2^232+25000)+6) := by
  let H := t.view f (row (if flag then 1 else 0) α β γ)
  let D := μ.cell ρ flag w a b
  change Fits Γ (H.imp (t.view f p)) _
  intro size
  have hs := size
  rw [depth] at hs
  have low := run.fromRow flag cw ca cb (by change depth H ≤ _; omega)
  have hd : depth D ≤ 201 := Mode.cellBound ..
  have act := (body (Force.addContext Γ D) (get List.mem_cons_self)).imp
    (by rw [depth];omega)
  exact (ap (extra H act) low).impI.enlarge (max_le le_rfl
    (by unfold price Strong.K;omega)) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTableRead

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteComparisonAllocate
section




/-! # Allocate all four table fields in a common extension

A numerical radius determines a length covering all addresses in the
box. Separation and multiplication then give the modulus factor and
the product. Only after these choices does the proof choose a single
limit above every table field and every register supplied by the caller.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Row.MP.Witness.Reach (Base)
open Row.Rejection
open Row.Rejection.Trail (Small)
open Row.Rejection.Probe.Logic
open Row.Rejection.Probe.Logic.Special
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename)
open Strong (Pf pad get ap carry fit room)
open HistoryAgreement.Graph (Ground)
open private Row.Rejection.Probe.Logic.Special.Counter.fromLiteral
  from Hub.CodeRowLogicSpecialKind
open private Line.rename_comp from Hub.ClassCost
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {q : HF.Formula n}
    {P : HF.Formula 5} {σ : Fin 4 → Fin n} {U B M L l H i s u v R c : Fin n}

structure Registered (Γ : List (HF.Formula n)) (P : HF.Formula 5) : Prop where
  common : Order.closed n (RawSeparate.sepF Finite.multipleTest) ∈ Γ
  product : Order.closed n (RawSeparate.sepF Finite.productTest) ∈ Γ
  filter : Order.closed n (RawSeparate.sepF P) ∈ Γ
  size : depth P ≤ 1000

theorem Registered.map (a : Registered Γ P) (e : Force.extend f Γ Δ) : Registered Δ P :=
  ⟨Values.closedMap e a.common,Values.closedMap e a.product,Values.closedMap e a.filter,a.size⟩

structure Sheet (Γ : List (HF.Formula n)) (P : HF.Formula 5) (σ : Fin 4 → Fin n)
    (R l M c v : Fin n) : Prop where
  nr : AddSeed.Pf Γ (number R) 0
  nl : AddSeed.Pf Γ (number l) 0
  nm : AddSeed.Pf Γ (number M) 0
  nc : AddSeed.Pf Γ (number c) 0
  nv : AddSeed.Pf Γ (number v) 0
  step : AddSeed.Pf Γ (successor v c) 0
  capacity : Counter.Length Γ R l
  packed : Packed Γ P σ l M v

theorem Sheet.map (a : Sheet Γ P σ R l M c v) (e : Force.extend f Γ Δ) :
    Sheet Δ P (f ∘ σ) (f R) (f l) (f M) (f c) (f v) :=
  ⟨Values.num e a.nr,Values.num e a.nl,Values.num e a.nm,Values.num e a.nc,Values.num e a.nv,
    Values.succMap e a.step,a.capacity.map e,a.packed.map e⟩

theorem allocate (A : Base Γ) (G : Ground Γ U) (ok : Registered Γ P)
    (σ : Fin 4 → Fin n) (nr : AddSeed.Pf Γ (number R) 0)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ l M c v, Sheet Δ P (f ∘ σ) (f R) l M c v → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^233)+80000) := by
  refine pad (Counter.chooseLabel (j:=31) (Q:=.bot)
    (d:=max (d+1000) (2^232+2^230)+20000) A (by decide) (of_decide_eq_true rfl) ?_) (by omega)
  intro m Δ g e h nh tag
  refine Row.Rejection.Probe.Logic.Special.Counter.fromLiteral (A.map e) (Values.num e nr) nh tag ?_
  intro k Θ j y l nl len
  have a := Force.comp e y
  have pay := ok.map a
  refine withPacked (d:=d+1000) (q:=.bot) (A.map a) (G.map a)
    pay.common pay.product pay.filter pay.size (AddSeed.pad nl (by decide)) ((j ∘ g) ∘ σ)
    (of_decide_eq_true rfl) ?_
  intro m' Ξ w i M v nm nv pack
  refine Trail.nextNumber (Q:=.bot) (d:=d) (A.map (Force.comp a i)) nv
    (of_decide_eq_true rfl) ?_
  intro k' Λ r b c nc sc
  have x := Force.comp i b
  have t := Force.comp a x
  have nl₀ := Values.num x nl
  have ready := len.map x
  exact body t (r (w l)) (r M) c (r v) ⟨Values.num t nr,nl₀,
    Values.num b nm,nc,Values.num b nv,sc,ready,pack.map b⟩

structure Window (Γ : List (HF.Formula n)) (L R l M c : Fin n) : Prop where
  nL : AddSeed.Pf Γ (number L) 0
  sr : Small Γ L R (2^230)
  sl : Small Γ L l (2^230)
  sm : Small Γ L M (2^230)
  sc : Small Γ L c (2^230)
  cut : AddSeed.Pf Γ (.mem c L) 0

theorem Window.map (u : Window Γ L R l M c) (e : Force.extend f Γ Δ) :
    Window Δ (f L) (f R) (f l) (f M) (f c) :=
  ⟨Values.num e u.nL,u.sr.map e,u.sl.map e,u.sm.map e,u.sc.map e,Values.carry e u.cut⟩

theorem Sheet.limit (a : Sheet Γ P σ R l M c v) (A : Base Γ)
    (xs : List (Fin n)) (bound : xs.length ≤ 12)
    (num : ∀ x ∈ xs, AddSeed.Pf Γ (number x) 0)
    (sq : depth q ≤ 2^245)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ L, Window Δ L (f R) (f l) (f M) (f c) →
      (∀ x ∈ xs, Small Δ L (f x) (2^230)) → Pf Δ (rename f q) d) :
    Pf Γ q (d+2^234) := by
  let ys := R :: l :: M :: c :: xs
  have all : ∀ x ∈ ys, AddSeed.Pf Γ (number x) 0 := by
    simp only [ys,List.forall_mem_cons]
    exact ⟨a.nr,a.nl,a.nm,a.nc,num⟩
  refine Trail.above A ys a.nr all (by simp [ys];omega) sq ?_
  intro m Δ f e L nL lt
  have sm (x : Fin n) (h : x ∈ ys) : Small Δ L (f x) (2^230) := by
    have u := Small.mkFrom (A.map e).facts (AddSeed.pad (Values.num e (all x h)) (by decide))
      (AddSeed.pad nL (by decide)) (AddSeed.pad (lt x h) (by decide))
    exact ⟨pad u.num (by decide),pad u.lt (by decide)⟩
  exact body e L ⟨nL,sm R (by simp [ys]),sm l (by simp [ys]),
    sm M (by simp [ys]),sm c (by simp [ys]),lt c (by simp [ys])⟩
    (fun x h => sm x (by simp [ys,h]))

open Row.Rejection.Probe.Logic.Special.Alignment (Address)
open Row.MP.Witness.Reach.Pure (Mod)
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
variable {z a b : Fin n} {k : Nat}

theorem Sheet.located (table : Sheet Γ P σ R l M c v) (A : Base Γ) (hk : k < 31)
    (nz : AddSeed.Pf Γ (number z) 512)
    (na : AddSeed.Pf Γ (number a) 512)
    (nb : AddSeed.Pf Γ (number b) 512)
    (lz : Pf Γ (.mem z R) (2^230)) (la : Pf Γ (.mem a R) (2^230))
    (lb : Pf Γ (.mem b R) (2^230))
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ i h r w s u B, Address Δ k i (f z) (f a) (f b) h r w →
        Mod Δ (f M) i s u B → AddSeed.Pf Δ (.mem i (f l)) 0 → Pf Δ .bot d) :
    Pf Γ .bot (d+2^231) := by
  refine pad (Counter.chooseLabel (Q:=.bot) (j:=k) (d:=d+2^230+15700)
    A (Nat.le_of_lt hk) (of_decide_eq_true rfl) ?_) (by omega)
  intro m Δ f e h nh label
  refine pad (Counter.locate (k:=k) (d:=2^230+500+d)
    (A.map e) (AddSeed.pad (Values.num e table.nm) (by decide))
    (AddSeed.pad nh (by decide)) (AddSeed.pad label (by decide))
    (Values.num e nz) (Values.num e na) (Values.num e nb) ?_) (by omega)
  intro m' Θ g j i r w s u B addr md
  have t := Force.comp e j
  have lz₀ := carry t lz
  have la₀ := carry t la
  have lb₀ := carry t lb
  have cap := (table.capacity.map t).bound (A.map t) addr hk lz₀ la₀ lb₀
  let I := HF.Formula.mem i (g (f l))
  have z' := Force.addContext Θ I
  have out := body (Force.comp t z') i (g h) r w s u B
    (addr.map z') (md.map z') (AddSeed.get List.mem_cons_self)
  exact pad (out.inlineProof cap) (by omega)

theorem Sheet.output {C : SortContext sig} {t : Trail.Stage C m} {f : Fin m → Fin n}
    (table : Sheet Γ P σ R l M c v) (A : Base Γ) (win : Window Γ L R l M c)
    (lim : t.Limit f L) (len : Flag.Register t f 2 l)
    (val : Flag.Register t f 3 c) (factor : Flag.Register t f 4 M) :
    Counter.Output Γ t f L R l M c v :=
  ⟨A,lim,len,val,factor,AddSeed.pad table.nl (by decide),AddSeed.pad table.nm (by decide),
    AddSeed.pad table.nc (by decide),AddSeed.pad win.nL (by decide),win.sc,table.step,table.capacity⟩

end Q5Bounds.Frontend.SetProof.Prepared.Comparison
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteComparisonAllocate

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteComparisonSelect
section


/-! # Reading a selected root pattern in an arbitrary register stage

The arithmetic selector may choose different branches at different
assignments. We open the selected branch under its actual assignment.
The callback receives a parsed tree with four holes and the same root,
allowing one argument to handle all header tags.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open GraphKit (depth depth_rename)
open MatrixEval (P E)
open MatrixEval.Coding (pair)
open MatrixEval.Table (testTerms testFormulas one row)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Stage Fits Small initial start done)
open Row.Rejection.Probe.Calc (Tree)
open Strong (Pf pad carry ap get)
open private Line.rename_comp from Hub.ClassCost
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {X x r y w L l c M Z a i h b T D U v s j B : Fin n}

open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open MatrixEval.RejectPath (Pattern)
open Row.Rejection
open Row.Rejection.Probe.Logic (openPattern patternOutput patternRegisters
  patternStage bindFour valid cost compound Args decode emptyCase)
namespace Selector
open Row.Rejection.Probe
variable {B₀ : SortContext sig} {t : Stage B₀ m} {f : Fin m → Fin n}
  {k : Nat} {p : Pattern}

def Pass (Γ : List (HF.Formula n)) (p : Pattern) (a : Fin n) (d : Nat) :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
    ∀ x y z w, Logic.Read Δ x y z w p (g a) → Pf Δ .bot d

theorem openTree (A : Base Γ) (reg : Flag.Register t f 10 a)
    (na : Pf Γ (number a) 0) (h : Pf Γ (t.view f p.accept) 0)
    (sm : depth (t.view f p.accept) ≤ 2^245)
    (good : valid p = true ∧ compound p = true ∧ cost p ≤ 8192)
    (body : Pass Γ p a d) : Pf Γ .bot (d+2^240) := by
  refine pad (openPattern (s:=t) (f:=f) (p:=p) (d:=d+2^226*cost p) A reg h sm ?_)
    (by have := good.2.2; omega)
  intro n₁ Δ g e x y z w b r nx ny nz nw eq right size
  rw [patternOutput] at right size
  obtain ⟨rx,ry,rz,rw⟩ := patternRegisters t (g ∘ f) x y z w b
  have slots : Args Δ (patternStage t).slots.bind (Fin.cases b (bindFour (g ∘ f) x y z w))
      (MatrixEval.Limited.wks (patternStage t).reg) x y z w :=
    ⟨rx,ry,rz,rw,nx.enlarge (by decide) le_rfl,ny.enlarge (by decide) le_rfl,
      nz.enlarge (by decide) le_rfl,nw.enlarge (by decide) le_rfl⟩
  refine decode p good.1 (d:=d) (a:=g a) (r:=r) (A.map e) slots
    (Row.MP.numMap e na) (pad eq (by decide)) right size ?_
  intro n₂ Θ f' e' c nc ec read same
  have ok := same good.2.1
  subst c
  exact body (g:=f' ∘ g) (Force.comp e e') _ _ _ _ read

theorem select (A : Base Γ) (reg : Flag.Register t f 10 a) (na : Pf Γ (number a) 0)
    (u : Nat → Pattern) (h : Pf Γ (t.view f (Pattern.select u k)) 0)
    (sm : depth (t.view f (Pattern.select u k)) ≤ 2^245)
    (good : ∀ i < k, valid (u i) = true ∧ compound (u i) = true ∧ cost (u i) ≤ 8192)
    (body : ∀ i < k, Pass Γ (u i) a d) : Pf Γ .bot (d+2^240+64*k) := by
  induction k generalizing Γ with
  | zero => exact pad (emptyCase A h sm) (by omega)
  | succ k ih =>
    let p := t.view f (.eq (.var 7) (.lit k))
    let q := t.view f (u k).accept
    let r := t.view f (Pattern.select u k)
    let s := andF p q
    change Pf Γ (orF (andF p q) r) 0 at h
    change depth (orF (andF p q) r) ≤ _ at sm
    simp only [DecoderLookup.orDepth, GraphKit.depth_and] at sm
    have hq : depth q ≤ 2^245 := by omega
    have hr : depth r ≤ 2^245 := by omega
    have hs : price s ≤ Strong.K := by simp only [price,Strong.K,s,GraphKit.depth_and]; omega
    have b : Pf (s :: Γ) s 0 := get List.mem_cons_self
    have ext := Force.comp (Force.addContext Γ s) (Force.addContext (s :: Γ) q)
    have g : Pf (q :: s :: Γ) .bot (d+2^240) := by
      refine openTree (t:=t) (f:=f) (p:=u k) (A.map ext) reg (Row.MP.numMap ext na)
        (get List.mem_cons_self) hq (good k (by omega)) ?_
      intro m Δ g z
      exact body k (by omega) (g:=g) (Force.comp ext z)
    have l : Pf Γ (s.imp .bot) (24+(d+2^240)+2) := by
      apply (g.inlineProof (b.right hs)).impI.enlarge _ le_rfl
      simp only [price,depth,GraphKit.depth_and,s,Strong.K]
      omega
    have e := Force.addContext Γ r
    have st : Pf (r :: Γ) .bot (d+2^240+64*k) := by
      apply ih (A.map e) (Strong.extra r na) (get List.mem_cons_self) hr
        (fun i hi => good i (by omega))
      intro i hi m Δ g z
      exact body i (by omega) (g:=g) (Force.comp e z)
    have v : Pf Γ (r.imp .bot) (d+2^240+64*k+2) := by
      apply st.impI.enlarge _ le_rfl
      simp only [price,Strong.K,depth]
      omega
    exact pad (ap v (ap h l)) (by omega)

end Selector

end Q5Bounds.Frontend.SetProof.Prepared.Comparison
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteComparisonSelect

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteComparisonShell
section


/-! # Recover the one-hole translated header from any root

The original parse retains all four metavariables, including the
translation of each child. The comparison needs just the complete body.
Expose the address at that hole and retain the parse of the outer shell.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open GraphKit (depth depth_rename)
open MatrixEval (P E)
open MatrixEval.Coding (pair)
open MatrixEval.Table (testTerms testFormulas one row)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Stage Fits Small initial start done)
open Row.Rejection.Probe.Calc (Tree)
open Strong (Pf pad carry ap get)
open private Line.rename_comp from Hub.ClassCost
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {X x r y w L l c M Z a i h b T D U v s j B : Fin n}

open MatrixEval.RejectPath (Pattern)
open MatrixEval.RejectRoot (root)
open Row.Rejection.Probe
open private Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.ex
  Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.conj
  Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.domain
  Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.first
  Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.neg
  Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.imp
  Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.all
  Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.bot
  Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.payload
  Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.translated
  from Hub.RejectPath
namespace Root
variable {Y W V : Fin n} {u v' : Pattern}

def fixed : Pattern → Bool
  | .node l r => fixed l && fixed r
  | .lit _ => true
  | _ => false

theorem rehole (h : Logic.Read Γ X Y Z W u a) (c : fixed u = true)
    (b : Fin n) : Logic.Read Γ b b b b u a := by
  induction h with
  | x | y | z | w => simp [fixed] at c
  | lit t => exact .lit t
  | pair l r g _ _ ih jh =>
    rw [fixed,Bool.and_eq_true] at c
    exact .pair l r g (ih c.1) (jh c.2)

inductive Layer : (Pattern → Pattern) → Prop where
  | itself : Layer id
  | left {C : Pattern → Pattern} {t : Pattern} :
      Layer C → fixed t = true → Layer (fun p => .node (C p) t)
  | right {C : Pattern → Pattern} {t : Pattern} :
      fixed t = true → Layer C → Layer (fun p => .node t (C p))

theorem Layer.expose {C : Pattern → Pattern} (stack : Layer C)
    (na : Pf Γ (number a) 0) (read : Logic.Read Γ X Y Z W (C u) a) :
    ∃ b, Pf Γ (number b) 0 ∧ Logic.Read Γ X Y Z W u b ∧ Logic.Read Γ b b b b (C .x) a := by
  induction stack generalizing a with
  | itself => exact ⟨a,na,read,.x⟩
  | left _ closed ih =>
    cases read with
    | pair nx ny p l r =>
      obtain ⟨b,nb,r₁,r₂⟩ := ih nx l
      exact ⟨b,nb,r₁,.pair nx ny p r₂ (rehole r closed b)⟩
  | right closed _ ih =>
    cases read with
    | pair nx ny p l r =>
      obtain ⟨b,nb,r₁,r₂⟩ := ih ny r
      exact ⟨b,nb,r₁,.pair nx ny p (rehole l closed b) r₂⟩

open MatrixEval.RejectRoot (domain first conj neg imp bot translated payload)
def guard := domain ArithmeticPath.canonical first
def shell (p : Pattern) := Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.ex (conj guard p)
def code (i : Nat) := root ArithmeticPath.canonical i
def part (i : Nat) := translated ArithmeticPath.canonical i

theorem guardFixed : fixed guard = true := by decide +kernel

private theorem negate {C : Pattern → Pattern} (l : Layer C) :
    Layer (fun p => neg (C p)) :=
  .right (t:=.lit 7) rfl (.left (t:=bot) l rfl)

theorem outer : Layer shell :=
  negate (.right (t:=.lit 9) rfl (negate (negate
    (.right (t:=.lit 7) rfl (.right guardFixed (negate .itself))))))

theorem size : ∀ i : Fin 11, Logic.valid (code i) = true ∧
    Logic.compound (code i) = true ∧ Logic.cost (code i) ≤ 8192 := by
  decide +kernel

end Root

end Q5Bounds.Frontend.SetProof.Prepared.Comparison
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteComparisonShell

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteComparisonCapacity
section


/-! # Weighted depth of the numerical comparison

The generated polynomial cap uses its arguments unequally. Counting
eight levels for a left arithmetic argument and eleven for a right one
gives thirty-five and thirty-eight for the full cap. This keeps the
whole translated header under the existing 2000-level test allowance.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open GraphKit (depth depth_rename)
open MatrixEval (P E)
open MatrixEval.Coding (pair)
open MatrixEval.Table (testTerms testFormulas one row)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Stage Fits Small initial start done)
open Row.Rejection.Probe.Calc (Tree)
open Strong (Pf pad carry ap get)
open private Line.rename_comp from Hub.ClassCost
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {X x r y w L l c M Z a i h b T D U v s j B : Fin n}

namespace Root
open MatrixEval.RejectPath (Pattern)
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open MatrixEval (Arg)
open MatrixEval.Limited (bound)
open SetArithmetic (Slots)
open GraphKit (depth_ex depth_and)
open Row.Rejection.Probe
open private LaverWA0.SetArithmetic.Slots.up from Q5Bounds.Theory.Arithmetic
open private Search.Reflection.reindex from Hub.CodeCheckSuccessor
local notation "S" => ArithmeticPath.canonical

def equationExpr : E := pair (.var 9)
  (pair (pair (.lit 0) ((shell .x).read (E.var 10) (.lit 0) (.lit 0) (.lit 0))) (.var 11))

def weight : E → Nat
  | .var _ => 13
  | .lit i => 13+5*i
  | .bin _ a b => max 165 (max (weight a+35) (weight b+38))

theorem exactWeight : weight equationExpr = 1973 := by decide +kernel

variable {B₀ : SortContext sig} {j k : Nat} {p q : Arg B₀}

private def Budget (p : Arg B₀) (j : Nat) :=
  ∀ ⦃m : Nat⦄ (s : Slots B₀ [] m) (x : Fin m),
    depth (SetArithmetic.graph S s x p) ≤ j

private theorem Budget.step (h : Budget p j) :
    Budget (MatrixEval.Limited.succ p) (max 13 (j+5)) := by
  intro m s x
  rw [MatrixEval.Limited.succ,SetArithmetic.graph]
  change depth (ex (andF _ _)) ≤ _
  rw [depth_ex,depth_and,depth_rename]
  have l := h s.up 0
  have b : depth ArithmeticPath.canonical.succ = 7 := by decide +kernel
  omega

private theorem Budget.sum (l : Budget p j) (r : Budget q k) :
    Budget (MatrixEval.Limited.plus p q) (max 89 (max (j+8) (k+11))) := by
  intro m s x
  rw [MatrixEval.Limited.plus,SetArithmetic.graph]
  change depth (ex (ex (andF _ (andF _ _)))) ≤ _
  rw [depth_ex,depth_ex,depth_and,depth_and,depth_rename]
  have a := l s.up.up 1
  have b := r s.up.up 0
  have c : depth ArithmeticPath.canonical.add = 77 := by decide +kernel
  omega

private theorem Budget.prod (l : Budget p j) (r : Budget q k) :
    Budget (MatrixEval.Limited.times p q) (max 141 (max (j+8) (k+11))) := by
  intro m s x
  rw [MatrixEval.Limited.times,SetArithmetic.graph]
  change depth (ex (ex (andF _ (andF _ _)))) ≤ _
  rw [depth_ex,depth_ex,depth_and,depth_and,depth_rename]
  have a := l s.up.up 1
  have b := r s.up.up 0
  have c : depth ArithmeticPath.canonical.mul = 129 := by decide +kernel
  omega

private theorem ceilingNum (j : Nat) :
    Budget (B₀:=B₀) (MatrixEval.Limited.succ (MatrixEval.Limited.numeral j)) (13+5*j) := by
  induction j with
  | zero =>
    have h : Budget (B₀:=B₀) (MatrixEval.Limited.numeral 0) 2 := by
      intro m s x
      rw [MatrixEval.Limited.numeral,SetArithmetic.graph,depth_rename]
      decide +kernel
    exact h.step
  | succ j ih =>
    intro m s x
    rw [MatrixEval.Limited.numeral]
    exact (ih.step s x).trans (by omega)

private theorem budget {s : Slots B₀ [] m} {f : Fin m → Fin n} {ρ : Nat → Arg B₀} {p : E}
    (g : Tree Γ s f ρ p x k) : Budget (bound ρ p) (weight p) := by
  induction g with
  | reg h _ =>
    obtain ⟨i,e,_⟩ := h
    rw [bound,e,weight]
    have u : Budget (B₀:=B₀) (.bvar i) 0 := by
      intro m s x
      rw [SetArithmetic.graph]
      rfl
    exact u.step
  | lit _ _ _ => exact ceilingNum _
  | binary _ _ _ _ l r =>
    rw [bound,weight]
    have t := ((l.prod l).sum (r.prod r)).sum ((l.prod r).sum (l.sum r))
    intro m s x
    exact (t.step s x).trans (by omega)

theorem ceilingBound {s : Slots B₀ [] m} {f : Fin m → Fin n} {ρ : Nat → Arg B₀}
    {p : E} (g : Tree Γ s f ρ p x k) :
    depth (Calc.ceiling s f (bound ρ p)) ≤ weight p :=
  budget g (Search.Reflection.reindex s f).up 0

end Root

end Q5Bounds.Frontend.SetProof.Prepared.Comparison
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteComparisonCapacity

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteComparisonReplay
section



/-! # Replay a parsed one-hole header as an arithmetic expression

The parser supplied all numeral and pairing facts at hypotheses.
Their height-zero derivations are just assumptions under context maps.
This lets the replay use the arithmetic fragment's smaller rank bound.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open GraphKit (depth depth_rename)
open MatrixEval (P E)
open MatrixEval.Coding (pair)
open MatrixEval.Table (testTerms testFormulas one row)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Stage Fits Small initial start done)
open Row.Rejection.Probe.Calc (Tree)
open Strong (Pf pad carry ap get)
open private Line.rename_comp from Hub.ClassCost
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {X x r y w L l c M Z a i h b T D U v s j B : Fin n}

namespace Root
open MatrixEval.RejectPath (Pattern)
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open Row.Rejection.Probe
open SetArithmetic (Slots)

theorem initialFact {q : HF.Formula n} {k : Nat} (a : Pf Γ q 0) : AddSeed.Pf Γ q k :=
  a.arithmetic

def levels : Pattern → Nat
  | .node l r => max (levels l) (levels r) + 1
  | _ => 0

def unary : Pattern → Bool
  | .lit k => decide (k ≤ 31)
  | .x => true
  | .node l r => unary l && unary r
  | _ => false

def variableBody (p : Pattern) :=
  p.read (E.var 10) (.lit 0) (.lit 0) (.lit 0)

theorem formulaTest : unary (shell .x) = true ∧ levels (shell .x) = 47 := by
  decide +kernel

variable {B₀ : SortContext sig} {t : Stage B₀ m}
  {f : Fin m → Fin n} {p : Pattern} {k : Nat}

theorem replay (reg : Row.Rejection.Flag.Register t f 10 b)
    (na : Pf Γ (number a) 0)
    (read : Logic.Read Γ b b b b p a) (use : unary p = true) (w : levels p ≤ k) :
    Tree Γ t.slots f t.reg (variableBody p) a k := by
  induction read generalizing k with
  | x => exact .reg reg (initialFact na)
  | y | z | w => simp [unary] at use
  | lit num =>
    rw [unary,decide_eq_true_eq] at use
    exact .lit (initialFact na) use (initialFact num)
  | pair nx ny pr _ _ ih jh =>
    rw [unary,Bool.and_eq_true] at use
    rw [levels] at w
    cases k with
    | zero => omega
    | succ k =>
      exact .node (initialFact na) (initialFact pr) (ih nx use.1 (by omega))
        (jh ny use.2 (by omega))

theorem formTree (reg : Row.Rejection.Flag.Register t f 10 b)
    (na : Pf Γ (number a) 0) (read : Logic.Read Γ b b b b (shell .x) a) :
    Tree Γ t.slots f t.reg (variableBody (shell .x)) a 47 :=
  replay reg na read formulaTest.1 formulaTest.2.le

end Root

end Q5Bounds.Frontend.SetProof.Prepared.Comparison
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteComparisonReplay

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteComparisonValue
section



/-! # Pair-expression values up to the weighted depth of a root

A long expression still has a small derivation height. Its guard is
the independent weighted bound proved for that actual expression.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open GraphKit (depth depth_rename)
open MatrixEval (P E)
open MatrixEval.Coding (pair)
open MatrixEval.Table (testTerms testFormulas one row)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Stage Fits Small initial start done)
open Row.Rejection.Probe.Calc (Tree)
open Strong (Pf pad carry ap get)
open private Line.rename_comp from Hub.ClassCost
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {X x r y w L l c M Z a i h b T D U v s j B : Fin n}

namespace Root
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open MatrixEval (Arg shift)
open MatrixEval.Limited (bound graph wks exLt top prev operation)
open Row.Rejection.Probe
open SetArithmetic (Slots)
open Calc (cost test Value ScanValue)
open private Row.Rejection.Probe.Calc.sameRead Row.Rejection.Probe.Calc.testBvar
  from Hub.CodeRowTrailEnter

variable {B₀ : SortContext sig} {e k : Nat} {z : Fin n}
  {s : Slots B₀ [] m} {f : Fin m → Fin n} {ρ : Nat → Arg B₀}
  {α β : E}

def simple : E → Prop
  | .bin .pair a b => simple a ∧ simple b
  | .bin _ _ _ => False
  | _ => True

private theorem wide (A : Base Γ) (h : Tree Γ s f ρ α x k)
    (simpOp : simple α) (small : weight α ≤ 1980) : ScanValue Γ s f ρ α x (cost k) := by
  induction k generalizing B₀ m x α with
  | zero => exact ScanValue.small (h.value A (by decide)) le_rfl
  | succ k ih =>
    cases h with
    | reg h nx =>
      obtain ⟨i,e,g⟩ := h
      exact ScanValue.small (Value.register A _ i e g nx) (by unfold cost;omega)
    | lit nx hj t => exact ScanValue.small (Value.literal A hj nx t) (by unfold cost;omega)
    | @binary y z _ u v _ o nx eq l r =>
      cases o with
      | mul | add => exact False.elim simpOp
      | pair =>
        rw [weight] at small
        have left := ih (l.push x) simpOp.1 (by omega)
        have right := ih ((r.push x).push y) simpOp.2 (by omega)
        have sz := (ceilingBound (Tree.node nx eq l r)).trans small
        have a := ScanValue.fromRow .pair (s:=s) (f:=f) (ρ:=ρ) A nx eq left right
          (sz.trans (by decide))
        exact ⟨nx,a.size, AddSeed.pad a.guard (by unfold cost;omega), a.body.pad (by unfold cost;omega)⟩

theorem check (A : Base Γ) (l : Tree Γ s f ρ α x 0) (r : Tree Γ s f ρ β x k)
    (simpOp : simple β) (small : weight β ≤ 1980) (hk : k ≤ 2000) :
    Fits Γ (test s f (MatrixEval.Limited.compareAt ρ α β false)) (2^230) := by
  have t : Fits Γ (test s.bind.bind (Fin.cases x (Fin.cases x f))
      (.equal prev top)) 84 := by
    rw [MatrixEval.Limited.prev,MatrixEval.Limited.top,Row.Rejection.Probe.Calc.testBvar]
    have e := A.facts.data.basis.env
    exact Row.Rejection.Probe.Calc.sameRead e (AddSeed.pad (e.refl x) (by decide))
  exact ((l.value A (by decide)).into ((wide A (r.push x) simpOp small).into t)).pad
    (by unfold cost;omega)

end Root

end Q5Bounds.Frontend.SetProof.Prepared.Comparison
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteComparisonValue

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteComparisonPositive
section




/-! # The positive half of the uniform numerical request -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open GraphKit (depth depth_rename)
open MatrixEval (P E)
open MatrixEval.Coding (pair)
open MatrixEval.Table (testTerms testFormulas one row)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Stage Fits Small initial start done)
open Row.Rejection.Probe.Calc (Tree)
open Strong (Pf pad carry ap get)
open private Line.rename_comp from Hub.ClassCost
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {X x r y w L l c M Z a i h b T D U v s j B : Fin n}

def positive (X : Fin n) := rename (fun _ => X) (Line.searchF MatrixEval.check)

theorem positiveMap (g : Fin n → Fin m) :
    rename g (positive X) = positive (g X) := by
  rw [positive,Line.rename_comp]
  rfl

theorem positiveDepth (X : Fin n) : depth (positive X) ≤ 2^245 := by
  rw [positive,depth_rename]
  have a := Search.positiveCost
  apply (Line.ScreenDepth.search_depth MatrixEval.check).trans
  omega

end Q5Bounds.Frontend.SetProof.Prepared.Comparison
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteComparisonPositive
