import Hub.CodeRowBinderAlignVariables
import Hub.CodeHistoryAgreementPaid
import Hub.CodeRowTrailEnter
import Hub.CodeRowUnarySubstDecode
import Hub.CodeRowLogicSpecialKind
import Hub.CodeRowReportRequest
import Hub.CodeRowUnaryLookupTag
import Hub.CodeRowTrailProof

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteComparisonDeny
section



/-! # The two tests that refer to the same arithmetic matrix

An alleged discrepancy can choose its own finite search limit. The value
in register one is the old input, so both tests begin from precisely the
slots used to parse the request.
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

open MatrixEval.RejectRoot.Numeric (bad combined missing)
open Row.Rejection (searchSmall)
open Row.Rejection
open Row.Recognize (rejectAt)
open MatrixEval.RejectPath.Unary (full)

def inner := (Trail.initial.push 9).push 10
def split (X x r w L : Fin n) : Fin 5 → Fin n := Fin.cases r (Fin.cases x (three L w X))

theorem noReport (no : Pf Γ ((rejectAt X).imp .bot) 24)
    (nw : Pf Γ (number w) 512) (nL : Pf Γ (number L) 512)
    (h : Fits Γ (Trail.initial.view (three L w X) MatrixEval.reject) d) :
    Pf Γ .bot (max d 512+73) := by
  have small : depth (rejectAt X) ≤ 2^245 := by
    rw [rejectAt,depth_rename]
    exact searchSmall
  have report := Trail.search nw nL h
  exact pad (ap no (report small)) (by omega)

theorem noMismatch (no : Pf Γ ((rejectAt X).imp .bot) 24)
    (nw : Pf Γ (number w) 512) (nL : Pf Γ (number L) 512)
    (h : Fits Γ (Trail.initial.view (three L w X) MatrixEval.compareRoot) d) :
    Pf Γ .bot (max d 512+75) := by
  have g := Stage.right (u:=Trail.initial) (f:=three L w X)
    (q:=MatrixEval.compareRoot) combined h
  exact pad (noReport no nw nL g) (by omega)

def equation := P.eq (.var 1) (pair (.var 9) (.var 10))

private theorem splitEq (A : Base Γ) (nX : AddSeed.Pf Γ (number X) 512)
    (nx : AddSeed.Pf Γ (number x) 512) (nr : AddSeed.Pf Γ (number r) 512)
    (e : AddSeed.Pf Γ (pairF x r X) 48) :
    Fits Γ (inner.view (split X x r w L) equation) (2^230) := by
  have left : Tree Γ inner.slots (split X x r w L) inner.reg (.var 1) X 0 :=
    .reg ⟨.there (.there (.there (.there .here))),rfl,rfl⟩ nX
  have right : Tree Γ inner.slots (split X x r w L) inner.reg (pair (.var 9) (.var 10)) X 1 :=
    .node nX e (.reg ⟨.there .here,rfl,rfl⟩ nx) (.reg ⟨.here,rfl,rfl⟩ nr)
  exact Tree.checkEq (t:=inner) A left right
    (AddSeed.pad (A.facts.data.basis.env.refl X) (by decide)) (by decide) (by decide)

theorem noMissing (A : Base Γ) (no : Pf Γ ((rejectAt X).imp .bot) 24)
    (nw : Pf Γ (number w) 512) (nL : Pf Γ (number L) 512)
    (nX : AddSeed.Pf Γ (number X) 512) (nx : AddSeed.Pf Γ (number x) 512)
    (nr : AddSeed.Pf Γ (number r) 512) (e : AddSeed.Pf Γ (pairF x r X) 48)
    (sx : Small Γ L x (2^230)) (sr : Small Γ L r (2^230))
    (h : Fits Γ (inner.view (split X x r w L) missing) d) :
    Pf Γ .bot (max d (2^230)+232) := by
  have l := start L w X
  have t := Stage.both (u:=inner) (f:=split X x r w L) (p:=equation) (q:=missing)
    (splitEq (L:=L) (w:=w) A nX nx nr e) h
  have u := Stage.pick (j:=10) (p:=.both equation missing) (l.push x 9) sr t
  have v := Stage.pick (j:=9) (p:=.ex 10 (.both equation missing)) l sx u
  have z := Stage.right (u:=Trail.initial) (f:=three L w X) (q:=bad) full v
  have b := Stage.left (u:=Trail.initial) (f:=three L w X) (p:=combined)
    MatrixEval.compareRoot z
  exact pad (noReport no nw nL b) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteComparisonDeny

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveRequest
section



/-! # Opening the request at the positive comparison

The request specifies its second component r and hides the first under
a single guarded existential. Read the arithmetic graph on that exact
witness, then pass both components to the comparison.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF)
open Source.Forcing.Arithmetic.Test.Definable (pairAt head)
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_and depth_rename)
open Strong (Pf K pad get carry extra fit)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail
open DecoderArithmetic.Path (guard)
open private Line.rename_comp Line.rename_ex Line.rename_and Line.rename_number Line.rename_pair
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Q : HF.Formula n}
  {X x r z a u t y p : Fin n}

theorem withRequest (A : Base Γ) (h : Pf Γ (pairAt Line.requestRoot X r) 144)
    (sm : depth Q ≤ 2^245)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {l : Fin n → Fin m}, Force.extend l Γ Δ →
      ∀ x, Pf Δ (number x) 0 → Pf Δ (pairF x (l r) (l X)) 0 → Pf Δ (rename l Q) d) :
    Pf Γ Q (d+2^226) := by
  let S := Native.pair X.succ 0 r.succ
  let H := guard S
  have sz : depth H ≤ 800 := by
    change depth (guard (ex (andF (.eq 0 X.succ.succ) (Pairs.inside 1 r.succ.succ 0)))) ≤ _
    simp only [DecoderArithmetic.Path.guard,Pairs.inside,depth_and,depth_ex,depth,
      Row.MP.Tag.size,DecoderLookup.numberDepth]
    decide
  have body : Pf (H :: Γ) Q (d+7000+96) := by
    refine Native.take (P:=S) (get List.mem_cons_self) sz
      (by unfold price Row.K; omega) ?_
    intro Δ e nx hx
    let j := Force.comp (Force.addContext Γ H) e
    let R := pairF 0 r.succ X.succ
    let k := Force.addContext Δ R
    let w := Force.addContext Δ S
    have p := Pairs.readPair (x:=0) (v:=X.succ) (y:=r.succ)
      (A.map (Force.comp j w)) (AddSeed.get List.mem_cons_self)
    have v := (p.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof hx
    have q := go (Force.comp j k) 0 (extra _ nx) (get List.mem_cons_self)
    exact pad (q.inlineProof v) (by omega)
  exact pad (body.inlineProof h) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveRequest

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveInput
section


/-! # Arithmetic data at the positive root comparison

The input X is s 1 and the proof code r is s 5. The two parse checks give
X = J(x,r), r = J(J(z,a),u). The comparison consumes truth of a on the
empty assignment ν. At this point the parser has imposed no test on z.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF)
open Source.Forcing.Arithmetic.Test.Definable (pairAt head)
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_and depth_rename)
open Strong (Pf K pad get carry extra fit)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail
open DecoderArithmetic.Path (guard)
open private Line.rename_comp Line.rename_ex Line.rename_and Line.rename_number Line.rename_pair
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Q : HF.Formula n}
  {X x r z a u t y p : Fin n}

open Row.MP (sat satMap)
variable {s : Fin 6 → Fin n} {G : HF.Formula 1} {ν : Fin n}

structure Input (Γ : List (HF.Formula n)) (G : HF.Formula 1) (s : Fin 6 → Fin n)
    (x z p u a ν : Fin n) : Prop where
  book : Tag.Book Γ G s
  nx : Pf Γ (number x) 0
  nz : Pf Γ (number z) 0
  np : Pf Γ (number p) 0
  nu : Pf Γ (number u) 0
  na : Pf Γ (number a) 0
  nν : Pf Γ (number ν) 0
  zero : Pf Γ (empty ν) 0
  request : Pf Γ (pairF x (s 5) (s 1)) 0
  lower : Pf Γ (pairF z a p) 0
  upper : Pf Γ (pairF p u (s 5)) 0
  sat : Pf Γ (sat (s 2) (s 3) a ν) 0

theorem Input.map {Δ : List (HF.Formula m)} {g : Fin n → Fin m}
    (v : Input Γ G s x z p u a ν) (j : Force.extend g Γ Δ) :
    Input Δ G (g ∘ s) (g x) (g z) (g p) (g u) (g a) (g ν) := by
  have h := carry j v.sat
  rw [satMap] at h
  exact ⟨v.book.map j, Row.MP.numMap j v.nx, Row.MP.numMap j v.nz, Row.MP.numMap j v.np,
    Row.MP.numMap j v.nu, Row.MP.numMap j v.na, Row.MP.numMap j v.nν, carry j v.zero,
    Row.MP.Tag.mapPair j v.request, Row.MP.Tag.mapPair j v.lower, Row.MP.Tag.mapPair j v.upper, h⟩

end Q5Bounds.Frontend.SetProof.Prepared.Comparison
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveInput

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteComparisonLink
section





/-! # Sending the parsed sentence back to the comparison test

Register 10 receives the actual hole of the parsed shell. The arithmetical
comparison must now see the very same input as the decoder. Consequently a
mismatch on this pair of codes, at any sufficiently large finite limit,
contradicts the denial of the rejection search.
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
open MatrixEval.RejectRoot.Numeric (mismatch)
open Row.Rejection.Probe

variable {σ : Fin 6 → Fin n} {G : HF.Formula 1} {ν z p u : Fin n}

def linkStage := inner.push 11
def linkSlots (X x b u w L : Fin n) : Fin 6 → Fin n :=
  Fin.cases u (Comparison.split X x b w L)
def question := mismatch ArithmeticPath.canonical
def sameInput := P.eq (.var 1) equationExpr

private theorem simpleBody (t : Pattern) : simple (variableBody t) := by
  induction t with
  | node _ _ l r => exact ⟨l,r⟩
  | _ => trivial

theorem same (B : Input Γ G σ x z p u a ν)
    (zero : AddSeed.Pf Γ (numeralF z 0) 0)
    (tree : Logic.Read Γ b b b b (shell .x) a) (w L : Fin n) :
    Fits Γ (linkStage.view (linkSlots (σ 1) x b u w L) sameInput) (2^230+48) := by
  let N := number (σ 1)
  let R := number (σ 5)
  let Δ := R :: N :: Γ
  have e := Force.comp (Force.addContext Γ N) (Force.addContext (N :: Γ) R)
  have C := B.map e
  let f := linkSlots (σ 1) x b u w L
  have na : AddSeed.Pf Δ N 512 := AddSeed.get (.tail _ List.mem_cons_self)
  have nr : AddSeed.Pf Δ R 512 := AddSeed.get List.mem_cons_self
  have right := formTree (t:=linkStage) (f:=f) ⟨.there .here,rfl,rfl⟩ C.na (tree.map e)
  have left : Tree Δ linkStage.slots f linkStage.reg (.var 1) (σ 1) 0 :=
    .reg ⟨.there (.there (.there (.there (.there .here)))),rfl,rfl⟩ na
  have c : Tree Δ linkStage.slots f linkStage.reg equationExpr (σ 1) 50 :=
    .node na (initialFact C.request)
      (.reg ⟨.there (.there .here),rfl,rfl⟩ (initialFact C.nx))
      (.node nr (initialFact C.upper)
        (.node (initialFact C.np) (initialFact C.lower)
          (.lit (initialFact C.nz) (by decide) (AddSeed.extra R (AddSeed.extra N
            (AddSeed.pad zero (by decide))))) right)
        (.reg ⟨.here,rfl,rfl⟩ (initialFact C.nu)))
  have simpleExpr : simple equationExpr := ⟨trivial,⟨trivial,simpleBody (shell .x)⟩,trivial⟩
  have stamp := check (s:=linkStage.slots) (f:=f) (ρ:=linkStage.reg) C.book.basis left c simpleExpr (by rw [exactWeight];decide) (by decide)
  intro small
  exact pad (((stamp small).inlineProof (Strong.extra N B.book.root)).inlineProof B.book.num) (by decide)

theorem noLink (B : Input Γ G σ x z p u a ν)
    (zero : AddSeed.Pf Γ (numeralF z 0) 0)
    (tree : Logic.Read Γ b b b b (shell .x) a)
    (nw : Pf Γ (number w) 512) (nL : Pf Γ (number L) 512)
    (sx : Small Γ L x (2^230)) (sb : Small Γ L b (2^230)) (su : Small Γ L u (2^230))
    (bad : Fits Γ (linkStage.view (linkSlots (σ 1) x b u w L) question) d) :
    Pf Γ .bot (max d (2^230)+327) := by
  let tail := P.both sameInput question
  have e := same B zero tree w L
  have r := Stage.both (u:=linkStage) (f:=linkSlots (σ 1) x b u w L)
    (p:=sameInput) (q:=question) e bad
  have lim := start L w (σ 1)
  have t := Stage.pick (j:=11) (p:=tail) ((lim.push x 9).push b 10) su r
  have q := Stage.pick (j:=10) (p:=.ex 11 tail) (lim.push x 9) sb t
  have v := Stage.pick (j:=9) (p:=.ex 10 (.ex 11 tail)) lim sx q
  exact pad (noMismatch B.book.no nw nL v) (by omega)

end Root

end Q5Bounds.Frontend.SetProof.Prepared.Comparison
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteComparisonLink

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteComparisonTables
section


/-! # Reading the row forced by either rejection test

The two tests share the allocation of a radius, length, coded product
and modulus. A table satisfying the local rules must contain the row
for the original question. Otherwise its negative literal completes
the very same bounded rejection test used when parsing the request.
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

namespace Index
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open Row.Rejection.Probe

open MatrixEval.RejectRoot.Numeric (rules missing)

variable {σ : Fin 6 → Fin n} {G : HF.Formula 1} {ν z p u R : Fin n}
   {B₀ : SortContext sig} {t : Stage B₀ m} {f : Fin m → Fin n}

def stage (t : Stage B₀ m) := (((t.push 14).push 2).push 3).push 4
def cells (f : Fin m → Fin n) (R l c M : Fin n) : Fin (m+4) → Fin n :=
  Fin.cases M (Fin.cases c (Fin.cases l (Fin.cases R f)))
def four (p : P) := P.ex 14 (.ex 2 (.ex 3 (.ex 4 p)))

structure Room (Γ : List (HF.Formula n)) (L R l c M : Fin n) : Prop where
  radius : Small Γ L R (2^230)
  len : Small Γ L l (2^230)
  val : Small Γ L c (2^230)
  mod : Small Γ L M (2^230)

theorem Room.map (q : Room Γ L R l c M) (e : Force.extend g Γ Δ) :
    Room Δ (g L) (g R) (g l) (g c) (g M) :=
  ⟨q.radius.map e, q.len.map e, q.val.map e, q.mod.map e⟩

theorem pack {p : P} (h : t.Limit f L) (r : Room Γ L R l c M)
    (q : Fits Γ ((stage t).view (cells f R l c M) p) d) :
    Fits Γ (t.view f (four p)) (max d (2^230)+240) := by
  have h₁ := h.push R 14
  have h₂ := h₁.push l 2
  have h₃ := h₂.push c 3
  have a := Stage.pick (j:=4) (p:=p) h₃ r.mod q
  have b := Stage.pick (j:=3) (p:=.ex 4 p) h₂ r.val a
  have v := Stage.pick (j:=2) (p:=.ex 3 (.ex 4 p)) h₁ r.len b
  exact (Stage.pick (j:=14) (p:=.ex 2 (.ex 3 (.ex 4 p))) h r.radius v).pad (by omega)

private theorem last {q r : P}
    (h : Fits Γ (t.view f q) d)
    (bad : Fits ((t.view f r).imp .bot :: Γ) (t.view f (.both q (.neg r))) (d+24) →
      Pf ((t.view f r).imp .bot :: Γ) .bot (max d (2^230)+1024)) :
    Fits Γ (t.view f r) (max d (2^230)+1034) := by
  let a := (t.view f r).imp .bot
  have p : Fits (a :: Γ) (t.view f q) d := fun i => Strong.extra a (h i)
  have b : Fits (a :: Γ) (t.view f (.neg r)) d := done (get List.mem_cons_self)
  have w := bad ((Stage.both (u:=t) (f:=f) (p:=q) (q:=.neg r) p b).pad (by omega))
  intro sz
  refine w.impI.classical.enlarge ?_ le_rfl
  simp only [price,depth,Strong.K]
  omega

def allowance := P.lt (MatrixEval.Table.plus (.lit 1) (.var 9)) (.var 14)
def valid := MatrixEval.Table.row 1 (.lit 1) (.lit 0) (.var 9)
def root := P.lt (MatrixEval.Table.plus (MatrixEval.Table.plus (.lit 0) (.var 9)) (.var 10)) (.var 14)
def oneIn := P.lt (.lit 1) (.var 14)
def matchRow := MatrixEval.Table.row 1 (.lit 0) (.var 9) (.var 10)
def compat := MatrixEval.RejectRoot.Numeric.Emit.check ArithmeticPath.canonical
def tested := stage inner
def matched := stage Root.linkStage

def index (X x r w L R l c M : Fin n) := cells (split X x r w L) R l c M
def link (X x b u w L R l c M : Fin n) := cells (Root.linkSlots X x b u w L) R l c M

theorem validity (B : Input Γ G σ x z p u a ν)
    (nw : Pf Γ (number w) 512) (nL : Pf Γ (number L) 512)
    (sx : Small Γ L x (2^230)) (sr : Small Γ L (σ 5) (2^230))
    (room : Room Γ L R l c M)
    (wide : Fits Γ (tested.view (index (σ 1) x (σ 5) w L R l c M) allowance) (2^230))
    (test : Fits Γ (tested.view (index (σ 1) x (σ 5) w L R l c M) rules) d) :
    Fits Γ (tested.view (index (σ 1) x (σ 5) w L R l c M) valid) (max d (2^230)+1034) := by
  let f := index (σ 1) x (σ 5) w L R l c M
  let D := (tested.view f valid).imp .bot
  refine last (t:=tested) (f:=f) (q:=rules) (r:=valid) test ?_
  intro miss
  have i := Force.addContext Γ D
  let W := P.both allowance (.both rules (.neg valid))
  have all := Stage.both (u:=tested) (f:=f) (p:=allowance) (q:=.both rules (.neg valid))
    (Γ:=D::Γ) (d:=2^230) (fun sz => Strong.extra D (wide sz)) miss
  have limit : inner.Limit (split (σ 1) x (σ 5) w L) L :=
    ((start L w (σ 1)).push x 9).push (σ 5) 10
  have out := pack (p:=W) limit (room.map i) all
  let N := number (σ 1)
  let J := number (σ 5)
  have ctx := Force.comp i (Force.comp (Force.addContext (D :: Γ) N)
    (Force.addContext (N::D::Γ) J))
  have A := B.map ctx
  have w' : Fits (J::N::D::Γ) (inner.view (split (σ 1) x (σ 5) w L) missing)
      (max (max (2^230) (d+24)+24) (2^230)+240) :=
    fun sz => Strong.extra J (Strong.extra N (out sz))
  have fail := noMissing (x:=x) (r:=σ 5) (X:=σ 1) (w:=w) (L:=L)
    A.book.basis A.book.no (Row.MP.numMap ctx nw) (Row.MP.numMap ctx nL)
    (AddSeed.get (.tail _ List.mem_cons_self)) A.nx.arithmetic (AddSeed.get List.mem_cons_self)
    A.request.arithmetic (sx.map ctx) (sr.map ctx) w'
  exact pad ((fail.inlineProof (Strong.extra N (Strong.extra D B.book.root))).inlineProof
    (Strong.extra D B.book.num)) (by omega)

theorem agreement (B : Input Γ G σ x z p u a ν)
    (zero : AddSeed.Pf Γ (numeralF z 0) 0)
    (tree : Logic.Read Γ b b b b (Root.shell .x) a)
    (nw : Pf Γ (number w) 512) (nL : Pf Γ (number L) 512)
    (sx : Small Γ L x (2^230)) (sb : Small Γ L b (2^230)) (su : Small Γ L u (2^230))
    (room : Room Γ L R l c M)
    (one : Fits Γ (matched.view (link (σ 1) x b u w L R l c M) oneIn) (2^230))
    (wide : Fits Γ (matched.view (link (σ 1) x b u w L R l c M) root) (2^230))
    (test : Fits Γ (matched.view (link (σ 1) x b u w L R l c M) compat) d) :
    Fits Γ (matched.view (link (σ 1) x b u w L R l c M) matchRow) (max d (2^230)+1034) := by
  let f := link (σ 1) x b u w L R l c M
  let D := (matched.view f matchRow).imp .bot
  refine last (t:=matched) (f:=f) (q:=compat) (r:=matchRow) test ?_
  intro miss
  have i := Force.addContext Γ D
  let W := P.both oneIn (.both root (.both compat (.neg matchRow)))
  have first := Stage.both (u:=matched) (f:=f) (p:=root) (q:=.both compat (.neg matchRow))
    (Γ:=D::Γ) (d:=2^230) (fun sz => Strong.extra D (wide sz)) miss
  have all := Stage.both (u:=matched) (f:=f) (p:=oneIn) (q:=.both root (.both compat (.neg matchRow)))
    (Γ:=D::Γ) (d:=2^230) (fun sz => Strong.extra D (one sz)) first
  have limit : Root.linkStage.Limit (Root.linkSlots (σ 1) x b u w L) L :=
    (((start L w (σ 1)).push x 9).push b 10).push u 11
  have out := pack (p:=W) limit (room.map i) all
  exact pad (Root.noLink (B.map i) (AddSeed.extra D zero) (tree.map i) (Strong.extra D nw)
    (Strong.extra D nL) (sx.map i) (sb.map i) (su.map i) out) (by omega)

end Index

end Q5Bounds.Frontend.SetProof.Prepared.Comparison
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteComparisonTables

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteComparisonBit
section




/-! # Extracting actual divisibility from the root and validity tests

The proof chooses the addresses before testing the two rows. The same
arithmetic selector supplies both divisibility witnesses, even though
the queries use different expressions for their three coordinates.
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

namespace Index
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open Row.Rejection
open Row.Rejection.Probe.Logic.Special
open Row.MP.Witness.Reach.Pure (Mod Div)
open Counter (readBit Coordinate location divisor payload)
open private renameId from Hub.CodeSetBlock
open GraphKit (depth_and)

variable {σ : Fin 6 → Fin n} {G : HF.Formula 1} {ν z p u R t Y o a' : Fin n}
   {B₀ : SortContext sig} {st : Stage B₀ m} {f : Fin m → Fin n}
   {α β γ : E}

private theorem read (A : Base Γ) (sc : AddSeed.Pf Γ (successor v c) 0)
    (addr : Alignment.Address Γ 1 i z x y h r w) (md : Mod Γ M i t u B)
    (rc : Flag.Register st f 3 c) (rm : Flag.Register st f 4 M)
    (pp : Trail.Prepared st) (sp : Trail.Local (MatrixEval.Table.row 1 α β γ))
    (cz : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ → Coordinate Δ st f α z)
    (cx : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ → Coordinate Δ st f β x)
    (cy : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ → Coordinate Δ st f γ y)
    (src : Fits Γ (st.view f (MatrixEval.Table.row 1 α β γ)) d) :
    Pf Γ (Div B v) (max d (2^232)+8) := by
  let H := st.view f (MatrixEval.Table.row 1 α β γ)
  have sm : depth H ≤ 2^245 :=
    (pp.bound f _).trans (by unfold Trail.Local at sp;omega)
  let L := st.view f (.lt (Counter.location 1 α β γ) (.var 2))
  let q := st.view f (.ex 11 (payload (divisor (Counter.location 1 α β γ))))
  have h : Pf (H :: Γ) (andF L q) 0 := get List.mem_cons_self
  have sz : depth (andF L q) ≤ 2^245 := sm
  have cost : price (andF L q) ≤ Strong.K := by unfold price Strong.K; omega
  rw [depth_and] at sz
  have e := Force.addContext Γ H
  have lit := readBit (j:=1) (st:=st) (f:=f) (A.map e)
    (AddSeed.extra H sc) (addr.map e) (by decide) (md.map e) rc rm
    (cz e) (cx e) (cy e) (h.right cost) (by change depth q ≤ 2^245;omega)
  have q₀ : Pf (H::Γ) (Div B v) (2^232) := pad lit (by decide)
  have t : price (H.imp (Div B v)) ≤ Strong.K := by
    have := Row.MP.Witness.Reach.Pure.divSizeSmall B v
    simp only [price,Strong.K,depth]
    omega
  exact pad (((src sm).cut q₀).enlarge (max_le (max_le le_rfl t) le_rfl) le_rfl) (by omega)

theorem validDiv (A : Base Γ) (sc : AddSeed.Pf Γ (successor v c) 0)
    (addr : Alignment.Address Γ 1 i o z x h r Y) (md : Mod Γ M i t a' B)
    (one : Pf Γ (numeralF o 1) 24) (zero : Pf Γ (numeralF z 0) 24)
    (src : Fits Γ (tested.view (index X x u w L R l c M) valid) d) :
    Pf Γ (Div B v) (max d (2^232)+8) := by
  have prep : Trail.Prepared tested :=
    ((((((Trail.Prepared.start.push 9).push 10).push 14).push 2).push 3).push 4)
  have small : Trail.Local valid := by unfold Trail.Local; decide +kernel
  refine read (st:=tested) (f:=index X x u w L R l c M)
    (α:=.lit 1) (β:=.lit 0) (γ:=.var 9) A sc addr md
    ⟨.there .here,rfl,rfl⟩ ⟨.here,rfl,rfl⟩ prep small ?_ ?_ ?_ src
  · intro Δ e
    exact .lit (by have h := carry e one; rw [renameId] at h; exact h) (by decide)
  · intro Δ e
    exact .lit (by have h := carry e zero; rw [renameId] at h; exact h) (by decide)
  · exact fun _ => .reg ⟨.there (.there (.there (.there (.there .here)))),rfl,rfl⟩ (by decide)

theorem matchDiv (A : Base Γ) (sc : AddSeed.Pf Γ (successor v c) 0)
    (addr : Alignment.Address Γ 1 i z x b h r Y) (md : Mod Γ M i t a' B)
    (zero : Pf Γ (numeralF z 0) 24)
    (src : Fits Γ (matched.view (link X x b u w L R l c M) matchRow) d) :
    Pf Γ (Div B v) (max d (2^232)+8) := by
  have prep : Trail.Prepared matched :=
    (((((((Trail.Prepared.start.push 9).push 10).push 11).push 14).push 2).push 3).push 4)
  have small : Trail.Local matchRow := by unfold Trail.Local; decide +kernel
  refine read (st:=matched) (f:=link X x b u w L R l c M)
    (α:=.lit 0) (β:=.var 9) (γ:=.var 10) A sc addr md
    ⟨.there .here,rfl,rfl⟩ ⟨.here,rfl,rfl⟩ prep small ?_ ?_ ?_ src
  · intro Δ e
    exact .lit (by have h := carry e zero; rw [renameId] at h; exact h) (by decide)
  · exact fun _ => .reg ⟨.there (.there (.there (.there (.there (.there .here))))),rfl,rfl⟩ (by decide)
  · exact fun _ => .reg ⟨.there (.there (.there (.there (.there .here)))),rfl,rfl⟩ (by decide)

end Index

end Q5Bounds.Frontend.SetProof.Prepared.Comparison
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteComparisonBit

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteComparisonCheck
section


/-! # From a positive evaluation table to the actual search predicate

The matrix code replaces register one. First save the complete input
in register three. Check the original pair against that saved value
before overwriting register three with the table certificate.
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

def opened := ((Row.Rejection.Trail.initial.push 3).push 2).push 1
def scan := ((opened.push 2).push 3).push 4

def inputs (X x r w L : Fin n) : Fin 6 → Fin n :=
  Fin.cases x (Fin.cases r (Fin.cases X (three L w X)))

def cells (X x r w L l c M : Fin n) : Fin 9 → Fin n :=
  Fin.cases M (Fin.cases c (Fin.cases l (inputs X x r w L)))

theorem openedLimit (X x r w L : Fin n) : opened.Limit (inputs X x r w L) L :=
  (((start L w X).push X 3).push r 2).push x 1

theorem scanLimit (X x r w L l c M : Fin n) : scan.Limit (cells X x r w L l c M) L :=
  (((openedLimit X x r w L).push l 2).push c 3).push M 4

def success := MatrixEval.Table.f (.var 1) (pair (.var 0) (.lit 0)) one

def tests := P.both testTerms (.both testFormulas success)

theorem accept (sl : Small Γ L l (2^230)) (sc : Small Γ L c (2^230))
    (sm : Small Γ L M (2^230))
    (ready : Fits Γ (scan.view (cells X x r w L l c M) tests) d) :
    Fits Γ (opened.view (inputs X x r w L) MatrixEval.Table.accept) (max d (2^230)+180) := by
  have lim := openedLimit X x r w L
  have t := Stage.pick (j:=4) (p:=tests) ((lim.push l 2).push c 3) sm ready
  have v := Stage.pick (j:=3) (p:=.ex 4 tests) (lim.push l 2) sc t
  exact (Stage.pick (j:=2) (p:=.ex 3 (.ex 4 tests)) lim sl v).pad (by omega)

def header := P.eq (pair (.var 1) (.var 2)) (.var 3)

private theorem pairCheck (A : Base Γ)
    (nX : AddSeed.Pf Γ (number X) 512) (nx : AddSeed.Pf Γ (number x) 512)
    (nr : AddSeed.Pf Γ (number r) 512) (code : AddSeed.Pf Γ (pairF x r X) 48) :
    Fits Γ (opened.view (inputs X x r w L) header) (2^230) := by
  exact Tree.checkEq (t:=opened) (a:=pair (.var 1) (.var 2)) (b:=.var 3) (x:=X) (y:=X) (f:=inputs X x r w L) (j:=1) (k:=0) A
    (.node nX code (.reg ⟨.here,rfl,rfl⟩ nx) (.reg ⟨.there .here,rfl,rfl⟩ nr))
    (.reg ⟨.there (.there .here),rfl,rfl⟩ nX)
    (AddSeed.pad (A.facts.data.basis.env.refl X) (by decide)) (by decide) (by decide)

def first := Row.Rejection.Trail.initial.push 3

def saved (X w L : Fin n) : Fin 4 → Fin n := Fin.cases X (three L w X)

def save := P.eq (.var 3) (.var 1)

private theorem saveCheck (A : Base Γ) (nX : AddSeed.Pf Γ (number X) 512) :
    Fits Γ (first.view (saved X w L) save) (2^230) := by
  have right : Tree Γ first.slots (saved X w L) first.reg (.var 1) X 0 :=
    .reg ⟨.there (.there (.there .here)),rfl,rfl⟩ nX
  have left : Tree Γ first.slots (saved X w L) first.reg (.var 3) X 0 :=
    .reg ⟨.here,rfl,rfl⟩ nX
  exact Tree.checkEq (t:=first) A left right
    (AddSeed.pad (A.facts.data.basis.env.refl X) (by decide)) (by decide) (by decide)

theorem found (A : Base Γ)
    (nX : AddSeed.Pf Γ (number X) 512) (nx : AddSeed.Pf Γ (number x) 512)
    (nr : AddSeed.Pf Γ (number r) 512) (code : AddSeed.Pf Γ (pairF x r X) 48)
    (nw : AddSeed.Pf Γ (number w) 512) (nL : AddSeed.Pf Γ (number L) 512)
    (sx : Small Γ L x (2^230)) (sr : Small Γ L r (2^230)) (sX : Small Γ L X (2^230))
    (ready : Fits Γ (opened.view (inputs X x r w L) MatrixEval.Table.accept) d) :
    Pf Γ (positive X) (max d (2^230)+300) := by
  have h := Stage.both (u:=opened) (f:=inputs X x r w L) (p:=header)
    (q:=MatrixEval.Table.accept) (pairCheck (L:=L) (w:=w) A nX nx nr code) ready
  let tail := P.both header MatrixEval.Table.accept
  have lim := start L w X
  have a := Stage.pick (j:=1) (p:=tail) ((lim.push X 3).push r 2) sx h
  have b := Stage.pick (j:=2) (p:=.ex 1 tail) (lim.push X 3) sr a
  have t := Stage.both (u:=first) (f:=saved X w L)
    (p:=save) (q:=.ex 2 (.ex 1 tail)) (saveCheck (L:=L) (w:=w) A nX) b
  have z := Stage.pick (j:=3) (p:=.both save (.ex 2 (.ex 1 tail))) lim sX t
  have q := Row.Rejection.Trail.search (X:=X) (L:=L) (Z:=w) (p:=.ex 3 (.both save (.ex 2 (.ex 1 tail))))
    (nw.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl)
    (nL.enlarge (by decide) le_rfl) z
  exact pad (q (positiveDepth X)) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteComparisonCheck

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteComparisonRow
section


/-! # The positive matrix table at its final output row

Registers 1 and 0 provide the matrix and witness. The semantic row is
indexed by the matrix, the singleton stack of the witness, and truth.
The address and divisor describe the actual row of this same table.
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

open Row.MP.Witness.Reach.Pure (Mod Div)
open Row.Rejection.Probe.Logic.Special
open Row.Rejection.Probe.Calc (avoids)

structure Answer (Γ : List (HF.Formula n)) (X x r w L l c M : Fin n) : Prop where
  nw : AddSeed.Pf Γ (number w) 512
  nL : AddSeed.Pf Γ (number L) 512
  nl : AddSeed.Pf Γ (number l) 512
  nc : AddSeed.Pf Γ (number c) 512
  nM : AddSeed.Pf Γ (number M) 512
  sx : Small Γ L x (2^230)
  sr : Small Γ L r (2^230)
  sX : Small Γ L X (2^230)
  sl : Small Γ L l (2^230)
  sc : Small Γ L c (2^230)
  sm : Small Γ L M (2^230)
  live : AddSeed.Pf Γ (.mem c L) 0
  terms : Fits Γ (scan.view (cells X x r w L l c M) testTerms) (2^243)
  forms : Fits Γ (scan.view (cells X x r w L l c M) testFormulas) (2^243)
  hit : ∃ Z b y v i h a u s j B, AddSeed.Pf Γ (number Z) 512 ∧
    AddSeed.Pf Γ (numeralF Z 0) 24 ∧ AddSeed.Pf Γ (number b) 512 ∧
    AddSeed.Pf Γ (numeralF b 1) 24 ∧ AddSeed.Pf Γ (number y) 512 ∧
    AddSeed.Pf Γ (pairF w Z y) 48 ∧ AddSeed.Pf Γ (successor v c) 0 ∧
    Alignment.Address Γ 1 i x y b h a u ∧ Mod Γ M i s j B ∧
    AddSeed.Pf Γ (.mem i l) 0 ∧ Pf Γ (Div B v) (2^243)

theorem Answer.selected (q : Answer Γ X x r w L l c M) (A : Base Γ)
    (nx : AddSeed.Pf Γ (number x) 512) :
    Fits Γ (scan.view (cells X x r w L l c M) success) (2^243+2^224) := by
  obtain ⟨zero,o,y,v,i,h,a,u,s,j,B,nz,oz,no,oo,ny,pr,sv,addr,md,il,dv⟩ := q.hit
  have hit := Counter.write (j:=1) (α:=.var 1) (β:=pair (.var 0) (.lit 0)) (γ:=.lit 1)
    A (scanLimit X x r w L l c M)
    ⟨.there (.there .here),rfl,rfl⟩ ⟨.there .here,rfl,rfl⟩ ⟨.here,rfl,rfl⟩
    q.nl q.nM q.nc q.nL q.live sv (by decide)
    (.reg ⟨.there (.there (.there .here)),rfl,rfl⟩ nx)
    (.node ny pr (.reg ⟨.there (.there (.there (.there (.there (.there (.there .here)))))),
      rfl,rfl⟩ q.nw) (.lit nz (by decide) oz))
    (.lit no (by decide) oo)
    (show 1 ≠ (11:Nat) by decide) ⟨show 0 ≠ (11:Nat) by decide,trivial⟩ trivial
    addr md il dv
  exact hit.pad (by decide)

theorem Answer.proof (q : Answer Γ X x r w L l c M) (A : Base Γ)
    (nX : AddSeed.Pf Γ (number X) 512) (nx : AddSeed.Pf Γ (number x) 512)
    (nr : AddSeed.Pf Γ (number r) 512) (code : AddSeed.Pf Γ (pairF x r X) 48) :
    Pf Γ (positive X) (2^244) := by
  have endRow := Stage.both (u:=scan) (f:=cells X x r w L l c M)
    (p:=testFormulas) (q:=success) q.forms (q.selected A nx)
  have both := Stage.both (u:=scan) (f:=cells X x r w L l c M)
    (p:=testTerms) (q:=.both testFormulas success) q.terms endRow
  have ok := accept (X:=X) (x:=x) (r:=r) (w:=w) q.sl q.sc q.sm both
  exact pad (found A nX nx nr code q.nw q.nL q.sx q.sr q.sX ok) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteComparisonRow

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteComparisonForced
section



/-! # Arithmetic guards and the consequences of the two root tests

In each table the row address and corresponding modulus are fixed ahead
of the search. A rule-closed table in range must pay the exact divisor
at that address, since skipping it activates a rejection test.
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

namespace Index
open MatrixEval.RejectRoot.Numeric (rules)
open Row.Rejection.Probe
open Row.Rejection.Probe.Logic.Special
open Row.MP.Witness.Reach.Pure (Mod Div)

variable {σ : Fin 6 → Fin n} {G : HF.Formula 1}
    {ν z p u R o t Y a' I J : Fin n}

theorem forcedValid (C : Input Γ G σ x z p u a ν)
    (nw : Pf Γ (number w) 512) (nL : Pf Γ (number L) 512)
    (sx : Small Γ L x (2^230)) (sr : Small Γ L (σ 5) (2^230))
    (room : Room Γ L R l c M)
    (nr : AddSeed.Pf Γ (number R) 512) (no : AddSeed.Pf Γ (number o) 512)
    (ni : AddSeed.Pf Γ (number I) 512)
    (one : AddSeed.Pf Γ (numeralF o 1) 24) (zero : AddSeed.Pf Γ (numeralF z 0) 0)
    (plusOne : AddSeed.Pf Γ (plus o x I) 48) (high : AddSeed.Pf Γ (.mem I R) 48)
    (sc : AddSeed.Pf Γ (successor v c) 0)
    (addr : Alignment.Address Γ 1 i o z x h r Y) (md : Mod Γ M i t a' B)
    (test : Fits Γ (tested.view (index (σ 1) x (σ 5) w L R l c M) rules) d) :
    Pf Γ (Div B v) (max d (2^232)+1042) := by
  let S := Tree Γ tested.slots (index (σ 1) x (σ 5) w L R l c M) tested.reg
  have vo : S (.lit 1) o 0 := .lit no (by decide) one
  have vx : S (.var 9) x 0 :=
    .reg ⟨.there (.there (.there (.there (.there .here)))),rfl,rfl⟩ C.nx.arithmetic
  have vr : S (.var 14) R 0 := .reg ⟨.there (.there (.there .here)),rfl,rfl⟩ nr
  have sum := Tree.add ni plusOne vo vx
  have wide := Tree.checkLess (t:=tested) C.book.basis sum vr high (by decide) (by decide)
  have out := validity C nw nL sx sr room wide test
  exact pad (validDiv C.book.basis sc addr md (one.enlarge (by decide) le_rfl)
    (zero.enlarge (by decide) (by decide)) out) (by omega)

theorem forcedMatch (C : Input Γ G σ x z p u a ν)
    (zero : AddSeed.Pf Γ (numeralF z 0) 0)
    (tree : Logic.Read Γ b b b b (Root.shell .x) a)
    (nw : Pf Γ (number w) 512) (nL : Pf Γ (number L) 512)
    (sx : Small Γ L x (2^230)) (sb : Small Γ L b (2^230)) (su : Small Γ L u (2^230))
    (room : Room Γ L R l c M)
    (no : AddSeed.Pf Γ (number o) 512)
    (one : AddSeed.Pf Γ (numeralF o 1) 24) (high : AddSeed.Pf Γ (.mem o R) 48)
    (span : Counter.Span Γ R z I J x b)
    (sc : AddSeed.Pf Γ (successor v c) 0)
    (addr : Alignment.Address Γ 1 i z x b h r Y) (md : Mod Γ M i t a' B)
    (test : Fits Γ (matched.view (link (σ 1) x b u w L R l c M) compat) d) :
    Pf Γ (Div B v) (max d (2^232)+1042) := by
  let S := Tree Γ matched.slots (link (σ 1) x b u w L R l c M) matched.reg
  have vo : S (.lit 1) o 0 := .lit no (by decide) one
  have vz : S (.lit 0) z 0 := .lit span.nz (by decide) span.zero
  have vx : S (.var 9) x 0 :=
    .reg ⟨.there (.there (.there (.there (.there (.there .here))))),rfl,rfl⟩ span.nx
  have vb : S (.var 10) b 1 :=
    .reg ⟨.there (.there (.there (.there (.there .here)))),rfl,rfl⟩ span.ny
  have vr : S (.var 14) R 0 := .reg ⟨.there (.there (.there .here)),rfl,rfl⟩ span.nr
  have sum := Tree.add span.na span.last (Tree.add span.ni span.first vz vx) vb
  have wide := Tree.checkLess (t:=matched) C.book.basis sum vr span.hit (by decide) (by decide)
  have allowed := Tree.checkLess (t:=matched) C.book.basis vo vr high (by decide) (by decide)
  have out := agreement C zero tree nw nL sx sb su room allowed wide test
  exact pad (matchDiv C.book.basis sc addr md (zero.enlarge (by decide) (by decide)) out)
    (by omega)

end Index

end Q5Bounds.Frontend.SetProof.Prepared.Comparison
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteComparisonForced

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveWidths
section





/-! # Choosing the two radii for the comparison rows

The guard for the syntax row uses 1+x, while the match row uses
(0+x)+b. Each radius strictly bounds the row arguments and its tested
sum. A maximum over the named registers works even if x=b=0.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Index
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (nextNumber maximum)
open Row.Rejection.Probe.Logic.Special
open DecoderArithmetic.Values (num carry)
open DecoderArithmetic.Unpair (before plusMap)
open Source.Forcing.Arithmetic.Test (numeralF)
open Strong (Pf pad)
open private Line.rename_num from Hub.ClassCost
open private Row.Rejection.Trail.install from Hub.CodeRowTrailEnter
variable {n m d : Nat} {Γ : List (HF.Formula n)}
  {Δ : List (HF.Formula m)} {g : Fin n → Fin m} {x z b o : Fin n}

private theorem five (A : Base Γ) (xs : List (Fin n)) (nz : AddSeed.Pf Γ (number z) 0)
    (nums : ∀ v ∈ xs, AddSeed.Pf Γ (number v) 0) (len : xs.length ≤ 5)
    (use : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
      ∀ R, AddSeed.Pf Δ (number R) 0 → (∀ v ∈ xs, AddSeed.Pf Δ (.mem (g v) R) 0) →
      Pf Δ .bot d) : Pf Γ .bot (d+2^229) := by
  refine pad (maximum (d:=d+5*2^226+1000) (Q:=.bot) A xs nz nums
    (of_decide_eq_true rfl) ?_) (by omega)
  intro Λ j w nw h
  refine nextNumber (Q:=.bot) (d:=d+5*2^226) (A.map j) nw (of_decide_eq_true rfl) ?_
  intro m Θ f k r nr t
  have b : ∀ y ∈ xs.map f, AddSeed.Pf Θ (.mem y r) (2^226) := by
    intro y i
    obtain ⟨v,q,rfl⟩ := List.mem_map.mp i
    have a : AddSeed.Pf Θ (before (f v) (f w)) (2^223*xs.length+4) := carry k (h v q)
    exact AddSeed.pad (AddSeed.ap (AddAdvance.successorTest (AddSeed.pad t (by decide)) (f v)).2 a)
      (by omega)
  refine pad (Row.Rejection.Trail.install (Q:=.bot) (d:=d) _ b ?_) (by rw [List.length_map];omega)
  intro Ξ l u
  exact use (Force.comp (Force.comp j k) l) r (num l nr)
    (fun v hv => u (f v) (List.mem_map_of_mem hv))

private theorem withOne (A : Base Γ) (nz : AddSeed.Pf Γ (number z) 0)
    (zero : AddSeed.Pf Γ (numeralF z 0) 0)
    (use : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
      ∀ o, AddSeed.Pf Δ (number o) 0 → AddSeed.Pf Δ (numeralF o 1) 0 → Pf Δ .bot d) :
    Pf Γ .bot (d+1100) := by
  refine pad (nextNumber (Q:=.bot) (d:=d+60) A nz (of_decide_eq_true rfl) ?_) (by omega)
  intro m Δ f j o no step
  have e := carry j zero
  rw [Line.rename_num] at e
  have q := Row.Rejection.Flag.unitTest (e.enlarge (by decide) le_rfl)
    (step.enlarge (by decide) (by decide))
  let P := numeralF o 1
  let t := Force.addContext Δ P
  have h := use (Force.comp j t) o (AddSeed.extra P no) (AddSeed.get List.mem_cons_self)
  exact pad (h.inlineProof q) (by omega)

theorem withValidGuard (A : Base Γ) (nz : AddSeed.Pf Γ (number z) 0)
    (zero : AddSeed.Pf Γ (numeralF z 0) 0) (nx : AddSeed.Pf Γ (number x) 0)
    (use : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ o R I, AddSeed.Pf Δ (number o) 0 → AddSeed.Pf Δ (number R) 0 →
      AddSeed.Pf Δ (number I) 0 → AddSeed.Pf Δ (numeralF o 1) 0 →
      AddSeed.Pf Δ (plus o (f x) I) 0 → AddSeed.Pf Δ (.mem I R) 0 →
      AddSeed.Pf Δ (.mem (f x) R) 0 → AddSeed.Pf Δ (.mem o R) 0 →
      AddSeed.Pf Δ (.mem (f z) R) 0 → Pf Δ .bot d) : Pf Γ .bot (d+2^230) := by
  refine pad (withOne (d:=d+2^229+3300) A nz zero ?_) (by omega)
  intro m Δ f e o no one
  refine Counter.add (d:=d+2^229) (A.map e) (AddSeed.pad no (by decide))
    (AddSeed.pad (num e nx) (by decide)) ?_
  intro Θ j ni sum
  have k := Force.comp e j
  refine five (d:=d) (A.map k) [0,(f x).succ,o.succ,(f z).succ] ni ?_
    (of_decide_eq_true rfl) ?_
  · simp only [List.forall_mem_cons]
    exact ⟨ni,num j (num e nx),num j no,num j (num e nz),by simp⟩
  intro l Ξ g r R nr low
  have t := carry (Force.comp j r) one
  rw [Line.rename_num] at t
  exact use (Force.comp k r) (g o.succ) R (g 0) (num r (num j no)) nr (num r ni)
    t (plusMap r sum) (low _ List.mem_cons_self) (low _ (.tail _ List.mem_cons_self))
    (low _ (.tail _ (.tail _ List.mem_cons_self))) (low _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))

theorem withMatchingGuard (A : Base Γ) (nz : AddSeed.Pf Γ (number z) 0)
    (zero : AddSeed.Pf Γ (numeralF z 0) 0) (nx : AddSeed.Pf Γ (number x) 0)
    (nb : AddSeed.Pf Γ (number b) 0)
    (use : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ o R I J, AddSeed.Pf Δ (number o) 0 → AddSeed.Pf Δ (number R) 0 →
      AddSeed.Pf Δ (number I) 0 → AddSeed.Pf Δ (number J) 0 → AddSeed.Pf Δ (numeralF o 1) 0 →
      Counter.Span Δ R (f z) I J (f x) (f b) → AddSeed.Pf Δ (.mem o R) 0 →
      AddSeed.Pf Δ (.mem (f z) R) 0 → AddSeed.Pf Δ (.mem (f x) R) 0 →
      AddSeed.Pf Δ (.mem (f b) R) 0 → Pf Δ .bot d) : Pf Γ .bot (d+2^230) := by
  refine pad (withOne (d:=d+2^229+3300+3300) A nz zero ?_) (by omega)
  intro m Δ f e o no one
  refine Counter.add (d:=d+2^229+3300) (A.map e) (AddSeed.pad (num e nz) (by decide))
    (AddSeed.pad (num e nx) (by decide)) ?_
  intro Θ j ni sum
  have k := Force.comp e j
  refine Counter.add (d:=d+2^229) (A.map k) (AddSeed.pad ni (by decide))
    (AddSeed.pad (num k nb) (by decide)) ?_
  intro Λ h nj plusB
  have l := Force.comp k h
  refine five (d:=d) (A.map l)
    [0,o.succ.succ,(f z).succ.succ,(f x).succ.succ,(f b).succ.succ] nj ?_
    (of_decide_eq_true rfl) ?_
  · simp only [List.forall_mem_cons]
    exact ⟨nj,num h (num j no),num h (num j (num e nz)),num h (num j (num e nx)),num h (num j (num e nb)),by simp⟩
  intro a Ξ g r R nr low
  have p := Force.comp h r
  have q := Force.comp l r
  have s := Force.comp j p
  have t := carry s one
  have v := carry q zero
  rw [Line.rename_num] at t v
  have no' := num s no
  have ni' := num p ni
  have ga := plusMap p sum
  exact use q (g o.succ.succ) R (g (Fin.succ 0)) (g 0) no' nr ni' (num r nj) t
    ⟨AddSeed.pad nr (by decide),AddSeed.pad (num q nz) (by decide),
     AddSeed.pad (num q nx) (by decide),AddSeed.pad (num q nb) (by decide),
     AddSeed.pad ni' (by decide),AddSeed.pad (num r nj) (by decide),
     AddSeed.pad v (by decide),AddSeed.pad ga (by decide),
     AddSeed.pad (plusMap r plusB) (by decide),AddSeed.pad (low _ List.mem_cons_self) (by decide)⟩
    (low _ (.tail _ List.mem_cons_self)) (low _ (.tail _ (.tail _ List.mem_cons_self)))
    (low _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (low _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Index
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveWidths

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteComparisonGrammar
section



/-! # Forcing the start row of any internally closed grammar

Only closure under the arithmetic rules is needed. The caller supplies
the predicate, its Separation instances and the closure derivation.
The row and all of its arithmetic witnesses are then obtained by
instantiating non-rejection in one common extension.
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

namespace Index
open MatrixEval.RejectRoot.Numeric (rules)
open Row.Rejection.Probe.Logic.Special.Alignment (Address)
open DecoderArithmetic.Values (num)
open DecoderArithmetic.Unpair (plusMap)
open private Line.rename_num from Hub.ClassCost

variable {σ : Fin 6 → Fin n} {G : HF.Formula 1} {ν z p u : Fin n}
    {F : HF.Formula 5} {η : Fin 4 → Fin n}

def Grammar (Γ : List (HF.Formula n)) (F : HF.Formula 5) (η : Fin 4 → Fin n)
    (X x r w : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
    ∀ R l M c v L, Sheet Δ F (g ∘ η) R l M c v → Window Δ L R l M c →
    Fits Δ (tested.view (index (g X) (g x) (g r) (g w) L R l c M) rules) (2^241)

theorem liftNum {j : Nat} {o : Fin n} (e : Force.extend g Γ Δ)
    (label : AddSeed.Pf Γ (numeralF o j) 0) : AddSeed.Pf Δ (numeralF (g o) j) 0 := by
  have a := DecoderArithmetic.Values.carry e label
  rw [Line.rename_num] at a
  exact a

theorem grammarRow (C : Input Γ G σ x z p u a ν)
    (zero : AddSeed.Pf Γ (numeralF z 0) 0)
    (nr : Pf Γ (number (σ 5)) 0) (nw : Pf Γ (number w) 0)
    (reg : Registered Γ F) (cls : Grammar Γ F η (σ 1) x (σ 5) w)
    (use : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
      ∀ o i h r Y, AddSeed.Pf Δ (number o) 0 → AddSeed.Pf Δ (numeralF o 1) 0 →
      Address Δ 1 i o (g z) (g x) h r Y →
      Pf Δ (Strong.test F (g ∘ η) i) (2^242) → Pf Δ .bot d) :
    Pf Γ .bot (d+2^235) := by
  refine pad (withValidGuard (d:=d+2^231+2^234+80000)
    C.book.basis C.nz.arithmetic zero C.nx.arithmetic ?_) (by omega)
  intro m Δ f e o R I no nR ni one first high lx lo lz
  have C₁ := C.map e
  refine pad (allocate (d:=d+2^231+2^234) C₁.book.basis C₁.book.ground
    (reg.map e) (f ∘ η) nR ?_) (by omega)
  intro k Θ j y l M c v table
  have a₁ := Force.comp e y
  have C₂ := C.map a₁
  let xs := [j (f x),j (f (σ 5))]
  have nums : ∀ e ∈ xs, AddSeed.Pf Θ (number e) 0 := by
    simp only [xs,List.forall_mem_cons]
    exact ⟨C₂.nx.arithmetic,(Row.MP.numMap a₁ nr).arithmetic,by simp⟩
  refine table.limit (q:=.bot) (d:=d+2^231) C₂.book.basis xs (by simp [xs])
    nums (of_decide_eq_true rfl) ?_
  intro n' Γ' t a₂ L win small
  have b₁ := Force.comp y a₂
  have C₃ := C.map (Force.comp e b₁)
  refine (table.map a₂).located (k:=1) C₃.book.basis (by decide)
    (AddSeed.pad (num b₁ no) (by decide)) C₃.nz.arithmetic C₃.nx.arithmetic
    ((DecoderArithmetic.Values.carry b₁ lo).enlarge (by decide) (by decide))
    ((DecoderArithmetic.Values.carry b₁ lz).enlarge (by decide) (by decide))
    ((DecoderArithmetic.Values.carry b₁ lx).enlarge (by decide) (by decide)) ?_
  intro n₂ Γ₂ q a₃ i h r Y s u' B addr md il
  have y₂ := Force.comp a₂ a₃
  have j₂ := Force.comp y y₂
  have a₄ := Force.comp e j₂
  have sh := table.map y₂
  have wnd := win.map a₃
  have Q := C.map a₄
  have ok := cls a₄ _ _ _ _ _ _ sh wnd
  have tag := liftNum j₂ one
  have bit := forcedValid Q (pad (Row.MP.numMap a₄ nw) (by decide))
    (wnd.nL.enlarge (by decide) (by decide))
    ((small _ List.mem_cons_self).map a₃) ((small _ (.tail _ List.mem_cons_self)).map a₃)
    ⟨wnd.sr,wnd.sl,wnd.sc,wnd.sm⟩ (AddSeed.pad sh.nr (by decide))
    (AddSeed.pad (num j₂ no) (by decide)) (AddSeed.pad (num j₂ ni) (by decide))
    (AddSeed.pad tag (by decide)) (liftNum a₄ zero)
    (AddSeed.pad (plusMap j₂ first) (by decide))
    (AddSeed.pad (DecoderArithmetic.Values.carry j₂ high) (by decide))
    sh.step addr md ok
  exact use a₄ _ i h r Y (num j₂ no) tag addr (pad (sh.packed.read md il bit) (by decide))

end Index

end Q5Bounds.Frontend.SetProof.Prepared.Comparison
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteComparisonGrammar

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveRadius
section





/-! # The pair radius for comparison of emitted witnesses

A pair J(x,y) strictly exceeds x when y is positive. In the lower half
of the square interval x < y ≤ J(x,y). In the upper half we have
x ≤ x²+x < (x²+x)+y. Thus K = J(R,2) gives a strict upper bound both for
R itself and for the pairs with first input below R and second below 2.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Index
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex)
open AddSeed
open Row.MP.Witness.Reach (Base)
open private Row.Rejection.Probe.Logic.Special.Counter.binary
  from Hub.CodeRowLogicSpecialKind
open Row.Rejection.Trail (nextNumber)
open Values (carry num fit room succMap)
open private Unpair.plusDepth Unpair.prodDepth from Hub.CodeAddSeedMul
open private Unpair.twoOpen Unpair.underTwo from Hub.CodeDecoderReachOpen
open private Line.rename_num from Hub.ClassCost
variable {n d : Nat} {Γ : List (HF.Formula n)} {i x y z R : Fin n}

private theorem aboveUpper (F : Commutative.Facts Γ) (hy : Pf Γ (.mem i y) 512)
    (h : Pf Γ (Unpair.upper x y z) 0) : Pf Γ (.mem x z) (2^222) := by
  let q := andF (plus (1 : Fin (n+2)) x.succ.succ 0) (plus 0 y.succ.succ z.succ.succ)
  let p := andF (prodF x.succ.succ x.succ.succ 1) q
  have r : price (Unpair.upper x y z) ≤ AddSeed.K := by rw [price,Unpair.upperDepth]; decide
  have d : depth p ≤ 200 := by simp only [p,q,depth_and,Unpair.prodDepth,Unpair.plusDepth]; decide
  have a : Pf (Unpair.twoOpen Γ p) p 0 := get List.mem_cons_self
  have rp := fit (d.trans (by decide))
  have rq : price q ≤ AddSeed.K := by simp only [q,price,depth_and,Unpair.plusDepth]; decide
  have k := Unpair.underTwo Γ p
  have B := F.map k
  have s := (a.right rp).left rq
  have t := (a.right rp).right rq
  have left := Commutative.secondSum B.data B.compare B.left B.addInd B.ind B.difference s
  have right := Row.MP.Strict.positive B (i:=i.succ.succ) (carry k hy) t
  have v := Row.MP.Strict.weakStrict B (pad (Unpair.plusNumber s) (by decide))
    (pad (Unpair.plusNumber t) (by decide)) left right
  have b : Pf (ex p :: Γ.map (rename Fin.succ)) (ex p) 0 := get List.mem_cons_self
  have l := b.exE (q:=.mem x.succ z.succ) v
    (room (by rw [depth_ex];omega)) (of_decide_eq_true rfl)
  exact pad ((h.right r).exE (p:=ex p) (q:=.mem x z) l
    (room (by rw [depth_ex,depth_ex];omega)) (of_decide_eq_true rfl)) (by decide)

private theorem aboveLeft (A : Base Γ) (ny : Pf Γ (number y) 0) (nz : Pf Γ (number z) 0)
    (hy : Pf Γ (successor i y) 0) (g : Pf Γ (pairF x y z) 0) :
    Pf Γ (.mem x z) (2^224) := by
  let l := Unpair.lower x y z
  let u := Unpair.upper x y z
  have r : Pf (l :: Γ) l 0 := get List.mem_cons_self
  have h := (Commutative.pair A.facts (pad ny (by decide)) (pad g (by decide))).2
  have lo := Row.MP.Strict.strictWeak (A.map (Force.addContext Γ l)).facts
    (pad (extra l ny) (by decide)) (pad (extra l nz) (by decide))
    (r.left (show price l ≤ AddSeed.K by rw [price,Unpair.lowerDepth];decide)) (extra l h)
  have hi := aboveUpper (x:=x) (z:=z) (A.map (Force.addContext Γ u)).facts
    (pad (extra u (AddAdvance.selfMember A.facts.data.basis.env (pad hy (by decide)))) (by decide))
    (get List.mem_cons_self)
  have w : Pf Γ (orF l u) 0 := g
  exact pad (Unpair.splitAt w lo hi (by rw [Unpair.lowerDepth];decide)
    (by rw [Unpair.upperDepth];decide) (of_decide_eq_true rfl)) (by decide)

private theorem two (y : Fin n) (one : Strong.Pf Γ (numeralF x 1) 60)
    (next : Pf Γ (successor x y) 0) : Strong.Pf Γ (numeralF y 2) 96 := by
  simp only [numeralF] at one ⊢
  have s : Strong.Pf Γ (successor x y) 24 := next.enlarge (by decide) (by decide)
  exact Deriv.exI x (one.andI s (of_decide_eq_true rfl)) (of_decide_eq_true rfl)

theorem withPairRadius (A : Base Γ) (nR : Pf Γ (number R) 0)
    (use : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ K o, Pf Δ (number K) 0 → Pf Δ (number o) 0 → Pf Δ (numeralF o 2) 0 →
      Pf Δ (pairF (f R) o K) 0 → Pf Δ (.mem (f R) K) 0 → Strong.Pf Δ .bot d) :
    Strong.Pf Γ .bot (d+2^230) := by
  refine Strong.pad (Row.Rejection.Probe.Logic.Special.Counter.binary (d:=d+2^225+5300)
    (pad (Values.zero A.facts.data) (by decide)) (of_decide_eq_true rfl) ?_) (by omega)
  intro Δ j nz zero
  refine nextNumber (Q:=.bot) (d:=d+2^225+4300) (A.map j) nz (of_decide_eq_true rfl) ?_
  intro m Θ g k o no s
  have e : Strong.Pf Θ (numeralF (g 0) 0) 0 := by
    rw [numeralF]
    exact (carry k zero).enlarge (by decide) le_rfl
  have one := Row.Rejection.Flag.unitTest e (s.enlarge (by decide) (by decide))
  have h := Force.comp j k
  refine nextNumber (Q:=.bot) (d:=d+2^225+3300) (A.map h) no (of_decide_eq_true rfl) ?_
  intro l Φ f r v nv t
  have u := Strong.carry r one
  rw [Line.rename_num] at u
  have a := two v u t
  have p := Force.comp h r
  refine Row.Rejection.Probe.Logic.Special.Counter.join (d:=d+2^225) (A.map p)
    (pad (num p nR) (by decide)) (pad nv (by decide)) ?_
  intro Ξ b nk graph
  have c := Force.comp p b
  have lt := aboveLeft (A.map c) (num b nv) nk (succMap b t) graph
  have val := Strong.carry b a
  rw [Line.rename_num] at val
  let P := numeralF v.succ 2
  let Q := HF.Formula.mem ((f (g R.succ)).succ) 0
  have i := Force.comp (Force.addContext Ξ P) (Force.addContext (P::Ξ) Q)
  have nv' := num i (num b nv)
  have result := use (Force.comp c i) 0 v.succ (num i nk) nv'
    (get (.tail _ List.mem_cons_self)) (extra Q (extra P graph)) (get List.mem_cons_self)
  have bound : Strong.Pf Ξ Q (2^224) := lt.enlarge (by decide) le_rfl
  exact Strong.pad ((result.inlineProof (Strong.extra P bound)).inlineProof val) (by omega)
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Index
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveRadius

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteComparisonEmission
section



/-! # The selected translation row

The code for a shifted term stores two indices in the first coordinate.
That coordinate is bounded by pairing the radius with two. The other
coordinates are already below the original radius. Both bounds are
preserved together until lookup in the arithmetic product.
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

namespace Index
open Row.Rejection.Probe
open Row.Rejection.Probe.Logic.Special.Alignment (Address)
open DecoderArithmetic.Values (num)
open DecoderArithmetic.Unpair (plusMap)
open private Line.rename_num from Hub.ClassCost

variable {σ : Fin 6 → Fin n} {G : HF.Formula 1} {ν z p u : Fin n}
    {F : HF.Formula 5} {η : Fin 4 → Fin n}

def Emission (Γ : List (HF.Formula n)) (F : HF.Formula 5) (η : Fin 4 → Fin n)
    (X x b u w : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
    ∀ R K t l M c v L, AddSeed.Pf Δ (number R) 0 → AddSeed.Pf Δ (number t) 0 →
    AddSeed.Pf Δ (numeralF t 2) 0 → AddSeed.Pf Δ (pairF R t K) 0 →
    AddSeed.Pf Δ (.mem R K) 0 → Small Δ L R (2^230) →
    Sheet Δ F (g ∘ η) K l M c v → Window Δ L K l M c →
    Fits Δ (matched.view (link (g X) (g x) (g b) (g u) (g w) L R l c M) compat) (2^241)

theorem matchRowOf (C : Input Γ G σ x z p u a ν)
    (zero : AddSeed.Pf Γ (numeralF z 0) 0)
    (tree : Logic.Read Γ b b b b (Root.shell .x) a)
    (nb : Pf Γ (number b) 0) (nw : Pf Γ (number w) 0)
    (reg : Registered Γ F) (cls : Emission Γ F η (σ 1) x b u w)
    (use : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
      ∀ i h r Y, Address Δ 1 i (g z) (g x) (g b) h r Y →
      Pf Δ (Strong.test F (g ∘ η) i) (2^242) → Pf Δ .bot d) :
    Pf Γ .bot (d+2^235) := by
  refine pad (withMatchingGuard (d:=d+2^231+2^234+80000+2^230)
    C.book.basis C.nz.arithmetic zero C.nx.arithmetic nb.arithmetic ?_) (by omega)
  intro m Δ f e o R I J no nR _ _ one span lo lz lx lb
  refine withPairRadius (d:=d+2^231+2^234+80000) (C.book.basis.map e) nR ?_
  intro m₀ Θ₀ f₀ e₀ K t nK nt two pair rk
  have u₀ := Force.comp e e₀
  have C₁ := C.map u₀
  refine pad (allocate (d:=d+2^231+2^234) C₁.book.basis C₁.book.ground
    (reg.map u₀) ((f₀ ∘ f) ∘ η) nK ?_) (by omega)
  intro k Θ j y l M c v table
  have a₁ := Force.comp u₀ y
  have C₂ := C.map a₁
  let xs := [j (f₀ (f x)),j (f₀ (f b)),j (f₀ (f u)),j (f₀ R)]
  have nums : ∀ e ∈ xs, AddSeed.Pf Θ (number e) 0 := by
    simp only [xs,List.forall_mem_cons]
    exact ⟨C₂.nx.arithmetic,(Row.MP.numMap a₁ nb).arithmetic,C₂.nu.arithmetic,
      num y (num e₀ nR),by simp⟩
  refine table.limit (q:=.bot) (d:=d+2^231) C₂.book.basis xs (by simp [xs])
    nums (of_decide_eq_true rfl) ?_
  intro n' Γ' t' a₂ L win small
  have b₁ := Force.comp y a₂
  have u₁ := Force.comp e₀ b₁
  have C₃ := C.map (Force.comp e u₁)
  have low {z'} (lt : AddSeed.Pf Δ (.mem z' R) 0) :
      Pf Γ' (.mem (t' (j (f₀ z'))) (t' (j K))) (2^230) := by
    have h := DecoderArithmetic.Difference.trans C₁.book.basis.facts.data
      C₁.book.basis.facts.difference (AddSeed.pad (num e₀ nR) (by decide))
      (AddSeed.pad nK (by decide))
      (AddSeed.pad (DecoderArithmetic.Values.carry e₀ lt) (by decide)) (AddSeed.pad rk (by decide))
    exact (DecoderArithmetic.Values.carry b₁ h).enlarge (by decide) (by decide)
  refine (table.map a₂).located (k:=1) C₃.book.basis (by decide)
    C₃.nz.arithmetic C₃.nx.arithmetic (Row.MP.numMap (Force.comp e u₁) nb).arithmetic
    (low lz) (low lx) (low lb) ?_
  intro n₂ Γ₂ q a₃ i h r Y s u' B addr md il
  have y₂ := Force.comp a₂ a₃
  have j₂ := Force.comp y y₂
  have u₂ := Force.comp e₀ j₂
  have a₄ := Force.comp e u₂
  have sh := table.map y₂
  have wnd := win.map a₃
  have Q := C.map a₄
  have sr := (small _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))).map a₃
  have ok := cls a₄ _ _ _ _ _ _ _ _ (num u₂ nR) (num j₂ nt) (liftNum j₂ two)
    (Row.MP.Tag.mapPair j₂ (pair.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl)).arithmetic (DecoderArithmetic.Values.carry j₂ rk)
    sr sh wnd
  have bit := forcedMatch Q (liftNum a₄ zero) (tree.map a₄) (pad (Row.MP.numMap a₄ nw) (by decide))
    (wnd.nL.enlarge (by decide) (by decide))
    ((small _ List.mem_cons_self).map a₃) ((small _ (.tail _ List.mem_cons_self)).map a₃)
    ((small _ (.tail _ (.tail _ List.mem_cons_self))).map a₃)
    ⟨sr,wnd.sl,wnd.sc,wnd.sm⟩ (AddSeed.pad (num u₂ no) (by decide))
    (AddSeed.pad (liftNum u₂ one) (by decide))
    (AddSeed.pad (DecoderArithmetic.Values.carry u₂ lo) (by decide)) (span.map u₂)
    sh.step addr md ok
  exact use a₄ i h r Y addr (pad (sh.packed.read md il bit) (by decide))

end Index

end Q5Bounds.Frontend.SetProof.Prepared.Comparison
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteComparisonEmission

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeTableInduction
section



/-! # A derived rule for internal finite tables

For a predicate P with one address and four environment slots, construct
two numbers M and v. At every i < l, division of v by M(i+1)+1 has zero
remainder exactly when P(i) holds. Both quantification over i and the
existence of the two numbers belong to the object theory. The proof
uses numerical induction on the common multiple and on the product
prefix through the existing finite arithmetic construction.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.TableInduction
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Row.MP.Witness.Reach (Base)
open Row.MP.Witness.Reach.Pure (Div Mod divSizeSmall divRename)
open Row.Rejection.Probe.Logic
open Source.Forcing.Arithmetic (prodF)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf pad get carry fit ap)
open HistoryAgreement.Graph (Ground)
open Prepared.Comparison (Packed withPacked)
open private Line.rename_and Line.rename_ex Line.rename_prod Line.rename_number
  from Hub.ClassCost
open private Unpair.prodDepth from Hub.CodeAddSeedMul
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {q : HF.Formula n}
    {P : HF.Formula 5} {σ : Fin 4 → Fin n} {U B M l i s u v : Fin n}

def equation (P : HF.Formula 5) (σ : Fin 4 → Fin n) (v i B : Fin n) : HF.Formula n :=
  andF ((Div B v).imp (Strong.test P σ i)) ((Strong.test P σ i).imp (Div B v))

def entry (P : HF.Formula 5) (σ : Fin 4 → Fin n) (M v i s u B : Fin n) :=
  (successor i s).imp ((prodF M s u).imp ((successor u B).imp (equation P σ v i B)))

def rows (P : HF.Formula 5) (σ : Fin 4 → Fin n) (l M v : Fin n) : HF.Formula n :=
  .all (.imp (number 0) (.imp (.mem 0 l.succ)
    (.all (.all (.all (entry P (Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ σ)
      M.succ.succ.succ.succ v.succ.succ.succ.succ 3 2 1 0))))))

def table (P : HF.Formula 5) (σ : Fin 4 → Fin n) (l : Fin n) : HF.Formula n :=
  ex (ex (andF (number 1) (andF (number 0)
    (rows P (Fin.succ ∘ Fin.succ ∘ σ) l.succ.succ 1 0))))

theorem equationSize (small : depth P ≤ 1000) (v i B : Fin n) :
    depth (equation P σ v i B) ≤ 1010 := by
  have h := divSizeSmall B v
  simp only [equation,depth_and,depth,Strong.test,depth_rename]
  omega

theorem entrySize (small : depth P ≤ 1000) (M v i s u B : Fin n) :
    depth (entry P σ M v i s u B) ≤ 1020 := by
  have h := equationSize (σ:=σ) small v i B
  simp only [entry,depth,AddAdvance.succDepth,Unpair.prodDepth]
  omega

theorem rowsSize (small : depth P ≤ 1000) (l M v : Fin n) :
    depth (rows P σ l M v) ≤ 1040 := by
  have h := entrySize (σ:=Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ σ)
    small M.succ.succ.succ.succ v.succ.succ.succ.succ 3 2 1 0
  simp only [rows,depth,AddAdvance.numDepth]
  omega

theorem tableSize (small : depth P ≤ 1000) (σ : Fin 4 → Fin n) (l : Fin n) :
    depth (table P σ l) ≤ 1070 := by
  have h := rowsSize (σ:=Fin.succ ∘ Fin.succ ∘ σ) small l.succ.succ 1 0
  simp only [table,depth_ex,depth_and,AddAdvance.numDepth]
  omega

theorem renameRows (f : Fin n → Fin m) :
    rename f (rows P σ l M v) = rows P (f ∘ σ) (f l) (f M) (f v) := by
  simp only [rows,entry,equation,rename,Line.rename_and,Line.rename_number,Line.rename_prod,
    divRename,Strong.renameTest]
  rfl

theorem renameTable (f : Fin n → Fin m) :
    rename f (table P σ l) = table P (f ∘ σ) (f l) := by
  rw [table,Line.rename_ex,Line.rename_ex,Line.rename_and,Line.rename_number,Line.rename_and,
    Line.rename_number,renameRows]
  rfl

theorem lookup (p : Packed Γ P σ l M v) (mod : Mod Γ M i s u B)
    (lt : AddSeed.Pf Γ (.mem i l) 0) : Pf Γ (equation P σ v i B) 1200 := by
  let bit := Div B v
  let pred := Strong.test P σ i
  have e := Force.addContext Γ bit
  have j := Force.addContext Γ pred
  have h := divSizeSmall B v
  have t : depth pred ≤ 1000 := by
    unfold pred Strong.test
    rw [depth_rename]
    exact p.small
  have read : Pf Γ (bit.imp pred) 1176 := by
    have y := (p.map e).read (mod.map e) (AddSeed.extra bit lt) (get (d:=0) List.mem_cons_self)
    exact y.impI.enlarge (max_le le_rfl (by
      change price (bit.imp pred) ≤ Strong.K
      rw [price,depth,Strong.K];unfold bit;omega)) (by decide)
  have write : Pf Γ (pred.imp bit) 1176 := by
    have y := (p.map j).write (mod.map j) (AddSeed.extra pred lt) (get (d:=0) List.mem_cons_self)
    exact y.impI.enlarge (max_le le_rfl (by
      change price (pred.imp bit) ≤ Strong.K
      rw [price,depth,Strong.K];unfold bit;omega)) (by decide)
  exact read.andI write (fit ((equationSize (σ:=σ) p.small v i B).trans (by decide)))

private theorem fresh (Γ : List (HF.Formula n)) :
    Force.extend Fin.succ Γ (Γ.map (rename Fin.succ)) :=
  fun _ h => List.mem_map_of_mem h

theorem lookupAll (p : Packed Γ P σ l M v) : Pf Γ (rows P σ l M v) 1232 := by
  let N := number (0 : Fin (n+1))
  let L := HF.Formula.mem 0 l.succ
  let Θ := L :: N :: Γ.map (rename Fin.succ)
  let a := Force.comp (Values.bind Γ N) (Force.addContext _ L)
  let j := Force.comp (fresh Θ) (Force.comp (fresh _) (fresh _))
  let S := successor (3 : Fin (n+4)) 2
  let T := prodF M.succ.succ.succ.succ 2 1
  let Z := successor (1 : Fin (n+4)) 0
  let k := Force.comp j (Force.comp (Force.addContext _ S)
    (Force.comp (Force.addContext _ T) (Force.addContext _ Z)))
  have h : AddSeed.Pf Θ N 0 := AddSeed.get (.tail _ List.mem_cons_self)
  have t : AddSeed.Pf Θ L 0 := AddSeed.get List.mem_cons_self
  have b := lookup (i:=3) (s:=2) (u:=1) (B:=0) (p.map (Force.comp a k))
    ⟨AddSeed.pad (Values.num k h) (by decide),AddSeed.get (.tail _ (.tail _ List.mem_cons_self)),
      AddSeed.get (.tail _ List.mem_cons_self),AddSeed.get List.mem_cons_self⟩ (Values.carry k t)
  apply b.impI.impI.impI.allI.allI.allI.impI.impI.allI.enlarge _ (by decide)
  have y := divSizeSmall (0 : Fin (n+4)) v.succ.succ.succ.succ
  have bound := p.small
  simp only [price,depth,S,T,Z,N,L,Unpair.prodDepth,AddAdvance.succDepth,equation,
    depth_and,Strong.test,depth_rename,AddAdvance.numDepth,Strong.K,Function.comp_apply,id_eq]
  omega

theorem introduce (p : Packed Γ P σ l M v)
    (nm : AddSeed.Pf Γ (number M) 0) (nv : AddSeed.Pf Γ (number v) 0) :
    Pf Γ (table P σ l) 1304 := by
  have b : Build Γ (table P σ l) Strong.K 1304 := by
    unfold table
    apply Build.two (d:=1280) M v
    rw [Line.rename_and,Line.rename_number,Line.rename_and,Line.rename_number,renameRows]
    exact Build.and (d:=0) (e:=1256) (done (nm.enlarge (by decide) le_rfl))
      (Build.and (d:=0) (e:=1232) (done (nv.enlarge (by decide) le_rfl)) (done (lookupAll p)))
  exact b (fit ((tableSize p.small σ l).trans (by decide)))

theorem build (A : Base Γ) (G : Ground Γ U)
    (common : Order.closed n (RawSeparate.sepF Finite.multipleTest) ∈ Γ)
    (product : Order.closed n (RawSeparate.sepF Finite.productTest) ∈ Γ)
    (filter : Order.closed n (RawSeparate.sepF P) ∈ Γ)
    (small : depth P ≤ 1000) (nl : AddSeed.Pf Γ (number l) 512)
    (σ : Fin 4 → Fin n) :
    Pf Γ (table P σ l) (2^232+2^230+10100) := by
  refine withPacked (d:=1304) (q:=table P σ l) A G common product filter small nl σ
    ((tableSize small σ l).trans (by decide)) ?_
  intro r Λ g e M v nm nv p
  rw [renameTable]
  exact introduce p nm nv

/-! ## Reading a table supplied by the derived rule

A consumer sees the numerical fields and the universal law in the same
extension. It can choose a particular index later. The equation follows
by ordinary universal elimination and application of the modulus facts.
-/
open private Line.rename_comp from Hub.ClassCost

theorem renameEntry (f : Fin n → Fin m) :
    rename f (entry P σ M v i s u B) =
      entry P (f ∘ σ) (f M) (f v) (f i) (f s) (f u) (f B) := by
  simp only [entry,equation,rename,Line.rename_and,Line.rename_prod,divRename,Strong.renameTest]
  rfl

theorem read (small : depth P ≤ 1000) (h : Pf Γ (rows P σ l M v) 0)
    (mod : Mod Γ M i s u B) (lt : AddSeed.Pf Γ (.mem i l) 0) :
    Pf Γ (equation P σ v i B) 523 := by
  have a := (h.allE i).enlarge
    (max_le le_rfl (fit ((rowsSize (σ:=σ) small l M v).trans (by decide)))) le_rfl
  simp only [rename,Line.rename_number,renameEntry] at a
  let I := HF.Formula.all (.all (.all (entry P (Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ σ)
    M.succ.succ.succ v.succ.succ.succ i.succ.succ.succ 2 1 0)))
  have b : Pf Γ I 514 := ap (ap a (mod.ni.enlarge (by decide) le_rfl))
    (lt.enlarge (by decide) le_rfl)
  have p : price I ≤ Strong.K := fit (by
    have := entrySize (σ:=Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ σ) small
      M.succ.succ.succ v.succ.succ.succ i.succ.succ.succ 2 1 0
    simp only [I,depth]
    omega)
  have c := (b.allE s).enlarge (max_le le_rfl p) le_rfl
  simp only [rename,renameEntry] at c
  let J := HF.Formula.all (.all (entry P (Fin.succ ∘ Fin.succ ∘ σ)
    M.succ.succ v.succ.succ i.succ.succ s.succ.succ 1 0))
  have p' : price J ≤ Strong.K := fit (by
    have := entrySize (σ:=Fin.succ ∘ Fin.succ ∘ σ) small
      M.succ.succ v.succ.succ i.succ.succ s.succ.succ 1 0
    simp only [J,depth]
    omega)
  have t := ((show Pf Γ J 516 from c).allE u).enlarge (max_le le_rfl p') le_rfl
  simp only [rename,renameEntry] at t
  let K := HF.Formula.all (entry P (Fin.succ ∘ σ)
    M.succ v.succ i.succ s.succ u.succ 0)
  have p'' : price K ≤ Strong.K := fit (by
    have := entrySize (σ:=Fin.succ ∘ σ) small M.succ v.succ i.succ s.succ u.succ 0
    simp only [K,depth]
    omega)
  have z := ((show Pf Γ K 518 from t).allE B).enlarge (max_le le_rfl p'') le_rfl
  rw [renameEntry] at z
  exact ap (ap (ap z (mod.first.enlarge (by decide) le_rfl))
    (mod.product.enlarge (by decide) le_rfl)) (mod.last.enlarge (by decide) le_rfl)

theorem withCode (A : Base Γ) (G : Ground Γ U)
    (common : Order.closed n (RawSeparate.sepF Finite.multipleTest) ∈ Γ)
    (product : Order.closed n (RawSeparate.sepF Finite.productTest) ∈ Γ)
    (filter : Order.closed n (RawSeparate.sepF P) ∈ Γ)
    (small : depth P ≤ 1000) (nl : AddSeed.Pf Γ (number l) 512)
    (σ : Fin 4 → Fin n) (sq : depth q ≤ 2^245)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
      ∀ M v c, AddSeed.Pf Δ (number M) 0 → AddSeed.Pf Δ (number v) 0 →
        AddSeed.Pf Δ (number c) 0 → AddSeed.Pf Δ (successor v c) 0 →
        Pf Δ (rows P (g ∘ σ) (g l) M v) 0 → Pf Δ (rename g q) d) :
    Pf Γ q (max (d+2232) (2^232+2^230)+10100) := by
  refine withPacked (d:=d+2232) A G common product filter small nl σ sq ?_
  intro m Δ f e M v nm nv p
  refine Row.Rejection.Trail.nextNumber (d:=d+1232) (A.map e) nv
    (by rw [depth_rename]; exact sq) ?_
  intro m' Θ g j c nc next
  let R := rows P ((g ∘ f) ∘ σ) (g (f l)) (g M) (g v)
  have h := Force.addContext Θ R
  have closed := body (Force.comp (Force.comp e j) h) (g M) (g v) c
    (AddSeed.extra R (Values.num j nm)) (AddSeed.extra R (Values.num j nv))
    (AddSeed.extra R nc) (AddSeed.extra R next) (get List.mem_cons_self)
  rw [Line.rename_comp]
  exact pad (closed.inlineProof (lookupAll (p.map j))) (by omega)

end Q5Bounds.Frontend.SetProof.TableInduction
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeTableInduction

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveRootSlots
section




/-! # Registers for the outer-root test -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF)
open SetArithmetic (rename three)
open GraphKit (depth depth_and depth_rename)
open Strong (Pf pad get carry extra fit)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Stage Fits Small)
open Row.Rejection.Trail (start)
open Row.Rejection.Probe.Calc (Tree)
open MatrixEval (P E)
open MatrixEval.RejectRoot (badRoot)
open MatrixEval.Coding (pair)
open MatrixEval.RejectPath
variable {n d : Nat} {Γ : List (HF.Formula n)}
    {X w L i m h u b x r : Fin n}

def stage := ((((Row.Rejection.Trail.initial.push 7).push 8).push 9).push 6).push 10

def slots (X w L i m h u b : Fin n) : Fin 8 → Fin n :=
  Fin.cases b (Fin.cases u (Fin.cases h (Fin.cases m (Fin.cases i (three L w X)))))

def test := P.both (.neg (.eq (.var 7) (.lit 2)))
  (Pattern.select (MatrixEval.RejectRoot.root ArithmeticPath.canonical) 11)
def proofCode := P.eq (.var 1) (pair (pair (E.var 7) (.var 8)) (pair (E.var 9) (.var 6)))
def bodyCode := P.eq (.var 10) (pair (E.var 8) (.var 9))

def final := P.both proofCode (.both bodyCode (.neg test))

open private Line.ScreenDepth.plainCost from Q5Bounds.Q5.Lower.Frontend.CodeScreenedDepth

theorem testDepth (ρ : Fin 8 → Fin n) : depth (stage.view ρ test) ≤ 2^245 := by
  have a := Line.ScreenDepth.plainCost
  change Line.ScreenDepth.cost (P.either (.ex 7 (.ex 8 (.ex 9 (.ex 6 (.ex 10 final)))))
    (report unannotated)) ≤ 80000000 at a
  rw [Line.ScreenDepth.cost,Line.ScreenDepth.cost,Line.ScreenDepth.cost,Line.ScreenDepth.cost,
    Line.ScreenDepth.cost,Line.ScreenDepth.cost,final,Line.ScreenDepth.cost,Line.ScreenDepth.cost,
    Line.ScreenDepth.cost] at a
  have p : Row.Rejection.Trail.Prepared stage :=
    ((((Row.Rejection.Trail.Prepared.start.push 7).push 8).push 9).push 6).push 10
  apply (p.bound ρ test).trans
  omega

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveRootSlots

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveRoot
section


/-! # Reading compatibility from the failure of the outer-root check

The five witnesses of badRoot are the tag and payload of the matrix,
the proof header and the rest of the proof, and the code which combines
the payload and that header. The final test therefore uses the very same
header as the positive decoder.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF)
open SetArithmetic (rename three)
open GraphKit (depth depth_and depth_rename)
open Strong (Pf pad get carry extra fit)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Stage Fits Small)
open Row.Rejection.Trail (start)
open Row.Rejection.Probe.Calc (Tree)
open MatrixEval (P E)
open MatrixEval.RejectRoot (badRoot)
open MatrixEval.Coding (pair)
open Row.Recognize (rejectAt)
open MatrixEval.RejectPath
variable {n d : Nat} {Γ : List (HF.Formula n)}
    {X w L i m h u b x r : Fin n}

structure Data (Γ : List (HF.Formula n)) (X x r i m h u b : Fin n) : Prop where
  nX : AddSeed.Pf Γ (number X) 512
  nx : AddSeed.Pf Γ (number x) 512
  nr : AddSeed.Pf Γ (number r) 512
  ni : AddSeed.Pf Γ (number i) 512
  nm : AddSeed.Pf Γ (number m) 512
  nh : AddSeed.Pf Γ (number h) 512
  nu : AddSeed.Pf Γ (number u) 512
  nb : AddSeed.Pf Γ (number b) 512
  req : AddSeed.Pf Γ (pairF x r X) 48
  tag : AddSeed.Pf Γ (pairF i m x) 48
  proof : AddSeed.Pf Γ (pairF h u r) 48
  body : AddSeed.Pf Γ (pairF m h b) 48

private theorem codes (A : Base Γ) (v : Data Γ X x r i m h u b) (L w : Fin n) :
    Fits Γ (stage.view (slots X w L i m h u b) proofCode) (2^230) ∧
    Fits Γ (stage.view (slots X w L i m h u b) bodyCode) (2^230) := by
  let f := slots X w L i m h u b
  have a : Tree Γ stage.slots f stage.reg (.var 1) X 0 :=
    .reg ⟨.there (.there (.there (.there (.there (.there (.there .here)))))),rfl,rfl⟩ v.nX
  have x' : Tree Γ stage.slots f stage.reg (pair (.var 7) (.var 8)) x 1 :=
    .node v.nx v.tag (.reg ⟨.there (.there (.there (.there .here))),rfl,rfl⟩ v.ni)
      (.reg ⟨.there (.there (.there .here)),rfl,rfl⟩ v.nm)
  have r' : Tree Γ stage.slots f stage.reg (pair (.var 9) (.var 6)) r 1 :=
    .node v.nr v.proof (.reg ⟨.there (.there .here),rfl,rfl⟩ v.nh)
      (.reg ⟨.there .here,rfl,rfl⟩ v.nu)
  have l : Tree Γ stage.slots f stage.reg (.var 10) b 0 := .reg ⟨.here,rfl,rfl⟩ v.nb
  have y : Tree Γ stage.slots f stage.reg (pair (.var 8) (.var 9)) b 1 :=
    .node v.nb v.body (.reg ⟨.there (.there (.there .here)),rfl,rfl⟩ v.nm)
      (.reg ⟨.there (.there .here),rfl,rfl⟩ v.nh)
  have t (z : Fin n) : AddSeed.Pf Γ (.eq z z) 48 :=
    AddSeed.pad (A.facts.data.basis.env.refl z) (by decide)
  exact ⟨Tree.checkEq (t:=stage) A a (.node v.nX v.req x' r') (t X) (by decide) (by decide),
    Tree.checkEq (t:=stage) A l y (t b) (by decide) (by decide)⟩

private theorem reportBad
    (t : Fits Γ (Row.Rejection.Trail.initial.view (three L w X) badRoot) d) :
    Fits Γ (Row.Rejection.Trail.initial.view (three L w X) MatrixEval.reject) (d+78) := by
  let J := Row.Rejection.Trail.initial
  let f := three L w X
  have b := Stage.left (u:=J) (f:=f) (p:=badRoot) (report unannotated) t
  have c := Stage.left (u:=J) (f:=f) (p:=MatrixEval.RejectChecks.plain) (report Inst.bad) b
  have a := Stage.left (u:=J) (f:=f) (p:=Inst.combined) (report Unary.bad) c
  have e := Stage.left (u:=J) (f:=f) (p:=Unary.combined) (report TheoryCode.bad) a
  have o := Stage.left (u:=J) (f:=f) (p:=Unary.full) MatrixEval.RejectRoot.Numeric.bad e
  exact Stage.left (u:=J) (f:=f) (p:=MatrixEval.RejectRoot.Numeric.combined)
    MatrixEval.compareRoot o

private theorem assemble (si : Small Γ L i (2^230)) (sm : Small Γ L m (2^230))
    (sh : Small Γ L h (2^230)) (su : Small Γ L u (2^230)) (sb : Small Γ L b (2^230))
    (t : Fits Γ (stage.view (slots X w L i m h u b) final) (2^230+48)) :
    Fits Γ (Row.Rejection.Trail.initial.view (three L w X) MatrixEval.reject) (2^230+500) := by
  let k := start L w X
  have p := Stage.pick (j:=10) (p:=final)
    ((((k.push i 7).push m 8).push h 9).push u 6) sb t
  have q := Stage.pick (j:=6) (p:=.ex 10 final) (((k.push i 7).push m 8).push h 9) su p
  have z := Stage.pick (j:=9) (p:=.ex 6 (.ex 10 final)) ((k.push i 7).push m 8) sh q
  have y := Stage.pick (j:=8) (p:=.ex 9 (.ex 6 (.ex 10 final))) (k.push i 7) sm z
  have a := Stage.pick (j:=7) (p:=.ex 8 (.ex 9 (.ex 6 (.ex 10 final)))) k si y
  exact (reportBad (L:=L) (w:=w) (X:=X) a).pad (by decide)

private theorem finishFacts {p : HF.Formula n}
    (bad : Pf (p.imp .bot :: Γ) .bot (max (2^230+500) 512+73))
    (size : depth p ≤ 2^245) : Pf Γ p (2^234) ∧ depth p ≤ 2^245 := by
  refine ⟨?_,size⟩
  apply bad.impI.classical.enlarge _ (by decide)
  simp only [price,Strong.K,depth]
  omega

private theorem codeFailure (C : P) (f : Fin 8 → Fin n)
    (l : Fits Γ (stage.view f proofCode) (2^230))
    (r : Fits Γ (stage.view f bodyCode) (2^230)) :
    Fits (((stage.view f C).imp .bot)::Γ)
      (stage.view f (.both proofCode (.both bodyCode (.neg C)))) (2^230+48) := by
  let R := (stage.view f C).imp .bot
  have a : Fits (R::Γ) (stage.view f proofCode) (2^230) := fun sz => extra R (l sz)
  have c : Fits (R::Γ) (stage.view f bodyCode) (2^230) := fun sz => extra R (r sz)
  have ref : Fits (R::Γ) (stage.view f (.neg C)) 0 := fun _ => get List.mem_cons_self
  have q := Stage.both (u:=stage) (f:=f) (p:=bodyCode) (q:=.neg C) c ref
  have p := Stage.both (u:=stage) (f:=f) (p:=proofCode) (q:=.both bodyCode (.neg C)) a q
  exact p.pad (by decide)

theorem facts (A : Base Γ) (v : Data Γ X x r i m h u b)
    (no : Pf Γ ((rejectAt X).imp .bot) 24) (nw : Pf Γ (number w) 512)
    (nL : Pf Γ (number L) 512)
    (si : Small Γ L i (2^230)) (sm : Small Γ L m (2^230))
    (sh : Small Γ L h (2^230)) (su : Small Γ L u (2^230)) (sb : Small Γ L b (2^230)) :
    Pf Γ (stage.view (slots X w L i m h u b) test) (2^234) ∧
    depth (stage.view (slots X w L i m h u b) test) ≤ 2^245 := by
  let f := slots X w L i m h u b
  let R := (stage.view f test).imp .bot
  let e := Force.addContext Γ R
  obtain ⟨l,r⟩ := codes A v L w
  have p := codeFailure test f l r
  have t := assemble (X:=X) (w:=w) (si.map e) (sm.map e) (sh.map e) (su.map e) (sb.map e) p
  have bad := noReport (extra R no) (extra R nw) (extra R nL) t
  exact finishFacts bad (testDepth f)
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveRoot
