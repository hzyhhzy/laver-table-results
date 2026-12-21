import Hub.CodeSiteNumericEmitInitial
import Hub.CodeSiteNumericEqualityResolved
import Hub.CodeRowLogicSpecialKind
import Hub.CodeSiteNumericProject
import Hub.CodeSiteNumericLessBound
import Hub.CodeSiteNumericTailRead
import Hub.CodeSiteNumericEmitRules
import Hub.CodeRowBinderAlignPush
import Hub.CodeSiteNumericArithmeticIntro
import Hub.CodeSiteNumericEmptyBase
import Hub.CodeRowUnarySubstLast
import Hub.CodeSiteNumericPureCases
import Hub.CodeSiteRankOmegaRules
import Hub.CodeSiteMeasureSupportConclude
import Hub.CodeSiteMeasureSupportRank
import Hub.ForcingSignedForward

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericQuantMeaningChildren
section






/-! # Producing the finite table of signed body answers

The all-children branch specialises the decoder at the stack in the
prefix induction. In the one-child branch an arbitrary live assignment
at the chosen index first determines the bound test and body sign.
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

variable {P Q : HF.Formula n}

def binderGate (all : Bool) : GateKind := if all then .arrow else .both

def matrix (all : Bool) (i u : Fin n) (P : HF.Formula n) :=
  if all then (HF.Formula.mem i u).imp P else andF (.mem i u) P

theorem matrixSize (all : Bool) (i u : Fin n) (sm : depth P ≤ 200) :
    depth (matrix all i u P) ≤ 210 := by
  cases all <;> simp only [matrix,↓reduceIte,Bool.false_eq_true,depth_and,depth] <;> omega

theorem moveSign (value : Bool) (h : Bi Γ P Q K d) (a : Pf Γ (sign value P) e)
    (sp : depth P ≤ 1000) (sq : depth Q ≤ 1000) :
    Pf Γ (sign value Q) (max d e + 10) := by
  cases value
  · exact pad (h.not.use a (by simp only [GuardRewrite.neg,price,K,depth];omega)) (by omega)
  · exact pad (h.use a (by simp only [price,K,depth];omega)) (by omega)

theorem matrixEvery (value : Bool) (sm : depth P ≤ 200)
    (h : Pf Γ (sign value (matrix value i u P)) d) (hi : Pf Γ (.mem i u) 0) :
    Pf Γ (sign value P) (d+40) := by
  cases value
  · have y : Pf (P::Γ) (andF (.mem i u) P) 24 :=
      (extra P hi).andI (get List.mem_cons_self) (by simp only [price,K,depth_and,depth];omega)
    exact (ap (extra P h) y).impI.enlarge (by simp only [price,K,depth];omega) (by omega)
  · exact pad (ap h hi) (by omega)

theorem matrixOne (value : Bool) (sm : depth P ≤ 200)
    (h : Pf Γ (sign value (matrix (!value) i u P)) d) :
    Pf Γ (.mem i u) (d+40) ∧ Pf Γ (sign value P) (d+40) := by
  cases value
  · let M := HF.Formula.mem i u
    have no : Pf Γ ((M.imp P).imp .bot) d := h
    have bad : Pf ((P.imp .bot)::M::(M.imp .bot)::Γ) .bot 1 :=
      ap (get (d:=0) (p:=M.imp .bot) (.tail _ (.tail _ List.mem_cons_self)))
        (get (d:=0) (.tail _ List.mem_cons_self))
    have f : Pf ((M.imp .bot)::Γ) (M.imp P) 16 :=
      bad.impI.classical.impI.enlarge (by simp only [price,K,depth,M];omega) (by decide)
    have t : Pf (P::Γ) (M.imp P) 2 :=
      (get (Γ:=M::P::Γ) (p:=P) (d:=0) (.tail _ List.mem_cons_self)).impI.enlarge
        (by simp only [price,K,depth,M];omega) le_rfl
    exact ⟨(ap (extra _ no) f).impI.classical.enlarge (of_decide_eq_true rfl) (by omega),
      (ap (extra _ no) t).impI.enlarge (by simp only [price,K,depth];omega) (by omega)⟩
  · have w : Pf Γ (andF (.mem i u) P) d := h
    have r : price (andF (.mem i u) P) ≤ K := by simp only [price,K,depth_and,depth];omega
    exact ⟨pad (w.left r) (by omega),pad (w.right r) (by omega)⟩

def MatrixRead (Γ : List (HF.Formula n)) (all : Bool) (U D p q σ u : Fin n) (d : Nat) :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ i τ, Pf Δ (number i) 0 → Pf Δ (.mem i (f U)) 0 →
      Pf Δ (.mem τ (f U)) 0 → Pf Δ (ordered i (f σ) τ) 0 →
      Bi Δ (onHead (f U) (f D) (f p) (f σ) i)
        (matrix all i (f u) (onHead (f U) (f D) (f q) (f σ) i)) K d

theorem MatrixRead.map (a : MatrixRead Γ all U D p q σ u d) (e : Force.extend g Γ Δ) :
    MatrixRead Δ all (g U) (g D) (g p) (g q) (g σ) (g u) d :=
  fun j => a (Force.comp e j)

theorem readMatrixAt (all : Bool) (B : Ground Γ U) (ord : Pf Γ (ordered i σ τ) 0)
    (branch : Bi Γ (sat U D p τ) ((binderGate all).rel (sat U D h τ) (sat U D q τ)) K (2^234))
    (guard : Bi Γ (sat U D h τ) (.mem i u) K d) :
    Bi Γ (onHead U D p σ i) (matrix all i u (onHead U D q σ i)) K
      (max d (2^234)+100) := by
  have head := satOnHead (D:=D) (p:=p) B ord
  have tail := satOnHead (D:=D) (p:=q) B ord
  have both : Bi Γ ((binderGate all).rel (sat U D h τ) (sat U D q τ))
      (matrix all i u (onHead U D q σ i)) K (max d 11000+20) := by
    cases all
    · exact (guard.and tail).pad (by omega)
    · exact (guard.imp tail).pad (by omega)
  have s := (gateSize (binderGate all) U D h q τ).trans (show 1000 ≤ 2000 by decide)
  have l := (onHeadSize U D p σ i).trans (show 200 ≤ 2000 by decide)
  have a := Tag.bridge head.symm branch l (by rw [satDepth];decide) s
  exact (Tag.bridge a both l s ((matrixSize _ _ _ (onHeadSize ..)).trans (by decide))).pad (by omega)

def BodyAssignments (Γ : List (HF.Formula n)) (U T σ N z a : Fin n) (d : Nat) :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ i r τ, Pf Δ (number i) 0 → Pf Δ (number r) 0 → Pf Δ (pairF i (f a) r) 0 →
      Pf Δ (.mem i (f U)) 0 → Pf Δ (.mem τ (f U)) 0 → Pf Δ (ordered i (f σ) τ) 0 →
      Pf Δ (Assigned (combined Rest.rest) (f T) τ (f N) (f z) r) d

theorem BodyAssignments.map (a₀ : BodyAssignments Γ U T σ N z a d) (e : Force.extend g Γ Δ) :
    BodyAssignments Δ (g U) (g T) (g σ) (g N) (g z) (g a) d :=
  fun j => a₀ (Force.comp e j)

def WithChildren (Γ : List (HF.Formula n)) (many : Bool) (y a u b : Fin n) (d : Nat) :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ W, Pf Δ (finite W) 0 → Pf Δ (accepts (combined Rest.rest) W) 0 →
      Pf Δ (Rest.children many W (f y) (f a) (f u) (f b)) 72 → Pf Δ .bot d

theorem WithChildren.map (a₀ : WithChildren Γ all y a u b d) (e : Force.extend g Γ Δ) :
    WithChildren Δ all (g y) (g a) (g u) (g b) d :=
  fun j => a₀ (Force.comp e j)

theorem signedRenaming (value : Bool) (f : Fin n → Fin m) (P : HF.Formula n) :
    rename f (sign value P) = sign value (rename f P) := by cases value <;> rfl

abbrev binderWork := 2^238 + 2^235 + 100
variable (site : GrammarSite Γ G s Λ A H S) (body : BodyRow Γ S H N z y q b value)
    (live : Pf Γ (.mem σ (s 2)) 0) (na : Pf Γ (number a) 0)
    (assign : BodyAssignments Γ (s 2) (s 4) σ N z a (2^238))

include site body live na assign

theorem everyAnswer (nu : Pf Γ (number u) 0)
    (read : MatrixRead Γ value (s 2) (s 3) p q σ u binderWork)
    (status : Pf Γ (sign value (quantified value (s 2) (s 3) p σ)) (2^236+20030))
    (go : WithChildren Γ true y a u b (2^238)) :
    Pf Γ .bot (binderWork+50000) := by
  have packet : Pf Γ (Prefix.packet true y a u b) (binderWork+41000) := by
    refine pad (BodyRow.every (d:=2^238) (j:=binderWork+100) site body live na.arithmetic nu ?_)
      (by decide)
    intro m Δ f e i r τ ni hi nr pr li lτ ord
    refine ⟨assign e i r τ ni nr pr li lτ ord,?_⟩
    have st := carry e status
    rw [signedRenaming,quantifiedMap] at st
    have hit := quantHeadAt value st li ni
    have mtx := moveSign value (read e i τ ni li lτ ord) hit
      ((onHeadSize ..).trans (by decide)) ((matrixSize _ _ _ (onHeadSize ..)).trans (by decide))
    have mark := matrixEvery value (onHeadSize ..) mtx hi
    exact pad (moveSign value (satOnHead (site.book.ground.map e) ord).symm mark
      ((onHeadSize ..).trans (by decide)) (by rw [satDepth];decide)) (by decide)
  refine pad (Prefix.unpack (e:=2^238) (Q:=.bot) packet (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f e W fw ok kids
  exact go e W fw ok (pad kids (by decide))

omit na in
private theorem chosenAt (ni : Pf Γ (number i) 0) (hi : Pf Γ (.mem i u) 0)
    (nr : Pf Γ (number r) 0) (pr : Pf Γ (pairF i a r) 0)
    (mark : Pf Γ (sign value (onHead (s 2) (s 3) q σ i)) 0)
    (go : WithChildren Γ false y a u b (2^238)) :
    Pf Γ .bot (2^238+22000) := by
  refine pad (BodyRow.one (Q:=.bot) (d:=2^238) (j:=12000) (e:=2^238)
    (i:=i) (a:=a) (r:=r) (u:=u) site body live ni nr ?_ hi pr (of_decide_eq_true rfl) ?_) (by decide)
  · intro m Θ f j τ li lτ ord
    have st := carry j mark
    rw [signedRenaming,onHeadMap] at st
    exact ⟨assign j (f i) (f r) τ (numMap j ni) (numMap j nr) (mapPair j pr) li lτ ord,
      pad (moveSign value (satOnHead (site.book.ground.map j) ord).symm st
        ((onHeadSize ..).trans (by decide)) (by rw [satDepth];decide)) (by decide)⟩
  · intro m Θ f j W fw ok kids
    exact go j W fw ok kids

private theorem chosenAnswer (ni : Pf Γ (number i) 0) (hi : Pf Γ (.mem i u) 0)
    (mark : Pf Γ (sign value (onHead (s 2) (s 3) q σ i)) 0)
    (go : WithChildren Γ false y a u b (2^238)) :
    Pf Γ .bot (2^238+30000) := by
  refine pad (Row.Rejection.Probe.Logic.Special.Counter.join (d:=2^238+22000) site.book.basis
    ni.arithmetic na.arithmetic ?_) (by decide)
  intro Δ e nr pr
  have st := carry e mark
  rw [signedRenaming,onHeadMap] at st
  exact chosenAt (site.map e) (body.map e) (carry e live) (assign.map e)
    (numMap e ni) (carry e hi) (raise0 nr) (raise0 pr) st (go.map e)

theorem oneAnswer
    (read : MatrixRead Γ (!value) (s 2) (s 3) p q σ u binderWork)
    (status : Pf Γ (sign value (quantified (!value) (s 2) (s 3) p σ)) (2^236+20030))
    (go : WithChildren Γ false y a u b (2^238)) :
    Pf Γ .bot (binderWork+50000) := by
  refine pad (withQuantHead (e:=binderWork+45000) value status ?_) (by decide)
  intro m Δ f e i li ni st
  refine pad (Tag.Scheme.withLivePair (Q:=.bot) (d:=binderWork+44000)
    (site.book.ground.map e) li (carry e live) (of_decide_eq_true rfl) ?_) (by decide)
  intro l Θ g j τ lτ ord
  let k := Force.comp e j
  have hit := carry j st
  rw [signedRenaming,onHeadMap] at hit
  have mtx := moveSign value (read k (g i) τ (numMap j ni) (carry j li) lτ ord) hit
    ((onHeadSize ..).trans (by decide)) ((matrixSize _ _ _ (onHeadSize ..)).trans (by decide))
  obtain ⟨hi,mark⟩ := matrixOne value (onHeadSize ..) mtx
  let L := HF.Formula.mem (g i) (g (f u))
  let P := sign value (onHead (g (f (s 2))) (g (f (s 3))) (g (f q)) (g (f σ)) (g i))
  change Pf Θ L _ at hi
  change Pf Θ P _ at mark
  let x := Force.comp (Force.addContext Θ L) (Force.addContext (L::Θ) P)
  let t := Force.comp k x
  have next : Pf (P::L::Θ) .bot (2^238+30000) :=
    chosenAnswer (site.map t) (body.map t) (carry t live) (numMap t na) (assign.map t)
      (numMap (Force.comp j x) ni) (get (.tail _ List.mem_cons_self))
      (get List.mem_cons_self) (go.map t)
  have hp : depth P ≤ 801 := Row.Propositional.signedSize value ((onHeadSize ..).trans (by decide))
  apply (hi.cut ((extra L mark).cut next)).enlarge _ (by decide)
  simp only [price,K,depth,L]
  omega

theorem signedAnswers (all : Bool) (nu : Pf Γ (number u) 0)
    (read : MatrixRead Γ all (s 2) (s 3) p q σ u binderWork)
    (status : Pf Γ (sign value (quantified all (s 2) (s 3) p σ)) (2^236+20030))
    (go : WithChildren Γ (all == value) y a u b (2^238)) :
    Pf Γ .bot (binderWork+50000) := by
  cases value <;> cases all
  · exact everyAnswer site body live na assign nu read status go
  · exact oneAnswer site body live na assign read status go
  · exact oneAnswer site body live na assign read status go
  · exact everyAnswer site body live na assign nu read status go

omit site body live na assign

/-! # Inverting the binder and its inner connective

The two inversions expose one comparison and one body. Only an actual
number on the live stack requires the comparison's truth equation.
-/
def BoundGuard (Γ : List (HF.Formula n)) (U D H σ z x u : Fin n) :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ i τ z' o w l h, Pf Δ (number i) 0 → Pf Δ (.mem i (f U)) 0 →
      Pf Δ (.mem τ (f U)) 0 → Pf Δ (ordered i (f σ) τ) 0 →
      Pf Δ (numeralF z' 0) 0 → Pf Δ (numeralF o 1) 0 → Pf Δ (pairF z' o w) 0 →
      LessCode Δ w (f x) l → Pf Δ (entryF 1 (f H) (f z) l h) 0 →
      Bi Δ (sat (f U) (f D) h τ) (.mem i (f u)) K (2^238+2^235)

theorem BoundGuard.map (a₀ : BoundGuard Γ U D H σ z x u) (e : Force.extend g Γ Δ) :
    BoundGuard Δ (g U) (g D) (g H) (g σ) (g z) (g x) (g u) :=
  fun j => a₀ (Force.comp e j)

theorem quantChildren (site : GrammarSite Γ G s Λ A H S) (all value : Bool)
    (code : BindCode Γ all x y c) (live : Pf Γ (.mem σ (s 2)) 0)
    (na : Pf Γ (number a) 0) (nu : Pf Γ (number u) 0)
    (nN : Pf Γ (number N) 0) (nz : Pf Γ (number z) 0) (zero : Pf Γ (numeralF z 0) 0)
    (ny : Pf Γ (number y) 0) (nb : Pf Γ (number b) 0)
    (label : Pf Γ (numeralF b (truthTag value)) 0)
    (source : Pf Γ (entryF 1 S N z y) 0)
    (row : Pf Γ (entryF 1 H z c p) 0)
    (status : Pf Γ (sign value (sat (s 2) (s 3) p σ)) 0)
    (assign : BodyAssignments Γ (s 2) (s 4) σ N z a (2^238))
    (guard : BoundGuard Γ (s 2) (s 3) H σ z x u)
    (go : WithChildren Γ (all == value) y a u b (2^238)) :
    Pf Γ .bot (binderWork+200000) := by
  obtain ⟨t,z₀,k,z',o,w,l,m,q,v,tag,_,op,zero',one,vr,less,args,body,sort,root⟩ := code
  refine pad (Index.Emit.quant (d:=binderWork+120000) site.book.basis site.fixed
    all tag zero root sort row ?_) (by decide)
  intro m' Δ f e η a₀ _ rq qv qe
  have hop : Pf Γ (numeralF k (binderGate all).tag) 0 := by cases all <;> exact op
  have low : (binderGate all).tag ∈ [5,6,7,8] := by cases all <;> decide
  refine Index.Emit.binary (d:=binderWork+50000) (site.book.basis.map e) (site.fixed.map e)
    (binderGate all).tag low (mapLit e hop) (mapPair e body) (mapPair e args)
    (mapLit e zero) rq ?_
  intro n' Θ g j ξ _ _ np rowL rowB val eq
  let r := Force.comp e j
  have B := site.map r
  have st := carry r status
  have src := carry r source
  rw [signedRenaming,satMap] at st
  rw [entryMap] at src
  have quant := quantStatus all B.book B.add (carry r live) (qv.map j) (carry j qe)
  have read := moveSign value quant st (by rw [satDepth];decide)
    ((quantifiedSize ..).trans (by decide))
  have br : BodyRow Θ ((g ∘ f) S) ((g ∘ f) H) ((g ∘ f) N) ((g ∘ f) z) ((g ∘ f) y) (ξ 19)
      ((g ∘ f) b) value :=
    ⟨numMap r nN,numMap r nz,mapLit r zero,numMap r ny,np,numMap r nb,mapLit r label,src,rowB⟩
  refine signedAnswers B br (carry r live) (numMap r na) (assign.map r) all
    (numMap r nu) ?_ read (go.map r)
  intro o' Ψ h a i τ ni li lτ ord
  let J := Force.comp r a
  have bl := carry a rowL
  rw [entryMap] at bl
  have lt := guard J i τ _ _ _ _ _ ni li lτ ord (mapLit J zero') (mapLit J one)
    (mapPair J vr) (less.map J) bl
  have C := site.map J
  have out := binaryStatus (D:=h (g (f (s 3)))) C.book.basis C.book.ground lτ
    (binderGate all) (val.map a) (carry a eq)
  exact readMatrixAt all C.book.ground ord out lt

theorem answerAtBound (site : GrammarSite Γ G s Λ A H S) (all : Bool)
    (code : BindCode Γ all x y c) (live : Pf Γ (.mem σ (s 2)) 0)
    (nz : Pf Γ (number z) 0) (ny : Pf Γ (number y) 0) (nc : Pf Γ (number c) 0)
    (na : Pf Γ (number a) 0) (no : Pf Γ (number o) 0) (nN : Pf Γ (number N) 0)
    (zero : Pf Γ (numeralF z 0) 0) (one : Pf Γ (numeralF i 1) 0)
    (source : Pf Γ (entryF 1 S N z y) 0)
    (row : Pf Γ (entryF 1 H z c p) 0)
    (pr₁ : Pf Γ (pairF z a r) 0) (pr₂ : Pf Γ (pairF z r h) 0)
    (nu : Pf Γ (number u) 0) (term : Pf Γ (CanHit (combined Rest.rest) 0 x h u) 0)
    (assign : BodyAssignments Γ (s 2) (s 4) σ N z a (2^238))
    (guard : BoundGuard Γ (s 2) (s 3) H σ z x u) :
    Pf Γ (signed (combined Rest.rest) (s 2) (s 3) c p σ a o) (2^238+2^236) := by
  refine pad (bySign (d:=binderWork+210000) ?_) (by decide)
  intro value Δ e st bit
  let b := if value then i else z
  have label : Pf Γ (numeralF b (truthTag value)) 0 := by
    unfold b
    cases value
    · exact zero
    · exact one
  have nb := Row.Rejection.Probe.literalNumber site.book.basis.facts
    (by cases value <;> decide) label.arithmetic
  have nb' : Pf Γ (number b) 900 := nb.enlarge (by decide) (by cases value <;> decide)
  let L := (CanHit (combined Rest.rest) 1 c a o).imp .bot
  let P := number b
  let R := P::L::Δ
  let j := Force.comp (Force.addContext Δ L) (Force.addContext (L::Δ) P)
  let w := Force.comp e j
  have bad : Pf R .bot (binderWork+200000) := by
    have src := carry w source
    have out := carry w row
    rw [entryMap] at src out
    refine quantChildren (site.map w) all value (code.map w) (carry w live)
      (numMap w na) (numMap w nu) (numMap w nN) (numMap w nz) (mapLit w zero)
      (numMap w ny) (b:=b) (get List.mem_cons_self) (mapLit w label) src out
      (extra P (extra L st)) (assign.map w) (guard.map w) ?_
    intro m Θ f k W fw ok kids
    let t := Force.comp w k
    have deny := carry k (get (Γ:=R) (p:=L) (d:=0) (.tail _ List.mem_cons_self))
    have bound := carry t term
    rw [canHitMap] at bound
    unfold L at deny
    rw [rename,canHitMap] at deny
    have bp : f b = if value then f i else f z := by unfold b; cases value <;> rfl
    rw [bp] at kids
    have hit := binderHit (site.book.map t) site.reg site.add all value (code.map t)
      (numMap t nc) (numMap t na) (numMap t no) (mapLit (Force.comp j k) bit)
      (mapLit t zero) (mapLit t one) (mapPair t pr₁) (mapPair t pr₂) bound fw ok kids
    exact pad (ap deny hit) (by decide)
  have sm := canHitSize (Prefix.sizeGood.trans (by decide)) (k:=1) (by decide) c a o
  apply (bad.inlineProof (extra L (numMap e nb'))).impI.classical.enlarge _ (by decide)
  simp only [price,K,L,depth];omega

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericQuantMeaningChildren

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericAssignReal
section






/-! # Extending the object assignment and its numerical stack together

At the head use the singleton table for the new variable. At a successor
index the old row provides both a term lookup and an answer. Shift each
past its own head, keeping the value of the variable unchanged.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open Strong (Pf K pad carry get extra)
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open GraphKit (depth)
open Row.MP.Witness.Reach (Base)
open Row.MP.Tag (mapPair mapLit)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.Rejection.Trail (Fits done)
variable {n : Nat} {Γ : List (HF.Formula n)}
  {i j k t x y z o a r u σ τ N N' A H S : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
attribute [local irreducible] combined Rest.rest

open private Row.MP.parts from Hub.CodeRowMPContext
namespace RealHead

/-- The arithmetic index from the old assignment can have a different
name from the object index. Addition by zero identifies them. -/
private theorem sameStep (B : Base Γ) (nk : Pf Γ (number k) 0)
    (zero : Pf Γ (numeralF z 0) 0) (step : Pf Γ (successor k t) 0)
    (sum : Pf Γ (plus k z j) 72) : Pf Γ (successor j t) 24000 := by
  rw [numeralF] at zero
  let P := plus k z j
  have F := (B.map (Force.addContext Γ P)).facts
  have l := DecoderArithmetic.Unpair.sumZero F.data.basis.env
    (extra P nk).arithmetic (extra P zero).arithmetic
  have eq := DecoderArithmetic.Unpair.LeftProof.sameAdd (v:=j) F.data F.compare
    (AddSeed.pad l (by decide)) (AddSeed.get List.mem_cons_self)
  let E := HF.Formula.eq k j
  have h := DecoderArithmetic.Unpair.shiftSucc (x:=k) (y:=j) (F.data.basis.env.push E)
    (AddSeed.get List.mem_cons_self) (extra E (extra P step)).arithmetic
  exact pad (((h.inlineProof eq).enlarge (show AddSeed.K ≤ K by decide) le_rfl).inlineProof sum)
    (by decide)

/-- After extending both stacks, the same new tag serves the lookup
and the answer. The new displacement is again zero. -/
private theorem oldAt (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem σ (s 2)) 0) (ord : Pf Γ (ordered i σ τ) 0)
    (fresh : Pf Γ (.mem τ (s 2)) 0) (zero : Pf Γ (numeralF z 0) 0)
    (nk : Pf Γ (number k) 0) (nt : Pf Γ (number t) 0)
    (step : Pf Γ (successor k t) 0) (nu : Pf Γ (number u) 24)
    (val : Pf Γ (variableValue (s 2) (s 4) σ k u) 3200)
    (tag : Pf Γ (tagged 0 x t) 0)
    (ans : Pf Γ (CanHit (combined Rest.rest) 0 x r u) (2^237+1000)) :
    Pf Γ (assignedAt (combined Rest.rest) (s 4) τ z r t) (2^237+1220) := by
  let P := variableValue (s 2) (s 4) σ k u
  have h := olderValue (u:=u) (B.map (Force.addContext Γ P)) add (extra P live)
    (extra P ord) (extra P fresh) (extra P nk) (extra P step) (extra P tag)
    (get List.mem_cons_self)
  rw [numeralF] at zero
  have q := DecoderArithmetic.Unpair.sumZero B.ground.env nt.arithmetic zero.arithmetic
  exact assignedAtIntro (d:=2^237+1000) (combinedSize (Rest.small.trans (by decide)))
    (pad nu (by decide)) (pad nt (by decide)) (q.enlarge (by decide) (by decide))
    (pad tag (by decide)) (pad (h.inlineProof val) (by decide)) (pad tag (by decide)) ans

private theorem headAt (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (arg : Pf Γ (.mem i (s 2)) 0) (ord : Pf Γ (ordered i σ τ) 0)
    (fresh : Pf Γ (.mem τ (s 2)) 0) (nz : Pf Γ (number z) 0)
    (ni : Pf Γ (number i) 0) (na : Pf Γ (number a) 0) (nr : Pf Γ (number r) 0)
    (zero : Pf Γ (numeralF z 0) 0) (pair : Pf Γ (pairF i a r) 0)
    (emptyT : Pf Γ (empty t) 0) :
    Pf Γ (assignedAt (combined Rest.rest) (s 4) τ z r t) (2^232+221) := by
  have sg := combinedSize (Rest.small.trans (by decide))
  have h := BindingLaw.atZero (Initial.forBook B.toBook) sg B.toBook (B.laws _ add)
    nz zero.arithmetic ni na.arithmetic nr.arithmetic pair.arithmetic arg ord fresh
  rw [numeralF] at zero
  have e := B.ground.env.emptyEq emptyT.arithmetic zero.arithmetic
  exact assignedAtChange sg B.basis (e.enlarge (by decide) (by decide)) h

private theorem mapOrd {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    (e : Force.extend f Γ Δ) (h : Pf Γ (ordered i σ τ) 0) :
    Pf Δ (ordered (f i) (f σ) (f τ)) 0 := by
  have p := carry e h
  rw [Order.renameOrdered] at p
  exact p

private theorem mapStep {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    (e : Force.extend f Γ Δ) (h : Pf Γ (successor k t) 0) :
    Pf Δ (successor (f k) (f t)) 0 := carry e h

private theorem mapLive {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    (e : Force.extend f Γ Δ) (h : Pf Γ (.mem x y) 0) :
    Pf Δ (.mem (f x) (f y)) 0 := carry e h

private theorem mappedAt {m d : Nat} {Δ : List (HF.Formula m)} {T : Fin n}
    {good : HF.Formula 1} {f : Fin n → Fin m}
    (h : Pf Δ (assignedAt good (f T) (f τ) (f z) (f r) (f t)) d) :
    Pf Δ (rename f (assignedAt good T τ z r t)) d := by
  rw [assignedAtMap]
  exact h

attribute [local irreducible] CanHit assignedAt variableValue

private theorem linkAt (B : Tag.Supplied Γ G s Λ) (reg : Registered Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem σ (s 2)) 0) (ord : Pf Γ (ordered i σ τ) 0)
    (fresh : Pf Γ (.mem τ (s 2)) 0) (nr : Pf Γ (number r) 0)
    (zero : Pf Γ (numeralF z 0) 0) (one : Pf Γ (numeralF o 1) 0)
    (pair : Pf Γ (pairF i a r) 0) (nk : Pf Γ (number k) 0)
    (step : Pf Γ (successor k t) 0)
    (val : Pf Γ (variableValue (s 2) (s 4) σ k u) 3200)
    (nu : Pf Γ (number u) 24) (nj : Pf Γ (number j) 0) (nt : Pf Γ (number t) 0)
    (inc : Pf Γ (successor j t) 0) (ty : Pf Γ (tagged 0 y j) 144)
    (hit : Pf Γ (CanHit (combined Rest.rest) 0 y a u) 144) :
    Pf Γ (assignedAt (combined Rest.rest) (s 4) τ z r t) (2^237+22000) := by
  have sg := combinedSize (Rest.small.trans (by decide))
  refine pad (withTailAnswer (d:=2^237+1220)
    (Q:=assignedAt (combined Rest.rest) (s 4) τ z r t)
    B reg add one nj nt inc pair nr nu ty hit
    ((assignedAtSize sg (s 4) τ z r t).trans (by decide)) ?_) (by decide)
  intro m Θ f g l tag ans
  have p := mapOrd g ord
  have h := carry g val
  rw [valueMap] at h
  have b := B.map g
  have vi := mapLive g live
  have vf := mapLive g fresh
  have n₀ := Row.MP.numMap g nk
  have n₁ := Row.MP.numMap g nt
  have n₂ := Row.MP.numMap g nu
  have zz := mapLit g zero
  have st := mapStep g step
  have out := oldAt (i:=f i) (k:=f k) (t:=f t) (u:=f u) (x:=l) (r:=f r)
    b add vi p vf zz n₀ n₁ st n₂ h tag ans
  exact mappedAt (f:=f) (T:=s 4) out

private theorem linkTail (B : Tag.Supplied Γ G s Λ) (reg : Registered Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem σ (s 2)) 0) (ord : Pf Γ (ordered i σ τ) 0)
    (fresh : Pf Γ (.mem τ (s 2)) 0) (nr : Pf Γ (number r) 0)
    (zero : Pf Γ (numeralF z 0) 0) (one : Pf Γ (numeralF o 1) 0)
    (pair : Pf Γ (pairF i a r) 0) (nk : Pf Γ (number k) 0)
    (step : Pf Γ (successor k t) 0)
    (val : Pf Γ (variableValue (s 2) (s 4) σ k u) 3200)
    (nu : Pf Γ (number u) 24) (nj : Pf Γ (number j) 48)
    (sum : Pf Γ (plus k z j) 72) (ty : Pf Γ (tagged 0 y j) 144)
    (hit : Pf Γ (CanHit (combined Rest.rest) 0 y a u) 144) :
    Pf Γ (assignedAt (combined Rest.rest) (s 4) τ z r t) (2^237+50000) := by
  have sg := combinedSize (Rest.small.trans (by decide))
  have st := sameStep B.basis nk zero step sum
  have nt := AddAdvance.isSuccNumber B.ground.env nk.arithmetic step.arithmetic
  let P := number j
  let L := number t
  let M := successor j t
  let Δ := M::L::P::Γ
  have e : Force.extend id Γ Δ := Force.comp (Force.addContext Γ P)
    (Force.comp (Force.addContext _ L) (Force.addContext _ M))
  suffices h : Pf Δ (assignedAt (combined Rest.rest) (s 4) τ z r t) (2^237+22000) by
    have l := h.inlineProof (extra L (extra P st))
    have m := l.inlineProof (extra P (nt.enlarge (show AddSeed.K ≤ K by decide) le_rfl))
    exact pad (m.inlineProof nj) (by decide)
  have nt' : Pf Δ (number t) 0 := get (.tail _ List.mem_cons_self)
  have nj' : Pf Δ (number j) 0 := get (.tail _ (.tail _ List.mem_cons_self))
  have st' : Pf Δ (successor j t) 0 := get List.mem_cons_self
  have lift {d} {Q : HF.Formula n} (h : Pf Γ Q d) : Pf Δ Q d :=
    extra M (extra L (extra P h))
  exact linkAt (B.map e) reg add (lift live) (lift ord) (lift fresh) (lift nr)
    (lift zero) (lift one) (lift pair) (lift nk) (lift step) (lift val) (lift nu)
    nj' nt' st' (lift ty) (lift hit)

private theorem tailAt (B : Tag.Supplied Γ G s Λ) (reg : Registered Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem σ (s 2)) 0) (ord : Pf Γ (ordered i σ τ) 0)
    (fresh : Pf Γ (.mem τ (s 2)) 0) (nr : Pf Γ (number r) 0)
    (zero : Pf Γ (numeralF z 0) 0) (one : Pf Γ (numeralF o 1) 0)
    (pair : Pf Γ (pairF i a r) 0) (nk : Pf Γ (number k) 0)
    (step : Pf Γ (successor k t) 0)
    (row : Pf Γ (assignRow (combined Rest.rest) (s 4) σ z a k u x y j) 0) :
    Pf Γ (assignedAt (combined Rest.rest) (s 4) τ z r t) (2^237+50000) := by
  have sg := combinedSize (Rest.small.trans (by decide))
  have val := (sampleValue B.ground sg row).2.2.1
  have r₁ := Row.MP.parts row ((assignRowSize sg ..).trans (by decide))
  have r₂ := Row.MP.parts r₁.2.1 r₁.2.2.2
  have r₃ := Row.MP.parts r₂.2.1 r₂.2.2.2
  have r₄ := Row.MP.parts r₃.2.1 r₃.2.2.2
  have r₅ := Row.MP.parts r₄.2.1 r₄.2.2.2
  have r₆ := Row.MP.parts r₅.2.1 r₅.2.2.2
  exact linkTail B reg add live ord fresh nr zero one pair nk step val
    r₁.1 r₂.1 r₃.1 r₆.1 r₆.2.1

private theorem sampleAt (site : GrammarSite Γ G s Λ A H S)
    (live : Pf Γ (.mem σ (s 2)) 0)
    (ord : Pf Γ (ordered i σ τ) 0) (fresh : Pf Γ (.mem τ (s 2)) 0)
    (nr : Pf Γ (number r) 0)
    (zero : Pf Γ (numeralF z 0) 0) (one : Pf Γ (numeralF o 1) 0)
    (nk : Pf Γ (number k) 0) (inc : Pf Γ (successor k t) 0) (pair : Pf Γ (pairF i a r) 0)
    (asn : Pf Γ (Assigned (combined Rest.rest) (s 4) σ N z a) 0)
    (lt : Pf Γ (.mem k N) 0) :
    Pf Γ (assignedAt (combined Rest.rest) (s 4) τ z r t) (2^237+50400) := by
  have sg := combinedSize (Rest.small.trans (by decide))
  refine sample (d:=2^237+50000) (Q:=assignedAt (combined Rest.rest) (s 4) τ z r t)
    sg asn lt ((assignedAtSize sg (s 4) τ z r t).trans (by decide)) ?_
  intro m Θ g e u x y j row
  have p := mapOrd e ord
  have b := site.book.map e
  have vi := mapLive e live
  have vf := mapLive e fresh
  have n₀ := Row.MP.numMap e nk
  have n₁ := Row.MP.numMap e nr
  have zz := mapLit e zero
  have oo := mapLit e one
  have pr := mapPair e pair
  have st := mapStep e inc
  have h := tailAt (i:=g i) (k:=g k) (t:=g t) (u:=u) (x:=x) (y:=y) (j:=j)
    b site.reg site.add vi p vf n₁ zz oo pr n₀ st row
  exact mappedAt (f:=g) (T:=s 4) h

theorem atIndex (site : GrammarSite Γ G s Λ A H S)
    (live : Pf Γ (.mem σ (s 2)) 0) (arg : Pf Γ (.mem i (s 2)) 0)
    (ord : Pf Γ (ordered i σ τ) 0) (fresh : Pf Γ (.mem τ (s 2)) 0)
    (nN : Pf Γ (number N) 0) (nz : Pf Γ (number z) 0)
    (ni : Pf Γ (number i) 0) (na : Pf Γ (number a) 0) (nr : Pf Γ (number r) 0)
    (zero : Pf Γ (numeralF z 0) 0) (one : Pf Γ (numeralF o 1) 0)
    (step : Pf Γ (successor N N') 0) (pair : Pf Γ (pairF i a r) 0)
    (asn : Pf Γ (Assigned (combined Rest.rest) (s 4) σ N z a) 0)
    (lt : Pf Γ (.mem t N') 0) :
    Pf Γ (assignedAt (combined Rest.rest) (s 4) τ z r t) (2^237+2^223) := by
  have sg := combinedSize (Rest.small.trans (by decide))
  have h := headAt (t:=t) (site.book.map (Force.addContext Γ (empty t))) site.add
    (extra _ arg) (extra _ ord) (extra _ fresh) (extra _ nz) (extra _ ni) (extra _ na)
    (extra _ nr) (extra _ zero) (extra _ pair) (get List.mem_cons_self)
  refine pad (Row.Unary.Alignment.belowCases (d:=2^237+50400)
    (P:=assignedAt (combined Rest.rest) (s 4) τ z r t) site.book.basis
    site.book.ground (pad nN (by decide)) step lt ((assignedAtSize sg ..).trans (by decide))
    (pad h (by decide)) ?_) (by decide)
  intro Δ f nk inc below
  have old := carry f asn
  rw [assignedMap] at old
  have p := mapOrd f ord
  have vi := mapLive f live
  have vf := mapLive f fresh
  have n₁ := Row.MP.numMap f nr
  have zz := mapLit f zero
  have oo := mapLit f one
  have pr := mapPair f pair
  have w := sampleAt (i:=i.succ) (k:=0) (t:=t.succ) (N:=N.succ)
    (site.map f) vi p vf n₁ zz oo nk inc pr old below
  exact mappedAt (f:=Fin.succ) (T:=s 4) w

end RealHead

theorem realHead (site : GrammarSite Γ G s Λ A H S)
    (live : Pf Γ (.mem σ (s 2)) 0) (arg : Pf Γ (.mem i (s 2)) 0)
    (ord : Pf Γ (ordered i σ τ) 0) (fresh : Pf Γ (.mem τ (s 2)) 0)
    (nN : Pf Γ (number N) 0) (nz : Pf Γ (number z) 0)
    (ni : Pf Γ (number i) 0) (na : Pf Γ (number a) 0)
    (_nN' : Pf Γ (number N') 0) (nr : Pf Γ (number r) 0)
    (zero : Pf Γ (numeralF z 0) 0) (one : Pf Γ (numeralF o 1) 0)
    (sum : Pf Γ (plus N o N') 0) (pair : Pf Γ (pairF i a r) 0)
    (asn : Pf Γ (Assigned (combined Rest.rest) (s 4) σ N z a) 0) :
    Pf Γ (Assigned (combined Rest.rest) (s 4) τ N' z r) (2^238) := by
  have sg := combinedSize (Rest.small.trans (by decide))
  have st := Row.Rejection.Probe.Calc.readSucc site.book.basis sum (pad one (by decide))
  let P := HF.Formula.mem 0 N'.succ
  let L := successor N.succ N'.succ
  let b := Strong.bind Γ P
  let e := Force.comp b (Force.addContext _ L)
  have p := carry e ord
  rw [Order.renameOrdered] at p
  have q := carry e asn
  rw [assignedMap] at q
  have h := RealHead.atIndex (t:=0) (N':=N'.succ) (site.map e)
    (carry e live) (carry e arg) p (carry e fresh) (Row.MP.numMap e nN)
    (Row.MP.numMap e nz) (Row.MP.numMap e ni) (Row.MP.numMap e na) (Row.MP.numMap e nr)
    (mapLit e zero) (mapLit e one) (get List.mem_cons_self) (mapPair e pair) q
    (get (.tail _ List.mem_cons_self))
  have value := h.inlineProof (carry b st)
  have out : Fits Γ (Assigned (combined Rest.rest) (s 4) τ N' z r) (2^238) :=
    (done value).imp.all.pad (by decide)
  exact out ((assignedSize sg ..).trans (by decide))

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericAssignReal

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericQuantMeaning
section




/-! # Both bounded quantifiers on the actual numerical assignment

The bound was evaluated at two dummy heads. Rebase that graph for
the comparison, then extend the assignment once with the real head
when invoking the signed body clause.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open Strong (Pf carry)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Row.MP (numMap)
open Row.MP.Tag (mapLit)
open private Line.rename_plus from Hub.ClassCost
variable {n : Nat} {Γ : List (HF.Formula n)}
  {N N' H a u t i x y z o p σ A S h c r : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
attribute [local irreducible] combined Rest.rest Assigned emission

theorem binderAnswer (site : GrammarSite Γ G s Λ A H S)
    (fees : ∀ m, RawSeparate.sepF (Arithmetic.clause m) ∈ Λ) (all : Bool)
    (code : BindCode Γ all x y c) (live : Pf Γ (.mem σ (s 2)) 0)
    (nN : Pf Γ (number N) 0) (nz : Pf Γ (number z) 0) (_nx : Pf Γ (number x) 0)
    (ny : Pf Γ (number y) 0) (nc : Pf Γ (number c) 0)
    (na : Pf Γ (number a) 0) (no : Pf Γ (number o) 0) (nN' : Pf Γ (number N') 0)
    (zero : Pf Γ (numeralF z 0) 0) (two : Pf Γ (numeralF t 2) 0)
    (one : Pf Γ (numeralF i 1) 0) (sum : Pf Γ (plus N i N') 0)
    (asn : Pf Γ (Assigned (combined Rest.rest) (s 4) σ N z a) 0)
    (source : Pf Γ (entryF 1 S N' z y) 0)
    (row : Pf Γ (entryF 1 H z c p) 0)
    (pr₁ : Pf Γ (pairF z a r) 0) (pr₂ : Pf Γ (pairF z r h) 0)
    (nu : Pf Γ (number u) 0) (term : Pf Γ (CanHit (combined Rest.rest) 0 x h u) 0)
    (emiss : Pf Γ (emission H (s 2) (s 4) (s 3) σ N t x u) 0) :
    Pf Γ (signed (combined Rest.rest) (s 2) (s 3) c p σ a o) (2^238+2^236) := by
  refine answerAtBound site all code live nz ny nc na no nN' zero one source row
    pr₁ pr₂ nu term ?_ ?_
  · intro m Δ f e j v τ nj nv pr lj lτ ord
    have asn' := carry e asn
    have next := carry e sum
    rw [assignedMap] at asn'
    rw [Line.rename_plus] at next
    have result := realHead (σ:=f σ) (N:=f N) (N':=f N') (i:=j) (r:=v)
      (site.map e) (carry e live) lj ord lτ (numMap e nN) (numMap e nz)
      nj (numMap e na) (numMap e nN') nv (mapLit e zero) (mapLit e one) next pr asn'
    exact result
  · intro m Δ f e j τ z' o' w l h nj lj lτ ord zero' one' vr less rowL
    have src := carry e emiss
    rw [emissionMap] at src
    have result := lessBound (σ:=f σ) (i:=j) (τ:=τ) (N:=f N) (u:=f u)
      (site.book.map e) site.add site.paid (site.fixed.map e) fees
      (carry e live) lj ord lτ (numMap e nN) nj (numMap e nu) (mapLit e two) src
      zero' one' vr (mapLit e zero) less rowL
    exact result

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericQuantMeaning

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGrammarBind
section




/-! # Bounded existential and universal rows in the grammar

The emission table names the term at displacement two. Its numerical
answer and its emission certificate enter the binder rule together.
The formula child, in contrast, receives a real head and displacement zero.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic CodeInduction
open GraphKit (depth)
open Source.Forcing.Arithmetic.Test (numeralF tagged)
open Source.Forcing.Decoder (four)
open Strong (Pf pad carry get)
open Row.Rejection.Trail (Fits done)
open Row.Rejection.Probe.Logic.Special.Alignment (index)
open SetArithmetic (rename)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Source.Forcing.Arithmetic.Test (pairF)
open private Line.rename_num Line.rename_plus Line.rename_number Line.rename_pair
  from Hub.ClassCost
open Row.MP (sat)
open HistoryAgreement.Graph (Ground)
variable {n d j : Nat} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n}
    {Λ : List (HF.Formula 0)} {G good : HF.Formula 1} {R : HF.Formula 5}
    {U H T D : Fin n} {ρ : Fin 4 → Fin n}

namespace Truth
variable {N w x z y A S v t i : Fin n}
attribute [local irreducible] combined Rest.rest

open MatrixEval (E succ equal ltCode exCode allCode)
open Index.Grammar (TreeRule)

open Row.MP (numMap)
open Row.MP.Tag (mapLit)
variable {N' b c p σ o a : Fin n}

theorem GrammarSite.quantified (site : GrammarSite Γ G s Λ A H S)
    (fees : ∀ m, RawSeparate.sepF (Arithmetic.clause m) ∈ Λ)
    (every : Bool) (code : BindCode Γ every x y c)
    (live : Pf Γ (.mem σ (s 2)) 0)
    (nN : Pf Γ (number N) 0) (nz : Pf Γ (number z) 0) (nx : Pf Γ (number x) 0)
    (ny : Pf Γ (number y) 0) (nc : Pf Γ (number c) 0)
    (na : Pf Γ (number a) 0) (no : Pf Γ (number o) 0) (nN' : Pf Γ (number N') 0)
    (nt : Pf Γ (number t) 0) (zero : Pf Γ (numeralF z 0) 0)
    (two : Pf Γ (numeralF t 2) 0) (one : Pf Γ (numeralF i 1) 0)
    (sum : Pf Γ (plus N i N') 0)
    (asn : Pf Γ (Assigned (combined Rest.rest) (s 4) σ N z a) 0)
    (term : Pf Γ (entryF 0 S N t x) 0)
    (source : Pf Γ (entryF 1 S N' z y) 0)
    (row : Pf Γ (entryF 1 H z c p) 0) :
    Pf Γ (signed (combined Rest.rest) (s 2) (s 3) c p σ a o) (2^238+2^237) := by
  have sg := combinedSize (Rest.small.trans (by decide))
  refine pad (site.withBoundTerm (d:=2^238+2^236) nN nz nt nx na zero two term live asn
    ((signedSize sg ..).trans (by decide)) ?_) (by decide)
  intro m Δ f e r h u _ _ pr₁ pr₂ _ nu hit emit
  rw [signedMap]
  have sm := carry e sum
  have av := carry e asn
  have child := carry e source
  have main := carry e row
  rw [Line.rename_plus] at sm
  rw [assignedMap] at av
  rw [entryMap] at child main
  exact binderAnswer (site.map e) fees every (code.map e) (carry e live)
    (numMap e nN) (numMap e nz) (numMap e nx) (numMap e ny) (numMap e nc)
    (numMap e na) (numMap e no) (numMap e nN') (mapLit e zero)
    (mapLit e two) (mapLit e one) sm av child main pr₁ pr₂ nu hit emit

theorem GrammarSite.binderRow (site : GrammarSite Γ G s Λ A H S)
    (fees : ∀ m, RawSeparate.sepF (Arithmetic.clause m) ∈ Λ)
    (η : Nat → Fin n) (every : Bool) (ex : Index.Eval Γ η (.var 17) x)
    (ey : Index.Eval Γ η (.var 18) y) (et : Index.Eval Γ η (.lit 2) t)
    (eu : Index.Eval Γ η (.lit 0) w)
    (en : Index.Eval Γ η (MatrixEval.Table.plus (.var 15) (.lit 1)) N')
    (term : Pf Γ (entryF 0 S (η 15) t x) 0)
    (body : Pf Γ (entryF 1 S N' w y) 0) :
    (TreeRule.hit 1 (.var 15) (.lit 0) (boundTree every (.var 17) (.var 18))).Valid Γ S η := by
  intro N z c en₀ ez ec
  cases en₀ with | var _ nn =>
  cases ex with | var _ xn =>
  cases ey with | var _ yn =>
  cases et with | lit _ tn two =>
  cases en with | add l r nn' sum =>
  cases l
  cases r with | lit _ _ one =>
  have rew := site.rezero η eu ez body
  let R := entryF 1 S N' z (η 18)
  let i := Force.addContext Γ R
  have t := site.map i
  have sg := combinedSize (Rest.small.trans (by decide))
  suffices v : Pf (R::Γ) (entryF 1 S (η 15) z c) (Work+30000) from
    pad (v.inlineProof rew) (by decide)
  refine writeFormula sg t.book.basis t.dom t.law (DecoderArithmetic.Values.num i nn)
    (ez.map i).numeric (ec.map i).numeric ?_
  intro m Δ f j p σ a o live row nN nz zero nc _ na no asn
  let e := Force.comp i j
  refine pad (withBindCode (site.book.map e).basis every (ec.map e)
    (d:=2^238+2^237) ?_) (by decide)
  intro Θ q x y ax ay code
  cases ax; cases ay
  let g := Force.comp e q
  have parent := carry q row
  have child := carry (Force.comp j q) (get (Γ:=R::Γ) (p:=R) (d:=0) List.mem_cons_self)
  have trm := carry g term
  unfold R at child
  rw [entryMap] at parent child trm
  have sa := carry q asn
  have ss := carry g (raise0 sum)
  rw [assignedMap] at sa
  rw [Line.rename_plus] at ss
  have live' := carry q live
  have nN' := numMap q nN
  have nz' := numMap q nz
  have nc' := numMap q nc
  have na' := numMap q na
  have no' := numMap q no
  have zero' := mapLit q zero
  have h := (site.map g).quantified fees every code live'
    nN' nz' (numMap g (raise0 xn)) (numMap g (raise0 yn))
    nc' na' no' (numMap g (raise0 nn'))
    (numMap g (raise0 tn)) zero' (mapLit g (raise0 two)) (mapLit g (raise0 one))
    ss sa trm child parent
  exact h

theorem GrammarSite.binderCase (site : GrammarSite Γ G s Λ A H S)
    (fees : ∀ m, RawSeparate.sepF (Arithmetic.clause m) ∈ Λ) (η : Nat → Fin n) :
    (TreeRule.seen 0 (.var 15) (.lit 2) (.var 17)
      (.seen 1 (MatrixEval.Table.plus (.var 15) (.lit 1)) (.lit 0) (.var 18)
        (.both (.hit 1 (.var 15) (.lit 0) (exCode (.var 17) (.var 18)))
          (.hit 1 (.var 15) (.lit 0) (allCode (.var 17) (.var 18)))))).Valid Γ S η := by
  intro N t x en et ex term N' w y e' ew ey body
  cases en
  exact ⟨site.binderRow fees η false ex ey et ew e' term body,
    site.binderRow fees η true ex ey et ew e' term body⟩

end Truth
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGrammarBind

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGrammarArithmetic
section



/-! # The two arithmetic cases of the numerical grammar -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic CodeInduction
open GraphKit (depth)
open Source.Forcing.Arithmetic.Test (numeralF tagged)
open Source.Forcing.Decoder (four)
open Strong (Pf pad carry get)
open Row.Rejection.Trail (Fits done)
open Row.Rejection.Probe.Logic.Special.Alignment (index)
open SetArithmetic (rename)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Source.Forcing.Arithmetic.Test (pairF)
open private Line.rename_num Line.rename_plus Line.rename_number Line.rename_pair
  from Hub.ClassCost
open Row.MP (sat)
open HistoryAgreement.Graph (Ground)
variable {n d j : Nat} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n}
    {Λ : List (HF.Formula 0)} {G good : HF.Formula 1} {R : HF.Formula 5}
    {U H T D : Fin n} {ρ : Fin 4 → Fin n}

namespace Truth
variable {N w x z y A S v t i : Fin n}
attribute [local irreducible] combined Rest.rest

open MatrixEval (E succ equal ltCode exCode allCode)
open Index.Grammar (TreeRule)

theorem GrammarSite.operation (site : GrammarSite Γ G s Λ A H S)
    (fees : ∀ m, RawSeparate.sepF (Arithmetic.clause m) ∈ Λ)
    (η : Nat → Fin n) (mul : Bool)
    (nx : AddSeed.Pf Γ (number (η 17)) 0) (ny : AddSeed.Pf Γ (number (η 18)) 0)
    (left : Pf Γ (entryF 0 S (η 15) (η 16) (η 17)) 0)
    (right : Pf Γ (entryF 0 S (η 15) (η 16) (η 18)) 0) :
    (TreeRule.hit 0 (.var 15) (.var 16)
      (MatrixEval.binary (Index.Emit.doubleTag mul) (.var 17) (.var 18))).Valid Γ S η := by
  intro N w a en ew ea
  cases en with | var _ nn =>
  cases ew with | var _ nw =>
  have sg := combinedSize (Rest.small.trans (by decide))
  refine pad (writeTerm sg site.book.basis site.dom site.law nn nw ea.numeric ?_) (by decide)
  intro m Δ f j σ r live nN nw na nr assigned
  have q := site.map j
  have l := carry j left
  have u := carry j right
  rw [entryMap] at l u
  have tx := childTerm sg q.book.ground q.law nN nw
    (raise0 (DecoderArithmetic.Values.num j nx)) nr l live assigned
  have ty := childTerm sg q.book.ground q.law nN nw
    (raise0 (DecoderArithmetic.Values.num j ny)) nr u live assigned
  cases ea.map j with | pair t r₃ _ outer =>
  cases t with | lit _ _ two =>
  cases r₃ with | pair o r₂ _ third =>
  cases o with | lit _ _ op =>
  cases r₂ with | pair a₁ r₁ _ second =>
  cases a₁
  cases r₁ with | pair a₂ z _ first =>
  cases a₂
  cases z with | lit _ _ zero =>
  exact doubleOutput (mul:=mul) q.book q.reg q.add q.paid fees q.fixed
    ⟨raise0 zero,raise0 op,raise0 two,raise0 first,raise0 second,raise0 third,raise0 outer⟩ na tx ty

theorem GrammarSite.arithmeticCase (site : GrammarSite Γ G s Λ A H S)
    (fees : ∀ m, RawSeparate.sepF (Arithmetic.clause m) ∈ Λ)
    (η : Nat → Fin n) :
    (TreeRule.seen 0 (.var 15) (.var 16) (.var 17)
      (.seen 0 (.var 15) (.var 16) (.var 18)
        (.both (.hit 0 (.var 15) (.var 16) (MatrixEval.binary 2 (.var 17) (.var 18)))
          (.hit 0 (.var 15) (.var 16) (MatrixEval.binary 3 (.var 17) (.var 18)))))).Valid Γ S η := by
  intro N w x en ew ex hx M v y em ev ey hy
  cases en; cases em; cases ew; cases ev
  cases ex with | var _ xn =>
  cases ey with | var _ yn =>
  exact ⟨site.operation fees η false xn yn hx hy,site.operation fees η true xn yn hx hy⟩

end Truth
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGrammarArithmetic

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericBinary
section


/-! # Binary gates reuse the two child tables by finite union -/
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
open private Line.rename_num Line.rename_pair Line.rename_ex Line.rename_and
  from Hub.ClassCost
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {a u v w t i j x y z o r W : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
attribute [local irreducible] combined Rest.rest

private theorem withBoth (book : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (left : Pf Γ (CanHit (combined Rest.rest) 1 x w u) e)
    (right : Pf Γ (CanHit (combined Rest.rest) 1 y w v) k)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ W, Pf Δ (finite W) 0 → Pf Δ (accepts (combined Rest.rest) W) 0 →
      Pf Δ (entryF 1 W (f x) (f w) (f u)) 3436 →
      Pf Δ (entryF 1 W (f y) (f w) (f v)) 3436 → Pf Δ .bot d) :
    Pf Γ .bot (e+(k+(max (24+2^225) d+1000)+200)+200) := by
  refine withHit (d:=k+(max (24+2^225) d+1000)+200) (by decide : 1 ≤ 1) left ?_
  intro m Δ f h A fa va l
  have p := carry h right
  rw [canHitMap] at p
  refine withHit (d:=max (24+2^225) d+1000) (by decide : 1 ≤ 1) p ?_
  intro n' Θ g b B fb vb r
  have fA := carry b fa
  have vA := carry b va
  rw [renameFinite] at fA
  rw [renameAccepts] at vA
  have b' := Force.comp h b
  refine withMerge (d:=24) (e:=d) (Q:=.bot) (book.map b')
    reg.union fA fb vA vb (of_decide_eq_true rfl) ?_
  intro z Ξ t₁ t₂ W merge fw ok
  have lt := carry (Force.comp b t₂) l
  have rt := carry t₂ r
  rw [entryMap] at lt rt
  exact go (Force.comp b' t₂) W fw ok (merge.left.liftEntry (by decide : 1 ≤ 1) lt)
    (merge.right.liftEntry (by decide : 1 ≤ 1) rt)

private theorem denyAt {P : HF.Formula n} (a : Pf Γ (P.imp .bot) 0) (h : Pf Γ P d) :
    Pf Γ .bot (d+1) := pad (ap a h) (by omega)

theorem binaryHit (book : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (gate : GateKind) (tag : Pf Γ (numeralF t gate.tag) 0)
    (link : Pf Γ (pairF x y r) 0) (pr : Pf Γ (pairF t r a) 0)
    (na : Pf Γ (number a) 0) (nw : Pf Γ (number w) 0) (no : Pf Γ (number o) 0)
    (one : Pf Γ (numeralF i 1) 0) (bit : Pf Γ (gate.bit o u v i) d)
    (left : Pf Γ (CanHit (combined Rest.rest) 1 x w u) e)
    (right : Pf Γ (CanHit (combined Rest.rest) 1 y w v) k) :
    Pf Γ (CanHit (combined Rest.rest) 1 a w o) (d+e+k+2^237+10000) := by
  let L := (CanHit (combined Rest.rest) 1 a w o).imp .bot
  let j := Force.addContext Γ L
  have bad : Pf (L::Γ) .bot (e+(k+(d+2^237+5000)+200)+200) := by
    refine pad (withBoth (d:=d+3600+2^237+1) (book.map j) reg
      (extra L left) (extra L right) ?_) (by omega)
    intro z Ξ t₁ c W fw ok lt rt
    have m₀ := Force.comp j c
    have eq := carry m₀ bit
    rw [bitMap] at eq
    have out := binaryOnTable (book.map m₀) reg add gate (Row.MP.Tag.mapLit m₀ tag)
      (Row.MP.Tag.mapPair m₀ link) (Row.MP.Tag.mapPair m₀ pr)
      (Row.MP.numMap m₀ na) (Row.MP.numMap m₀ nw) (Row.MP.numMap m₀ no)
      (Row.MP.Tag.mapLit m₀ one) eq fw ok
      lt rt
    have deny := carry c (get (Γ:=L::Γ) (p:=L) (d:=0) List.mem_cons_self)
    unfold L at deny
    rw [rename,canHitMap] at deny
    exact denyAt deny out
  have sm := canHitSize (Prefix.sizeGood.trans (by decide)) (k:=1) (by decide) a w o
  apply bad.impI.classical.enlarge _ (by omega)
  simp only [price,K,L,depth];omega

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericBinary

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGateBinaryAnswer
section





/-! # Choosing both child bits and certifying a binary answer -/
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

open Row.Propositional (law)
open GuardRewrite (Bi)
open Source.Forcing.Decoder (four four_map)
variable {c W S A T : Fin n} {R : HF.Formula 5} {e : Nat}

variable {r : Fin n} {P Q : HF.Formula n}
local notation "sg" => Row.Propositional.signed

private theorem selectSign (sp : depth P ≤ 1000) (sq : depth Q ≤ 4000)
    (step : ∀ (v : Bool) {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      Pf Δ (sg v P) 0 → Pf Δ Q d) :
    Pf Γ Q (d+24) := by
  have forward : Pf Γ (P.imp Q) (d+2) :=
    (done (step true (Force.addContext Γ P) (get List.mem_cons_self))).imp
      (by rw [depth];omega)
  have backward : Pf Γ ((P.imp .bot).imp Q) (d+2) :=
    (done (step false (Force.addContext Γ (P.imp .bot)) (get List.mem_cons_self))).imp
      (by rw [depth,depth,depth];omega)
  let L := Q.imp .bot
  have t := ap (get (Γ:=P::L::Γ) (p:=L) (d:=0) (.tail _ List.mem_cons_self))
    (ap (extra P (extra L forward)) (get (d:=0) List.mem_cons_self))
  have u : Pf (L::Γ) (P.imp .bot) (d+6) :=
    t.impI.enlarge (by simp only [price,depth,K];omega) (by omega)
  have f := ap (get (Γ:=L::Γ) (p:=L) (d:=0) List.mem_cons_self)
    (ap (extra L backward) u)
  exact f.impI.classical.enlarge (by simp only [price,K,L,depth];omega) (by omega)

private def choice (v : Bool) (i z : Fin n) : Fin n := if v then i else z

private theorem chooseChild (one : Pf Γ (numeralF i 1) 0) (zero : Pf Γ (numeralF z 0) 0)
    (yes : Pf Γ (signed (combined Rest.rest) U D x p σ w i) 8200)
    (no : Pf Γ (signed (combined Rest.rest) U D x p σ w z) 8200)
    (v : Bool) (sign : Pf Γ (sg v (sat U D p σ)) 0) :
    Pf Γ (numeralF (choice v i z) (truthTag v)) 0 ∧
    Pf Γ (CanHit (combined Rest.rest) 1 x w (choice v i z)) 8226 := by
  have sm (b : Fin n) := fit ((signedSize
    (Prefix.sizeGood.trans (by decide)) U D x p σ w b).trans (by decide))
  cases v with
  | true => exact ⟨one,pad (ap (ap (yes.left (sm i)) sign) one) (by decide)⟩
  | false => exact ⟨zero,pad (ap (ap (no.right (sm z)) sign) zero) (by decide)⟩

private theorem follow (gate : GateKind) (v : Bool)
    (branch : Bi Γ (sat U D b σ) (gate.rel (sat U D p σ) (sat U D q σ)) K (2^234))
    (sign : Pf Γ (sg v (sat U D b σ)) 0) :
    Pf Γ (sg v (gate.rel (sat U D p σ) (sat U D q σ))) (2^234+8) := by
  have h := gateSize gate U D p q σ
  cases v with
  | true => exact pad (branch.use sign (by simp only [price,K,depth,satDepth];omega)) (by decide)
  | false => exact pad (branch.not.use sign
      (by simp only [GuardRewrite.neg,price,K,depth,satDepth];omega)) (by decide)

open private renameId from Hub.CodeSetBlock

private theorem weakening {Δ : List (HF.Formula n)} (e : Force.extend id Γ Δ) : ∀ T ∈ Γ, T ∈ Δ := by
  intro T h
  have q := e T h
  rw [renameId] at q
  exact q

theorem binaryAnswered (book : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (gate : GateKind)
    (tag : Pf Γ (numeralF t gate.tag) 0) (link : Pf Γ (pairF x y r) 0)
    (pr : Pf Γ (pairF t r a) 0)
    (na : Pf Γ (number a) 0) (nw : Pf Γ (number w) 0) (no : Pf Γ (number o) 0)
    (zero : Pf Γ (numeralF z 0) 0) (one : Pf Γ (numeralF i 1) 0)
    (branch : Bi Γ (sat (s 2) (s 3) b σ)
      (gate.rel (sat (s 2) (s 3) p σ) (sat (s 2) (s 3) q σ)) K (2^234))
    (leftOne : Pf Γ (signed (combined Rest.rest) (s 2) (s 3) x p σ w i) 8200)
    (leftZero : Pf Γ (signed (combined Rest.rest) (s 2) (s 3) x p σ w z) 8200)
    (rightOne : Pf Γ (signed (combined Rest.rest) (s 2) (s 3) y q σ w i) 8200)
    (rightZero : Pf Γ (signed (combined Rest.rest) (s 2) (s 3) y q σ w z) 8200) :
    Pf Γ (signed (combined Rest.rest) (s 2) (s 3) a b σ w o)
      (2^237+2^235+2^234+50076) := by
  let d := 2^237+2^235+2^234+50000
  have sm := (signedSize (Prefix.sizeGood.trans (by decide)) (s 2) (s 3) a b σ w o).trans
    (show 1140 ≤ 4000 by decide)
  refine selectSign (P:=sat (s 2) (s 3) p σ) (d:=d+52) (by rw [satDepth];decide) sm ?_
  intro l Δ el left
  refine selectSign (P:=sat (s 2) (s 3) q σ) (d:=d+28) (by rw [satDepth];decide) sm ?_
  intro j Θ er right
  refine bySign (d:=d) ?_
  intro v Ξ h sign bit
  have hi := Force.comp er h
  have e := Force.comp el hi
  have f := weakening e
  have B := book.map e
  have y₁ := chooseChild (one.weaken f) (zero.weaken f)
    (leftOne.weaken f) (leftZero.weaken f) l (left.weaken (weakening hi))
  have y₂ := chooseChild (one.weaken f) (zero.weaken f)
    (rightOne.weaken f) (rightZero.weaken f) j (right.weaken (weakening h))
  have ok := follow gate v (branch.weaken f) sign
  have ans := binaryBit B.basis B.ground gate v l j ok
    (left.weaken (weakening hi)) (right.weaken (weakening h)) (one.weaken f) bit y₁.1 y₂.1
  exact pad (binaryHit B reg add gate (tag.weaken f) (link.weaken f) (pr.weaken f)
    (na.weaken f) (nw.weaken f) (no.weaken f) (one.weaken f) ans y₁.2 y₂.2)
    (by unfold d;decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGateBinaryAnswer

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGateBinary
section



/-! # Signed answers for the four binary connectives -/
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

open Row.Propositional (law)
open GuardRewrite (Bi)
open Source.Forcing.Decoder (four four_map)
variable {c W S A T : Fin n} {R : HF.Formula 5} {e : Nat}

open private Row.Rejection.Probe.Calc.literalChoice
  from Hub.CodeRowLogicSpecialKind
variable {r : Fin n}

theorem binary (book : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (fixed : Least.Fixed Γ Index.Emit.operator A (s 2) (s 2) (s 2) H)
    (law : Pf Γ (Strong.law (test (combined Rest.rest) (term (combined Rest.rest)))
      A S (four H (s 2) (s 4) (s 3))) 0)
    (gate : GateKind)
    (tag : Pf Γ (numeralF t gate.tag) 0) (link : Pf Γ (pairF x y r) 0)
    (pr : Pf Γ (pairF t r a) 0)
    (row : Pf Γ (entryF 1 H z a b) 0) (live : Pf Γ (.mem σ (s 2)) 0)
    (nN : Pf Γ (number N) 0) (nz : Pf Γ (number z) 0)
    (zero : Pf Γ (numeralF z 0) 0)
    (nx : Pf Γ (number x) 0) (ny : Pf Γ (number y) 0) (na : Pf Γ (number a) 0)
    (nw : Pf Γ (number w) 0) (no : Pf Γ (number o) 0)
    (left : Pf Γ (entryF 1 S N z x) 0) (right : Pf Γ (entryF 1 S N z y) 0)
    (assigned : Pf Γ (Assigned (combined Rest.rest) (s 4) σ N z w) 0) :
    Pf Γ (signed (combined Rest.rest) (s 2) (s 3) a b σ w o) (2^238) := by
  let R := (signed (combined Rest.rest) (s 2) (s 3) a b σ w o).imp .bot
  let e := Force.addContext Γ R
  have fail : Pf (R::Γ) .bot (2^237+2^235+2^234+150000) := by
    refine pad (Row.Rejection.Probe.Calc.literalChoice (d:=2^237+2^235+2^234+121000)
      (j:=1) (book.basis.map e) (by decide) ?_) (by decide)
    intro m Δ f j I nI one
    have p := Force.comp e j
    have h := carry p row
    rw [entryMap] at h
    have good : gate.tag ∈ [5,6,7,8] := by cases gate <;> decide
    refine pad (Index.Emit.binary (d:=2^237+2^235+2^234+50077) (book.basis.map p)
      (fixed.map p) gate.tag good (Row.MP.Tag.mapLit p tag) (Row.MP.Tag.mapPair p pr)
      (Row.MP.Tag.mapPair p link) (Row.MP.Tag.mapLit p zero) h ?_) (by decide)
    intro l Θ g v η _ nP nQ r₁ r₂ expr eq
    have u := Force.comp p v
    have B := book.map u
    have branch := binaryStatus (D:=(g ∘ f) (s 3)) B.basis B.ground (carry u live)
      gate expr eq
    have hyp := carry u law
    have l₀ := carry u left
    have r₀ := carry u right
    have asn := carry u assigned
    rw [Strong.renameLaw,four_map] at hyp
    rw [entryMap] at l₀ r₀
    rw [assignedMap] at asn
    have sr := termSize (Prefix.sizeGood.trans (by decide))
    have zero' := Row.MP.Tag.mapLit u zero
    have lAns (c : Fin l) (nc : Pf Θ (number c) 0) := childSigns sr B.ground hyp (carry u nN)
      (carry u nz) zero' (carry u nx) nP (carry u nw) nc l₀ r₁ (carry u live) asn
    have rAns (c : Fin l) (nc : Pf Θ (number c) 0) := childSigns sr B.ground hyp (carry u nN)
      (carry u nz) zero' (carry u ny) nQ (carry u nw) nc r₀ r₂ (carry u live) asn
    have ni : Pf Θ (number (g I)) 0 :=
      (DecoderArithmetic.Values.num v nI).enlarge (by decide) le_rfl
    have one' := Row.MP.Tag.mapLit v (one.enlarge (show AddSeed.K ≤ K by decide) le_rfl)
    have a := binaryAnswered B reg add gate (Row.MP.Tag.mapLit u tag) (Row.MP.Tag.mapPair u link)
      (Row.MP.Tag.mapPair u pr) (carry u na) (carry u nw) (carry u no) zero' one' branch
      (lAns _ ni) (lAns _ (carry u nz)) (rAns _ ni) (rAns _ (carry u nz))
    have deny := carry (Force.comp j v) (get (Γ:=R::Γ) (p:=R) (d:=0) List.mem_cons_self)
    unfold R at deny
    rw [rename,signedMap] at deny
    exact ap deny a
  have sm := signedSize (Prefix.sizeGood.trans (by decide)) (s 2) (s 3) a b σ w o
  apply fail.impI.classical.enlarge _ (by decide)
  simp only [price,K,R,depth];omega

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGateBinary

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericConnectives
section




/-! # The bounded choice of a connective in the grammar

The operation number comes from inside the theory. Use the two
bounds of the grammar to dispatch it to the four possible gates.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic CodeInduction
open GraphKit (depth)
open Source.Forcing.Arithmetic.Test (numeralF tagged)
open Source.Forcing.Decoder (four)
open Strong (Pf pad carry get)
open Row.Rejection.Trail (Fits done)
open Row.Rejection.Probe.Logic.Special.Alignment (index)
open SetArithmetic (rename)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Source.Forcing.Arithmetic.Test (pairF)
open private Line.rename_num Line.rename_plus Line.rename_number Line.rename_pair
  from Hub.ClassCost
open Row.MP (sat)
open HistoryAgreement.Graph (Ground)
variable {n d j : Nat} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n}
    {Λ : List (HF.Formula 0)} {G good : HF.Formula 1} {R : HF.Formula 5}
    {U H T D : Fin n} {ρ : Fin 4 → Fin n}

namespace Truth
variable {N w x z y A S v t i : Fin n}
attribute [local irreducible] combined Rest.rest

open MatrixEval.Coding (pair)
open Index.Grammar (TreeRule)
open Strong (K ap extra)
open Row.Rejection.Probe.Logic.Special.Counter
variable {l r a u : Fin n}
private theorem gateOf (j : Nat) (h : 4 < j) (e : j < 9) : ∃ g : GateKind, g.tag = j := by
  have : j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
  rcases this with rfl|rfl|rfl|rfl
  · exact ⟨.both,rfl⟩
  · exact ⟨.either,rfl⟩
  · exact ⟨.arrow,rfl⟩
  exact ⟨.iff,rfl⟩

private theorem gateCases (B : Row.MP.Witness.Reach.Base Γ)
    (four : AddSeed.Pf Γ (numeralF l 4) 0) (nine : AddSeed.Pf Γ (numeralF r 9) 0)
    (lt : Pf Γ (.mem l t) 0) (gt : Pf Γ (.mem t r) 0)
    (next : ∀ g : GateKind, Pf (numeralF t g.tag :: Γ) (entryF 1 S N z a) (Work+2^232)) :
    Pf Γ (entryF 1 S N z a) (2^239) := by
  let P := (entryF 1 S N z a).imp .bot
  let e := Force.addContext Γ P
  have no (j : Nat) (hj : j < 9) : Pf (P::Γ) ((numeralF t j).imp .bot) (Work+2^232+1000) := by
    by_cases h : j ≤ 4
    · exact pad (extra P (Range.below B h (by decide) four.arithmetic
        (pad lt (by decide)))) (by decide)
    obtain ⟨g,rfl⟩ := gateOf j (by omega) hj
    have k : Pf (numeralF t g.tag :: P :: Γ) (entryF 1 S N z a) (Work+2^232) :=
      (next g).weaken (by
        intro q h
        rcases List.mem_cons.mp h with rfl|h
        · exact List.mem_cons_self
        exact .tail _ (.tail _ h))
    have fail := ap (get (p:=P) (d:=0) (.tail _ List.mem_cons_self)) k
    apply fail.impI.enlarge _ (by decide)
    have sp := Row.Rejection.Probe.literalSizeAll t g.tag
    simp only [price,K,depth]; omega
  have bad := Range.excludes (B.map e) (j:=9) (by decide) (extra P (raise0 nine)).arithmetic
    (pad (extra P gt) (by decide)) no
  apply bad.impI.classical.enlarge _ (by decide)
  have := entrySize (k:=1) (by decide) S N z a
  simp only [P,price,K,depth]; omega

variable (site : GrammarSite Γ G s Λ A H S) (η : Nat → Fin n)
include site

theorem GrammarSite.binaryCase :
    (TreeRule.lt (.lit 4) (.var 16) (.lt (.var 16) (.lit 9)
      (.seen 1 (.var 15) (.lit 0) (.var 17) (.seen 1 (.var 15) (.lit 0) (.var 18)
        (.hit 1 (.var 15) (.lit 0) (pair (.var 16) (pair (.var 17) (.var 18)))))))).Valid Γ S η := by
  intro l t el et low t' r et' er high
    N u x en eu ex hx N' v y en' ev ey hy N'' z a en'' ez ea
  cases et; cases et'; cases en; cases en'; cases en'' with | var _ nn =>
  cases ex with | var _ xn =>
  cases ey with | var _ yn =>
  cases el with | lit _ _ hl =>
  cases er with | lit _ _ hr =>
  refine gateCases site.book.basis hl hr low high ?_
  intro gate
  let L := entryF 1 S (η 15) z (η 17)
  let R := entryF 1 S (η 15) z (η 18)
  let T := numeralF (η 16) gate.tag
  let Δ := R :: L :: T :: Γ
  let e := Force.comp (Force.addContext Γ T)
    (Force.comp (Force.addContext (T::Γ) L) (Force.addContext (L::T::Γ) R))
  have lx := site.rezero η eu ez hx
  have ry := site.rezero η ev ez hy
  have p := site.map e
  suffices out : Pf Δ (entryF 1 S (η 15) z a) (Work+30000) from
    pad ((out.inlineProof (extra L (extra T ry))).inlineProof (extra T lx)) (by decide)
  refine writeFormula (combinedSize (Rest.small.trans (by decide))) p.book.basis p.dom p.law
    (DecoderArithmetic.Values.num e nn) (ez.map e).numeric (ea.map e).numeric ?_
  intro m Θ f j b σ w o live row nN nz zero na nb nw no assigned
  have q := p.map j
  have J := Force.comp e j
  have label := carry j (get (Γ:=Δ) (p:=T) (d:=0)
    (.tail _ (.tail _ List.mem_cons_self)))
  have left := carry j (get (Γ:=Δ) (p:=L) (d:=0) (.tail _ List.mem_cons_self))
  have right := carry j (get (Γ:=Δ) (p:=R) (d:=0) List.mem_cons_self)
  unfold T at label
  rw [Line.rename_num] at label
  unfold L at left
  rw [entryMap] at left
  unfold R at right
  rw [entryMap] at right
  cases ea.map J with
  | pair t link _ pr =>
    cases t
    cases link with
    | pair x y _ pair =>
      cases x; cases y
      exact pad (binary q.book q.reg q.add q.fixed q.law gate label (raise0 pair) (raise0 pr)
        row live nN nz zero (raise0 (DecoderArithmetic.Values.num J xn))
        (raise0 (DecoderArithmetic.Values.num J yn)) na nw no left right assigned) (by decide)

end Truth
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericConnectives

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericRemaining
section








/-! # Closure of the numerical grammar

Use the same arithmetic assignment for all the rules. In particular the
two filter sets are the very sets provided by the construction in Scan.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic CodeInduction
open GraphKit (depth)
open Source.Forcing.Arithmetic.Test (numeralF tagged)
open Source.Forcing.Decoder (four)
open Strong (Pf pad carry get)
open Row.Rejection.Trail (Fits done)
open Row.Rejection.Probe.Logic.Special.Alignment (index)
open SetArithmetic (rename)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Source.Forcing.Arithmetic.Test (pairF)
open private Line.rename_num Line.rename_plus Line.rename_number Line.rename_pair
  from Hub.ClassCost
open Row.MP (sat)
open HistoryAgreement.Graph (Ground)
variable {n d j : Nat} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n}
    {Λ : List (HF.Formula 0)} {G good : HF.Formula 1} {R : HF.Formula 5}
    {U H T D : Fin n} {ρ : Fin 4 → Fin n}

namespace Truth
variable {N w x z y A S v t i : Fin n}
attribute [local irreducible] combined Rest.rest

open MatrixEval (E succ equal ltCode exCode allCode)
open Index.Grammar (TreeRule)

theorem GrammarSite.successorCase (site : GrammarSite Γ G s Λ A H S) (η : Nat → Fin n) :
    (TreeRule.seen 0 (.var 15) (.var 16) (.var 17)
      (.hit 0 (.var 15) (.var 16) (succ (.var 17)))).Valid Γ S η := by
  intro N w x en ew ex row M w' y em ew' ey
  cases en; cases ew; cases em with | var _ nn =>
  cases ew' with | var _ nw =>
  cases ex with | var _ nx =>
  have sg := combinedSize (Rest.small.trans (by decide))
  refine pad (writeTerm sg site.book.basis site.dom site.law nn nw ey.numeric ?_) (by decide)
  intro m Δ f j σ a live nN nw ny na assigned
  have q := site.map j
  have g := carry j row
  rw [entryMap] at g
  have t := childTerm sg q.book.ground q.law nN nw
    (raise0 (DecoderArithmetic.Values.num j nx)) na g live assigned
  cases ey.map j with | pair c₂ inner _ outer =>
  cases c₂ with | lit _ _ two =>
  cases inner with | pair c₁ args _ second =>
  cases c₁ with | lit _ _ one =>
  cases args with | pair source c₀ _ first =>
  cases source
  cases c₀ with | lit _ _ zero =>
  exact succOutput q.book q.reg q.add q.paid q.fixed
    ⟨raise0 zero,raise0 one,raise0 two,raise0 first,raise0 second,raise0 outer⟩ ny t

theorem grammar (reg : Registered Λ) (add : adjoinF ∈ Λ) (paid : Row.Rejection.Term.law ∈ Λ)
    (fees : ∀ m, RawSeparate.sepF (Arithmetic.clause m) ∈ Λ) : Scan.Closed Λ G := by
  intro n Γ s A H S book dom fixed law m Δ f j η _
  have a : GrammarSite Γ G s Λ A H S := ⟨book,reg,add,paid,dom,fixed,law⟩
  have b := a.map j
  exact ⟨b.variableCase η, b.zeroCase η, b.successorCase η, b.arithmeticCase fees η,
    b.constantCase η false, b.constantCase η true, b.equalityCase η, b.lessCase fees η,
    b.negationCase η, b.binaryCase η, b.binderCase fees η⟩

end Truth
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericRemaining

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericFinish
section




/-! # Registration of both scans at the reflection site -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Funded
open Q5Bounds.Q5.Lower
open LaverWA0
open CodeInduction
open GraphKit (depth)
open Prepared.Comparison.Root.Proof
open Prepared.Comparison.Root.Proof.Rest (rest)
open Prepared.Comparison.Root (ScanTables)
variable {ps : List (HF.Formula 5)}

open Scan.Truth.Arithmetic (clause clauseSmall)

def comparison (ps : List (HF.Formula 5)) :=
  Scan.profile ++ (clause false :: clause true :: ps)

theorem comparisonSmall (h : ∀ p ∈ ps, depth p ≤ 210) : ∀ p ∈ comparison ps, depth p ≤ 9000 := by
  intro p i
  rcases List.mem_append.mp i with i | i
  · exact Scan.profileSize p i
  rcases List.mem_cons.mp i with rfl | i
  · exact (clauseSmall false).trans (by decide)
  rcases List.mem_cons.mp i with rfl | i
  · exact (clauseSmall true).trans (by decide)
  exact (h _ i).trans (by decide)

theorem registered : Scan.Registered (adjoinF :: extra (comparison ps)) :=
  fun _ i => .tail _ (List.mem_map_of_mem (f:=RawSeparate.sepF)
    (List.mem_append_right schemaTables (.tail _ (.tail _ (.tail _ (.tail _
      (List.mem_append_left _ i)))))))

theorem arithmeticPaid (mul : Bool) :
    RawSeparate.sepF (clause mul) ∈ adjoinF :: extra (comparison ps) := by
  have h : clause mul ∈ clause false :: clause true :: ps := by
    cases mul
    · exact List.mem_cons_self
    exact .tail _ List.mem_cons_self
  exact .tail _ (List.mem_map_of_mem (f:=RawSeparate.sepF)
    (List.mem_append_right schemaTables (.tail _ (.tail _ (.tail _ (.tail _
      (List.mem_append_right Scan.profile h)))))))

/-- All term and formula cases hold for the two scans at this site.
The predicate and all Separation instances are fixed before any proof
or arithmetic assignment is supplied to the verifier. -/
theorem scanTables :
    ScanTables (adjoinF :: extra (comparison ps)) Prepared.Tag.rankF (combined rest) :=
  Scan.ofGrammar registered
    (Scan.Truth.grammar registered List.mem_cons_self termPaid arithmeticPaid)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Funded
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericFinish

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureProofProfile
section






/-! # One list of separation formulas for the comparison and the measure

Use the same two image predicates, the three Boolean and cone filters,
the normality fiber and the bounded intersection in both listings. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0
open GraphKit (depth)

def filters : List (HF.Formula 5) :=
  Image.filters ++ (Fiber.test :: SupportedIndex.test :: Slices.filters)

theorem filtersSmall : ∀ q ∈ filters, depth q ≤ 210 := by
  intro q h
  rcases List.mem_append.mp h with h | h
  · exact Image.small q h
  rcases List.mem_cons.mp h with rfl | h
  · exact Fiber.small
  rcases List.mem_cons.mp h with rfl | h
  · exact SupportedIndex.small
  exact Slices.small q h

def profile := Funded.comparison filters

theorem filterPaid {q} (h : q ∈ filters) : q ∈ profile :=
  List.mem_append_right _ (.tail _ (.tail _ h))

theorem imagesPaid : ∀ q ∈ Image.filters, q ∈ profile :=
  fun _ h => filterPaid (List.mem_append_left _ h)

theorem fiberPaid : Fiber.test ∈ profile :=
  filterPaid (List.mem_append_right _ List.mem_cons_self)

theorem supportPaid : SupportedIndex.test ∈ profile :=
  filterPaid (List.mem_append_right _ (.tail _ List.mem_cons_self))

theorem slicesPaid : ∀ q ∈ Slices.filters, q ∈ profile :=
  fun _ h => filterPaid (List.mem_append_right _ (.tail _ (.tail _ h)))

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureProofProfile
