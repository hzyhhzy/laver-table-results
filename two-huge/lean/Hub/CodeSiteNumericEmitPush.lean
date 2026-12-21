import Hub.CodeSiteNumericEmitRules
import Hub.CodeSiteNumericLeastBase
import Hub.CodeRowTrailProof
import Hub.CodeSitePositiveNumeric
import Hub.CodeSiteTagReport
import Hub.CodeRowMPContext
import Hub.CodeRowUnaryCounter29
import Hub.CodeSearchAdjoinPatch

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmitPush
section


/-! # A tracked assignment survives extending only the translated stack -/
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

open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open private Row.MP.parts from Hub.CodeRowMPContext
open private Least.liveNum from Hub.CodeSiteNumericEmitRules
open private withTrackAt from Hub.CodeSiteNumericEmitRules

open private pushValue nextSum setEntry from Hub.CodeSiteNumericEmitRules

private theorem pushAt (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem τ (s 2)) 0) (ord : Pf Γ (ordered a τ τ') 0)
    (live' : Pf Γ (.mem τ' (s 2)) 0)
    (tr : Pf Γ (trackAt (s 2) (s 4) σ τ i w r x y v) 24)
    (step : Pf Γ (successor r r') 0) :
    Pf Γ (trackEntry (s 2) (s 4) σ τ' i w r') (2^234) := by
  obtain ⟨nx,h,_,sz⟩ := Row.MP.parts tr ((trackAtSize ..).trans (by decide))
  obtain ⟨ny,h,_,sz⟩ := Row.MP.parts h sz
  obtain ⟨left,h,_,sz⟩ := Row.MP.parts h sz
  obtain ⟨right,h,_,sz⟩ := Row.MP.parts h sz
  obtain ⟨vs,vt,_⟩ := Row.MP.parts h sz
  let P := number y
  let Q := variableValue (s 2) (s 4) τ y v
  let u := Force.comp (Force.addContext Γ P) (Force.addContext (P::Γ) Q)
  suffices out : Pf (Q::P::Γ) (trackEntry (s 2) (s 4) σ τ' i w r') (2^233+1700) by
    exact pad ((out.inlineProof (extra P vt)).inlineProof ny) (by decide)
  refine pad (withSuccAt (u:=y) (d:=2^233+600) (B.map u).basis
    (get (.tail _ List.mem_cons_self)) ((trackEntrySize ..).trans (by decide)) ?_) (by decide)
  intro Δ g nt t
  let l := Force.comp u g
  let C := B.map l
  have o := carry l ord
  have a := carry l left
  have b := carry l right
  have c := carry l vs
  have h := carry g (show Pf (Q::P::Γ) Q 0 from get List.mem_cons_self)
  rw [Order.renameOrdered] at o
  rw [Line.rename_plus] at a b
  rw [valueMap] at c
  unfold Q at h
  rw [valueMap] at h
  have v := pushValue C add (carry l live) o (carry l live')
    (Row.MP.numMap g (a:=y) (get (.tail _ List.mem_cons_self))) nt t h
  have sum := nextSum (r':=r'.succ) C.basis (pad b (by decide)) (carry l step) t
  have n := Row.MP.numMap l nx
  rw [trackEntryMap]
  exact setEntry (pad (Least.liveNum C.ground n) (by decide))
    (pad (Least.liveNum C.ground nt) (by decide)) (pad n (by decide)) nt
    (pad a (by decide)) sum (pad c (by decide)) v

theorem pushTracks (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem τ (s 2)) 0) (_arg : Pf Γ (.mem a (s 2)) 0)
    (ord : Pf Γ (ordered a τ τ') 0) (live' : Pf Γ (.mem τ' (s 2)) 0)
    (tr : Pf Γ (Tracks (s 2) (s 4) σ τ N w r) 0)
    (step : Pf Γ (successor r r') 0) :
    Pf Γ (Tracks (s 2) (s 4) σ τ' N w r') (2^235) := by
  let L := HF.Formula.mem (0 : Fin (n+1)) (s 2).succ
  let M := HF.Formula.mem (0 : Fin (n+1)) N.succ
  let f := Force.comp (Strong.bind Γ L) (Force.addContext (L :: Γ.map (rename Fin.succ)) M)
  let Δ := M :: L :: Γ.map (rename Fin.succ)
  suffices h : Pf Δ (trackEntry (s 2).succ (s 4).succ σ.succ τ'.succ 0 w.succ r'.succ)
      (2^234+9000) by
    have k : Fits Γ (Tracks (s 2) (s 4) σ τ' N w r') (2^234+9008) :=
      (done h).imp.imp.all
    exact k.pad (by decide) ((tracksSize ..).trans (by decide))
  have t := carry f tr
  rw [tracksMap] at t
  refine withTrackAt (i:=0) (d:=2^234) t (get List.mem_cons_self)
    (get (.tail _ List.mem_cons_self)) ((trackEntrySize ..).trans (by decide)) ?_
  intro m Θ g e x y v row
  let l := Force.comp f e
  have o := carry l ord
  rw [Order.renameOrdered] at o
  rw [trackEntryMap]
  exact pushAt (B.map l) add (carry l live) o (carry l live') row (carry l step)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmitPush

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmitOperator
section






/-! # The emission operator and its closure -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Index
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open SetArithmetic (rename)
open Row.MP.Witness.Reach (Base)
open Row.Rejection
open Trail (Fits Stage)
open Strong (Pf K pad get ap carry)
open GraphKit (depth depth_rename)
open MatrixEval (P E)
open MatrixEval.Coding (pair)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open DecoderArithmetic.Values (num)
open private Line.rename_plus Line.rename_num Line.rename_pair Line.rename_comp
  from Hub.ClassCost
variable {B : SortContext sig} {n m o j k d : Nat} {Γ : List (HF.Formula n)}
  {Δ : List (HF.Formula o)} {g : Fin n → Fin o} {t : Stage B m} {f : Fin m → Fin n}
  {η : Nat → Fin n} {x y z a b c R L M l v H : Fin n} {α β γ : E} {p q : P}
open Probe.Logic.Special
open Root.Proof (entryF)
variable {mode : Bool} {s : Fin n}
open HistoryAgreement.Graph (Ground)
open Row.Rejection.Trail (done)
open Probe.Logic.Special.Alignment (indexMap)
open Root.Proof (entryMap)
open Root.Proof.Scan
open Source.Forcing.Decoder (four)
open private Line.rename_number Line.rename_ex Line.rename_and Line.rename_or
  from Hub.ClassCost
namespace Emit
variable {U Y i N : Fin n} {Q : HF.Formula n} {r : Rule}

/-! ## The one-step emission operator

The inputs are i,Y,U. Registers 15 to 19 represent arbitrary numbers.
A term rule additionally binds register 20 below two. Each intermediate
expression value is bound over the live region. In a demand the field
triple must be present in Y. The output triple must have address i. -/

section
def bindNum (U : Fin n) (p : HF.Formula (n+1)) : HF.Formula n :=
  ex (andF (.mem 0 U.succ) (andF (number 0) p))

def opGraph : MatrixEval.Op → Fin n → Fin n → Fin n → HF.Formula n
  | .pair => pairF
  | .add => VonNeumannArithmetic.plus
  | .mul => fun _ _ _ => .bot

def graph : E → {n : Nat} → Fin n → (Nat → Fin n) → Fin n → HF.Formula n
  | .var j, _, _, η, x => .eq (η j) x
  | .lit j, _, _, _, x => numeralF x j
  | .bin op α β, _, U, η, x =>
    bindNum U <| bindNum U.succ <|
      andF (graph α U.succ.succ (Fin.succ ∘ Fin.succ ∘ η) 1) <|
      andF (graph β U.succ.succ (Fin.succ ∘ Fin.succ ∘ η) 0)
        (opGraph op 1 0 x.succ.succ)

def triple (U : Fin n) (η : Nat → Fin n) (α β γ : E) (q : HF.Formula (n+3)) :
    HF.Formula n :=
  let e := Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ η
  let V := U.succ.succ.succ
  bindNum U <| bindNum U.succ <| bindNum U.succ.succ <|
    andF (graph α V e 2) <| andF (graph β V e 1) <| andF (graph γ V e 0) q

def applies (U Y i : Fin n) (η : Nat → Fin n) (m : Bool) : Rule → HF.Formula n
  | .both a b => orF (applies U Y i η m a) (applies U Y i η m b)
  | .demand j h a b rest =>
    andF (triple U η h a b (entryF j Y.succ.succ.succ 2 1 0)) (applies U Y i η m rest)
  | .output a b => triple U η (key m) a b
      (Alignment.index (tag m) i.succ.succ.succ 2 1 0)

def args (w x y a b z : Fin n) (j : Nat) :=
  if j = 15 then w else if j = 16 then x else if j = 17 then y else
  if j = 18 then a else if j = 19 then b else z

def small (U z : Fin n) : HF.Formula n :=
  bindNum U (andF (numeralF 0 2) (.mem z.succ 0))

def choose (U Y i w x y a b : Fin n) :=
  orF (bindNum U (andF (small U.succ 0)
    (applies U.succ Y.succ i.succ (args w.succ x.succ y.succ a.succ b.succ 0) true terms)))
    (applies U Y i (args w x y a b w) false formulas)

def stepAt (U Y i : Fin n) : HF.Formula n :=
  bindNum U <| bindNum U.succ <| bindNum U.succ.succ <|
  bindNum U.succ.succ.succ <| bindNum U.succ.succ.succ.succ <|
  choose U.succ.succ.succ.succ.succ Y.succ.succ.succ.succ.succ i.succ.succ.succ.succ.succ
    4 3 2 1 0

def operator : HF.Formula 5 := stepAt 2 1 0
end

/-! ## Changing the slots in the emission operator -/

section
theorem bindMap (g : Fin n → Fin o) (p : HF.Formula (n+1)) :
    rename g (bindNum U p) = bindNum (g U) (rename (Fin.cases 0 (Fin.succ ∘ g)) p) := by
  rw [bindNum,Line.rename_ex,Line.rename_and,Line.rename_and,Line.rename_number]
  rfl

theorem opMap (g : Fin n → Fin o) (op : MatrixEval.Op) :
    rename g (opGraph op x y z) = opGraph op (g x) (g y) (g z) := by
  cases op
  all_goals simp only [opGraph,Line.rename_plus,Line.rename_pair,rename]

theorem graphMap (g : Fin n → Fin o) :
    rename g (graph α U η x) = graph α (g U) (g ∘ η) (g x) := by
  induction α generalizing n o with
  | var => rfl
  | lit => exact Line.rename_num .. 
  | bin op a b u v =>
    rw [graph,bindMap,bindMap,Line.rename_and,Line.rename_and,u,v,opMap]
    rfl

theorem tripleMap (g : Fin n → Fin o) {P : HF.Formula (n+3)} :
    rename g (triple U η α β γ P) = triple (g U) (g ∘ η) α β γ
      (rename (Fin.cases 0 (Fin.succ ∘ Fin.cases 0 (Fin.succ ∘ Fin.cases 0 (Fin.succ ∘ g)))) P) := by
  simp only [triple,bindMap,Line.rename_and,graphMap]
  rfl

theorem appliesMap (g : Fin n → Fin o) :
    rename g (applies U Y i η mode r) = applies (g U) (g Y) (g i) (g ∘ η) mode r := by
  induction r with
  | both _ _ h j => rw [applies,Line.rename_or,h,j,applies]
  | output =>
    rw [applies,tripleMap,Alignment.indexMap]
    rfl
  | demand _ _ _ _ _ h =>
    rw [applies,Line.rename_and,tripleMap,entryMap,h]
    rfl

theorem argsMap (g : Fin n → Fin o) :
    g ∘ args x y z a b c = args (g x) (g y) (g z) (g a) (g b) (g c) := by
  funext j
  simp only [Function.comp_apply,args]
  split_ifs <;> rfl

theorem smallMap (g : Fin n → Fin o) :
    rename g (small U x) = small (g U) (g x) := by
  rw [small,bindMap,Line.rename_and,Line.rename_num,rename]
  rfl

theorem chooseMap (g : Fin n → Fin o) :
    rename g (choose U Y i x y z a b) = choose (g U) (g Y) (g i) (g x) (g y) (g z) (g a) (g b) := by
  rw [choose,Line.rename_or,bindMap,Line.rename_and,smallMap,appliesMap,appliesMap,argsMap,argsMap]
  rfl

theorem stepMap (g : Fin n → Fin o) :
    rename g (stepAt U Y i) = stepAt (g U) (g Y) (g i) := by
  rw [stepAt,bindMap,bindMap,bindMap,bindMap,bindMap,chooseMap]
  rfl

theorem operatorAt :
    Strong.test operator (Source.Forcing.Decoder.four Y U a b) i = stepAt U Y i := by
  rw [Strong.test,operator,stepMap]
  rfl
end

/-! ## Each evaluation witness proves its graph in the live universe -/

section
open private Root.Proof.Scan.live from Hub.CodeSiteNumericLeastBase
open Root.ScanSize (height)
variable {σ : Nat → Fin n} {p' : HF.Formula (n+1)}

theorem put (G : Ground Γ U) (x : Fin n) (nx : AddSeed.Pf Γ (number x) 2048)
    (h : Fits Γ (rename (atSlot x) p') d) :
    Fits Γ (bindNum U p') (max d 2050+60) := by
  unfold bindNum
  refine Fits.pad (Fits.some (d:=max 2050 (max 2048 d + 24)+24) x ?_) (by omega)
  rw [Line.rename_and,rename,Line.rename_and,Line.rename_number]
  exact (done (Root.Proof.Scan.live G nx)).and
    ((done (nx.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl)).and h)

def Agree (k : Nat) (η σ : Nat → Fin n) :=
  ∀ j, 15 ≤ j → j ≤ k → η j = σ j

theorem Agree.map (eq : Agree k η σ) (g : Fin n → Fin o) :
    Agree k (g ∘ η) (g ∘ σ) := fun j lo hi => congrArg g (eq j lo hi)

private theorem binaryIntro {op : MatrixEval.Op} {u v : Nat}
    (G : Ground Γ U) (nx : AddSeed.Pf Γ (number x) 0)
    (ny : AddSeed.Pf Γ (number y) 0)
    (l : Fits Γ (graph α U σ x) (5000*u+5000))
    (r : Fits Γ (graph β U σ y) (5000*v+5000))
    (p : AddSeed.Pf Γ (opGraph op x y z) 0) :
    Fits Γ (graph (.bin op α β) U σ z) (5000*(max u v+1)+5000) := by
  rw [graph]
  let b := max (5000*u+5000) (max (5000*v+5000) 0 + 24)+24
  refine Fits.pad (put (d:=max b 2050+60) G x (AddSeed.pad nx (by decide)) ?_)
    (by unfold b; omega)
  rw [bindMap]
  refine put (d:=b) G y (AddSeed.pad ny (by decide)) ?_
  rw [Line.rename_comp,Line.rename_and,Line.rename_and,graphMap,graphMap,opMap]
  exact l.and (r.and (done (p.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl)))

private theorem graphIntroAux (A : Base Γ) (G : Ground Γ U) (eq : Agree k η σ)
    (h : Eval Γ η α x) (ok : legal k α = true) :
    Fits Γ (graph α U σ x) (5000*height α+5000) := by
  induction h with
  | var j n =>
    simp only [legal,decide_eq_true_eq] at ok
    rw [graph,eq j ok.1 ok.2]
    exact done ((A.facts.data.basis.env.refl _).enlarge (by decide) (by rw [height];decide))
  | lit _ _ p =>
    rw [graph,height]
    exact done (p.enlarge (by decide) (by decide))
  | pair l r _ p hl hr =>
    simp only [legal,Bool.and_eq_true] at ok
    rw [height]
    exact binaryIntro (op:=.pair) G l.numeric r.numeric (hl ok.1) (hr ok.2) p
  | add l r _ p hl hr =>
    simp only [legal,Bool.and_eq_true] at ok
    rw [height]
    exact binaryIntro (op:=.add) G l.numeric r.numeric (hl ok.1) (hr ok.2) p

theorem graphIntro (A : Base Γ) (G : Ground Γ U) (eq : Agree k η σ)
    (h : Eval Γ η α x) (ok : Cheap k α) : Fits Γ (graph α U σ x) 2000000 :=
  (graphIntroAux A G eq h ok.1).pad (by have := ok.2.1;omega)

theorem writeTriple {P : HF.Formula (n+3)} (A : Base Γ) (G : Ground Γ U) (eq : Agree k η σ)
    (ex : Eval Γ η α x) (ey : Eval Γ η β y) (ez : Eval Γ η γ z)
    (hx : Cheap k α) (hy : Cheap k β) (hz : Cheap k γ)
    (body : Pf Γ (rename (atSlot z ∘ Fin.cases 0 (Fin.succ ∘ atSlot y) ∘
      Fin.cases 0 (Fin.succ ∘ Fin.cases 0 (Fin.succ ∘ atSlot x))) P) d) :
    Fits Γ (triple U σ α β γ P) (max 2000000 d+300) := by
  let price := max 2000000 (max 2000000 (max 2000000 d + 24) + 24) + 24
  unfold triple
  refine Fits.pad (put (d:=max (max price 2050+60) 2050+60) G x
    (AddSeed.pad ex.numeric (by decide)) ?_) (by unfold price;omega)
  rw [bindMap]
  refine put (d:=max price 2050+60) G y (AddSeed.pad ey.numeric (by decide)) ?_
  rw [bindMap,bindMap]
  refine put (d:=price) G z (AddSeed.pad ez.numeric (by decide)) ?_
  rw [Line.rename_comp,Line.rename_comp,Line.rename_and,Line.rename_and,Line.rename_and,
    graphMap,graphMap,graphMap]
  exact (graphIntro A G eq ex hx).and ((graphIntro A G eq ey hy).and
    ((graphIntro A G eq ez hz).and (done body)))
end

/-! ## Closing a row in the least emission table

Reading a demand fixes one positive row. The rule for the subtree
retains that very witness when preparing a proof at the output.
Only the output chooses an address and invokes the fixed point. -/

section
open Root.Proof (entered entrySize)
open private Probe.Calc.literalChoice from Hub.CodeRowLogicSpecialKind
variable {σ : Nat → Fin n}

/-- A height allowance for assembling the selected disjunct. -/
def credits : Rule → Nat
  | .both a b => max (credits a) (credits b) + 13
  | .demand _ _ _ _ tail => max 2000300 (credits tail) + 24
  | .output _ _ => 2000300

def Insert (Γ : List (HF.Formula n)) (U H : Fin n) (σ : Nat → Fin n) (m : Bool) (r : Rule) :=
  ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
    ∀ i, AddSeed.Pf Δ (number i) 0 →
      Fits Δ (applies (g U) (g H) i (g ∘ σ) m r) (credits r) → Pf Δ (.mem i (g H)) (2^232)

private theorem demandIntro (A : Base Γ) (G : Ground Γ U) (eq : Agree k η σ)
    (ex : Eval Γ η α x) (ey : Eval Γ η β y) (ez : Eval Γ η γ z)
    (hx : Cheap k α) (hy : Cheap k β) (hz : Cheap k γ)
    (hit : Pf Γ (entryF j H x y z) 0) :
    Fits Γ (triple U σ α β γ (entryF j H.succ.succ.succ 2 1 0)) 2000300 := by
  refine writeTriple (d:=0) A G eq ex ey ez hx hy hz ?_
  rw [entryMap]
  exact hit

private theorem restrict (A : Base Γ) (G : Ground Γ U)
    (s : Insert Γ U H σ mode (.demand j α β γ r))
    (eq : Agree k η σ) (ex : Eval Γ η α x) (ey : Eval Γ η β y) (ez : Eval Γ η γ z)
    (hx : Cheap k α) (hy : Cheap k β) (hz : Cheap k γ)
    (hit : Pf Γ (entryF j H x y z) 0) : Insert Γ U H σ mode r := by
  intro m Δ g e i ni part
  refine s e i ni ?_
  rw [applies,credits]
  have h := carry e hit
  rw [entryMap] at h
  exact (demandIntro (A.map e) (G.map e) (eq.map g)
    (ex.map e) (ey.map e) (ez.map e) hx hy hz h).and part

private theorem finish (A : Base Γ) (G : Ground Γ U) (eq : Agree (width mode) η σ)
    (s : Insert Γ U H σ mode (.output β γ))
    (ex : Eval Γ η (key mode) x) (ey : Eval Γ η β y) (ez : Eval Γ η γ z)
    (hy : Cheap (width mode) β) (hz : Cheap (width mode) γ) :
    Pf Γ (entryF (tag mode) H x y z) (2^239) := by
  have hk : tag mode ≤ 1 := by cases mode <;> decide
  have hx : Cheap (width mode) (key mode) := by cases mode <;> decide
  let R := entryF (tag mode) H x y z
  let N := R.imp .bot
  let u := Force.addContext Γ N
  have no : Pf (N::Γ) .bot (2^232+30000) := by
    refine pad (Probe.Calc.literalChoice (d:=2^232+12000) (j:=tag mode) (A.map u)
      (by omega) ?_) (by omega)
    intro m Δ f e l nl lab
    have h := Force.comp u e
    refine pad (Root.withNumericAddress (d:=2^232+100) (A.map h) nl lab (num h ex.numeric)
      (num h ey.numeric) (num h ez.numeric) ?_) (by decide)
    intro m' Θ g e' i a b ni addr
    have w := Force.comp h e'
    have out := s w i ni (by
      rw [applies,credits]
      refine writeTriple (d:=132) (A.map w) (G.map w) (eq.map _) (ex.map w) (ey.map w)
        (ez.map w) hx hy hz ?_
      rw [Alignment.indexMap]
      exact addr.read hk)
    have no := carry (Force.comp e e') (get (Γ:=N::Γ) (p:=N) (d:=0) List.mem_cons_self)
    unfold N R at no
    rw [rename,rename,entryMap] at no
    exact pad (ap no (entered hk addr out)) (by decide)
  apply no.impI.classical.enlarge _ (by decide)
  simp only [N,price,depth,K,R]
  have := entrySize hk H x y z
  omega

theorem fromInsert (A : Base Γ) (G : Ground Γ U) (eq : Agree (width mode) η σ)
    (s : Insert Γ U H σ mode r) (ok : checkedAt mode r = true) : Closed Γ H η mode r := by
  induction r generalizing n with
  | both a b left right =>
    rw [Closed]
    rw [checkedAt,Bool.and_eq_true] at ok
    constructor
    · refine left A G eq ?_ ok.1
      intro m Δ g e i ni t
      refine s e i ni ?_
      rw [credits,applies]
      exact (t.left _).pad (by omega)
    · refine right A G eq ?_ ok.2
      intro m Δ g e i ni t
      refine s e i ni ?_
      rw [credits,applies]
      exact (t.right _).pad (by omega)
  | demand j α β γ rest ih =>
    simp only [checkedAt,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨_,hx,hy,hz⟩,tail⟩ := ok
    rw [Closed]
    intro m Δ g e x y z ex ey ez hit
    have r : Insert Δ (g U) (g H) (g ∘ σ) mode (.demand j α β γ rest) :=
      fun i => s (Force.comp e i)
    exact ih (A.map e) (G.map e) (eq.map g)
      (restrict (A.map e) (G.map e) r (eq.map g) ex ey ez hx hy hz hit) tail
  | output β γ =>
    rw [checkedAt,decide_eq_true_eq] at ok
    rw [Closed]
    intro m Δ g e x y z ex ey ez
    exact finish (A.map e) (G.map e) (eq.map g) (fun i => s (Force.comp e i))
      ex ey ez ok.1 ok.2
end

/-! ## Closure from the fixed point on the decoder's own numbers

This is introduction at an arbitrary numerical assignment. The number
representing each intermediate expression is already present in the
current universe. No evaluation in the standard naturals enters the
object proof. -/

section
private theorem smallIntro (A : Base Γ) (G : Ground Γ U)
    (two : AddSeed.Pf Γ (numeralF x 2) 0) (lt : AddSeed.Pf Γ (.mem z x) 0) :
    Fits Γ (small U z) 2110 := by
  have nx := Probe.literalNumber A.facts (show 2 ≤ 31 by decide) (AddSeed.pad two (by decide))
  refine put (d:=24) G x (AddSeed.pad nx (by decide)) ?_
  rw [Line.rename_and,Line.rename_num,rename]
  exact (done (two.enlarge (by decide) le_rfl)).and (done (lt.enlarge (by decide) le_rfl))

private theorem chooseTerm (A : Base Γ) (G : Ground Γ U)
    (nz : AddSeed.Pf Γ (number z) 0)
    (small : ∃ t, AddSeed.Pf Γ (numeralF t 2) 0 ∧ AddSeed.Pf Γ (.mem z t) 0)
    (proof : Fits Γ (applies U H i (args x y a b c z) true terms) (credits terms)) :
    Fits Γ (choose U H i x y a b c) 3000000 := by
  obtain ⟨t,two,lt⟩ := small
  unfold choose
  refine Fits.pad (Fits.left _ (put (d:=max 2110 (credits terms)+24) G z
    (AddSeed.pad nz (by decide)) ?_)) (by decide)
  rw [Line.rename_and,smallMap,appliesMap,argsMap]
  exact (smallIntro A G two lt).and proof

private theorem chooseFormula
    (proof : Fits Γ (applies U H i (args x y a b c x) false formulas) (credits formulas)) :
    Fits Γ (choose U H i x y a b c) 3000000 :=
  (proof.right _).pad (by decide)

private theorem block (G : Ground Γ U)
    (nx : AddSeed.Pf Γ (number x) 0)
    (ny : AddSeed.Pf Γ (number y) 0)
    (na : AddSeed.Pf Γ (number a) 0)
    (nb : AddSeed.Pf Γ (number b) 0)
    (nc : AddSeed.Pf Γ (number c) 0)
    (proof : Fits Γ (choose U H i x y a b c) 3000000) :
    Fits Γ (stepAt U H i) 3000300 := by
  unfold stepAt
  refine put (d:=3000240) G x (AddSeed.pad nx (by decide)) ?_
  rw [bindMap]
  refine put (d:=3000180) G y (AddSeed.pad ny (by decide)) ?_
  rw [bindMap,bindMap]
  refine put (d:=3000120) G a (AddSeed.pad na (by decide)) ?_
  rw [bindMap,bindMap,bindMap]
  refine put (d:=3000060) G b (AddSeed.pad nb (by decide)) ?_
  rw [bindMap,bindMap,bindMap,bindMap]
  refine put (d:=3000000) G c (AddSeed.pad nc (by decide)) ?_
  rw [Line.rename_comp,Line.rename_comp,Line.rename_comp,Line.rename_comp,chooseMap]
  exact proof

private theorem writeAt (dom : Least.Domain Γ U N)
    (h : Least.Fixed Γ operator N U U U H)
    (ni : AddSeed.Pf Γ (number i) 0)
    (body : Fits Γ (stepAt U H i) 3000300) : Pf Γ (.mem i H) (2^232) := by
  have q := dom.mem (ni.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl)
  have setup := h.small
  apply Strong.pad (h.into (e:=3000300) q ?_) (by decide)
  rw [operatorAt]
  apply body
  have r := GraphKit.depth_rename (Fin.cases i (Source.Forcing.Decoder.four H U U U)) operator
  change depth (Strong.test operator (Source.Forcing.Decoder.four H U U U) i) = _ at r
  rw [operatorAt] at r
  omega

private theorem matchArgs (h : k = 19 ∨ k = 20)
    (z : Fin n) (last : k = 20 → η 20 = z) :
    Agree k η (args (η 15) (η 16) (η 17) (η 18) (η 19) z) := by
  intro j lo hi
  have : j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | rfl | exact last (by omega)

theorem closure (A : Base Γ) (G : Ground Γ U) (dom : Least.Domain Γ U N)
    (h : Least.Fixed Γ operator N U U U H) : EmissionClosed Γ H := by
  intro o Δ f e η mode nums bound
  have enough : 19 ≤ width mode := by cases mode <;> decide
  have all : ∀ j, 15 ≤ j → j ≤ 19 → AddSeed.Pf Δ (number (η j)) 0 :=
    fun j lo hi => nums j lo (hi.trans enough)
  have gen : ∀ {m} {Θ : List (HF.Formula m)} {g : Fin o → Fin m},
      Force.extend g Δ Θ → ∀ i, AddSeed.Pf Θ (number i) 0 →
      Fits Θ (choose (g (f U)) (g (f H)) i (g (η 15)) (g (η 16))
        (g (η 17)) (g (η 18)) (g (η 19))) 3000000 → Pf Θ (.mem i (g (f H))) (2^232) := by
    intro m Θ g u i ni proof
    let k := Force.comp e u
    exact writeAt (dom.map k) (h.map k) ni (block (G.map k)
      (num u (all 15 (by decide) (by decide))) (num u (all 16 (by decide) (by decide)))
      (num u (all 17 (by decide) (by decide))) (num u (all 18 (by decide) (by decide)))
      (num u (all 19 (by decide) (by decide))) proof)
  cases mode with
  | false =>
    have w := matchArgs (η:=η) (k:=width false) (.inl rfl) (η 15) (by intro h; cases h)
    refine fromInsert (A.map e) (G.map e) w ?_ formulasChecked.1
    intro m Θ g u i ni proof
    rw [argsMap] at proof
    exact gen u i ni (chooseFormula proof)
  | true =>
    have w := matchArgs (η:=η) (k:=width true) (.inr rfl) (η 20) (fun _ => rfl)
    refine fromInsert (A.map e) (G.map e) w ?_ termsChecked.1
    intro m Θ g u i ni proof
    rw [argsMap] at proof
    obtain ⟨t,two,lt⟩ := bound rfl
    let k := Force.comp e u
    exact gen u i ni (chooseTerm (A.map k) (G.map k)
      (num u (nums 20 (by decide) le_rfl)) ⟨g t,liftNum u two,DecoderArithmetic.Values.carry u lt⟩ proof)
end

/-! ## Size and monotonicity of the emission operator

Check arithmetic atoms once by renaming. There is no expansion of the
large arithmetic formulas when we traverse the fifteen emission rules.
-/

section
open private LaverWA0.VonNeumannArithmetic.neg from Q5Bounds.Theory.VonNeumannArithmetic
open GraphKit (depth_and depth_ex)
open Greatest (check)
open Root.ScanSize (height)

private theorem numSize (x : Fin n) (j : Nat) : depth (numeralF x j) ≤ 5*j+9 := by
  induction j generalizing n with
  | zero => rw [numeralF]; exact of_decide_eq_true rfl
  | succ j ih =>
    rw [numeralF,depth_ex,depth_and,AddAdvance.succDepth]
    have := ih (0 : Fin (n+1))
    omega

local macro "localSlot" : tactic => `(tactic| (
  intro hu
  have he := congrArg Fin.val hu
  simp only [Fin.val_succ, Fin.val_zero, Fin.val_one, Fin.val_two] at he
  omega))

private def Safe (Y : Fin n) (F : HF.Formula n) (d : Nat) :=
  depth F ≤ d ∧ check true Y F = true

private theorem absent {l : Nat} (F : HF.Formula l) (b : Bool) (g : Fin l → Fin n)
    (clear : ∀ j, g j ≠ Y) : check b Y (rename g F) = true := by
  induction F generalizing n b with
  | bot => rfl
  | mem x y | eq x y => simp [rename, check, clear]
  | imp p q hp hq =>
    rw [rename, check, hp _ g clear, hq _ g clear]; rfl
  | all p ih =>
    rw [rename, check]
    apply ih
    exact Fin.cases (show (0 : Fin (n+1)) ≠ Y.succ by localSlot) (fun j => by simpa using clear j)

private theorem arguments {a b c d : Fin n}
    (a' : a ≠ Y) (b' : b ≠ Y) (c' : c ≠ Y) (d' : d ≠ Y) :
    ∀ j, Source.Forcing.Decoder.four a b c d j ≠ Y :=
  Fin.cases a' (Fin.cases b' (Fin.cases c' (Fin.cases d' (fun j => j.elim0))))

private theorem numberOK (u : x ≠ Y) : Safe Y (number x) 19 := by
  refine ⟨(AddAdvance.numDepth _).le, ?_⟩
  have h := absent (number (0 : Fin 1)) true (fun _ => x) (fun _ => u)
  rw [Line.rename_number] at h
  exact h

private theorem litOK (u : x ≠ Y) (bound : j ≤ 31) : Safe Y (numeralF x j) 180 := by
  refine ⟨(numSize ..).trans (by omega), ?_⟩
  have h := absent (numeralF (0 : Fin 1) j) true (fun _ => x) (fun _ => u)
  rw [Line.rename_num] at h
  exact h

private theorem opOK (op : MatrixEval.Op) (a : x ≠ Y) (b : y ≠ Y) (c : z ≠ Y) :
    Safe Y (opGraph op x y z) 180 := by
  have h := absent (opGraph op 0 1 2) true (Source.Forcing.Decoder.four x y z z) (arguments a b c c)
  cases op with
  | pair =>
    rw [opGraph, Line.rename_pair] at h
    exact ⟨(Row.MP.Tag.size ..).le.trans (by decide),h⟩
  | add =>
    rw [opGraph, Line.rename_plus] at h
    exact ⟨(AddAdvance.graphDepth ..).le.trans (by decide),h⟩
  | mul => exact ⟨by rw [opGraph,depth]; decide,rfl⟩

private theorem indexOK (small : j ≤ 1) (a : i ≠ Y) (b : x ≠ Y) (c : y ≠ Y) (e : z ≠ Y) :
    Safe Y (Alignment.index j i x y z) 180 := by
  have h := absent (Alignment.index j 0 1 2 3) true (Source.Forcing.Decoder.four i x y z) (arguments a b c e)
  rw [indexMap] at h
  exact ⟨Alignment.indexSize small ..,h⟩

variable {F P' : HF.Formula n} {l : Nat}

private theorem Safe.pad (h : Safe Y F d) (le : d ≤ l) : Safe Y F l := ⟨h.1.trans le,h.2⟩

private theorem Safe.and (h : Safe Y F d) (t : Safe Y P' l) :
    Safe Y (andF F P') (max d l + 3) := by
  constructor
  · rw [depth_and]; have := h.1; have := t.1; omega
  · simp only [andF,LaverWA0.VonNeumannArithmetic.neg,check,Bool.not_true,Bool.not_false,h.2,t.2]; rfl

private theorem Safe.or (h : Safe Y F d) (t : Safe Y P' l) :
    Safe Y (orF F P') (max d l + 2) := by
  constructor
  · simp only [orF,LaverWA0.VonNeumannArithmetic.neg,depth]; have := h.1; have := t.1; omega
  · simp only [orF,LaverWA0.VonNeumannArithmetic.neg,check,Bool.not_true,Bool.not_false,h.2,t.2]; rfl

private theorem bind {p : HF.Formula (n+1)} (_a : U ≠ Y) (h : Safe Y.succ p d) :
    Safe Y (bindNum U p) (max 19 d + 9) := by
  have v := numberOK (x:=(0 : Fin (n+1))) (Y:=Y.succ) (by localSlot)
  have w : Safe Y.succ (.mem 0 U.succ) 0 := ⟨le_rfl,by simp [check]; localSlot⟩
  have t := w.and (v.and h)
  constructor
  · rw [bindNum,depth_ex]; have := t.1; omega
  · simp only [bindNum,ex,LaverWA0.VonNeumannArithmetic.neg,check,Bool.not_true,Bool.not_false,t.2]; rfl

private theorem graphOK (a : U ≠ Y) (v : ∀ j, η j ≠ Y) (w : x ≠ Y)
    (q : legal k α = true) : Safe Y (graph α U η x) (180 + 24 * height α) := by
  induction α generalizing n with
  | var j =>
    rw [graph,height]
    exact ⟨by rw [depth];decide,by simp [check,v,w]⟩
  | lit j => exact litOK w (of_decide_eq_true q)
  | bin op l r ih jh =>
    have lr : legal k l = true ∧ legal k r = true := by
      cases op <;> simp [legal] at q <;> exact q
    have ay : U.succ ≠ Y.succ := by simpa
    have av : U.succ.succ ≠ Y.succ.succ := by simpa
    have vv : ∀ j, (Fin.succ ∘ Fin.succ ∘ η) j ≠ Y.succ.succ := by simp [v]
    have hl := ih (x:=1) av vv (by localSlot) lr.1
    have hr := jh (x:=0) av vv (by localSlot) lr.2
    have ho := opOK (x:=1) (y:=0) (z:=x.succ.succ) (Y:=Y.succ.succ)
      op (by localSlot) (by localSlot) (by simpa)
    rw [graph, height]
    exact (bind a (bind ay (hl.and (hr.and ho)))).pad (by omega)

private theorem entryOK (s : j ≤ 1) (a : x ≠ Y) (b : y ≠ Y) (c : z ≠ Y) :
    Safe Y (entryF j Y x y z) 190 := by
  have h := indexOK (i:=(0 : Fin (n+1))) (Y:=Y.succ) (x:=x.succ) (y:=y.succ) (z:=z.succ)
    s (by localSlot) (by simpa) (by simpa) (by simpa)
  have t : Safe Y.succ (.mem 0 Y.succ) 0 := ⟨le_rfl,by simp [check]; localSlot⟩
  exact ⟨Root.Proof.entrySize s ..,by
    simp only [entryF,ex,LaverWA0.VonNeumannArithmetic.neg,check,Bool.not_true,Bool.not_false,(t.and h).2]; rfl⟩

private theorem tripleOK {p : HF.Formula (n+3)}
    (a : U ≠ Y) (v : ∀ j, η j ≠ Y)
    (l : Cheap k α) (r : Cheap k β) (s : Cheap k γ)
    (t : Safe Y.succ.succ.succ p 190) : Safe Y (triple U η α β γ p) 8000 := by
  have u : U.succ.succ.succ ≠ Y.succ.succ.succ := by simpa
  have w : ∀ j, (Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ η) j ≠ Y.succ.succ.succ := by simp [v]
  have x := graphOK (x:=2) u w (by localSlot) l.1
  have y := graphOK (x:=1) u w (by localSlot) r.1
  have z := graphOK (x:=0) u w (by localSlot) s.1
  have q := bind (U:=U.succ.succ) (by simpa) (x.and (y.and (z.and t)))
  have f := bind (U:=U.succ) (by simpa) q
  have := l.2.1
  have := r.2.1
  have := s.2.1
  exact (bind a f).pad (by omega)

private theorem keyOK (m : Bool) : Cheap (width m) (key m) := by
  cases m <;> decide +kernel

private def rankBound : Rule → Nat
  | .both l r => max (rankBound l) (rankBound r) + 2
  | .demand _ _ _ _ r => max 8000 (rankBound r) + 3
  | .output .. => 8000

private theorem rulesOK (a : U ≠ Y) (v : ∀ j, η j ≠ Y) (z : i ≠ Y)
    (q : checkedAt mode r = true) : Safe Y (applies U Y i η mode r) (rankBound r) := by
  induction r with
  | both l r ih jh =>
    rw [checkedAt,Bool.and_eq_true] at q
    rw [applies,rankBound]
    exact ((ih q.1).or (jh q.2))
  | demand j α β γ rest ih =>
    rw [checkedAt,Bool.and_eq_true,decide_eq_true_eq] at q
    obtain ⟨⟨s,ha,hb,hc⟩,t⟩ := q
    have e := entryOK (Y:=Y.succ.succ.succ) (x:=2) (y:=1) (z:=0)
      s (by localSlot) (by localSlot) (by localSlot)
    rw [applies,rankBound]
    exact ((tripleOK a v ha hb hc e).and (ih t))
  | output α β =>
    rw [checkedAt,decide_eq_true_eq] at q
    have e := indexOK (i:=i.succ.succ.succ) (Y:=Y.succ.succ.succ) (x:=2) (y:=1) (z:=0)
      (j:=tag mode) (by cases mode <;> decide) (by simpa) (by localSlot) (by localSlot) (by localSlot)
    rw [applies,rankBound]
    exact (tripleOK a v (keyOK mode) q.1 q.2 (e.pad (by decide))).pad (by decide)

private theorem stepOK : Safe (1 : Fin 5) operator 8400 := by
  have smallOK : Safe (7 : Fin 11) (small 8 0) 240 := by
    have l := litOK (Y:=(8 : Fin 12)) (x:=0) (j:=2) (by decide) (by decide)
    have t : Safe (8 : Fin 12) (.mem 1 0) 0 := ⟨le_rfl,rfl⟩
    exact (bind (U:=8) (Y:=7) (by decide) (l.and t)).pad (by decide)
  have left := rulesOK (Y:=(7 : Fin 11)) (U:=8) (i:=6)
    (η:=args 5 4 3 2 1 0) (by decide)
    (by intro j; unfold args; repeat' first | decide | split) (by decide) termsChecked.1
  have right := rulesOK (Y:=(6 : Fin 10)) (U:=7) (i:=5)
    (η:=args 4 3 2 1 0 4) (by decide)
    (by intro j; unfold args; repeat' first | decide | split) (by decide) formulasChecked.1
  have a := (bind (U:=7) (Y:=6) (by decide) (smallOK.and left)).or right
  have h : Safe (6 : Fin 10) (choose 7 6 5 4 3 2 1 0) 8300 := a.pad (by decide +kernel)
  have h := bind (U:=6) (Y:=5) (n:=9) (by decide) h
  have h := bind (U:=5) (Y:=4) (n:=8) (by decide) h
  have h := bind (U:=4) (Y:=3) (n:=7) (by decide) h
  have h := bind (U:=3) (Y:=2) (n:=6) (by decide) h
  exact (bind (U:=2) (Y:=1) (n:=5) (by decide) h).pad (by decide)

theorem operatorDepth : depth operator ≤ 8400 := stepOK.1
theorem operatorPositive : check true 1 operator = true := stepOK.2
end

end Emit
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Index
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmitOperator

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackValue
section



/-! # From variable evaluation to an equality in the supplied diagram -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic CodeInduction
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Source.Forcing.Decoder (four)
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_and)
open HistoryAgreement.Graph (Ground)
open Row.Rejection.Term (tripleMap)
open Row.Rejection.Probe.Logic.Special.Alignment (index indexMap indexSize)
open Row.MP (sat satMap)
open private Line.rename_number Line.rename_num Line.rename_pair Line.rename_plus
  Line.rename_and Line.rename_ex from Hub.ClassCost
variable {n m d k j : Nat} {Γ : List (HF.Formula n)} {ρ : Fin k → Fin n}
   {U T D H σ τ x y i z a N h p b w r u v : Fin n} {good : HF.Formula 1}

namespace Truth
open Least (someIn)
open Strong (Pf K pad carry extra get ap fit)
open Row.MP.Witness.Reach (Base)
open Row.MP (Move satDepth)
open Row.Rejection.Probe.Logic.Special.Alignment (Atomic meaning meaningSize rel relMap tuple)
open Row.Recognize (close)
open private Row.MP.parts from Hub.CodeRowMPContext
open private alignTriple from Hub.CodeSiteNumericEmitRules
open private Least.tagNum Least.liveNum from Hub.CodeSiteNumericEmitRules
variable {R : HF.Formula 1} {π : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
  {c t s l a' b' : Fin n}

theorem valueTriple (A : Base Γ) (tb : Pf Γ (tagged 0 b z) 0)
    (val : Pf Γ (variableValue U T τ z u) 0) :
    Pf Γ (tripleF T b τ u) 530000 := by
  refine pad (withValue (Q:=tripleF T b τ u) (d:=520000) val
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f e v _ h eq
  have C := A.map e
  have same := Row.Unary.Lookup.boundCodeSame C h
    (pad (Row.MP.Tag.mapTag e tb) (by decide)) (Order.AtRank.refl (by decide) C.eq (f z))
  rw [tripleMap]
  exact alignTriple C (pad same (by decide)) eq

private theorem transportOutput (E : Order.EqEnv Γ) (h : Pf Γ (.eq a u) (2^234+32))
    (src : Pf Γ (tripleF T b τ a) 24) : Pf Γ (tripleF T b τ u) (2^234+500) := by
  have l (v : Fin n) := pad (Order.AtRank.refl (k:=K) (by decide) E v)
    (show 2 ≤ 2^234+40 by decide)
  have agree : Order.AtRank.Agree K Γ (four T b τ a) (four T b τ u) (2^234+40) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)))
    · exact ⟨l T,l T⟩
    · exact ⟨l b,l b⟩
    · exact ⟨l τ,l τ⟩
    · exact ⟨pad h (by decide),pad (Order.AtRank.symm (by decide) E h) (by decide)⟩
  have cut := Order.AtRank.congr E (tripleF 0 1 2 3)
    (by rw [GuardRewrite.Lookup.tripleDepth];decide) _ _ agree (by decide)
  rw [tripleMap,tripleMap,GuardRewrite.Lookup.tripleDepth] at cut
  exact pad (ap cut src) (by decide)

private theorem inspectEquality
    (B : Tag.Supplied Γ R π Λ) (live : Pf Γ (.mem τ (π 2)) 0)
    (nc : Pf Γ (number c) 512) (tc : Pf Γ (tagged 0 c l) 0)
    (given : Pf Γ (tripleF (π 4) c τ u) 530000) :
    Move Γ (tuple 3 (π 4) τ b c a v) (tripleF (π 4) b τ u) (2^234+502) := by
  intro lo hi
  let P := tuple 3 (π 4) τ b c a v
  obtain ⟨left,z,_,sm⟩ := Row.MP.parts (get (d:=0) (p:=P) (Γ:=P::Γ) List.mem_cons_self) lo
  obtain ⟨right,eq,_⟩ := Row.MP.parts z sm
  have N := B.map (Force.addContext Γ P)
  have known := Tag.singleValue N (extra P live) (extra P nc)
    (pad (extra P tc) (by decide)) (pad (extra P given) (by decide)) right
  have aEq : Pf (P::Γ) (.eq a v) 48 := eq
  have same := Order.AtRank.trans (by decide) N.basis.eq aEq known
  exact close lo hi (transportOutput N.basis.eq (pad same (by decide)) left)

theorem readEquality
    (B : Tag.Supplied Γ R π Λ) (live : Pf Γ (.mem τ (π 2)) 0)
    (nc : Pf Γ (number c) 512) (tc : Pf Γ (tagged 0 c l) 0)
    (given : Pf Γ (tripleF (π 4) c τ u) 530000) :
    Move Γ (meaning 3 (π 4) τ b c) (tripleF (π 4) b τ u) (2^234+502+54+54) := by
  refine Move.eliminate (Move.eliminate ?_)
  have fresh {m} (D : List (HF.Formula m)) :
      Force.extend Fin.succ D (D.map (rename Fin.succ)) := fun _ h => List.mem_map_of_mem h
  have e := Force.comp (fresh Γ) (fresh _)
  have r := carry e given
  rw [tripleMap] at r
  rw [tripleMap,tripleMap]
  have hn := Row.MP.numMap e nc
  have ht := Row.MP.Tag.mapTag e tc
  exact inspectEquality (a:=1) (v:=0) (B.map e) (carry e live) hn ht r

end Truth
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackValue

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackVariable
section


/-! # An emitted equality has the value of the tracked source variable

The diagram can choose its two witnesses freely. Functionality of
evaluation at a variable identifies its second witness with u, hence
the first one also has value u. Conversely use u for both witnesses.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic CodeInduction
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Source.Forcing.Decoder (four)
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_and)
open HistoryAgreement.Graph (Ground)
open Row.Rejection.Term (tripleMap)
open Row.Rejection.Probe.Logic.Special.Alignment (index indexMap indexSize)
open Row.MP (sat satMap)
open private Line.rename_number Line.rename_num Line.rename_pair Line.rename_plus
  Line.rename_and Line.rename_ex from Hub.ClassCost
variable {n m d k j : Nat} {Γ : List (HF.Formula n)} {ρ : Fin k → Fin n}
   {U T D H σ τ x y i z a N h p b w r u v : Fin n} {good : HF.Formula 1}

namespace Truth
open Least (someIn)
open Strong (Pf K pad carry extra get ap fit)
open Row.MP.Witness.Reach (Base)
open Row.MP (Move satDepth)
open Row.Rejection.Probe.Logic.Special.Alignment (Atomic meaning meaningSize rel relMap tuple)
open Row.Recognize (close)
open private Least.tagNum Least.liveNum from Hub.CodeSiteNumericEmitRules
variable {R : HF.Formula 1} {π : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
  {c t s l a' b' : Fin n}

open DecoderArithmetic (Build done)
open Row.Propositional (law)

private theorem writeEquality (A : Base Γ)
    (left : Pf Γ (tripleF T b τ u) 530000) (right : Pf Γ (tripleF T c τ u) 530000) :
    Pf Γ (meaning 3 T τ b c) (530000+72) := by
  have h : Build Γ (meaning 3 T τ b c) K (530000+72) := by
    apply Build.two u u
    rw [Line.rename_and,tripleMap,Line.rename_and,tripleMap,relMap]
    have eu := pad (Order.AtRank.refl (k:=K) (by decide) A.eq u) (show 2 ≤ 530000 by decide)
    exact (done left).and ((done right).and (done eu))
  exact h (fit ((meaningSize ..).trans (by decide)))

private theorem fromTriple (G : Ground Γ U) (tb : Pf Γ (tagged 0 b z) 0)
    (v : Pf Γ (tripleF T b τ u) (2^234+620)) :
    Pf Γ (variableValue U T τ z u) (2^234+3900) := by
  let W := tripleF T b τ u
  have nb := Least.tagNum tb
  have lb := Least.liveNum G nb
  have r : Pf (W::Γ) (variableValue U T τ z u) 3200 :=
    valueIntro (pad (extra W lb) (by decide)) (pad (extra W nb) (by decide))
      (pad (extra W tb) (by decide)) (get List.mem_cons_self)
  exact pad (r.inlineProof v) (by decide)

private theorem variableStep (B : Tag.Supplied Γ R π Λ)
    (live : Pf Γ (.mem τ (π 2)) 0)
    (H : Atomic Γ 3 p b c)
    (tb : Pf Γ (tagged 0 b z) 0) (tc : Pf Γ (tagged 0 c l) 0)
    (val : Pf Γ (variableValue (π 2) (π 4) τ l u) 0) :
    Pf Γ (agreement (π 2) (π 4) (π 3) p τ z u) (2^234+5000) := by
  let P := sat (π 2) (π 3) p τ
  let Q := variableValue (π 2) (π 4) τ z u
  let M := meaning 3 (π 4) τ b c
  have sp : depth P ≤ 2000 := (satDepth ..).le.trans (by decide)
  have sq : depth Q ≤ 2000 := (valueSize ..).le.trans (by decide)
  have sm : depth M ≤ 2000 := (meaningSize ..).trans (by decide)
  have ev := Tag.atomicReading B.basis B.ground B (pad live (by decide)) (.inr rfl) H
  have fitPM := fit (p:=law P M) (by
    simp only [P,M,law,depth_and,depth,satDepth]
    have := meaningSize 3 (π 4) τ b c
    omega)
  have right := valueTriple B.basis tc val
  have trans := readEquality (b:=b) B live H.right tc right sm (of_decide_eq_true rfl)
  have premise := ap (extra P (ev.left fitPM)) (get (d:=0) List.mem_cons_self)
  have out := ap (extra P trans) premise
  have forward : Pf (P::Γ) Q (2^234+3900) :=
    fromTriple (B.ground.map (Force.addContext Γ P)) (extra P tb) (pad out (by decide))
  have A := B.basis.map (Force.addContext Γ Q)
  have left := valueTriple (U:=π 2) (T:=π 4) (τ:=τ) (u:=u) A (extra Q tb)
    (get List.mem_cons_self)
  have reverse := ap (extra Q (ev.right fitPM)) (writeEquality A left (extra Q right))
  exact pad ((close sp sq forward).andI (close sq sp reverse)
    (fit (by simp only [P,Q,depth_and,depth,satDepth,valueSize];decide))) (by decide)

theorem variableEq (B : Tag.Supplied Γ R π Λ) (live : Pf Γ (.mem τ (π 2)) 0)
    (np : Pf Γ (number p) 0)
    (tb : Pf Γ (tagged 0 b z) 0) (tc : Pf Γ (tagged 0 c l) 0)
    (t3 : Pf Γ (numeralF t 3) 0) (outer : Pf Γ (pairF t s p) 0)
    (inner : Pf Γ (pairF b c s) 0)
    (val : Pf Γ (variableValue (π 2) (π 4) τ l u) 0) :
    Pf Γ (agreement (π 2) (π 4) (π 3) p τ z u) (2^235) := by
  let L := number b
  let M := number c
  let Δ := M :: L :: Γ
  have e := Force.comp (Force.addContext Γ L) (Force.addContext _ M)
  have lift {P : HF.Formula n} (h : Pf Γ P 0) : Pf Δ P 0 := extra M (extra L h)
  have H : Atomic Δ 3 p b c :=
    ⟨pad (lift np) (by decide),get (.tail _ List.mem_cons_self),get List.mem_cons_self,
      t,s,c,lift t3,lift outer,lift inner,rfl⟩
  have h := variableStep (B.map e) (lift live) H (lift tb) (lift tc) (lift val)
  exact pad ((h.inlineProof (extra L (Least.tagNum tc))).inlineProof
    (Least.tagNum tb)) (by decide)

end Truth
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackVariable

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericChildTerm
section



/-! # Reading a term row from the comparison set

The witness obtained here must work for every later stack that
tracks the same free variables. No choice of an emitted formula
or dummy stack slots is needed when we open the child.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Strong (Pf K fit pad carry ap get extra)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Fits done)
open Row.Rejection.Probe.Logic.Special.Alignment (index indexMap indexSize Address)
open Row.Rejection.Term (tripleMap)
open private Line.rename_number Line.rename_comp Line.rename_and Line.rename_pair
  Line.rename_ex Line.rename_plus Line.rename_num
  from Hub.ClassCost
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {good : HF.Formula 1}
  {T σ N r a b i j u x y z p h w o : Fin n}

open Row.MP (sat satMap)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
variable {G : HF.Formula 1} {π : Fin 6 → Fin n} {ν H S : Fin n}

open Source.Forcing.Decoder (four four_map)
open HistoryAgreement.Graph (Ground)

namespace Proof.Scan.Truth
variable {U D A : Fin n} {R : HF.Formula 5}

open private Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth.next from Hub.CodeRowUnaryCounter29
open private live from Hub.CodeSiteNumericLeastBase
open Least (someIn)

theorem applyTerm (sg : depth good ≤ 1000) (gr : Ground Γ U)
    (ev : Pf Γ (Strong.test (term good) (four H U T D) i) 75)
    (nN : AddSeed.Pf Γ (number N) 0) (nw : AddSeed.Pf Γ (number w) 0)
    (nx : AddSeed.Pf Γ (number x) 0)
    (ls : Pf Γ (.mem σ U) 0) (na : AddSeed.Pf Γ (number a) 0) :
    Pf Γ (termClause good i H U T D N w x σ a) 2100 := by
  have h := termSize sg
  unfold Strong.test term at ev
  unfold term at h
  have p := Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth.next ev N (live gr (AddSeed.pad nN (by decide))) (h.trans (by decide))
  rw [eachDepth] at h
  have p := Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth.next p w (live gr (AddSeed.pad nw (by decide))) (by omega)
  rw [eachDepth] at h
  have p := Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth.next p x (live gr (AddSeed.pad nx (by decide))) (by omega)
  rw [eachDepth] at h
  have p := Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth.next p σ ls (by omega)
  rw [eachDepth] at h
  have p := Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth.next p a (live gr (AddSeed.pad na (by decide))) (by omega)
  rw [termClauseMap] at p
  exact pad p (by decide)

theorem childTerm (sg : depth good ≤ 1000) (gr : Ground Γ U)
    (law : Pf Γ (Strong.law (test good (term good)) A S (four H U T D)) 0)
    (nN : Pf Γ (number N) 0) (nw : Pf Γ (number w) 0)
    (nx : Pf Γ (number x) 0) (na : Pf Γ (number a) 0)
    (grammar : Pf Γ (entryF 0 S N w x) 0)
    (ls : Pf Γ (.mem σ U) 0) (va : Pf Γ (Assigned good T σ N w a) 0) :
    Pf Γ (someIn U (output good H.succ U.succ T.succ D.succ σ.succ N.succ w.succ x.succ 0)) 5200 := by
  have sm := outputSize sg H.succ U.succ T.succ D.succ σ.succ N.succ w.succ x.succ 0
  refine withEntry (d:=2200) (k:=0) (by decide) grammar (by rw [someDepth];omega) ?_
  intro m Δ f j i r v t _ hit addr
  have l := carry j law
  rw [Strong.renameLaw,four_map] at l
  have z := carry j va
  rw [assignedMap] at z
  have p := applyTerm sg (gr.map j) (read sg (termSize sg) l hit).2
    (carry j nN).arithmetic (carry j nw).arithmetic (carry j nx).arithmetic (carry j ls)
    (carry j na).arithmetic
  have q := ap (ap (ap p (addr.read (by decide))) (carry j nN)) (carry j nw)
  simp only [someIn,Line.rename_ex,Line.rename_and,outputMap,rename]
  exact pad (ap (ap (ap q (carry j nx)) (carry j na)) z) (by decide)

end Proof.Scan.Truth
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericChildTerm

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericWithChild
section



/-! # Opening a term witness with one shared result for both clauses -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Strong (Pf K fit pad carry ap get extra)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Fits done)
open Row.Rejection.Probe.Logic.Special.Alignment (index indexMap indexSize Address)
open Row.Rejection.Term (tripleMap)
open private Line.rename_number Line.rename_comp Line.rename_and Line.rename_pair
  Line.rename_ex Line.rename_plus Line.rename_num
  from Hub.ClassCost
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {good : HF.Formula 1}
  {T σ N r a b i j u x y z p h w o : Fin n}

open Row.MP (sat satMap)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
variable {G : HF.Formula 1} {π : Fin 6 → Fin n} {ν H S : Fin n}

open Source.Forcing.Decoder (four four_map)
open HistoryAgreement.Graph (Ground)

namespace Proof.Scan.Truth
variable {U D A : Fin n} {R : HF.Formula 5}

open Least (someIn)
open private Row.MP.parts from Hub.CodeRowMPContext
variable {Q : HF.Formula n}

theorem withChild (sg : depth good ≤ 1000)
    (child : Pf Γ (someIn U (output good H.succ U.succ T.succ D.succ σ.succ N.succ w.succ x.succ 0)) 5200)
    (sz : depth Q ≤ 2000)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ u, Pf Δ (.mem u (f U)) 0 → Pf Δ (number u) 0 →
      Pf Δ (total good (f U) (f T) (f σ) (f N) (f w) (f x) u) 0 →
      Pf Δ (emission (f H) (f U) (f T) (f D) (f σ) (f N) (f w) (f x) u) 0 →
      Pf Δ (rename f Q) d) : Pf Γ Q (d+10000) := by
  let L := HF.Formula.mem 0 U.succ
  let N₀ := number (0 : Fin (n+1))
  let R := total good U.succ T.succ σ.succ N.succ w.succ x.succ 0
  let E := emission H.succ U.succ T.succ D.succ σ.succ N.succ w.succ x.succ 0
  let P := andF L (andF N₀ (andF R E))
  let Δ := P :: Γ.map (rename Fin.succ)
  have sm := outputSize sg H.succ U.succ T.succ D.succ σ.succ N.succ w.succ x.succ 0
  have sp : depth P ≤ 1300 := by
    change depth (andF L (output good H.succ U.succ T.succ D.succ σ.succ N.succ w.succ x.succ 0)) ≤ _
    rw [depth_and]
    simp only [L,depth]; omega
  have e := Force.comp (Strong.bind Γ P) (Force.comp (Force.addContext Δ L)
    (Force.comp (Force.addContext _ N₀) (Force.comp (Force.addContext _ R) (Force.addContext _ E))))
  have r := go e 0 (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have h : Pf Δ P 0 := get List.mem_cons_self
  obtain ⟨l,p,_,s⟩ := Row.MP.parts h (sp.trans (by decide))
  obtain ⟨u,p,_,s⟩ := Row.MP.parts p s
  obtain ⟨term,graph,_⟩ := Row.MP.parts p s
  have r' := r.inlineProof (extra R (extra N₀ (extra L graph)))
  have r'' := ((r'.inlineProof (extra N₀ (extra L term))).inlineProof (extra L u)).inlineProof l
  exact pad (child.exE (p:=P) (q:=Q) r'' (Strong.room (by rw [depth_ex];omega))
    (Strong.room (by omega))) (by omega)

end Proof.Scan.Truth
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericWithChild

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericVariableSample
section


/-! # Sampling an assigned stack at an internal index -/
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

open private Least.tagNum from Hub.CodeSiteNumericEmitRules

theorem sampleValue (G : Ground Γ U) (sg : depth good ≤ 1000)
    (h : Pf Γ (assignRow good T σ w a i u x y j) 0) :
    Pf Γ (number u) 24 ∧ Pf Γ (.mem u U) 3000 ∧
    Pf Γ (variableValue U T σ i u) 3200 ∧ Pf Γ (plus i w j) 3200 ∧
    Pf Γ (tagged 0 y j) 3200 ∧ Pf Γ (CanHit good 0 y a u) 3200 := by
  obtain ⟨lu,lx,_⟩ := Least.rowLive G sg h
  obtain ⟨nu,h,_,sr⟩ := Row.MP.parts h ((assignRowSize sg ..).trans (by decide))
  obtain ⟨_,h,_,sr⟩ := Row.MP.parts h sr
  obtain ⟨sum,h,_,sr⟩ := Row.MP.parts h sr
  obtain ⟨tag,h,_,sr⟩ := Row.MP.parts h sr
  obtain ⟨v,h,_,sr⟩ := Row.MP.parts h sr
  obtain ⟨tag',hit,_⟩ := Row.MP.parts h sr
  have b := valueIntro lx (pad (Least.tagNum tag) (by decide))
    (pad tag (by decide)) (pad v (by decide))
  exact ⟨nu,lu,b,pad sum (by decide),pad tag' (by decide),pad hit (by decide)⟩

theorem sample (sg : depth good ≤ 1000) (h : Pf Γ (Assigned good T σ N w a) 0)
    (m : Pf Γ (.mem i N) 0) (sz : depth Q ≤ 2000)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ u x y j, Pf Δ (assignRow good (f T) (f σ) (f w) (f a) (f i) u x y j) 0 →
      Pf Δ (rename f Q) d) :
    Pf Γ Q (d+400) := by
  let R := assignRow good T.succ.succ.succ.succ σ.succ.succ.succ.succ
    w.succ.succ.succ.succ a.succ.succ.succ.succ i.succ.succ.succ.succ 3 2 1 0
  let Γ₁ := ex (ex (ex R)) :: Γ.map (rename Fin.succ)
  let Γ₂ := ex (ex R) :: Γ₁.map (rename Fin.succ)
  let Γ₃ := ex R :: Γ₂.map (rename Fin.succ)
  let Q₁ := rename Fin.succ Q
  let Q₂ := rename Fin.succ Q₁
  let Q₃ := rename Fin.succ Q₂
  have e := Force.comp (Strong.bind Γ (ex (ex (ex R))))
    (Force.comp (Strong.bind Γ₁ (ex (ex R))) (Force.comp (Strong.bind Γ₂ (ex R))
      (Strong.bind Γ₃ R)))
  have t : Pf (R :: Γ₃.map (rename Fin.succ)) (rename Fin.succ Q₃) d := by
    simp only [Q₃,Q₂,Q₁,Line.rename_comp]
    exact go e 3 2 1 0 (get List.mem_cons_self)
  have b : depth R ≤ 1150 := assignRowSize sg ..
  have v₃ : Pf Γ₃ (ex R) 0 := get List.mem_cons_self
  have v₂ : Pf Γ₂ (ex (ex R)) 0 := get List.mem_cons_self
  have v₁ : Pf Γ₁ (ex (ex (ex R))) 0 := get List.mem_cons_self
  have t₃ := v₃.exE (q:=Q₃) t (room (by rw [depth_ex];omega))
    (room (by simp only [Q₃,Q₂,Q₁,depth_rename];omega))
  have t₂ := v₂.exE (q:=Q₂) t₃ (room (by simp only [depth_ex];omega))
    (room (by simp only [Q₂,Q₁,depth_rename];omega))
  have t₁ := v₁.exE (q:=Q₁) t₂ (room (by simp only [depth_ex];omega))
    (room (by simp only [Q₁,depth_rename];omega))
  have b' := (h.allE i).enlarge (max_le le_rfl (fit ((assignedSize sg ..).trans (by decide)))) le_rfl
  rw [rename,rename,assignedAtMap] at b'
  have out : Pf Γ (ex (ex (ex (ex R)))) 3 := ap b' m
  exact pad (out.exE (q:=Q) t₁ (room (by simp only [depth_ex];omega)) (room (by omega))) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericVariableSample

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericVariableTotal
section



/-! # The value of the source lookup works for all coded assignments

At a new numerical assignment, sample its witness at the original
index and compare with the retained lookup at that index. The arbitrary
assignment need not be the one used to choose the output.
-/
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

theorem hitVariable (C : Env Γ U T σ) (sg : depth good ≤ 1000)
    (m : Pf Γ (.mem i N) 0) (v₀ : Pf Γ (variableValue U T σ i u) 3200)
    (t : Pf Γ (tagged 0 x j) 0) (sum : Pf Γ (plus i w j) 24)
    (a₀ : Pf Γ (Assigned good T σ N w a) 0) :
    Pf Γ (CanHit good 0 x a u) (2^231+600400) := by
  refine sample (d:=2^231+600000) sg a₀ m
    ((canHitSize sg (k:=0) (by decide) ..).trans (by decide)) ?_
  intro o Θ g e b y z k row
  obtain ⟨_,_,hb,hs,ht,hh⟩ := sampleValue (C.ground.map e) sg row
  have l := carry e v₀
  rw [valueMap] at l
  have eq := uniqueValue (C.map e) hb l
  have q := carry e sum
  rw [Line.rename_plus] at q
  have src := sameSource (C.base.map e) (Row.MP.Tag.mapTag e t) q ht hs
  rw [canHitMap]
  exact preserveHit (C.base.map e) sg src eq hh

theorem totalVariable (C : Env Γ U T σ) (sg : depth good ≤ 1000)
    (m : Pf Γ (.mem i N) 0) (v₀ : Pf Γ (variableValue U T σ i u) 3200)
    (t : Pf Γ (tagged 0 x j) 0) (sum : Pf Γ (plus i w j) 24) :
    Pf Γ (total good U T σ N w x u) (2^231+601000) := by
  let L := HF.Formula.mem 0 U.succ
  let Z := number (0 : Fin (n+1))
  let A := Assigned good T.succ σ.succ N.succ w.succ 0
  let Δ := L :: Γ.map (rename Fin.succ)
  have e := Force.comp (Strong.bind Γ L)
    (Force.comp (Force.addContext Δ Z) (Force.addContext (Z::Δ) A))
  have l := carry e v₀
  rw [valueMap] at l
  have q := carry e sum
  rw [Line.rename_plus] at q
  have h := hitVariable (a:=0) (C.map e) sg (carry e m) l (Row.MP.Tag.mapTag e t) q
    (get List.mem_cons_self)
  exact pad ((done h).imp.imp.imp.all ((totalSize sg U T σ N w x u).trans (by decide))) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericVariableTotal

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointRowAdjunction
section



/-! # Adjunction for the free assignment graph

The same site which constructs the comparison relations also forces
adjunction. Retain it as a closed law so the decoded line can build
a graph of arbitrarily many free-variable values.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup
open Q5Bounds.Q5.Lower
open LaverWA0
open GraphKit (depth)
open CodeInduction

variable {ps : List (HF.Formula 5)} {Ω : List (HF.Formula 1)}

open Force DecoderArithmetic
open private Force.trRename from Hub.CodeSiteTagRank

theorem adjoinAtRow (Ω : List (HF.Formula 1)) :
    Pf (Row.Input.contextAt Ω) (tr progressSite 0 Fin.elim0 adjoinF) (2^253) := by
  let Δ := Prepare.site :: Row.Input.contextAt Ω
  have i : Force.extend id (site Ω) Δ := by
    apply Atoms.EqLogic.keep
    intro u hu
    rcases List.mem_cons.mp hu with rfl | b
    · exact List.mem_cons_self
    · exact .tail _ (List.mem_append_right _ b)
  obtain ⟨a,v,_⟩ := progressData (Operation.theory Ω)
  have v' : Pf Δ (Force.valid progressSite 0) T := Order.extra _ v
  have z : Pf Δ (tr progressSite 0 Fin.elim0 adjoinF) (24*T) := adjoinAt Ω i v'
  exact pad (z.inlineProof a) (by decide)

theorem assembleWithAdjunction (s : ∀ p ∈ ps, depth p ≤ 210)
    (h : ∀ p ∈ ps, closedAtInput (Filter.law p) ∈ Ω)
    (i : Nonempty (SitePlan (Joint.theoryAt Ω)))
    (o : Orders (Joint.augment Ω))
    (r : Row.Input.Remaining (Order.closed 5 adjoinF :: Mono.Extra.row ps)) :
    SetupProofs (withCollection (base (full (Joint.augment Ω))))
      (Order.closed 5 adjoinF :: Mono.Extra.row ps) := by
  have ready : Filter.Ready (above (Joint.augment Ω)) := Filter.Bounded.ready (Orders.bounded o)
  have k := ready.fixed
  have diff := Orders.extra o Difference.small (.tail _ List.mem_cons_self)
  have comm := Orders.extra o Commutative.small List.mem_cons_self
  have old : ∀ p ∈ Commutative.rowTheory 5, p ∈ Order.closed 5 adjoinF :: Mono.Extra.row ps :=
    fun _ j => .tail _ (List.mem_append_right _ j)
  refine ⟨i,Commutative.fromRow old r,?_,?_,equationsAt k⟩
  · intro a j
    rcases List.mem_cons.mp j with rfl|j
    · exact of_decide_eq_true rfl
    exact Mono.Extra.rowDepth s a j
  intro a j
  rcases List.mem_cons.mp j with rfl|j
  · rw [Order.closed,Force.trRename,
      show progressSlots ∘ Fin.elim0 = Fin.elim0 from funext fun z => z.elim0]
    exact adjoinAtRow _
  rcases List.mem_append.mp j with j | j
  · obtain ⟨p,u,rfl⟩ := List.mem_map.mp j
    rw [Order.closed,Force.trRename,
      show progressSlots ∘ Fin.elim0 = Fin.elim0 from funext fun z => z.elim0]
    exact Orders.extra o (s p u) (.tail _ (.tail _ (h p u)))
  exact Commutative.forcedRow k ready.separated diff comm a j

theorem withAdjunction (s : ∀ p ∈ ps, depth p ≤ 210)
    (i : Nonempty (Plan (Mono.Extra.install ps Ω)))
    (o : Orders (Joint.augment (baseList (Mono.Extra.install ps Ω))))
    (tests : Row.Rejection.TestsFor (adjoinF :: rows (DecoderLookup.tests ++ ps))) :
    SetupProofs (withCollection (base (full (Joint.augment
      (baseList (Mono.Extra.install ps Ω))))))
      (Order.closed 5 adjoinF :: Mono.Extra.row ((DecoderLookup.tests ++ ps) ++ [Mono.test])) := by
  obtain ⟨p⟩ := i
  have t := tests.remaining
  change Row.Input.Remaining (Order.closed 5 adjoinF :: Row.Rejection.rowOf (rows (DecoderLookup.tests ++ ps))) at t
  rw [openedRows] at t
  refine assembleWithAdjunction ?_ (retainDecoderTests ps Ω) (p.complete o) o t
  rw [List.append_assoc]
  intro u hu
  rcases List.mem_append.mp hu with j | j
  · exact (DecoderLookup.small j).trans (by decide)
  rcases List.mem_append.mp j with k | k
  · exact s _ k
  obtain rfl := List.mem_singleton.mp k
  exact DecoderArithmetic.Monotone.small

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointRowAdjunction

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackSuccRead
section




/-! # Instantiating a child at the actual shift and demanded slot -/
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

open private Least.liveNum from Hub.CodeSiteNumericEmitRules

private theorem atEach {P : HF.Formula (n+1)} (h : Pf Γ (each U P) d)
    (s : depth (each U P) ≤ 1000) (live : Pf Γ (.mem x U) 1000) :
    Pf Γ (rename (Fin.cases x id) P) (d+1003) ∧ depth (rename (Fin.cases x id) P) ≤ 1000 := by
  have t := (h.allE x).enlarge (max_le le_rfl (Strong.fit (s.trans (by decide)))) le_rfl
  exact ⟨pad (ap t live) (by omega),by rw [depth_rename]; rw [eachDepth] at s; omega⟩

private def rise (g : Fin n → Fin m) : Fin (n+1) → Fin (m+1) :=
  Fin.cases 0 (Fin.succ ∘ g)

private def plugFive (τ r z p h : Fin n) : Fin (n+5) → Fin n :=
  ((((Fin.cases h id) ∘ rise (Fin.cases p id)) ∘ rise (rise (Fin.cases z id))) ∘
    rise (rise (rise (Fin.cases r id)))) ∘ rise (rise (rise (rise (Fin.cases τ id))))

private def bindFive (U : Fin n) (P : HF.Formula (n+5)) :=
  each U (each U.succ (each U.succ.succ (each U.succ.succ.succ (each U.succ.succ.succ.succ P))))

private theorem atFive {P : HF.Formula (n+5)} (q : Pf Γ (bindFive U P) 0)
    (sm : depth (bindFive U P) ≤ 1000)
    (a : Pf Γ (.mem τ U) 1000) (b : Pf Γ (.mem r U) 1000)
    (c : Pf Γ (.mem z U) 1000) (v : Pf Γ (.mem p U) 1000) (e : Pf Γ (.mem h U) 1000) :
    Pf Γ (rename (plugFive τ r z p h) P) 5015 := by
  have r₁ := atEach q sm a
  have r₂ := atEach r₁.1 r₁.2 b
  have r₃ := atEach r₂.1 r₂.2 c
  have r₄ := atEach r₃.1 r₃.2 v
  have r₅ := (atEach r₄.1 r₄.2 e).1
  simp only [Line.rename_comp] at r₅
  exact r₅

theorem useEmission (B : Tag.Supplied Γ G s Λ)
    (h₀ : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w x u) 0)
    (lt : Pf Γ (.mem τ (s 2)) 0) (nr : Pf Γ (number r) 0)
    (nz : Pf Γ (number z) 0) (np : Pf Γ (number p) 0) (nh : Pf Γ (number h) 0)
    (pr : Pf Γ (pairF r z h) 0) (entry : Pf Γ (entryF 0 H h x p) 0)
    (tr : Pf Γ (Tracks (s 2) (s 4) σ τ N w r) d) :
    Bi Γ (sat (s 2) (s 3) p τ) (variableValue (s 2) (s 4) τ z u) K (d+6000) := by
  have sm := emissionSize H (s 2) (s 4) (s 3) σ N w x u
  have lr := Least.liveNum B.ground nr
  have lz := Least.liveNum B.ground nz
  have lp := Least.liveNum B.ground np
  have lh := Least.liveNum B.ground nh
  have h' : Pf Γ (graphCase H (s 2) (s 4) (s 3) σ N w x u τ r z p h) 5015 := by
    have r₅ := atFive h₀ (sm.trans (by decide)) (pad lt (by decide))
      (pad lr (by decide)) (pad lz (by decide)) (pad lp (by decide)) (pad lh (by decide))
    rw [graphCaseMap] at r₅
    exact r₅
  have t := ap (ap (ap (ap (ap (ap (ap h' nr) nz) np) nh) pr) entry) tr
  exact (Tag.toBi (p:=sat (s 2) (s 3) p τ) (q:=variableValue (s 2) (s 4) τ z u) t
    (by rw [satDepth];decide) (by rw [valueSize];decide)).pad (by omega)

theorem eqValue (B : Tag.Supplied Γ G s Λ) (live : Pf Γ (.mem τ (s 2)) 0)
    (value : Pf Γ (variableValue (s 2) (s 4) τ z y) 3200) :
    Bi Γ (.eq y v) (variableValue (s 2) (s 4) τ z v) K (2^232) := by
  let L := HF.Formula.eq y v
  let R := variableValue (s 2) (s 4) τ z v
  have sm : depth R = 158 := valueSize ..
  apply Bi.ofProofs
  · have A := B.basis.map (Force.addContext Γ L)
    have h := valueCongr (k:=z) (y:=z) (u:=v) A
      (pad (Order.AtRank.refl (by decide) A.eq z) (by decide))
      (get List.mem_cons_self) (extra L value)
    exact h.impI.enlarge (max_le le_rfl (Strong.fit (by
      change depth (L.imp R) ≤ _;rw [depth,sm,depth];decide))) (by decide)
  · let C := B.map (Force.addContext Γ R)
    have F : Env (R::Γ) (s 2) (s 4) τ :=
      ⟨C.basis,C.ground,pad C.terms (by decide),pad (extra R live) (by decide)⟩
    have h := uniqueValue (v:=v) F (extra R value) (get List.mem_cons_self)
    exact h.impI.enlarge (max_le le_rfl (Strong.fit (by
      change depth (R.imp L) ≤ _;rw [depth,sm,depth];decide))) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackSuccRead
