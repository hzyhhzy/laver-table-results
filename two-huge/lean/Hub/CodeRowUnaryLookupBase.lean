import Hub.CodeRowLogicSpecial
import Hub.CodeRowGateRejectKey
import Hub.ForcingHierarchyGuard
import Hub.CodeRowLogicReflCode
import Hub.CodeRowLogicMultipleConflict
import Hub.TermVector
import Hub.CodeRowDecoderWitness
import Hub.CodeRowReportRequest
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialLive
import Hub.CodeRowTrailProof
import Hub.CodeAddSeedBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupBase
section




/-! # A graph witnessing a variable lookup

A reason for a row either reads the final graph, returns the head of a
stack or uses another row at the tail. The last case is the only one
whose type changes when the graph is enlarged.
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

open private Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.Terms.nextVar
  Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.Terms.initial
  from Hub.ClassCost

def first (a : Fin n) := rename (fun _ => a) (Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.Terms.initial (n:=1) 0)
def next (a b : Fin n) := rename (two a b) (Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.Terms.nextVar 0 1)
def head (x a h : Fin n) := andF (.eq x h) (first a)
def tail (g a t : Fin n) := ex (andF (next a.succ 0) (entry g.succ t.succ 0))
def view (g x a h t : Fin n) := orF (head x a h) (tail g a t)
def down (g x s a : Fin n) :=
  ex (ex (andF (ordered 1 0 s.succ.succ) (view g.succ.succ x.succ.succ a.succ.succ 1 0)))
def pair (s : Fin n) := ex (ex (ordered 1 0 s.succ.succ))
def base (x s a : Fin n) := andF ((pair s).imp .bot) (entry s a x)
def reason (g x s a : Fin n) := orF (base x s a) (down g x s a)
def history (g x : Fin n) :=
  HF.Formula.all (.all (.imp (entry g.succ.succ 1 0) (reason g.succ.succ x.succ.succ 1 0)))
def proofAt (g x s a : Fin n) := andF (entry g s a) (history g x)
def tailOut (x a t : Fin n) := ex (andF (next a.succ 0) (raw t.succ 0 x.succ))
def response (x a h t : Fin n) := orF (head x a h) (tailOut x a t)

theorem firstMap (f : Fin n → Fin m) (a : Fin n) : rename f (first a) = first (f a) := by
  rw [first,Line.rename_comp]; rfl

theorem nextMap (f : Fin n → Fin m) (a b : Fin n) :
    rename f (next a b) = next (f a) (f b) := by
  rw [next,Line.rename_comp,SetArithmetic.two_map]; rfl

theorem headMap (f : Fin n → Fin m) (x a h : Fin n) :
    rename f (head x a h) = head (f x) (f a) (f h) := by
  rw [head,Line.rename_and,rename,firstMap]; rfl

theorem tailMap (f : Fin n → Fin m) (g a t : Fin n) :
    rename f (tail g a t) = tail (f g) (f a) (f t) := by
  rw [tail,Line.rename_ex,Line.rename_and,nextMap,Order.renameEntry]; rfl

theorem viewMap (f : Fin n → Fin m) (g x a h t : Fin n) :
    rename f (view g x a h t) = view (f g) (f x) (f a) (f h) (f t) := by
  rw [view,Line.rename_or,headMap,tailMap]; rfl

theorem downMap (f : Fin n → Fin m) (g x s a : Fin n) :
    rename f (down g x s a) = down (f g) (f x) (f s) (f a) := by
  rw [down,Line.rename_ex,Line.rename_ex,Line.rename_and,Order.renameOrdered,viewMap]; rfl

theorem baseMap (f : Fin n → Fin m) (x s a : Fin n) :
    rename f (base x s a) = base (f x) (f s) (f a) := by
  rw [base,Line.rename_and,rename,Order.renameEntry]; rfl

theorem reasonMap (f : Fin n → Fin m) (g x s a : Fin n) :
    rename f (reason g x s a) = reason (f g) (f x) (f s) (f a) := by
  rw [reason,Line.rename_or,baseMap,downMap]; rfl

theorem historyMap (f : Fin n → Fin m) (g x : Fin n) :
    rename f (history g x) = history (f g) (f x) := by
  rw [history,rename,rename,rename,Order.renameEntry,reasonMap]; rfl

theorem proofMap (f : Fin n → Fin m) (g x s a : Fin n) :
    rename f (proofAt g x s a) = proofAt (f g) (f x) (f s) (f a) := by
  rw [proofAt,Line.rename_and,Order.renameEntry,historyMap]; rfl

theorem rawMap (f : Fin n → Fin m) (s a x : Fin n) :
    rename f (raw s a x) = raw (f s) (f a) (f x) := by
  rw [raw,Line.rename_comp,SetArithmetic.three_map]; rfl

theorem tailOutMap (f : Fin n → Fin m) (x a t : Fin n) :
    rename f (tailOut x a t) = tailOut (f x) (f a) (f t) := by
  rw [tailOut,Line.rename_ex,Line.rename_and,nextMap,rawMap]; rfl

theorem rawEq (s a x : Fin n) : raw s a x = ex (proofAt 0 x.succ s.succ a.succ) := by
  change rename (three s a x) (ex (proofAt 0 3 1 2)) = _
  rw [Line.rename_ex,proofMap]
  rfl

theorem responseMap (f : Fin n → Fin m) (x a h t : Fin n) :
    rename f (response x a h t) = response (f x) (f a) (f h) (f t) := by
  rw [response,Line.rename_or,headMap,tailOutMap]; rfl

end Q5Bounds.Frontend.SetProof.Row.Unary.Lookup
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTermUnique
section



/-! # Uniqueness of a variable's value

A real unique lookup rules out the empty default. If no unique
lookup exists, both outputs are empty and extensionality identifies
them.
-/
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

open private soleMap from Hub.CodeRowGateRejectKey
open Unary.Lookup (rawMap)

private def anyUnique (U σ a : Fin n) :=
  ex (originalOnly U.succ σ.succ a.succ 0)

private theorem givesUnique (o : Pf Γ (originalOnly U σ a x) 0) :
    Pf Γ (anyUnique U σ a) 12 := by
  unfold anyUnique
  refine Deriv.exI x ?_ (fit (by rw [depth_ex,originalOnlyDepth]; decide))
  rw [soleMap]
  exact o

private theorem forceReal (o : Pf Γ (originalOnly U σ a x) 0)
    (c : Pf Γ (choice U σ a y) (variableCost+49)) :
    Pf Γ (originalOnly U σ a y) (variableCost+90) := by
  let R := originalOnly U σ a y
  let N := R.imp .bot
  let Q := anyUnique U σ a
  have sm : price (andF (empty y) (Q.imp .bot)) ≤ Strong.K := by
    have z : depth (empty y) = 2 := rfl
    apply fit
    simp only [Q,anyUnique,depth_and,z,depth,depth_ex,originalOnlyDepth]
    decide
  have h : Pf (N::Γ) (andF (empty y) (Q.imp .bot)) (variableCost+50) :=
    ap (extra N c) (get (d:=0) List.mem_cons_self)
  have bad := ap (h.right sm) (extra N (givesUnique o))
  exact bad.impI.classical.enlarge
    (max_le (max_le le_rfl (fit (by
      change depth (((originalOnly U σ a y).imp .bot).imp .bot) ≤ _
      simp only [depth,originalOnlyDepth]
      decide))) (fit ((originalOnlyDepth U σ a y).le.trans (by decide)))) (by decide)

private def allOther (U σ a x : Fin n) :=
  HF.Formula.all ((HF.Formula.mem 0 U.succ).imp
    ((raw σ.succ a.succ 0).imp (.eq 0 x.succ)))

private theorem allOtherSize (U σ a x : Fin n) : depth (allOther U σ a x) ≤ 300 := by
  simp only [allOther,depth,rawDepth]; decide

private theorem others (o : Pf Γ (originalOnly U σ a x) 0) (y : Fin n) :
    Pf Γ ((HF.Formula.mem y U).imp ((raw σ a y).imp (.eq y x))) 50 := by
  have r : Pf Γ (andF (raw σ a x) (allOther U σ a x)) 24 :=
    o.right (fit ((originalOnlyDepth U σ a x).le.trans (by decide)))
  have sz := allOtherSize U σ a x
  have t : Pf Γ (allOther U σ a x) 48 :=
    r.right (fit (by rw [depth_and,rawDepth]; omega))
  have test := (t.allE y).enlarge (max_le le_rfl (fit (sz.trans (by decide)))) le_rfl
  rw [rename,rename,rename,rawMap,rename] at test
  exact test

private theorem matchesLookup (o : Pf Γ (originalOnly U σ a x) 0)
    (c : Pf Γ (choice U σ a y) (variableCost+49)) :
    Pf Γ (.eq y x) (variableCost+160) := by
  have ok := forceReal o c
  have sm := fit ((originalOnlyDepth U σ a y).le.trans (show 197 ≤ 4000 by decide))
  have r : Pf Γ (andF (raw σ a y) (allOther U σ a y)) (variableCost+114) := ok.right sm
  have sz := allOtherSize U σ a y
  have u := r.left (fit (by rw [depth_and,rawDepth]; omega))
  exact pad (ap (ap (others o y) (ok.left sm)) u) (by decide)

private theorem emptyValues (A : Base Γ)
    (nx : Pf Γ ((originalOnly U σ a x).imp .bot) 0)
    (cx : Pf Γ (choice U σ a x) (variableCost+49))
    (cy : Pf Γ (choice U σ a y) (variableCost+49)) :
    Pf Γ (.eq y x) (2^231-64) := by
  let N := (anyUnique U σ a).imp .bot
  have sz (z : Fin n) : price (andF (empty z) N) ≤ Strong.K := by
    have hz : depth (empty z) = 2 := rfl
    apply fit
    simp only [N,anyUnique,depth_and,hz,depth,depth_ex,originalOnlyDepth]
    decide
  have t : Pf Γ (andF (empty x) N) (variableCost+50) := ap cx nx
  let O := originalOnly U σ a y
  have no : Pf Γ (O.imp .bot) (variableCost+77) :=
    (ap (extra O (t.right (sz _))) (givesUnique (x:=y) (get List.mem_cons_self))).impI.enlarge
      (max_le le_rfl (fit (by simp only [O,depth,originalOnlyDepth]; decide))) le_rfl
  have fx := t.left (sz _)
  have fy := (ap cy no).left (sz _)
  have e := (A.facts.data.basis.env.push (empty y)).push (empty x)
  have u := e.emptyEq (x:=y) (y:=x) (AddSeed.get (.tail _ List.mem_cons_self))
    (AddSeed.get List.mem_cons_self)
  have w := u.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
  have p := ((extra (empty y) fx).cut w).enlarge (show _ ≤ Strong.K by
    exact of_decide_eq_true rfl) le_rfl
  exact (fy.cut p).enlarge (of_decide_eq_true rfl) (by decide)

theorem fromUnique (A : Base Γ) (G : Ground Γ U)
    (h : Pf Γ (rename (two U T) Line.termsF) 8192) (live : Pf Γ (.mem σ U) 8192)
    (na : Pf Γ (number a) 512) (ta : Pf Γ (tagged i a r) 0) (hi : i ≤ 1)
    (o : Pf Γ (originalOnly U σ a x) 0) :
    Pf Γ (tripleF T a σ x) (2^231) := by
  have z := variableEquation A G h live na ta hi x
  have l : Pf Γ (.mem x U) 24 := o.left (fit ((originalOnlyDepth U σ a x).le.trans (by decide)))
  have v : Trail.Fits Γ (terminal U σ a x) (24+24) :=
    (Trail.done l).and ((Trail.done o).left _)
  exact pad (ap (z.right (variableRoom ..)) (v ((terminalShort ..).trans (by decide)))) (by decide)

private theorem choiceOf (A : Base Γ) (G : Ground Γ U)
    (h : Pf Γ (rename (two U T) Line.termsF) 8192) (live : Pf Γ (.mem σ U) 8192)
    (na : Pf Γ (number a) 512) (ta : Pf Γ (tagged i a r) 0) (hi : i ≤ 1)
    (b : Pf Γ (tripleF T a σ y) 0) :
    Pf Γ (choice U σ a y) (variableCost+49) := by
  have z := variableEquation A G h live na ta hi y
  exact (ap (z.left (variableRoom ..)) b).right (fit ((terminalShort ..).trans (by decide)))

theorem uniqueOutput (A : Base Γ) (G : Ground Γ U)
    (h : Pf Γ (rename (two U T) Line.termsF) 8192) (live : Pf Γ (.mem σ U) 8192)
    (na : Pf Γ (number a) 512) (ta : Pf Γ (tagged i a r) 0) (hi : i ≤ 1)
    (o : Pf Γ (originalOnly U σ a x) 0)
    (b : Pf Γ (tripleF T a σ y) 0) : Pf Γ (.eq y x) (2^231) :=
  pad (matchesLookup o (choiceOf A G h live na ta hi b)) (by decide)

theorem variableUnique (A : Base Γ) (G : Ground Γ U)
    (h : Pf Γ (rename (two U T) Line.termsF) 8192) (live : Pf Γ (.mem σ U) 8192)
    (na : Pf Γ (number a) 512) (ta : Pf Γ (tagged i a r) 0) (hi : i ≤ 1)
    (b : Pf Γ (tripleF T a σ y) 0)
    (c : Pf Γ (tripleF T a σ x) 0) : Pf Γ (.eq y x) (2^231) := by
  let P := originalOnly U σ a x
  have cx := choiceOf A G h live na ta hi c
  have cy := choiceOf A G h live na ta hi b
  refine pad (termCases (p:=P) (d:=variableCost+160) (e:=2^231-64)
    (by unfold P;rw [originalOnlyDepth];decide) (of_decide_eq_true rfl) ?_ ?_) (by decide)
  · exact matchesLookup (get List.mem_cons_self) (extra P cy)
  · exact emptyValues (A.map (Force.addContext Γ (P.imp .bot))) (get List.mem_cons_self)
      (extra _ cx) (extra _ cy)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Term
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTermUnique

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTermTransfer
section



/-! # Transporting variable results through a change of assignment

Every equality used by the variable evaluator is stable under
pointwise equivalence of raw lookup. This includes the negative test
that selects the fallback value.
-/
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

open Unary.Alignment (equalAt)

def SameLookup (Γ : List (HF.Formula n)) (σ τ a b : Fin n) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ x, Bi Δ (raw (f σ) (f a) x) (raw (f τ) (f b) x) Strong.K (2^228)

theorem SameLookup.map (c : SameLookup Γ σ τ a b) (e : Force.extend f Γ Δ) :
    SameLookup Δ (f σ) (f τ) (f a) (f b) := by
  intro l Ξ g i x
  exact c (Force.comp e i) x

private theorem SameLookup.only (c : SameLookup Γ σ τ a b) (U x : Fin n) :
    Bi Γ (originalOnly U σ a x) (originalOnly U τ b x) Strong.K (2^228+64) := by
  have j : Force.extend Fin.succ Γ (GuardRewrite.lift Γ) := fun _ h => List.mem_map_of_mem h
  have rival := c j 0
  have uniq := ((Bi.refl (.mem 0 U.succ)).imp (rival.imp (Bi.refl (.eq 0 x.succ)))).all
  have view := c (Force.sameContext Γ) x
  exact ((Bi.refl (.mem x U)).and (view.and uniq)).pad (by decide)

theorem SameLookup.terminal (c : SameLookup Γ σ τ a b) (U x : Fin n) :
    Bi Γ (terminal U σ a x) (terminal U τ b x) Strong.K (2^228+160) := by
  have j : Force.extend Fin.succ Γ (GuardRewrite.lift Γ) := fun _ h => List.mem_map_of_mem h
  have fallback := (Bi.refl (empty x)).and ((SameLookup.only (SameLookup.map c j) U.succ 0).ex.not)
  exact ((Bi.refl (.mem x U)).and ((SameLookup.only c U x).or fallback)).pad (by decide)

theorem transferRaw (A : Base Γ) (G : Ground Γ U)
    (h : Pf Γ (rename (two U T) Line.termsF) 8192)
    (l : Pf Γ (.mem σ U) 8192) (r : Pf Γ (.mem τ U) 8192)
    (na : Pf Γ (number a) 512) (nb : Pf Γ (number b) 512)
    (ta : Pf Γ (tagged i a u) 0) (tb : Pf Γ (tagged j b v) 0)
    (hi : i ≤ 1) (hj : j ≤ 1) (raws : SameLookup Γ σ τ a b) :
    Pf Γ (equalAt T σ τ a b) (2^231) := by
  let p := tripleF T.succ a.succ σ.succ 0
  let Δ := p :: Γ.map (rename Fin.succ)
  have e := bind Γ p
  have h' := carry e h
  rw [Line.rename_comp,SetArithmetic.two_map] at h'
  have left := variableEquation (A.map e) (G.map e) h' (carry e l) (MP.numMap e na)
    (MP.Tag.mapTag e ta) hi 0
  have right := variableEquation (A.map e) (G.map e) h' (carry e r) (MP.numMap e nb)
    (MP.Tag.mapTag e tb) hj 0
  have t : Pf Δ p 0 := get List.mem_cons_self
  have out := ap (left.left (variableRoom ..)) t
  have result : Bi Δ (terminal U.succ σ.succ a.succ 0) (terminal U.succ τ.succ b.succ 0) Strong.K (2^228+160) :=
    SameLookup.terminal (SameLookup.map raws e) U.succ 0
  have q := result.use out (fit (by
    have sz₁ := terminalShort U.succ σ.succ a.succ 0
    have sz₂ := terminalShort U.succ τ.succ b.succ 0
    change depth ((terminal U.succ σ.succ a.succ 0).imp (terminal U.succ τ.succ b.succ 0)) ≤ _
    rw [depth]
    omega))
  have y := ap (right.right (variableRoom ..)) q
  have w : Pf Δ (tripleF T.succ b.succ τ.succ 0) (2^230+2^227+200) :=
    pad y (by decide)
  apply w.impI.allI.enlarge _ (by decide)
  simp only [p,price,depth,tripleDepth,Strong.K]
  decide

end Q5Bounds.Frontend.SetProof.Row.Rejection.Term
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTermTransfer

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflVariable
section




/-! # Comparison of all possible outputs of a variable

Passing from equality of lookup relations to the two-output form
requires uniqueness of the second variable's output. All of this
takes place in the same term table.
-/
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
open Unary.Alignment (equalAt)
open GuardRewrite (Bi)

theorem agreeAt {k : Nat} (A : Base Γ) (G : Ground Γ U)
    (h : Pf Γ (rename (two U T) Line.termsF) 8192)
    (l : Pf Γ (.mem s U) 8192) (r : Pf Γ (.mem t U) 8192)
    (na : Pf Γ (number a) 512) (tag : Pf Γ (tagged k a i) 0) (hk : k ≤ 1)
    (rel : Term.SameLookup Γ s t a a) (lu : Pf Γ (tripleF T a s u) 0)
    (rv : Pf Γ (tripleF T a t v) 0) : Pf Γ (.eq u v) (2^231+48) := by
  have e := Term.transferRaw A G h l r na na tag tag hk hk rel
  have usz : price (equalAt T s t a a) ≤ Strong.K := fit ((Unary.Alignment.equalSize ..).le.trans (by decide))
  have k := (e.allE u).enlarge (max_le le_rfl usz) le_rfl
  rw [rename,tripleMap,tripleMap] at k
  have ru := ap k lu
  let P := tripleF T a t u
  have ext := Force.addContext Γ P
  have w := Term.variableUnique (A.map ext) (G.map ext) (extra P h)
    (extra P r) (extra P na) (extra P tag) hk (get List.mem_cons_self) (extra P rv)
  have p := Recognize.close (p:=P) (by unfold P;rw [GuardRewrite.Lookup.tripleDepth];decide)
    (of_decide_eq_true rfl) w
  exact pad (ap p ru) (by decide)

theorem freeBy (A : Base Γ) (G : Ground Γ U)
    (h : Pf Γ (rename (two U T) Line.termsF) 8192)
    (l : Pf Γ (.mem s U) 8192) (r : Pf Γ (.mem t U) 8192)
    (rel : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
      ∀ i a, Pf Δ (number i) 0 → Pf Δ (tagged 1 a i) 0 → Term.SameLookup Δ (g s) (g t) a a) :
    Pf Γ (free T s t) (2^231+74) := by
  apply freeIntro (d:=2^231+60)
  intro m Δ g e i a ni na tag
  apply sameIntro (d:=2^231+48)
  intro k Θ j ext u v lu rv
  have ee := Force.comp e ext
  have terms := carry ee h
  rw [Line.rename_comp,SetArithmetic.two_map] at terms
  exact agreeAt (A.map ee) (G.map ee) terms (carry ee l) (carry ee r)
    (pad (MP.numMap ext na) (by decide)) (MP.Tag.mapTag ext tag)
    (by decide) (Term.SameLookup.map (rel e i a ni tag) ext) lu rv

theorem freeSelf (A : Base Γ) (G : Ground Γ U)
    (h : Pf Γ (rename (two U T) Line.termsF) 8192)
    (r : Pf Γ (.mem t U) 8192) : Pf Γ (free T t t) (2^231+74) := by
  refine freeBy A G h r r ?_
  intro m Δ g e i a ni tag k Θ j ext u
  exact (Bi.refl _).pad (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflVariable

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicRowAt
section



/-! # Reading an internal substitution row at both assignments

The row uses the recursion formula from TermRelation. The selected
truth values are the very same satisfaction formulas as in the
decoder book.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Vac
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open MatrixEval.RejectPath (Pattern)
open MP.Witness.Reach (Base)
open Strong (Pf pad fit get extra carry)
open SetArithmetic (rename)
open GraphKit (depth depth_and)
open HistoryAgreement.Graph (Ground)
open MP (sat satDepth)
open Recognize (site)
open Propositional (law)
variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {U D x y t z a b c σ : Fin n}
    {ps : List (HF.Formula 5)} {f : Fin 17 → Fin n} {g : Fin n → Fin m}

open Unary.Alignment (row rowUse rowSize answer)
variable {T h τ i : Fin n}

private theorem stepMap (g : Fin n → Fin m) (U D x σ τ : Fin n) (k : Nat) :
    rename g (step k (sat U D x σ) (sat U D x τ)) =
      step k (sat (g U) (g D) (g x) (g σ)) (sat (g U) (g D) (g x) (g τ)) := by
  unfold step
  split <;> rw [rename,MP.satMap,MP.satMap]

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Vac
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicRowAt

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowShiftTagged
section





/-! # Constructing the code of a free variable in the current row -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_ex depth_and depth_rename)
open Strong (Pf pad ap fit room get carry extra)
open MP.Witness.Reach (Base)
open Source.Forcing.Arithmetic.Test (tagged numeralF pairF)
open HistoryAgreement.Graph (Ground)
open DecoderArithmetic (Build done)
open private Line.rename_number Line.rename_and Line.rename_comp Line.rename_ex Line.rename_or
  Line.rename_pair Line.rename_num from Hub.ClassCost

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Q : HF.Formula n}
  {i T N a z x U L h τ : Fin n}

theorem takeBoth {p q : HF.Formula (n+1)}
    (t : Pf Γ (ex (andF p q)) e) (s : depth (ex (andF p q)) ≤ 4000) (sm : depth Q ≤ 2000)
    (go : ∀ {Δ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Δ →
      Pf Δ p 0 → Pf Δ q 0 → Pf Δ (rename Fin.succ Q) d) :
    Pf Γ Q (e+d+100) := by
  let R := andF p q
  let Δ := R :: Γ.map (rename Fin.succ)
  have a : Pf Δ R 0 := get List.mem_cons_self
  have r : price R ≤ Strong.K := fit (by rw [depth_ex] at s; exact Nat.le_of_add_right_le s)
  have b := go (Δ:=q :: p :: Δ) (fun _ i => .tail _ (.tail _ (.tail _ (List.mem_map_of_mem i))))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have w := (b.inlineProof (extra p (a.right r))).inlineProof (a.left r)
  exact pad (t.exE (q:=Q) w (room s) (room (sm.trans (by decide)))) (by omega)

private theorem pair (A : Base Γ) (nx : Pf Γ (number x) 512) (ni : Pf Γ (number i) 512) :
    Pf Γ (ex (andF (number 0) (pairF x.succ i.succ 0))) 4100 := by
  let P := number x
  let R := number i
  have j := Force.comp (Force.addContext Γ P) (Force.addContext (P :: Γ) R)
  have a := (A.map j).facts.data.pairAt (x:=x) (y:=i)
    (AddSeed.get (.tail _ List.mem_cons_self)) (AddSeed.get List.mem_cons_self)
  rw [DecoderArithmetic.Values.value,DecoderArithmetic.Values.asPair] at a
  have b := a.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
  exact pad ((b.inlineProof (extra P ni)).inlineProof nx) (by decide)

theorem withTagOne (A : Base Γ) (ni : Pf Γ (number i) 512) (sm : depth Q ≤ 2000)
    (go : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
       Force.extend f Γ Δ → ∀ a, Pf Δ (number a) 0 → Pf Δ (tagged 1 a (f i)) 0 →
       Pf Δ (rename f Q) d) : Pf Γ Q (d+10000) := by
  have o := (DecoderArithmetic.Values.zero A.facts.data).enlarge
    (show AddSeed.K ≤ Strong.K by decide) le_rfl
  refine pad (takeBoth (Q:=Q) (d:=d+7000) o (of_decide_eq_true rfl) sm ?_) (by omega)
  intro Δ j no eo
  have a := A.map j
  let P := number (0 : Fin (n+1))
  have v := DecoderArithmetic.Values.successorAt (x:=0)
    (a.map (Force.addContext Δ P)).facts.data (AddSeed.get List.mem_cons_self)
  have vv := (v.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof no
  refine pad (takeBoth (Q:=rename Fin.succ Q) (d:=d+5300) vv (of_decide_eq_true rfl)
    (by rwa [depth_rename]) ?_) (by omega)
  intro Θ k nt st
  have v0 : Pf Θ (numeralF (Fin.succ 0) 0) 0 := by rw [numeralF]; exact carry k eo
  have one := Rejection.Flag.unitTest v0 (pad st (by decide))
  have l := Force.comp j k
  have h := pair (A.map l) (pad nt (by decide)) (MP.numMap l ni)
  refine pad (takeBoth (Q:=rename Fin.succ (rename Fin.succ Q)) (d:=d+100) h
    (by rw [depth_ex,depth_and,MP.Tag.size,DecoderLookup.numberDepth]; decide)
    (by rw [depth_rename,depth_rename]; exact sm) ?_) (by omega)
  intro Ξ e na pa
  have u := carry e one
  rw [Line.rename_num] at u
  let R := numeralF (Fin.succ (0 : Fin (n+2))) 1
  have tag := Rejection.Gate.taggedAt (Γ:=R :: Ξ) (k:=1) (t:=Fin.succ (0 : Fin (n+2))) (by decide)
    (get List.mem_cons_self) (extra R pa)
  have r := tag.inlineProof u
  let B := tagged 1 0 (Fin.succ ((Fin.succ ∘ Fin.succ) i))
  have y := go (Force.comp l (Force.comp e (Force.addContext Ξ B))) 0
    (extra B na) (get List.mem_cons_self)
  rw [Line.rename_comp,Line.rename_comp]
  exact pad (y.inlineProof r) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowShiftTagged

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupRules
section



/-! # Using and constructing lookup histories -/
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

theorem firstDepth (a : Fin n) : depth (first a) = depth (first (0 : Fin 1)) := by
  rw [first,depth_rename,first,depth_rename]

theorem nextDepth (a b : Fin n) : depth (next a b) = depth (next (0 : Fin 1) 0) := by
  rw [next,depth_rename,next,depth_rename]

theorem orDepth (P Q : HF.Formula n) : depth (orF P Q) = max (depth (P.imp .bot)) (depth Q) + 1 := rfl

macro "lookupSize" : tactic =>
  `(tactic| (simp only [proofAt,history,reason,base,down,view,head,tail,response,tailOut,
    pair,orDepth,depth_and,depth_ex,depth_rename,entryDepth,orderedDepth,rawDepth,depth,
    firstDepth,nextDepth]; decide +kernel))

theorem write (u : Pf Γ (history g x) d) (m : Pf Γ (entry g s a) e) :
    Pf Γ (raw s a x) (max e d + 36) := by
  rw [rawEq]
  refine Deriv.exI g ?_ (fit (by lookupSize))
  rw [proofMap]
  exact m.andI u (fit (by lookupSize))

theorem read (u : Pf Γ (history g x) d) (m : Pf Γ (entry g s a) e) :
    Pf Γ (reason g x s a) (max (d+4) e+1) := by
  have h : price (history g x) ≤ Strong.K := fit (by lookupSize)
  have k := (u.allE s).enlarge (max_le le_rfl h) le_rfl
  rw [rename,rename,Order.renameEntry,reasonMap] at k
  have a' := (k.allE a).enlarge (max_le le_rfl (fit (by lookupSize))) le_rfl
  rw [rename,Order.renameEntry,reasonMap] at a'
  exact ap a' m

theorem openAt (v : Pf Γ (raw s a x) e) (size : depth P ≤ 1000)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ g, Pf Δ (history g (f x)) 24 →
      Pf Δ (entry g (f s) (f a)) 24 → Pf Δ (rename f P) d) : Pf Γ P (max e d + 48) := by
  rw [rawEq] at v
  let H := proofAt 0 x.succ s.succ a.succ
  have h : Pf (H :: Γ.map (rename Fin.succ)) H 0 := get List.mem_cons_self
  have k : price H ≤ Strong.K := fit (by unfold H; lookupSize)
  exact v.exE (q:=P) (body (Strong.bind Γ H) 0 (h.right k) (h.left k))
    (room (by lookupSize)) (room (size.trans (by decide)))

theorem downIntro (o : Pf Γ (ordered h t s) d) (v : Pf Γ (view g x a h t) e) :
    Pf Γ (down g x s a) (max d e + 48) := by
  apply Fits.some h _ (by lookupSize)
  rw [Line.rename_ex]
  apply Fits.some t
  simp only [Line.rename_and,Order.renameOrdered,viewMap]
  exact (done o).and (done v)

theorem historyIntro (g x : Fin n)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ s a, Pf Δ (entry (f g) s a) 0 →
      Pf Δ (reason (f g) (f x) s a) d) : Pf Γ (history g x) (d+10) := by
  let P := entry g.succ.succ 1 0
  have i : Force.extend (Fin.succ ∘ Fin.succ) Γ
      (P :: (Γ.map (rename Fin.succ)).map (rename Fin.succ)) :=
    fun _ h => by
      rw [← Line.rename_comp]
      exact .tail _ (List.mem_map_of_mem (List.mem_map_of_mem h))
  have v := body i 1 0 (get List.mem_cons_self)
  unfold P at v
  exact (done v).imp.all.all (by lookupSize)

end Q5Bounds.Frontend.SetProof.Row.Unary.Lookup
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupRules

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupDown
section


/-! # Opening a justified row on a stack -/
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

open Prepared (shiftSlots telescope)
open Source.Forcing.Decoder (four)
open private HistoryAgreement.Graph.equalPair
  from Hub.CodeRowLogicSpecialDiv

theorem replacePair (E : AddSeed.Env Γ) {s' a' : Fin n}
    (o : Pf Γ (ordered s a p) 24) (o' : Pf Γ (ordered s' a' p) 24)
    (x y : Fin n) (P : HF.Formula 4) (sz : depth P ≤ 500) :
    Pf Γ (.imp (rename (four x y s a) P) (rename (four x y s' a') P)) 7500 := by
  have h := HistoryAgreement.Graph.equalPair E o o'
  have l := h.left (of_decide_eq_true rfl)
  have r := h.right (of_decide_eq_true rfl)
  have q := E.toEqEnv
  have idt (w : Fin n) : Pf Γ (.eq w w) 529 :=
    pad (Order.AtRank.refl (by decide) q w) (by decide)
  have m : Order.AtRank.Agree Strong.K Γ (four x y s a) (four x y s' a') 529 := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)))
    · exact ⟨idt x,idt x⟩
    · exact ⟨idt y,idt y⟩
    · exact ⟨pad l (by decide),Order.AtRank.symm (by decide) q l⟩
    · exact ⟨pad r (by decide),Order.AtRank.symm (by decide) q r⟩
  exact pad (Order.AtRank.congr q P (by unfold Strong.K; omega) _ _ m (by decide)) (by omega)

theorem openDown (w : Pf Γ (down g x s a) e) (size : depth P ≤ 1000)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ h t, Pf Δ (ordered h t (f s)) 24 →
      Pf Δ (view (f g) (f x) (f a) h t) 24 → Pf Δ (rename f P) d) :
    Pf Γ P (max e (d+96)+3) := by
  let u := shiftSlots n 2
  let Q := andF (ordered 1 0 (u s)) (view (u g) (u x) (u a) 1 0)
  let Θ := Q :: Γ.map (rename u)
  have h : Force.extend u Γ Θ := fun _ i => .tail _ (List.mem_map_of_mem i)
  have a : Pf Θ Q 0 := get List.mem_cons_self
  have c : price Q ≤ Strong.K := fit (by unfold Q; lookupSize)
  have v := body h 1 0 (a.left c) (a.right c)
  have b : Pf Γ (telescope n 2 Q) e := w
  exact Prepared.openBlock b v (room (by rw [Prepared.telescopeDepth]; unfold Q; lookupSize))
    (room (size.trans (by decide)))

theorem unpackTail (w : Pf Γ (tail g a t) e) (size : depth P ≤ 1000)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ b, Pf Δ (next (f a) b) 24 →
      Pf Δ (entry (f g) (f t) b) 24 → Pf Δ (rename f P) d) :
    Pf Γ P (max e d + 48) := by
  let Q := andF (next a.succ 0) (entry g.succ t.succ 0)
  have y : Pf (Q :: Γ.map (rename Fin.succ)) Q 0 := get List.mem_cons_self
  have c : price Q ≤ Strong.K := fit (by unfold Q; lookupSize)
  exact w.exE (q:=P) (body (Strong.bind Γ Q) 0 (y.left c) (y.right c))
    (room (by lookupSize)) (room (size.trans (by decide)))

theorem pairIntro (o : Pf Γ (ordered h t s) 24) : Pf Γ (pair s) 48 := by
  apply Fits.some h _ (by lookupSize)
  rw [Line.rename_ex]
  apply Fits.some t
  simp only [Order.renameOrdered]
  exact done o

end Q5Bounds.Frontend.SetProof.Row.Unary.Lookup
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupDown

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupInspect
section


/-! # Reading the top justification of a lookup

The pair supplied by the row identifies the head and tail of the actual
assignment. If the justification uses the tail, the same history certifies
the requested lookup there.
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

theorem envMap (E : AddSeed.Env Γ) (i : Force.extend f Γ Δ) : AddSeed.Env Δ :=
  ⟨E.toEqEnv.map i, DecoderArithmetic.Values.closedMap i E.ext,
    DecoderArithmetic.Values.closedMap i E.pair⟩

private theorem outTail (u : Pf Γ (history g x) 24) (w : Pf Γ (tail g a t) 0) :
    Pf Γ (tailOut x a t) 144 := by
  refine unpackTail (P:=tailOut x a t) (d:=96) w (by lookupSize) ?_
  intro m Δ f i b p q
  have v := carry i u
  rw [historyMap] at v
  rw [tailOutMap]
  apply Fits.some b _ (by lookupSize)
  rw [Line.rename_and,nextMap,rawMap]
  exact (done p).and (done (write v q))

private theorem out (u : Pf Γ (history g x) 24) (w : Pf Γ (view g x a h t) 24) :
    Pf Γ (response x a h t) 256 := by
  let B := view g x a h t
  have k : Pf (B :: Γ) B 0 := get List.mem_cons_self
  refine pad ((casesAt (Q:=response x a h t) (P:=head x a h) (R:=tail g a t)
    (d:=180) k (by lookupSize) (room (by lookupSize)) ?_ ?_).inlineProof w) (by decide)
  · exact pad (Fits.left _ (done (get (d:=0) List.mem_cons_self)) (by lookupSize)) (by decide)
  · have v := outTail (a:=a) (t:=t) (extra _ (extra B u)) (get List.mem_cons_self)
    exact pad (Fits.right _ (done v) (by lookupSize)) (by decide)

private theorem assembled (E : AddSeed.Env Γ) (o : Pf Γ (ordered h t s) 24)
    (u : Pf Γ (history g x) 24) (z : Pf Γ (down g x s a) 0) :
    Pf Γ (response x a h t) 9000 := by
  refine pad (openDown (d:=8000) (P:=response x a h t) z (by lookupSize) ?_) (by decide)
  intro m Δ f e h' t' p y
  have u' := carry e u
  rw [historyMap] at u'
  have o' := carry e o
  rw [Order.renameOrdered] at o'
  have k := replacePair (envMap E e) p o' (f x) (f a) (response 0 1 2 3) (by lookupSize)
  rw [responseMap,responseMap] at k
  rw [responseMap]
  exact pad (ap k (out u' y)) (by decide)

private theorem atReason (E : AddSeed.Env Γ) (o : Pf Γ (ordered h t s) 24)
    (u : Pf Γ (history g x) 24) (z : Pf Γ (reason g x s a) 0) :
    Pf Γ (response x a h t) 9024 := by
  refine casesAt (d:=9000) (P:=base x s a) (R:=down g x s a)
    z (by lookupSize) (room (by lookupSize)) ?_ ?_
  · have v : Pf (base x s a :: Γ) (base x s a) 0 := get List.mem_cons_self
    have no := ap (v.left (fit (by lookupSize))) (extra _ (pairIntro o))
    let R := response x a h t
    have p := (extra (R.imp .bot) no).impI.classical
    exact p.enlarge (by unfold R; simp only [price,Strong.K]; lookupSize) (by decide)
  · let D := down g x s a
    exact assembled (a:=a) (E.push D) (extra D o) (extra D u) (get List.mem_cons_self)

theorem inspect (E : AddSeed.Env Γ) (o : Pf Γ (ordered h t s) 24)
    (r : Pf Γ (raw s a x) 0) : Pf Γ (response x a h t) 60000 := by
  refine pad (openAt (d:=10000) (P:=response x a h t) r (by lookupSize) ?_) (by decide)
  intro m Δ f i g u w
  have k := carry i o
  rw [Order.renameOrdered] at k
  let R := reason g (f x) (f s) (f a)
  have v := atReason (a:=f a) ((envMap E i).push R) (extra R k) (extra R u)
    (get List.mem_cons_self)
  rw [responseMap]
  exact pad (v.inlineProof (read u w)) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Unary.Lookup
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupInspect

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupInsert
section



/-! # Reading graph entries after one adjunction

The new row can be used directly. An arbitrary entry in the extension
either used the old graph or has both coordinates equal to that row.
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

open private Rejection.Term.shiftInner
  from Hub.CodeRowDecoderWitness

theorem openEntry (w : Pf Γ (entry g s a) e) (size : depth P ≤ 1000)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ p, Pf Δ (ordered (f s) (f a) p) 24 →
      Pf Δ (.mem p (f g)) 24 → Pf Δ (rename f P) d) : Pf Γ P (max e d + 48) := by
  let H := andF (ordered s.succ a.succ 0) (.mem 0 g.succ)
  have h : Pf (H :: Γ.map (rename Fin.succ)) H 0 := get List.mem_cons_self
  have k : price H ≤ Strong.K := of_decide_eq_true rfl
  exact w.exE (q:=P) (body (Strong.bind Γ H) 0 (h.left k)
    (h.right k)) (of_decide_eq_true rfl) (room (size.trans (by decide)))

theorem entryI (o : Pf Γ (ordered s a p) d) (w : Pf Γ (.mem p g) e) :
    Pf Γ (entry g s a) (max d e+36) := by
  apply Fits.some p _ (of_decide_eq_true rfl)
  rw [Line.rename_and,Order.renameOrdered,rename]
  exact (done o).and (done w)

theorem member (k : Pf Γ (insertAt g p v) 0) (l : Fin n) :
    Pf Γ (DecoderLookup.iffF (.mem l v) (orF (.mem l g) (.eq l p))) 2 :=
  (k.allE l).enlarge (of_decide_eq_true rfl) le_rfl

theorem newest (E : Order.EqEnv Γ) (k : Pf Γ (insertAt g p v) 0)
    (o : Pf Γ (ordered s a p) 0) : Pf Γ (entry v s a) 63 := by
  have l : Pf Γ (orF (.mem p g) (.eq p p)) 4 :=
    Fits.right _ (done (Order.AtRank.refl (by decide) E p)) (of_decide_eq_true rfl)
  exact entryI o (ap ((member k p).right (of_decide_eq_true rfl)) l)

theorem retain (k : Pf Γ (insertAt g p v) 0) (w : Pf Γ (entry g s a) 24) :
    Pf Γ (entry v s a) 122 := by
  refine openEntry (d:=74) (P:=entry v s a) w (of_decide_eq_true rfl) ?_
  intro m Δ f e l o h
  have l' : Pf Δ (orF (.mem l (f g)) (.eq l (f p))) 37 :=
    Fits.left _ (done h) (of_decide_eq_true rfl)
  have a := member (v:=f v) (g:=f g) (p:=f p) (carry e k) l
  rw [Order.renameEntry]
  exact entryI o (ap (a.right (of_decide_eq_true rfl)) l')

theorem select (E : AddSeed.Env Γ) (k : Pf Γ (insertAt g p v) 0)
    (o : Pf Γ (ordered s a p) 0)
    (stored : Pf Γ (reason v x s a) 4000)
    (old : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ b h, Pf Δ (entry (f g) b h) 60 →
      Pf Δ (reason (f v) (f x) b h) 4000)
    (b h : Fin n) (z : Pf Γ (entry v b h) 0) : Pf Γ (reason v x b h) 9000 := by
  refine pad (openEntry (d:=8500) (P:=reason v x b h) z (by lookupSize) ?_) (by decide)
  intro m Δ f e l q mem
  have gate := member (v:=f v) (g:=f g) (p:=f p) (carry e k) l
  let D := orF (.mem l (f g)) (.eq l (f p))
  have test : Pf Δ D 27 := ap (gate.left (of_decide_eq_true rfl)) mem
  have base := Force.comp e (Force.addContext Δ D)
  rw [reasonMap]
  refine pad ((casesAt (P:=.mem l (f g)) (R:=.eq l (f p)) (Q:=reason (f v) (f x) (f b) (f h))
    (d:=8000) (get (Γ:=D :: Δ) List.mem_cons_self) (of_decide_eq_true rfl)
      (room (by lookupSize)) ?_ ?_).inlineProof test) (by decide)
  · let B := HF.Formula.mem l (f g)
    have j := Force.comp base (Force.addContext (D :: Δ) B)
    exact pad (old j (f b) (f h) (entryI (extra B (extra D q))
      (get (d:=0) List.mem_cons_self))) (by decide)
  · let B := HF.Formula.eq l (f p)
    let Θ := B :: D :: Δ
    have j := Force.comp base (Force.addContext (D :: Δ) B)
    have env := envMap E j
    have u : Pf Θ (ordered (f b) (f h) (f p)) 850 :=
      Rejection.Term.shiftInner env (get List.mem_cons_self) (extra B (extra D q))
    let F := ordered (f b) (f h) (f p)
    have a := carry e o
    rw [Order.renameOrdered] at a
    have cert := carry e stored
    rw [reasonMap] at cert
    have c := replacePair (s':=f b) (a':=f h) (env.push F)
      (pad (extra F (extra B (extra D a))) (by decide)) (get List.mem_cons_self)
      (f v) (f x) (reason 0 1 2 3) (by lookupSize)
    rw [reasonMap,reasonMap] at c
    have rr := ap c (extra F (extra B (extra D cert)))
    exact (u.cut rr).enlarge (max_le (max_le le_rfl (fit (by lookupSize))) le_rfl) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Unary.Lookup
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupInsert

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowShiftExtend
section



/-! # One new ordered pair in the lookup graph -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Lookup
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_and depth_rename)
open Strong (Pf pad ap fit room get)
open DecoderLookup (orderedDepth entryDepth)
open Search.Reflection.Operation.Forward.Joint (adjoinF insertAt)
open private Line.rename_and Line.rename_comp Line.rename_ex Line.rename_or
  from Hub.ClassCost

variable {n m d : Nat} {Γ : List (HF.Formula n)} {P : HF.Formula n}
  {g p v : Fin n}

open private Search.Reflection.Operation.Forward.Joint.insert
  from Hub.ForcingHierarchyGuard

theorem insertMap (f : Fin n → Fin m) :
    rename f (insertAt g p v) = insertAt (f g) (f p) (f v) := by
  simp only [insertAt,rename,Line.rename_and,Line.rename_or]
  rfl

theorem insertSize (g p v : Fin n) : depth (insertAt g p v) ≤ 12 := by
  simp only [insertAt,depth,depth_and,DecoderLookup.orDepth]
  decide

theorem openAdjoin (paid : Order.closed n adjoinF ∈ Γ) (g p : Fin n)
    (small : depth P ≤ 1000)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ v, Pf Δ (insertAt (f g) (f p) v) 0 →
      Pf Δ (rename f P) d) : Pf Γ P (max 4 d + 48) := by
  let A := insertAt g.succ p.succ 0
  have q : Pf Γ (ex A) 4 := (Search.Reflection.Operation.Forward.Joint.insert paid g p).enlarge
    (by decide) le_rfl
  exact q.exE (q:=P) (body (Strong.bind Γ A) 0 (get List.mem_cons_self))
    (room (by rw [depth_ex]; exact Nat.add_le_add ((insertSize ..).trans (by decide : 12 ≤ 3997)) le_rfl))
    (room (small.trans (by decide)))

theorem extendGraph (paid : Order.closed n adjoinF ∈ Γ) (E : AddSeed.Env Γ) (g s a : Fin n)
    (small : depth P ≤ 1000)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ p v, Pf Δ (ordered (f s) (f a) p) 0 →
      Pf Δ (insertAt (f g) p v) 0 → Pf Δ (rename f P) d) :
    Pf Γ P (d+10000) := by
  let A := ordered s.succ a.succ 0
  let Δ := A :: Γ.map (rename Fin.succ)
  have paid' : Order.closed (n+1) adjoinF ∈ Δ := .tail _ (List.mem_map_of_mem
    (f:=rename Fin.succ) paid)
  have q : Pf Γ (ex A) 228 := (AddSeed.makePairs E.pair s a).enlarge (by decide) le_rfl
  have t : Pf Δ (rename Fin.succ P) (max 4 d + 48) := by
    refine openAdjoin (d:=d) paid' g.succ 0 (by rw [depth_rename]; exact small) ?_
    intro m Θ f i v h
    have u : Pf Θ (rename f A) 0 := get (i _ List.mem_cons_self)
    unfold A at u
    rw [Order.renameOrdered] at u
    rw [Line.rename_comp]
    exact body (Force.comp (Strong.bind Γ A) i) (f 0) v u h
  have y : depth A ≤ 200 := (orderedDepth ..).le.trans (by decide)
  exact pad (q.exE (q:=P) t (room (by rw [depth_ex]; omega))
    (room (small.trans (by decide)))) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Unary.Lookup
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowShiftExtend

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupMono
section



/-! # Extending the history of a variable lookup

In a tail step the justification cites a particular entry of the graph.
That entry is still present when adjoining another ordered pair. All
other justifications are independent of the graph.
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

private theorem keepTail (k : Pf Γ (insertAt g p v) 0) (w : Pf Γ (tail g a t) 0) :
    Pf Γ (tail v a t) 206 := by
  refine unpackTail (P:=tail v a t) (d:=158) w (by lookupSize) ?_
  intro m Δ f i b q z
  have l := carry i k
  rw [insertMap] at l
  rw [tailMap]
  apply Fits.some b _ (by lookupSize)
  rw [Line.rename_and,nextMap,Order.renameEntry]
  exact (done q).and (done (retain l z))

private theorem keepView (k : Pf Γ (insertAt g p v) 0) (w : Pf Γ (view g x a h t) 24) :
    Pf Γ (view v x a h t) 300 := by
  let B := view g x a h t
  have z : Pf (B :: Γ) B 0 := get List.mem_cons_self
  refine pad ((casesAt (Q:=view v x a h t) (P:=head x a h) (R:=tail g a t)
    (d:=220) z (by lookupSize) (room (by lookupSize)) ?_ ?_).inlineProof w) (by decide)
  · exact pad (Fits.left _ (done (get (d:=0) List.mem_cons_self)) (by lookupSize)) (by decide)
  · have u := keepTail (a:=a) (t:=t) (extra _ (extra B k)) (get List.mem_cons_self)
    exact pad (Fits.right _ (done u) (by lookupSize)) (by decide)

private theorem keepDown (k : Pf Γ (insertAt g p v) 0) (w : Pf Γ (down g x s a) 0) :
    Pf Γ (down v x s a) 447 := by
  refine openDown (d:=348) (P:=down v x s a) w (by lookupSize) ?_
  intro m Δ f e h t o u
  have l := carry e k
  rw [insertMap] at l
  rw [downMap]
  exact downIntro o (keepView l u)

theorem keep (k : Pf Γ (insertAt g p v) 0) (w : Pf Γ (reason g x s a) d) :
    Pf Γ (reason v x s a) (d+500) := by
  let B := reason g x s a
  have z : Pf (B :: Γ) B 0 := get List.mem_cons_self
  refine pad ((casesAt (Q:=reason v x s a) (P:=base x s a) (R:=down g x s a)
    (d:=476) z (by lookupSize) (room (by lookupSize)) ?_ ?_).inlineProof w) (by omega)
  · exact pad (Fits.left _ (done (get (d:=0) List.mem_cons_self)) (by lookupSize)) (by decide)
  · have u := keepDown (x:=x) (s:=s) (a:=a) (extra _ (extra B k)) (get List.mem_cons_self)
    exact pad (Fits.right _ (done u) (by lookupSize)) (by decide)

theorem adjoin (E : AddSeed.Env Γ) (paid : Order.closed n adjoinF ∈ Γ)
    (u : Pf Γ (history g x) 3000) (r : Pf Γ (reason g x s a) 3000) :
    Pf Γ (raw s a x) 20000 := by
  refine extendGraph (P:=raw s a x) (d:=10000) paid E g s a (by lookupSize) ?_
  intro m Δ f i p v o k
  have z := carry i r
  rw [reasonMap] at z
  have y := pad (keep k z) (show 3000+500 ≤ 4000 by decide)
  have h : Pf Δ (history v (f x)) 9010 := by
    apply historyIntro
    intro j Θ l w b t ent
    have kk := carry w k
    rw [insertMap] at kk
    have oo := carry w o
    rw [Order.renameOrdered] at oo
    have yy := carry w y
    rw [reasonMap] at yy
    refine select (envMap E (Force.comp i w)) kk oo yy ?_ b t ent
    intro q Λ r e z s' h
    have y' := carry (Force.comp i (Force.comp w e)) u
    rw [historyMap] at y'
    have k' := carry e kk
    rw [insertMap] at k'
    exact pad (keep k' (read y' h)) (by decide)
  rw [rawMap]
  exact pad (write h (newest (envMap E i).toEqEnv k o)) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Unary.Lookup
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupMono

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupAssemble
section


/-! # Certifying the head and tail branches of variable lookup -/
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

open MP.Witness.Reach (Base)

private theorem vacant (x : Fin n) (v : Pf Γ (empty g) 24) :
    Pf Γ (history g x) 3000 := by
  refine historyIntro (d:=2990) g x ?_
  intro m Δ f e b t w
  refine pad (openEntry (P:=reason (f g) (f x) b t) (d:=60) w (by lookupSize) ?_) (by decide)
  intro j Θ u z q _ k
  have h : Pf Θ (empty (u (f g))) 24 := carry (Force.comp e z) v
  have r : Pf Θ ((HF.Formula.mem q (u (f g))).imp .bot) 26 :=
    (h.allE q).enlarge (of_decide_eq_true rfl) le_rfl
  rw [reasonMap]
  let B := reason (u (f g)) (u (f x)) (u b) (u t)
  have c := (extra (B.imp .bot) (ap r k)).impI.classical
  apply c.enlarge _ (by decide)
  unfold B
  simp only [price,Strong.K]
  lookupSize

theorem blank (A : Base Γ) (paid : Order.closed n adjoinF ∈ Γ) (s a x : Fin n)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ g, Pf Δ (reason g (f x) (f s) (f a)) 3000) :
    Pf Γ (raw s a x) 21000 := by
  have z := (DecoderArithmetic.Values.zero A.facts.data).enlarge
    (show AddSeed.K ≤ Strong.K by decide) le_rfl
  let P := andF (number (0 : Fin (n+1))) (empty 0)
  have t : Pf (P :: Γ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have i := Strong.bind Γ P
  have h := adjoin (envMap A.facts.data.basis.env i) (DecoderArithmetic.Values.closedMap i paid)
    (vacant (g:=0) x.succ (t.right (of_decide_eq_true rfl))) (body i 0)
  refine pad (z.exE (q:=raw s a x) (e:=20000) ?_
    (of_decide_eq_true rfl) (room (by lookupSize))) (by decide)
  rw [rawMap]
  exact h

private theorem fromHead (A : Base Γ) (paid : Order.closed n adjoinF ∈ Γ)
    (o : Pf Γ (ordered h t s) 24) (z : Pf Γ (head x a h) 0) :
    Pf Γ (raw s a x) 21000 := by
  refine blank A paid s a x ?_
  intro m Δ f i g
  have y := carry i z
  rw [headMap] at y
  have w := carry i o
  rw [Order.renameOrdered] at w
  have u : Pf Δ (view g (f x) (f a) (f h) (f t)) 13 :=
    Fits.left _ (done y) (by lookupSize)
  exact pad (Fits.right _ (done (downIntro w u)) (by lookupSize)) (by decide)

private theorem fromNext (A : Base Γ) (paid : Order.closed n adjoinF ∈ Γ)
    (o : Pf Γ (ordered h t s) 24) (v : Pf Γ (next a b) 24) (w : Pf Γ (raw t b x) 24) :
    Pf Γ (raw s a x) 20048 := by
  refine openAt (d:=20000) (P:=raw s a x) w (by lookupSize) ?_
  intro m Δ f i g u e
  have q := carry i o
  rw [Order.renameOrdered] at q
  have r := carry i v
  rw [nextMap] at r
  have t' : Pf Δ (tail g (f a) (f t)) 60 := by
    apply Fits.some (f b) _ (by lookupSize)
    rw [Line.rename_and,nextMap,Order.renameEntry]
    exact (done r).and (done e)
  have y : Pf Δ (view g (f x) (f a) (f h) (f t)) 62 :=
    Fits.right _ (done t') (by lookupSize)
  rw [rawMap]
  exact adjoin (envMap A.facts.data.basis.env i) (DecoderArithmetic.Values.closedMap i paid)
    (pad u (by decide)) (pad (Fits.right _ (done (downIntro q y)) (by lookupSize)) (by decide))

private theorem fromTail (A : Base Γ) (paid : Order.closed n adjoinF ∈ Γ)
    (o : Pf Γ (ordered h t s) 24) (z : Pf Γ (tailOut x a t) 0) :
    Pf Γ (raw s a x) 21000 := by
  let B := andF (next a.succ 0) (raw t.succ 0 x.succ)
  have i := Strong.bind Γ B
  have y : Pf (B :: Γ.map (rename Fin.succ)) B 0 := get List.mem_cons_self
  have c : price B ≤ Strong.K := fit (by unfold B; lookupSize)
  have q := carry i o
  rw [Order.renameOrdered] at q
  refine pad (z.exE (q:=raw s a x) (e:=20048) ?_
    (room (by lookupSize)) (room (by lookupSize))) (by decide)
  rw [rawMap]
  exact fromNext (a:=a.succ) (b:=0) (A.map i) (DecoderArithmetic.Values.closedMap i paid)
    q (y.left c) (y.right c)

theorem assemble (A : Base Γ) (paid : Order.closed n adjoinF ∈ Γ)
    (o : Pf Γ (ordered h t s) 24) (r : Pf Γ (response x a h t) 0) :
    Pf Γ (raw s a x) 90000 := by
  refine pad (casesAt (P:=head x a h) (R:=tailOut x a t) (d:=21000)
    (Q:=raw s a x) r (by lookupSize) (room (by lookupSize)) ?_ ?_) (by decide)
  · let B := head x a h
    exact fromHead (A.map (Force.addContext Γ B)) (.tail _ paid)
      (extra B o) (get List.mem_cons_self)
  · let B := tailOut x a t
    exact fromTail (A.map (Force.addContext Γ B)) (.tail _ paid)
      (extra B o) (get List.mem_cons_self)

end Q5Bounds.Frontend.SetProof.Row.Unary.Lookup
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupAssemble

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupFreeHead
section



/-! # A free variable is never the head of a bound stack -/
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

theorem tagMap (f : Fin n → Fin m) (k : Nat) (a b : Fin n) :
    rename f (tagged k a b) = tagged k (f a) (f b) := by
  rw [tagged,Line.rename_ex,Line.rename_and,Line.rename_num,Line.rename_pair]
  rfl

def successorTag (a i : Fin n) :=
  ex (andF (successor i.succ 0) (tagged 0 a.succ 0))

def freeMove (a b i : Fin n) := andF (tagged 1 a i) (.eq a b)
def boundMove (a b i : Fin n) := andF (tagged 0 b i) (successorTag a i)
def eitherMove (a b i : Fin n) := orF (freeMove a b i) (boundMove a b i)

theorem firstEq (a : Fin n) :
    first a = ex (andF (empty 0) (tagged 0 a.succ 0)) := by
  rw [first,Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.Terms.initial,Line.rename_ex,
    Line.rename_and,tagMap]
  rfl

theorem nextEq (a b : Fin n) :
    next a b = ex (andF (number 0) (eitherMove a.succ b.succ 0)) := by
  unfold next Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.Terms.nextVar
  simp only [Line.rename_ex,Line.rename_and,Line.rename_or,tagMap]
  rfl

theorem eitherMap (f : Fin n → Fin m) (a b i : Fin n) :
    rename f (eitherMove a b i) = eitherMove (f a) (f b) (f i) := by
  unfold eitherMove freeMove boundMove successorTag
  simp only [Line.rename_or,Line.rename_and,Line.rename_ex,tagMap]
  rfl

theorem clashZero (L : Label Γ U a 1) (t : Pf Γ (tagged 0 a i) 48) :
    Pf Γ .bot (2^224+130048) := by
  refine openTag (p:=.bot) (e:=2^224+130000) (by decide) t (of_decide_eq_true rfl) ?_
  intro m Δ f i u v w
  exact L.deny i (by decide) (by decide) v w

theorem notFirst (L : Label Γ U a 1) (u : Pf Γ (first a) 24) :
    Pf Γ .bot (2^224+130096) := by
  rw [firstEq] at u
  let R := andF (empty 0) (tagged 0 a.succ 0)
  have k : Pf (R :: Γ.map (rename Fin.succ)) R 0 := get List.mem_cons_self
  have r : depth R ≤ 1000 := by
    have z : depth (numeralF (0 : Fin (n+2)) 0) ≤ 800 := Recognize.numeralSize (i:=0) (by decide) _
    rw [show R = andF (empty 0) (tagged 0 a.succ 0) from rfl,depth_and,tagged,depth_ex,depth_and,MP.Tag.size,show depth (empty (0 : Fin (n+1))) = 2 from rfl]
    omega
  exact u.exE (q:=.bot) (clashZero (i:=0) (L.map (Strong.bind Γ R))
    (pad (k.right (fit (r.trans (by decide)))) (by decide)))
    (room (by rw [depth_ex]; unfold R at r; omega)) (of_decide_eq_true rfl)

theorem stepped (L : Label Γ U a 1) (u : Pf Γ (successorTag a i) 24) :
    Pf Γ .bot (2^224+130096) := by
  let R := andF (successor i.succ 0) (tagged 0 a.succ 0)
  have k : Pf (R :: Γ.map (rename Fin.succ)) R 0 := get List.mem_cons_self
  have r : depth R ≤ 1000 := by
    have z : depth (numeralF (0 : Fin (n+2)) 0) ≤ 800 := Recognize.numeralSize (i:=0) (by decide) _
    unfold R
    rw [depth_and,tagged,depth_ex,depth_and,MP.Tag.size,show depth (successor i.succ 0) = 7 from rfl]
    omega
  exact u.exE (q:=.bot) (clashZero (i:=0) (L.map (Strong.bind Γ R))
    (pad (k.right (fit (r.trans (by decide)))) (by decide)))
    (room (by rw [depth_ex]; unfold R at r; omega)) (of_decide_eq_true rfl)

end Q5Bounds.Frontend.SetProof.Row.Unary.Lookup
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupFreeHead

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupFreeRead
section


/-! # The next-variable code of a free variable is itself -/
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
open private Line.rename_number Line.rename_pair Line.rename_num from Hub.ClassCost
open private Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.Terms.nextVar
  Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.Terms.initial
  from Hub.ClassCost
variable {i j : Fin n}

theorem nextFree (E : Order.EqEnv Γ) (nu : Pf Γ (number i) 0)
    (tag : Pf Γ (tagged 1 a i) 0) : Pf Γ (next a a) 75 := by
  have small : depth (next a a) ≤ 500 := by lookupSize
  have r := Order.AtRank.refl (k:=Strong.K) (by decide) E a
  rw [nextEq] at small ⊢
  apply Fits.some i _ (small.trans (by decide))
  rw [Line.rename_and,Line.rename_number,eitherMap]
  exact (done nu).and (Fits.left _ ((done tag).and (done r)))

private theorem eitherSize (a b i : Fin n) : depth (eitherMove a b i) ≤ 500 := by
  have e := depth_rename (three a b i) (eitherMove (0 : Fin 3) 1 2)
  rw [eitherMap] at e
  exact e.le.trans (by decide +kernel)

private theorem moveEq (L : Label Γ U a 1) (u : Pf Γ (eitherMove a b i) 0) :
    Pf Γ (.eq a b) (2^225+24) := by
  have s := eitherSize a b i
  unfold eitherMove at s u
  have sz := Rejection.Trail.Native.orSize (s.trans (by decide))
  refine casesAt (d:=2^225) u (s.trans (by decide)) (of_decide_eq_true rfl) ?_ ?_
  · let P := freeMove a b i
    have t : Pf (P :: Γ) P 0 := get List.mem_cons_self
    exact pad (t.right (fit (sz.1.trans (by decide)))) (by decide)
  · let P := boundMove a b i
    have t : Pf (P :: Γ) P 0 := get List.mem_cons_self
    have no := stepped (i:=i) (L.map (Force.addContext Γ P))
      (t.right (fit (sz.2.trans (by decide))))
    exact (extra ((HF.Formula.eq a b).imp .bot) no).impI.classical.enlarge
      (of_decide_eq_true rfl) (by decide)

theorem nextEqFree (L : Label Γ U a 1) (u : Pf Γ (next a b) 24) :
    Pf Γ (.eq a b) (2^226) := by
  have s : depth (next a b) ≤ 500 := by lookupSize
  rw [nextEq] at s u
  let P := andF (number 0) (eitherMove a.succ b.succ 0)
  have t : Pf (P :: Γ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have c : price P ≤ Strong.K := fit (by unfold P; rw [depth_ex] at s;omega)
  have j := Strong.bind Γ P
  have p := moveEq (b:=b.succ) (i:=0) (L.map (Force.comp j (Force.addContext _ (eitherMove a.succ b.succ 0))))
    (get (Γ:=eitherMove a.succ b.succ 0 :: P :: Γ.map (rename Fin.succ)) List.mem_cons_self)
  exact pad (u.exE (q:=.eq a b) (p.inlineProof (t.right c))
    (room (s.trans (by decide))) (of_decide_eq_true rfl)) (by decide)

theorem rewriteRaw (E : Order.EqEnv Γ) (k : Pf Γ (.eq a b) (2^226))
    (u : Pf Γ (raw t b x) 24) : Pf Γ (raw t a x) (2^226+5000) := by
  have same (z : Fin n) : Pf Γ (.eq z z) (2^226+5) :=
    pad (Order.AtRank.refl (by decide) E z) (by decide)
  have m : Order.AtRank.Agree Strong.K Γ (three t b x) (three t a x) (2^226+5) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))
    · exact ⟨same t,same t⟩
    · exact ⟨Order.AtRank.symm (by decide) E k,pad k (by decide)⟩
    · exact ⟨same x,same x⟩
  have z := Order.AtRank.congr E (raw 0 1 2) (by lookupSize) _ _ m (by decide)
  rw [rawMap,rawMap,rawDepth] at z
  exact pad (ap z u) (by decide)
end Q5Bounds.Frontend.SetProof.Row.Unary.Lookup
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupFreeRead

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupFree
section



/-! # Free lookup is invariant when pushing a bound head -/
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

private theorem readTail (L : Label Γ U a 1) (z : Pf Γ (tailOut x a t) 0) :
    Pf Γ (raw t a x) (2^226+5048) := by
  let B := andF (next a.succ 0) (raw t.succ 0 x.succ)
  have i := Strong.bind Γ B
  have y : Pf (B :: Γ.map (rename Fin.succ)) B 0 := get List.mem_cons_self
  have c : price B ≤ Strong.K := fit (by unfold B; lookupSize)
  have eq := nextEqFree (b:=0) (L.map i) (y.left c)
  refine z.exE (q:=raw t a x) (e:=2^226+5000) ?_
    (room (by lookupSize)) (room (by lookupSize))
  rw [rawMap]
  exact rewriteRaw (L.ctx.env.map i) eq (y.right c)

private theorem extract (L : Label Γ U a 1) (r : Pf Γ (response x a h t) 0) :
    Pf Γ (raw t a x) (2^226+6024) := by
  refine casesAt (P:=head x a h) (R:=tailOut x a t) (d:=2^226+6000)
    r (by lookupSize) (room (by lookupSize)) ?_ ?_
  · let D := head x a h
    have k : Pf (D :: Γ) D 0 := get List.mem_cons_self
    have no := notFirst (L.map (Force.addContext Γ D))
      (k.right (fit (by lookupSize)))
    exact (extra ((raw t a x).imp .bot) no).impI.classical.enlarge
      (by simp only [price,Strong.K,rawDepth,depth];decide) (by decide)
  · exact pad (readTail (x:=x) (t:=t) (L.map (Force.addContext Γ (tailOut x a t)))
      (get List.mem_cons_self)) (by decide)

private theorem value (C : MP.Context Γ U) (E : AddSeed.Env Γ)
    (o : Pf Γ (ordered h t s) 24) (tag : Pf Γ (tagged 1 a i) 0)
    (k : Pf Γ (raw s a x) 0) : Pf Γ (raw t a x) (2^227) := by
  refine pad (openTag (p:=raw t a x) (e:=2^226+70000) (by decide) tag (by lookupSize) ?_) (by decide)
  intro m Δ f e y n q
  have L := Label.ofPair (C.map e) (pad n (by decide)) (pad q (by decide)) (by decide)
  have o' := carry e o
  have k' := carry e k
  rw [Order.renameOrdered] at o'
  rw [rawMap] at k'
  have r := inspect (envMap E e) o' k'
  let D := response (f x) (f a) (f h) (f t)
  have b := extract (h:=f h) (t:=f t) (x:=f x) (L.map (Force.addContext Δ D))
    (get List.mem_cons_self)
  rw [rawMap]
  exact pad (b.inlineProof r) (by decide)

private theorem returnTail (E : Order.EqEnv Γ) (nu : Pf Γ (number i) 0)
    (tag : Pf Γ (tagged 1 a i) 0) (k : Pf Γ (raw t a x) 0) (h : Fin n) :
    Pf Γ (response x a h t) 113 := by
  have u : Pf Γ (tailOut x a t) 111 := by
    apply Fits.some a _ (by lookupSize)
    rw [Line.rename_and,nextMap,rawMap]
    exact (done (nextFree E nu tag)).and (done k)
  exact Fits.right _ (done u) (by lookupSize)

private theorem reuseTail (A : Base Γ) (paid : Order.closed n adjoinF ∈ Γ)
    (o : Pf Γ (ordered h t s) 24) (nu : Pf Γ (number i) 0)
    (tag : Pf Γ (tagged 1 a i) 0) (k : Pf Γ (raw t a x) 0) :
    Pf Γ (raw s a x) 90113 := by
  let P := response x a h t
  have u := assemble (x:=x) (a:=a) (A.map (Force.addContext Γ P)) (.tail _ paid)
    (extra P o) (get List.mem_cons_self)
  exact u.inlineProof (returnTail A.eq nu tag k h)

theorem freeTail (A : Base Γ) (G : Ground Γ U) (o : Pf Γ (ordered h t s) 24)
    (paid : Order.closed n adjoinF ∈ Γ) (na : Pf Γ (number i) 0)
    (tag : Pf Γ (tagged 1 a i) 0) : Rejection.Term.SameLookup Γ s t a a := by
  have C : MP.Context Γ U :=
    ⟨A.facts,A.closed _ (.tail _ List.mem_cons_self),
      pad G.site.region (by decide),fun p i => A.closed p (.tail _ i)⟩
  intro m Δ f e x
  have o' := carry e o
  rw [Order.renameOrdered] at o'
  have u := mapTag e tag
  have v := MP.numMap e na
  let P := raw (f s) (f a) x
  let Q := raw (f t) (f a) x
  apply Bi.ofProofs
  · have b := Force.comp e (Force.addContext Δ P)
    have w := value (x:=x) (C.map b) (envMap G.env b) (extra P o') (extra P u)
      (get List.mem_cons_self)
    exact w.impI.enlarge (max_le le_rfl (fit (by change depth (P.imp Q) ≤ _; unfold P Q; lookupSize)))
      (by decide)
  · have b := Force.comp e (Force.addContext Δ Q)
    have w := reuseTail (x:=x) (A.map b) (DecoderArithmetic.Values.closedMap b paid)
      (extra Q o') (extra Q v) (extra Q u) (get List.mem_cons_self)
    exact w.impI.enlarge (max_le le_rfl (fit (by change depth (Q.imp P) ≤ _; unfold P Q; lookupSize)))
      (by decide)
end Q5Bounds.Frontend.SetProof.Row.Unary.Lookup
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupFree

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicFree
section






/-! # A stack push leaves the free variables alone

The assignment changes, but every code tagged 1 follows the tail.
The defining equation of the same term table at the two stacks then
gives the value comparison, even in the default case.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Vac
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open MatrixEval.RejectPath (Pattern)
open MP.Witness.Reach (Base)
open Strong (Pf pad fit get extra carry)
open SetArithmetic (rename)
open GraphKit (depth depth_and)
open HistoryAgreement.Graph (Ground)
open MP (sat satDepth)
open Recognize (site)
open Propositional (law)
variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {U D x y t z a b c σ : Fin n}
    {ps : List (HF.Formula 5)} {f : Fin 17 → Fin n} {g : Fin n → Fin m}

open Source.Forcing.Arithmetic.Test (tagged)
open SetArithmetic (two)
open GraphKit (depth_ex)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Unary.Alignment (equalAt equalMap equalSize withTagOne)
open DecoderArithmetic (Build done)
open private Line.rename_and Line.rename_comp Line.rename_ex
  Line.rename_num Line.rename_pair from Hub.ClassCost

variable {T τ i h : Fin n}

def FreeTail : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {U h t s i a : Fin n},
    Base Γ → Ground Γ U → Pf Γ (ordered h t s) 24 →
    Order.closed n adjoinF ∈ Γ → Pf Γ (number i) 0 → Pf Γ (tagged 1 a i) 0 →
    Term.SameLookup Γ s t a a

private def atIndex (T τ σ i : Fin n) :=
  ex (andF (tagged 1 0 i.succ) (equalAt T.succ τ.succ σ.succ 0 0))

private theorem tagMap (g : Fin n → Fin m) (a i : Fin n) :
    rename g (tagged 1 a i) = tagged 1 (g a) (g i) := by
  rw [tagged,Line.rename_ex,Line.rename_and,Line.rename_num,Line.rename_pair]
  rfl

private theorem indexMap (g : Fin n → Fin m) :
    rename g (atIndex T τ σ i) = atIndex (g T) (g τ) (g σ) (g i) := by
  rw [atIndex,Line.rename_ex,Line.rename_and,tagMap,equalMap]
  rfl

private theorem size (T τ σ i : Fin n) : depth (atIndex T τ σ i) ≤ 1000 := by
  have := MP.Tag.tagSize (k:=1) (by decide) (0 : Fin (n+1)) i.succ
  rw [atIndex,depth_ex,depth_and,equalSize]
  omega

private theorem putIndex (tag : Pf Γ (tagged 1 a i) 0)
    (eq : Pf Γ (equalAt T τ σ a a) (2^231)) :
    Pf Γ (atIndex T τ σ i) (2^231+36) := by
  have b : Build Γ (atIndex T τ σ i) Strong.K (2^231+36) := by
    unfold atIndex
    apply Build.one a
    rw [Line.rename_and,tagMap,equalMap]
    exact (done tag).and (done eq)
  exact b (fit ((size ..).trans (by decide)))

private theorem eachIndex (rule : FreeTail) (A : Base Γ) (G : Ground Γ U)
    (paid : Order.closed n adjoinF ∈ Γ)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (l : Pf Γ (.mem τ U) 8192) (r : Pf Γ (.mem σ U) 8192)
    (o : Pf Γ (ordered h σ τ) 24) (ni : Pf Γ (number i) 0) :
    Pf Γ (atIndex T τ σ i) (2^231+10036) := by
  refine withTagOne (d:=2^231+36) A (pad ni (by decide)) ((size ..).trans (by decide)) ?_
  intro m Δ g e a na tag
  have u := carry e o
  rw [Order.renameOrdered] at u
  have q := carry e terms
  rw [Line.rename_comp,SetArithmetic.two_map] at q
  have same : Term.SameLookup Δ (g τ) (g σ) a a := rule (A.map e) (G.map e) u (DecoderArithmetic.Values.closedMap e paid)
    (MP.numMap e ni) tag
  have eq := Term.transferRaw (A.map e) (G.map e) q (carry e l) (carry e r)
    (pad na (by decide)) (pad na (by decide)) tag tag (by decide) (by decide) same
  rw [indexMap]
  exact putIndex tag eq

theorem explicitTail : FreeTail := by
  intro n Γ U h t s i a A G o paid ni tag
  exact Unary.Lookup.freeTail A G o paid ni tag

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Vac
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicFree

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflZero
section



/-! # From successful table rows to substitution at a live extended stack

The depth-zero term row is first applied to the original stack on both
sides. This proves uniqueness of the substituend's value, including for
a code whose length is nonstandard in the internal natural numbers.
-/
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
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open MatrixEval.RejectPath
variable {ps : List (HF.Formula 5)}

/-- A variable referring to the head gives the actual head value. -/
def Head : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {U T v t s a z : Fin n},
    Base Γ → Ground Γ U → Order.closed n adjoinF ∈ Γ →
    Pf Γ (rename (two U T) Line.termsF) 8192 → Pf Γ (.mem s U) 8192 →
    Pf Γ (.mem v U) 0 → Pf Γ (ordered v t s) 0 → Pf Γ (number a) 512 →
    Pf Γ (tagged 0 a z) 0 → Pf Γ (empty z) 0 →
    Pf Γ (tripleF T a s v) (2^231+2^230)

def rowCost := transferCost - 2^220

def CertifiedRows (ps : List (HF.Formula 5)) : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 17 → Fin n},
    Force.extend f seeded Γ → Paid Γ ps → Tester Inst.bad Γ f →
    ∀ {k : Nat} {x a b z : Fin n}, Query Γ f 0 x x x → Query Γ f k x a b →
    Pf Γ (number x) 512 → Pf Γ (number a) 512 → Pf Γ (number b) 512 →
    Pf Γ (number z) 0 → Pf Γ (empty z) 0 →
    Pf Γ (row (k == 1) (k == 1) (f (site 2)) (f (site 4)) (f (site 3)) x z a b) rowCost

theorem rootSame (A : Base Γ) (G : Ground Γ U)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (live : Pf Γ (.mem t U) 8192) (zero : Pf Γ (empty z) 0)
    (h : Pf Γ (row false false U T D x z x x) rowCost) :
    Pf Γ (same T t t x x) (rowCost+10) := by
  have q := freeSelf A G terms live
  have w : Pf Γ (hole false T t t z x) 2 :=
    (get (Γ:=.bot :: Γ) (p:=.bot) (d:=0) List.mem_cons_self).impI.enlarge
      (of_decide_eq_true rfl) le_rfl
  have r := zeroAlign zero live live q w
  exact pad (rowUse h r) (by decide)

theorem headValue (rule : Head) (A : Base Γ) (G : Ground Γ U)
    (paid : Order.closed n adjoinF ∈ Γ)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (live : Pf Γ (.mem s U) 8192)
    (head : Pf Γ (.mem v U) 0) (stack : Pf Γ (ordered v t s) 24)
    (na : Pf Γ (number a) 0) (tag : Pf Γ (tagged 0 a z) 0)
    (zero : Pf Γ (empty z) 0) (pu : Pf Γ (tripleF T a s u) 0) :
    Pf Γ (.eq u v) (2^232) := by
  let P := ordered v t s
  have e := Force.addContext Γ P
  have top := rule (t:=t) (A.map e) (G.map e) (DecoderArithmetic.Values.closedMap e paid)
    (extra P terms) (extra P live) (extra P head) (get List.mem_cons_self)
    (pad (extra P na) (by decide)) (extra P tag) (extra P zero)
  let Q := tripleF T a s v
  have j := Force.addContext Γ Q
  have k := Term.variableUnique (x:=v) (y:=u) (A.map j) (G.map j) (extra Q terms) (extra Q live)
    (pad (extra Q na) (by decide)) (extra Q tag) (by decide)
    (extra Q pu) (get List.mem_cons_self)
  have h := Recognize.close (p:=Q) (by unfold Q; rw [GuardRewrite.Lookup.tripleDepth];decide) (of_decide_eq_true rfl) k
  exact pad (ap h (top.inlineProof stack)) (by decide)

theorem rootHole (rule : Head) (A : Base Γ) (G : Ground Γ U)
    (paid : Order.closed n adjoinF ∈ Γ)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (live : Pf Γ (.mem s U) 8192)
    (head : Pf Γ (.mem v U) 0) (stack : Pf Γ (ordered v t s) 24)
    (zero : Pf Γ (empty z) 0)
    (val : Pf Γ (tripleF T x t v) 0) (unique : Pf Γ (same T t t x x) (rowCost+10)) :
    Pf Γ (hole true T s t z x) (rowCost+48) := by
  apply holeIntro (d:=rowCost+40)
  intro m Δ g e a na tag
  apply sameIntro (d:=rowCost+28)
  intro k Θ j ext l r pl pr
  have i := Force.comp e ext
  have tr := carry i terms
  rw [Line.rename_comp,SetArithmetic.two_map] at tr
  have c := carry i stack
  rw [Order.renameOrdered] at c
  have u := headValue rule (A.map i) (G.map i) (DecoderArithmetic.Values.closedMap i paid)
    tr (carry i live) (carry i head) c (MP.numMap ext na)
    (MP.Tag.mapTag ext tag) (carry i zero) pl
  have w := carry i unique
  rw [sameMap] at w
  have h := carry i val
  rw [tripleMap] at h
  have q := sameUse w h pr
  exact pad (Order.AtRank.trans (by decide) (A.map i).eq u q) (by decide)

theorem rootAlignment (rule : Head) (tail : Vac.FreeTail) (A : Base Γ) (G : Ground Γ U)
    (paid : Order.closed n adjoinF ∈ Γ)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (l : Pf Γ (.mem s U) 8192) (r : Pf Γ (.mem t U) 8192)
    (head : Pf Γ (.mem v U) 0) (stack : Pf Γ (ordered v t s) 24)
    (zero : Pf Γ (empty z) 0)
    (val : Pf Γ (tripleF T x t v) 0) (h : Pf Γ (row false false U T D x z x x) rowCost) :
    Pf Γ (aligned true U T x z s t) (rowCost+8448) := by
  have p := rootSame A G terms r zero h
  have b := rootHole rule A G paid terms l head stack zero val p
  have u : Pf Γ (free T s t) (2^231+74) := by
    refine freeBy A G terms l r ?_
    intro m Δ g e i a ni tag
    have c := carry e stack
    rw [Order.renameOrdered] at c
    intro k Θ j ext w
    exact tail (A.map e) (G.map e) c (DecoderArithmetic.Values.closedMap e paid) ni tag ext w
  exact pad (zeroAlign zero l r u b) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflZero
