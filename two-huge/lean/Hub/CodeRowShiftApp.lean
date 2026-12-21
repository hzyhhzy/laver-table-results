import Hub.CodeRowLogicVacuous
import Hub.CodeRowUnarySubstLast
import Hub.CodeRowSubstGates
import Hub.CodeRowUnarySubstReadEntry
import Hub.CodeRowUnarySubstVariable
import Hub.CodeRowBinderAlignVariables
import Hub.CodeSiteTagSchemeIntro
import Hub.CodeRowShiftRead
import Hub.CodeRowLogicReflQuant
import Hub.CodeRowShiftValue
import Hub.CodeRowUnaryLookupBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowShiftApp
section



/-! # Application preserves simultaneous forward and reverse transfer -/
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

open Strong (carry extra bind)
open HistoryAgreement.Graph (Ground)
open MP.Witness.Reach (Base)
open Rejection.Term (totality totalSize)
open GuardRewrite.Lookup (tripleDepth)

variable {j k : Nat} {u v w y : Fin n}

open Rejection.Probe.Logic.Special.Alignment (Application)
variable {w' : Fin n}

theorem applicationMove (A : Base Γ) (G : Ground Γ U)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (l : Pf Γ (.mem s U) 8192) (r : Pf Γ (.mem t U) 8192)
    (left : Application Γ a i) (right : Application Γ b w)
    (eq : Pf Γ (equalAt T s t i w) d) :
    Pf Γ (equalAt T s t a b) (max d (2^232)+36) := by
  let P := tripleF T.succ a.succ s.succ 0
  have e := bind Γ P
  have h := carry e terms
  rw [Line.rename_comp,SetArithmetic.two_map] at h
  have k := carry e eq
  rw [equalMap] at k
  have y := (left.map e).out (u:=0) (A.map e) (G.map e) h (carry e l) (get List.mem_cons_self)
  have fwd := equalUse k y
  let Q := tripleF T.succ w.succ t.succ 0
  have u := Force.addContext (P :: Γ.map (rename Fin.succ)) Q
  have p := Rejection.Term.parentTriple (x:=0) ((A.map e).map u) ((G.map e).map u)
    (extra Q h) (extra Q (carry e r)) ((right.map e).map u) (get List.mem_cons_self)
  have z₀ := ap (p.impI.enlarge
    (max_le le_rfl (fit (by simp only [depth,Q,tripleDepth];decide))) le_rfl) fwd
  apply z₀.impI.allI.enlarge _ (by omega)
  simp only [Strong.K,price,depth,P,tripleDepth]
  decide

theorem pairedApplication (A : Base Γ) (G : Ground Γ U)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (left : Application Γ a i) (right : Application Γ b w)
    (child : Pf Γ (pairedTerms head U T D N z i w) d) :
    Pf Γ (pairedTerms head U T D N z a b) (max d (2^232)+128) := by
  refine pad (pairedIntro (d:=max d (2^232)+90) ?_) (by omega)
  intro m Δ g e s t c
  obtain ⟨l,r,_⟩ := matchingParts c
  have p := carry e child
  rw [pairedTermsMap] at p
  obtain ⟨fwd,bck⟩ := pairedUse p c
  have h := carry e terms
  rw [Line.rename_comp,SetArithmetic.two_map] at h
  exact ⟨pad (applicationMove (A.map e) (G.map e) h (pad l (by decide)) (pad r (by decide))
    (left.map e) (right.map e) fwd) (by omega),
    pad (applicationMove (A.map e) (G.map e) h (pad r (by decide)) (pad l (by decide))
      (right.map e) (left.map e) bck) (by omega)⟩

theorem scannedApplication (A : Base Γ) (G : Ground Γ U)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (left : Application Γ a i) (right : Application Γ b w)
    (child : Pf Γ (scannedBoth head U T D N z i w) d) :
    Pf Γ (scannedBoth head U T D N z a b) (max d (2^232)+128) := by
  cases head
  · exact pairedApplication (head:=false) A G terms right left child
  exact pairedApplication (head:=true) A G terms left right child

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowShiftApp

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTableApp
section




/-! # Application preserves both term comparisons -/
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
open private renameId from Hub.CodeSetBlock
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

variable {μ : Mode n}
open Source.Forcing.Arithmetic.Test (tagged)

theorem Exact.asApp {Q : HF.Formula n}
    (h : Exact Γ t f (Stage.Clause.app (.var j)) a 3)
    (v : Tree Γ t.slots f t.reg (.var j) i 3)
    (body : ∀ {Θ : List (HF.Formula n)}, Force.extend id Γ Θ →
      Alignment.Application Θ a i → Pf Θ Q d) : Pf Γ Q (d+100) := by
  have parent := h.number
  have arg := (Exact.reg (t:=t) v).number
  cases h with
  | node n eq l r =>
    have nr := r.number
    cases l with
    | lit _ _ lit =>
      have tag := Rejection.Gate.taggedAt (k:=2) (by decide) (promote lit) (promote eq)
      cases r with
      | node _ eq' left right =>
        rw [left.regEq v] at eq'
        cases right with
        | lit _ _ o =>
          rw [numeralF] at o
          refine pad ((body (Force.addContext Γ _)
            ⟨_,_,extra _ parent,extra _ arg,extra _ nr,get List.mem_cons_self,
              extra _ (promote o),extra _ (promote eq')⟩).inlineProof tag) (by omega)

theorem Live.appStep (run : Live Γ t f ρ μ z)
    (l : Alignment.Application Γ a x) (r : Alignment.Application Γ b y)
    (prem : Pf Γ (μ.cell ρ false z x y) 0) :
    Pf Γ (μ.cell ρ false z a b) (2^232+5000) := by
  have terms := Refl.terms run.scope
  cases μ with
  | subst N V =>
    exact pad (Row.Unary.Subst.stepApplication (N:=N) (V:=V) run.base run.ground
      terms l r prem) (by decide)
  | one head N =>
    exact pad (Row.Unary.Alignment.scannedApplication (head:=head) run.base run.ground
      terms l r prem) (by decide)
  | inst erase insert w s c =>
    have proof := Alignment.stepApplication run.base run.ground terms l r (Alignment.entryRow prem)
    exact pad (Alignment.entryTerm proof) (by decide)

theorem Live.application (run : Live Γ t f ρ μ z)
    (l : Tree Γ t.slots f t.reg (.var 16) x 3)
    (r : Tree Γ t.slots f t.reg (.var 18) y 3) :
    Fits Γ (t.view f Stage.Clause.application) remainingPrice := by
  let target := Stage.Clause.hit 0 (Stage.Clause.app (.var 16)) (Stage.Clause.app (.var 18))
  refine (run.premise (p:=target) (d:=writePrice) false (Input.reg run.pos (by decide))
    (Input.reg l (by decide)) (Input.reg r (by decide)) ?_).pad (by decide)
  intro Θ w child
  refine (run.keep w).byCodes false (Generate.app (t:=t) (l.map w))
    (Generate.app (t:=t) (r.map w)) (by decide) (by decide)
    ⟨trivial,show 16 ≠ (11:Nat) by decide,trivial⟩ ⟨trivial,show 18 ≠ (11:Nat) by decide,trivial⟩ ?_
  intro _ _ _ i a b u v
  have p := carry i child
  rw [Mode.cellMap] at p
  refine pad (u.asApp (d:=2^232+5000+100) ((l.map w).map i) ?_) (by decide)
  intro Ξ e left
  refine (v.map e).asApp (d:=2^232+5000) (((r.map w).map i).map e) ?_
  intro Ω s right
  have p' := carry (Force.comp e s) p
  change Pf Ω (rename id _) 0 at p'
  rw [renameId] at p'
  exact (((run.keep w).map i).keep (Force.comp e s)).appStep (left.map s) right p'

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTableApp

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTableRelation
section


/-! # Reading the two term entries before writing relation or equality -/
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

variable {μ : Mode n}

theorem Live.relation (run : Live Γ t f ρ μ z)
    (l : Tree Γ t.slots f t.reg (.var 16) x 3)
    (l' : Tree Γ t.slots f t.reg (.var 17) y 3)
    (r : Tree Γ t.slots f t.reg (.var 18) v 3)
    (r' : Tree Γ t.slots f t.reg (.var 19) w 3) :
    Fits Γ (t.view f Stage.Clause.relation) remainingPrice := by
  let target := Stage.Clause.hit 1 (Stage.Clause.rel (.var 16) (.var 17))
    (Stage.Clause.rel (.var 18) (.var 19))
  refine (run.premise (p:=.imp (Stage.Clause.check 0 (.var 17) (.var 19)) target)
    (d:=writePrice+6) false (Input.reg run.pos (by decide))
    (Input.reg l (by decide)) (Input.reg r (by decide)) ?_).pad (by decide)
  intro Θ e first
  have u := run.keep e
  refine (u.premise (p:=target) (d:=writePrice) false (Input.reg u.pos (by decide))
    (Input.reg (l'.map e) (by decide)) (Input.reg (r'.map e) (by decide)) ?_).pad (by decide)
  intro Ξ j second
  have c := Force.comp e j
  refine (u.keep j).byCodes true (Generate.rel (t:=t) (l.map c) (l'.map c))
    (Generate.rel (t:=t) (r.map c) (r'.map c)) (by decide) (by decide)
    ⟨trivial,show 16 ≠ (11:Nat) by decide,show 17 ≠ (11:Nat) by decide,trivial⟩
    ⟨trivial,show 18 ≠ (11:Nat) by decide,show 19 ≠ (11:Nat) by decide,trivial⟩ ?_
  intro _ _ _ i a b left right
  have p := carry (Force.comp j i) first
  have q := carry i second
  rw [Mode.cellMap] at p q
  exact ((u.keep j).map i).atomStep (.inl rfl)
    (left.asRelation ((l.map c).map i) ((l'.map c).map i))
    (right.asRelation ((r.map c).map i) ((r'.map c).map i)) p q

theorem Live.equality (run : Live Γ t f ρ μ z)
    (l : Tree Γ t.slots f t.reg (.var 16) x 3)
    (l' : Tree Γ t.slots f t.reg (.var 17) y 3)
    (r : Tree Γ t.slots f t.reg (.var 18) v 3)
    (r' : Tree Γ t.slots f t.reg (.var 19) w 3) :
    Fits Γ (t.view f Stage.Clause.equality) remainingPrice := by
  let target := Stage.Clause.hit 1 (Stage.Clause.eq (.var 16) (.var 17))
    (Stage.Clause.eq (.var 18) (.var 19))
  refine (run.premise (p:=.imp (Stage.Clause.check 0 (.var 17) (.var 19)) target)
    (d:=writePrice+6) false (Input.reg run.pos (by decide))
    (Input.reg l (by decide)) (Input.reg r (by decide)) ?_).pad (by decide)
  intro Θ e first
  have u := run.keep e
  refine (u.premise (p:=target) (d:=writePrice) false (Input.reg u.pos (by decide))
    (Input.reg (l'.map e) (by decide)) (Input.reg (r'.map e) (by decide)) ?_).pad (by decide)
  intro Ξ j second
  have c := Force.comp e j
  refine (u.keep j).byCodes true (Generate.eq (t:=t) (l.map c) (l'.map c))
    (Generate.eq (t:=t) (r.map c) (r'.map c)) (by decide) (by decide)
    ⟨trivial,show 16 ≠ (11:Nat) by decide,show 17 ≠ (11:Nat) by decide⟩
    ⟨trivial,show 18 ≠ (11:Nat) by decide,show 19 ≠ (11:Nat) by decide⟩ ?_
  intro _ _ _ i a b left right
  have p := carry (Force.comp j i) first
  have q := carry i second
  rw [Mode.cellMap] at p q
  exact ((u.keep j).map i).atomStep (.inr rfl)
    (left.asEquality ((l.map c).map i) ((l'.map c).map i))
    (right.asEquality ((r.map c).map i) ((r'.map c).map i)) p q

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTableRelation

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTableRules
section




/-! # Fixed-label comparison rules for every active table -/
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

theorem shortRules : ShortRules :=
  ⟨Live.application, Live.relation, Live.equality, Live.negation⟩

theorem raiseTest (rule : Stage.Test Γ t f L p remainingPrice) :
    Stage.Test Γ t f L p (2^237) := by
  intro w Δ g e z a b x y k hz ha hb hx hy hk
  exact (rule e z a b x y k hz ha hb hx hy hk).pad (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTableRules

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowSubstShared
section




/-! # The shared scanner for the simultaneous substitution line

The free assignment is a vector of arbitrary internal length. Reading the
entry never requires expanding that vector into a list in the metatheory. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter.Sub
open Logic.Special.Counter (Live shortRules)

theorem shared : Need fun Γ L σ => Trail.Stage.Shared Γ check σ L (2^237) := by
  intro n Γ f formula c d v x y z R l C M w u L Z l₀ D M₀ r b sr sl sc sm σ
  have out := u.output (Z:=Z) (l₀:=l₀) (D:=D) (M₀:=M₀) (r:=r) b sc
  exact Live.shared (μ:=.subst d v) shortRules u.scope u.paid out.1 out.2 u.data trivial

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter.Sub
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowSubstShared

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstDischarge
section






/-! # Closing the five-field substitution table

The six vector and stability clauses are checked in one frame.
On the six-register scan, exactly one of the four variable clauses
is active. The remaining comparisons use the common table rules.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter.Sub
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic

open Trail (Stage)
open Trail.Stage (Test)
open Row.Unary.Subst (Countertables)
open Logic.Special.Counter (raiseTest remainingPrice)

theorem Scan.allRows : Scan.Run := by
  intro B n m Γ t f ρ N V L R z a b x y w
  exact (Stage.both w.firstRow (Stage.both w.tailRow (Stage.both w.freeRow
    (Stage.both w.appRow (Stage.both w.nilRow w.moreRow))))).pad (by decide)

theorem checkedRows (run : Need fun Γ L σ => Stage.Shared Γ check σ L (2^237)) :
    Countertables := by
  apply tables
  intro n Γ f formula c d v x y z R l C M w u L Z l₀ D M₀ r b sr sl sc sm
  let σ := table (One.slots L Z (f 12) l₀ D M₀ (f 11) (f 6) (f 5) (f 4) c d v x y v r) R l C M
  have repl : Test Γ check σ L Stage.Clause.replace remainingPrice :=
    replaceRule u L Z l₀ D M₀ r b sr sl sc sm
  have aux := scanPacket Scan.allRows u L Z l₀ D M₀ r b sr sl sc sm
  have shared : Stage.Shared Γ check σ L (2^237) := run u L Z l₀ D M₀ r b sr sl sc sm
  have out := u.output (Z:=Z) (l₀:=l₀) (D:=D) (M₀:=M₀) (r:=r) b sc
  have hd : Test Γ check σ L Stage.Clause.head remainingPrice := by
    unfold Stage.Clause.head
    exact inactive (j:=29) (by decide) u L Z l₀ D M₀ r b sr sl sc sm
  have sk : Test Γ check σ L Stage.Clause.skip remainingPrice := by
    unfold Stage.Clause.skip
    exact inactive (j:=29) (by decide) u L Z l₀ D M₀ r b sr sl sc sm
  have sh : Test Γ check σ L Stage.Clause.shift remainingPrice := by
    unfold Stage.Clause.shift
    exact inactive (j:=30) (by decide) u L Z l₀ D M₀ r b sr sl sc sm
  exact ⟨aux,(shared.unary out.1.lim (raiseTest hd) (raiseTest sk)
    (raiseTest sh) (raiseTest repl)).pad (by decide),
    u.failed L Z l₀ D M₀ r⟩

theorem actualSubstitution : Row.Unary.Subst.Countertables := checkedRows shared

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter.Sub
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstDischarge

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryVariableSteps
section


/-! # Interpreting the arity guard and the two directions of the shift -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction
open MatrixEval (P E)
open Trail (Stage Fits)
open Calc (Tree avoids)
open Logic.Special.Counter (Output Issue contextAt remainingPrice chooseLabel)
open Source.Forcing.Arithmetic.Test (numeralF tagged)
open GraphKit (depth depth_rename)
open SetArithmetic (rename)
open MP.Witness.Reach (Base)
open Strong (Pf pad extra get)
open Recognize (site)
open private Line.rename_num Line.rename_comp from Hub.ClassCost

variable {n m d e j : Nat} {Γ : List (HF.Formula n)}
  {B : SortContext sig} {t : Stage B m} {f : Fin m → Fin n}
  {Q : HF.Formula n} {z i k a b h N L R c v l M : Fin n} {α β : E}
  {u : Nat} {Δ : List (HF.Formula u)} {g : Fin n → Fin u}

open Row.Unary.Alignment (headRow generalFree weakenFree)
open Strong (ap carry)
open Trail.Stage.Clause (free bnd hit)
variable {flag : Bool} {r : Fin n} {q : P}

theorem VarFrame.guard (F : VarFrame Γ flag t f z i r)
    (p : Tree Γ t.slots f t.reg α k 2)
    (run : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ → Pf Δ (.mem k r) 0 →
      Fits Δ (t.view f q) varCost) :
    Fits Γ (t.view f (.imp (.lt α (.var 10)) q)) (varCost+100) := by
  let test := t.view f (.lt α (.var 10))
  let e := Force.addContext Γ test
  let a := HF.Formula.mem k r
  have body := run (Force.addContext Γ a) (get List.mem_cons_self)
  intro sm
  change depth (.imp test (t.view f q)) ≤ _ at sm
  have h := sm
  rw [depth] at h
  have low : Pf (test::Γ) a (2^231) :=
    Tree.readLess (t:=t) (f:=f) (F.base.map e)
      ((p.map e).raise (by decide)) (F.limit.map e)
      (get List.mem_cons_self) (by change depth test ≤ _; omega)
  have act := body.imp (by rw [depth]; unfold a; rw [depth]; omega)
  exact (ap (extra test act) low).impI.enlarge (max_le le_rfl
    (by unfold price Strong.K; omega)) (by unfold varCost; decide)

theorem VarFrame.withNext (F : VarFrame Γ flag t f z i r)
    (run : ∀ {u : Nat} {Δ : List (HF.Formula u)} {g : Fin n → Fin u},
      Force.extend g Γ Δ → ∀ k, Pf Δ (successor (g i) k) 0 →
      Tree Δ t.slots (g ∘ f) t.reg nextIndex k 2 →
      Fits Δ (t.view (g ∘ f) q) (varCost+100)) :
    Fits Γ (t.view f q) (varCost+40100) := by
  intro size
  refine atNextIndex (t:=t) (d:=varCost+100) F.base F.arg size ?_
  intro u Δ g e k succ a
  rw [Stage.view,Line.rename_comp]
  exact run e k succ a (by rw [Stage.view,depth_rename] at size ⊢;exact size)

private theorem cleanNext : avoids 11 nextIndex := ⟨show (16:Nat) ≠ 11 by decide,trivial⟩
private theorem cleanArg : avoids 11 (.var 16) := by rw [avoids];decide

theorem VarFrame.head (F : VarFrame Γ true t f z i r) :
    Fits Γ (t.view f (.imp (.lt (.lit 0) (.var 10))
      (hit 0 (free (.lit 0)) (bnd (.var 15))))) (varCost+40100) := by
  intro size
  refine pad (chooseLabel (j:=0) (d:=varCost+2) F.base (by decide) size ?_) (by decide)
  intro u Δ g e o no zero
  have image := F.map e
  have depthArg : Tree Δ t.slots (g ∘ f) t.reg (.var 15) (g z) 2 := by
    cases image.pos with | reg v n => exact .reg v n
  have tree : Tree Δ t.slots (g ∘ f) t.reg (.lit 0) o 2 :=
    .lit (AddSeed.pad no (by decide)) (by decide) (AddSeed.pad zero (by decide))
  have sem : Fits Δ (t.view (g ∘ f) (hit 0 (free (.lit 0)) (bnd (.var 15)))) varCost := by
    refine image.compare (j:=0) tree depthArg (by decide) trivial (by rw [avoids];decide) ?_
    intro w Θ h j a b ta tb U T D N c _ _ _ _
    rw [numeralF] at zero
    have empty : Pf Θ (VonNeumannArithmetic.empty (h o)) 0 :=
      (DecoderArithmetic.Values.carry j zero).enlarge (by decide) le_rfl
    exact pad (headRow empty ta tb) (by decide)
  have yes := skipPremise (.lt (.lit 0) (.var 10)) sem
  rw [Stage.view,Line.rename_comp]
  exact yes (by rw [Stage.view,depth_rename] at size ⊢;exact size)

theorem VarFrame.skip (F : VarFrame Γ true t f z i r) :
    Fits Γ (t.view f (.imp (.lt nextIndex (.var 10))
      (hit 0 (free nextIndex) (free (.var 16))))) (varCost+40100) := by
  refine F.withNext ?_
  intro u Δ g e k succ next
  have image := F.map e
  refine image.guard next ?_
  intro Θ j less
  refine (image.map j).compare (j:=1) (next.map j) ((image.arg.map j).raise (by decide))
    (by decide) cleanNext cleanArg ?_
  intro w Ξ h l a b ta tb U T D N c _ _ _ arity
  have eq : h (g r) = N := arity
  subst N
  have v := Force.comp j l
  exact pad (generalFree (MP.numMap v image.num) (carry v succ) (carry l less) ta tb)
    (by decide)

theorem VarFrame.shift (F : VarFrame Γ false t f z i r) :
    Fits Γ (t.view f (.imp (.lt (.var 16) (.var 10))
      (hit 0 (free (.var 16)) (free nextIndex)))) (varCost+40100) := by
  refine F.withNext ?_
  intro u Δ g e k succ next
  have image := F.map e
  refine image.guard (image.arg.raise (by decide)) ?_
  intro Θ j less
  refine (image.map j).compare (j:=1) ((image.arg.map j).raise (by decide)) (next.map j)
    (by decide) cleanArg cleanNext ?_
  intro w Ξ h l a b ta tb U T D N c A nc step arity
  have eq : h (g r) = c := arity
  subst c
  have v := Force.comp j l
  exact weakenFree A nc step (MP.numMap v image.num) (carry v succ) (carry l less) ta tb

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryVariableSteps

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryVariableRules
section


/-! # Initial free variables of generalization and strengthening

The first six registers of the scan are fresh. Register 10 still holds
the arity chosen before the table was constructed. The two tags choose
opposite orders for the operands of a successor comparison.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction
open MatrixEval (P E)
open Trail (Stage Fits)
open Calc (Tree)
open Logic.Special.Counter (contextAt atSix remainingPrice)
open Trail.Stage.Clause (free bnd hit)

private theorem byTag (flag : Bool) (p : P)
    (run : ∀ {n m : Nat} {Γ : List (HF.Formula n)}
      {B : SortContext sig} {t : Stage B m} {f : Fin m → Fin n} {z i r : Fin n},
      VarFrame Γ flag t f z i r → Fits Γ (t.view f p) (varCost+40100)) :
    Need fun Γ L σ => Stage.Test Γ check σ L
      (.imp (.eq (.var 7) (.lit (if flag then 29 else 30))) p) remainingPrice := by
  intro n Γ f head c d v i₀ j₀ N R l C M w u L Z l₀ D M₀ a₀ r bounds _ _ small _
    σ m Δ g e z a b x y k hz ha _ _ _ _
  let ρ := Stage.args6 (g ∘ σ) z a b x y k
  have reg : Flag.Register check.six ρ 7 (g (f 5)) :=
    sixTag (f:=f) (L:=L) (Z:=Z) (l₀:=l₀) (D:=D) (M₀:=M₀) (c:=c) (d:=d) (v:=v)
      (i₀:=i₀) (j₀:=j₀) (a₀:=a₀) (r:=r) (R:=R) (l:=l) (C:=C) (M:=M) g z a b x y k
  have image := u.map e
  by_cases same : head = flag
  · subst flag
    have out := u.output (Z:=Z) (l₀:=l₀) (D:=D) (M₀:=M₀) (a:=a₀) (r:=r) bounds small
    have surf := atSix (out.1.map e) (out.2.map e)
      (contextAt image.scope) (decoderGround.map image.scope) (.one image.data)
      z a b x y k hz
    obtain ⟨_,_,range⟩ := image.range
    have arity : Tree Δ check.six.slots ρ check.six.reg (.var 10) (g d) 3 :=
      .reg ⟨(.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there .here))))))))))))))),rfl,rfl⟩ range.nd
    have frame : VarFrame Δ head check.six ρ z a (g d) :=
      ⟨surf.pos,.reg ⟨.there (.there (.there (.there .here))),rfl,rfl⟩ ha.num.arithmetic,
       arity,ha.num,g ∘ f,g L,g R,g l,g M,g C,g w,g c,g N,
       image.scope,image.paid,(out.1.map e).six z a b x y k,surf.radius,image.data,
       image.parent,image.next.enlarge (by decide) le_rfl,image.arity⟩
    exact (skipPremise (.eq (.var 7) (.lit (if head then 29 else 30))) (run frame)).pad
      (by unfold remainingPrice varCost; decide)
  exact wrongGuard (lookupBase.map image.scope) reg (i:=if head then 29 else 30)
    (j:=if flag then 29 else 30) (by split <;> decide) (by split <;> decide)
    (by cases head <;> cases flag <;> first | contradiction | decide)
    image.label p

theorem headRule : Need fun Γ L σ =>
    Stage.Test Γ check σ L Stage.Clause.head remainingPrice :=
  byTag true (.imp (.lt (.lit 0) (.var 10))
    (hit 0 (free (.lit 0)) (bnd (.var 15)))) (fun w => w.head)

theorem skipRule : Need fun Γ L σ =>
    Stage.Test Γ check σ L Stage.Clause.skip remainingPrice :=
  byTag true (.imp (.lt nextIndex (.var 10))
    (hit 0 (free nextIndex) (free (.var 16)))) (fun w => w.skip)

theorem shiftRule : Need fun Γ L σ =>
    Stage.Test Γ check σ L Stage.Clause.shift remainingPrice :=
  byTag false (.imp (.lt (.var 16) (.var 10))
    (hit 0 (free (.var 16)) (free nextIndex))) (fun w => w.shift)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryVariableRules

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicOutput
section


/-! # Retaining the logical query registers through the table allocation

The scanner adds the radius, length, encoded product and modulus in
that order. The original search limit stays in force at each push.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open MP.Witness.Reach (Base)
open AddSeed (Pf pad)
variable {n : Nat} {Γ : List (HF.Formula n)}

theorem queryOutput {f : Fin 17 → Fin n} {L Z l₀ D M₀ h t o a b p q u w r l c M v : Fin n}
    (A : Base Γ) (bounds : Bounded Γ L (f 12) (f 11) (f 6) (f 5) (f 4))
    (nr : Pf Γ (number r) 512) (nl : Pf Γ (number l) 0)
    (nm : Pf Γ (number M) 0) (nc : Pf Γ (number c) 0)
    (succ : Pf Γ (successor v c) 0) (len : Length Γ r l)
    (small : Trail.Small Γ L c (2^230)) :
    let σ := slots (querySlots f L Z l₀ D M₀ h t o a b p q u w) r l c M
    Output Γ stage σ L r l M c v ∧ Calc.Tree Γ stage.slots σ stage.reg (.var 14) r 3 := by
  have k := Logic.limit f L Z l₀ D M₀ h
  have e := (((((((k.push t 12).push o 22).push a 13).push b 21).push p 23).push q 24).push u 25).push w 26
  have lim := (((e.push r 14).push l 2).push c 3).push M 4
  exact ⟨⟨A,lim,⟨.there (.there .here),rfl,rfl⟩,⟨.there .here,rfl,rfl⟩,⟨.here,rfl,rfl⟩,
    pad nl (by decide),pad nm (by decide),pad nc (by decide),pad bounds.nl (by decide),
    small,succ,len⟩,.reg ⟨.there (.there (.there .here)),rfl,rfl⟩ nr⟩

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicOutput

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTableInstCode
section



/-! # Producing a variable code for the two substitution-specific clauses

The table label is zero for terms. The separate tag of the variable
is one for a free index and zero for a bound index.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction
open MatrixEval (P E)
open MatrixEval.Coding (pair)
open MP.Witness.Reach (Base)
open Trail (Stage Fits)
open Calc (Tree avoids)
open Strong (Pf pad)
open Alignment (Directory)
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open private Line.rename_comp Line.rename_num from Hub.ClassCost
open DecoderArithmetic.Values (num carry)
variable {B : SortContext sig} {n m j k d e : Nat} {Γ : List (HF.Formula n)}
  {t : Stage B m} {f : Fin m → Fin n} {L R a b x y z : Fin n}
  {α β γ : E} {p q : P}
  {u : Nat} {Δ : List (HF.Formula u)} {g : Fin n → Fin u}
variable {U T D N l M c v h i r w : Fin n} {erase insert : Bool}

variable {Q : HF.Formula n}

theorem variableCode (A : Base Γ) (hk : k ≤ 1)
    (arg : Tree Γ t.slots f t.reg (.var j) i 3) (size : depth Q ≤ 2^245)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ h a, AddSeed.Pf Δ (number h) 0 →
      AddSeed.Pf Δ (numeralF h 0) 0 → AddSeed.Pf Δ (number a) 0 →
      Pf Δ (tagged k a (g i)) 0 →
      Tree Δ t.slots (g ∘ f) t.reg (pair (.lit k) (.var j)) a 3 →
      Pf Δ (rename g Q) d) : Pf Γ Q (d+60000) := by
  have ni : AddSeed.Pf Γ (number i) 512 := by cases arg with | reg _ nx => exact nx
  have index : Tree Γ t.slots f t.reg (.var j) i 2 := by
    cases arg with | reg h nx => exact .reg h nx
  let neg := Q.imp .bot
  have s := Force.addContext Γ neg
  have no : Pf (neg::Γ) .bot (d+59000) := by
    refine pad (chooseLabel (j:=0) (d:=d+57000) (Q:=.bot) (A.map s) (by decide)
      (of_decide_eq_true rfl) ?_) (by omega)
    intro u Δ g e h nh zero
    let se := Force.comp s e
    refine pad (chooseLabel (j:=k) (d:=d+47000) (Q:=.bot) (A.map se) (by omega)
      (of_decide_eq_true rfl) ?_) (by omega)
    intro m Ξ f' e' t nt label
    have prev := Force.comp se e'
    refine pad (join (d:=d+100) (A.map prev) (AddSeed.pad nt (by decide)) (num prev ni) ?_)
      (by omega)
    intro Θ j' na prod
    have z := carry j' label
    rw [Line.rename_num] at z
    let P := tagged k 0 (f' (g i)).succ
    have tag := Rejection.Gate.taggedAt (k:=k) (t:=t.succ) (by omega)
      (z.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl)
      (prod.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl)
    have c := Force.addContext Θ P
    have j₁ := Force.comp e' (Force.comp j' c)
    have l := Force.comp e j₁
    have m₁ := Force.comp s l
    have nh' := num j₁ nh
    have na' := AddSeed.extra P na
    have z' := carry j₁ zero
    rw [Line.rename_num] at z'
    have code := body m₁ (f' h).succ 0 nh' z' na' (Strong.get List.mem_cons_self)
      (Tree.node (AddSeed.pad na' (by decide)) (AddSeed.pad (AddSeed.extra P prod) (by decide))
        (.lit (AddSeed.pad (AddSeed.extra P (num j' nt)) (by decide)) (by omega)
          (AddSeed.pad (AddSeed.extra P z) (by decide))) (index.map m₁))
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
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTableInstCode

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTableInstHits
section


/-! # Writing the free-variable and replacement comparisons

Neither semantic argument uses its outer guard. The address writer
still checks the inner condition that the row lies in range.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction
open MatrixEval (P E)
open MatrixEval.Coding (pair)
open MP.Witness.Reach (Base)
open Trail (Stage Fits)
open Calc (Tree avoids)
open Strong (Pf pad)
open Alignment (Directory)
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open private Line.rename_comp Line.rename_num from Hub.ClassCost
open DecoderArithmetic.Values (num carry)
variable {B : SortContext sig} {n m j k d e : Nat} {Γ : List (HF.Formula n)}
  {t : Stage B m} {f : Fin m → Fin n} {L R a b x y z : Fin n}
  {α β γ : E} {p q : P}
  {u : Nat} {Δ : List (HF.Formula u)} {g : Fin n → Fin u}
variable {U T D N l M c v h i r w : Fin n} {erase insert : Bool}

open Alignment (row rowMap entryTerm stepFree stepInsert)

private theorem termIssue (table : Directory Γ erase insert U T D x r w l M v)
    (C : MP.Context Γ U) (src : Pf Γ (row insert false U T D x z a b) 128)
    (h : Fin n) : Issue Γ 0 z a b h l M v (2^226) := by
  intro m Δ g e idx p s t y j addr md il
  have out := Strong.carry e src
  rw [rowMap] at out
  exact pad ((table.map e).write (form:=false) addr (C.map e) md il (entryTerm out)) (by decide)

private theorem ignoreGuard {P Q : HF.Formula n}
    (p : Fits Γ Q (2^232)) : Fits Γ (.imp P Q) (2^232+2) := by
  apply Fits.imp
  intro s
  exact Strong.extra P (p s)

theorem fixedUsing (C : MP.Context Γ U)
    (table : Directory Γ erase insert U T D x r w l M v)
    (out : Output Γ t f L R l M c v) (pos : Tree Γ t.slots f t.reg (.var 15) z 3)
    (rad : Tree Γ t.slots f t.reg (.var 14) R 3)
    (arg : Tree Γ t.slots f t.reg (.var 16) i 3) (ni : Pf Γ (number i) 0) :
    Fits Γ (t.view f Stage.Clause.fixed) remainingPrice := by
  let u := Stage.Clause.free (.var 16)
  change Fits Γ (.imp (t.view f (.lt (.var 16) (.var 9))) (t.view f (Stage.Clause.hit 0 u u))) _
  refine Fits.pad (ignoreGuard ?_) (by unfold remainingPrice; decide)
  intro size
  refine pad (variableCode (k:=1) (d:=max (2^226) (2^231)+2^224+2^220)
    out.A (by decide) arg size ?_) (by decide)
  intro m Δ g e h a nh zero na tag tree
  have data := table.map e
  have h₀ := stepFree (insert:=insert) (U:=g U) (T:=g T) (D:=g D)
    (x:=g x) (z:=g z) (MP.numMap e ni) (na.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl) tag
  have issue : Issue Δ 0 (g z) a a h (g l) (g M) (g v) (2^226) :=
    termIssue data (C.map e) (pad h₀ (by decide)) h
  have safe : avoids 11 u := ⟨trivial,show 16 ≠ (11:Nat) by decide⟩
  have test := (out.map e).hit (j:=0) (by decide) (AddSeed.pad nh (by decide))
    (AddSeed.pad zero (by decide)) (pos.map e) tree tree safe safe (rad.map e) issue
  rw [Stage.view,Line.rename_comp]
  exact test (by rw [Stage.view,depth_rename] at size ⊢; exact size)

theorem insertUsing (C : MP.Context Γ U)
    (table : Directory Γ erase true U T D x r w l M v)
    (out : Output Γ t f L R l M c v) (pos : Tree Γ t.slots f t.reg (.var 15) z 3)
    (rad : Tree Γ t.slots f t.reg (.var 14) R 3)
    (arg : Tree Γ t.slots f t.reg (.var 12) x 3) :
    Fits Γ (t.view f Stage.Clause.insert) (2^232+2) := by
  let u := Stage.Clause.bnd (.var 15)
  change Fits Γ (.imp (t.view f (.neg (.eq (.var 12) (.lit 0))))
    (t.view f (Stage.Clause.hit 0 u (.var 12)))) _
  apply ignoreGuard
  intro size
  refine pad (variableCode (k:=0) (d:=max (2^226) (2^231)+2^224+2^220)
    out.A (by decide) pos size ?_) (by decide)
  intro m Δ g e h a nh zero na tag tree
  have data := table.map e
  have h₀ := stepInsert (U:=g U) (T:=g T) (D:=g D) (x:=g x) (na.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl) tag
  have issue : Issue Δ 0 (g z) a (g x) h (g l) (g M) (g v) (2^226) :=
    termIssue data (C.map e) (pad h₀ (by decide)) h
  have safe : avoids 11 u := ⟨trivial,show 15 ≠ (11:Nat) by decide⟩
  have test := (out.map e).hit (j:=0) (by decide) (AddSeed.pad nh (by decide))
    (AddSeed.pad zero (by decide)) (pos.map e) tree (arg.map e)
    safe (show 12 ≠ (11:Nat) by decide) (rad.map e) issue
  rw [Stage.view,Line.rename_comp]
  exact test (by rw [Stage.view,depth_rename] at size ⊢; exact size)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTableInstHits

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTableInstSix
section


/-! # The two special term clauses under all six numerical binders

Register 12 retains the replacement term. If its value is zero the
replacement condition is false already, including in a vacuity table.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction
open MatrixEval (P E)
open MatrixEval.Coding (pair)
open MP.Witness.Reach (Base)
open Trail (Stage Fits)
open Calc (Tree avoids)
open Strong (Pf pad)
open Alignment (Directory)
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open private Line.rename_comp Line.rename_num from Hub.ClassCost
open DecoderArithmetic.Values (num carry)
variable {B : SortContext sig} {n m j k d e : Nat} {Γ : List (HF.Formula n)}
  {t : Stage B m} {f : Fin m → Fin n} {L R a b x y z : Fin n}
  {α β γ : E} {p q : P}
  {u : Nat} {Δ : List (HF.Formula u)} {g : Fin n → Fin u}
variable {U T D N l M c v h i r w : Fin n} {erase insert : Bool}

open Row.Rejection.Flag (Register)
open HistoryAgreement.Graph (Ground)
open Recognize (site)

theorem fixedTest (C : MP.Context Γ U) (G : Ground Γ U)
    (table : Directory Γ erase insert U T D x r w l M v)
    (out : Output Γ t f L R l M c v) (radius : Tree Γ t.slots f t.reg (.var 14) R 3) :
    Stage.Test Γ t f L Stage.Clause.fixed remainingPrice := by
  intro m Δ g e z a b y t' k hz ha _ _ _ _
  have surf := atSix (out.map e) (radius.map e) (C.map e) (G.map e)
    (.inst (table.map e)) z a b y t' k hz
  refine fixedUsing (C.map e) (table.map e) ((out.map e).six z a b y t' k)
    surf.pos surf.radius (i:=a) ?_ ha.num
  exact .reg ⟨.there (.there (.there (.there .here))),rfl,rfl⟩ ha.num.arithmetic

private theorem variableAt (arg : Register t f 12 x) (z a b y v k : Fin n) :
    Register t.six (Stage.args6 f z a b y v k) 12 x := by
  have a₀ := arg.push z (u:=15) (by decide)
  have a₁ := a₀.push a (u:=16) (by decide)
  have a₂ := a₁.push b (u:=17) (by decide)
  have a₃ := a₂.push y (u:=18) (by decide)
  have a₄ := a₃.push v (u:=19) (by decide)
  exact a₄.push k (u:=20) (by decide)

theorem insertTest (C : MP.Context Γ U) (G : Ground Γ U)
    (table : Directory Γ erase true U T D x r w l M v)
    (out : Output Γ t f L R l M c v) (radius : Tree Γ t.slots f t.reg (.var 14) R 3)
    (nx : Pf Γ (number x) 512) (arg : Register t f 12 x) :
    Stage.Test Γ t f L Stage.Clause.insert remainingPrice := by
  intro m Δ g e z a b y t' k hz _ _ _ _ _ size
  have surf := atSix (out.map e) (radius.map e) (C.map e) (G.map e)
    (.inst (table.map e)) z a b y t' k hz
  let P := number (g x)
  have ext := Force.addContext Δ P
  have j := Force.comp e ext
  have reg := variableAt (arg.map g) z a b y t' k
  have tree : Tree (P::Δ) t.six.slots (Stage.args6 (g ∘ f) z a b y t' k) t.six.reg
      (.var 12) (g x) 3 := .reg reg (AddSeed.get List.mem_cons_self)
  have tc := insertUsing (C.map j) (table.map j) (((out.map e).six z a b y t' k).map ext)
    (surf.pos.map ext) (surf.radius.map ext) tree
  exact pad ((tc size).inlineProof (MP.numMap e nx)) (by unfold remainingPrice; decide)

private theorem zeroClash (A : Base Γ) (reg : Register t f 12 x)
    (nx : AddSeed.Pf Γ (number x) 512) (zero : AddSeed.Pf Γ (numeralF x 0) 24) :
    Fits Γ (t.view f Stage.Clause.insert) remainingPrice := by
  let X := t.view f (.eq (.var 12) (.lit 0))
  let Y := t.view f (Stage.Clause.hit 0 (Stage.Clause.bnd (.var 15)) (.var 12))
  change Fits Γ (.imp (.imp X .bot) Y) _
  intro size
  rw [depth,depth] at size
  have u : Pf Γ X (2^230) := Tree.checkVar (t:=t) (j:=12) (k:=0)
    A reg nx (.lit nx (by decide) zero) (by decide) (by change depth X ≤ _; omega)
  let N := X.imp .bot
  have bad := Strong.ap (Strong.get (Γ:=N::Γ) (p:=N) (d:=0) List.mem_cons_self) (Strong.extra N u)
  apply (Strong.extra (Y.imp .bot) bad).impI.classical.impI.enlarge _ (by unfold remainingPrice; decide)
  simp only [price,Strong.K,N,depth]
  omega

theorem skipTest (A : Base Γ) (reg : Register t f 12 x)
    (nx : AddSeed.Pf Γ (number x) 0) (zero : AddSeed.Pf Γ (numeralF x 0) 0) :
    Stage.Test Γ t f L Stage.Clause.insert remainingPrice := by
  intro m Δ g e z a b y t' k _ _ _ _ _ _
  have lit := carry e zero
  rw [Line.rename_num] at lit
  exact zeroClash (A.map e) (variableAt (reg.map g) z a b y t' k)
    (AddSeed.pad (num e nx) (by decide)) (AddSeed.pad lit (by decide))

theorem replacement {f : Fin 17 → Fin n} {Z l₀ D₀ M₀ h o p q u s : Fin n} :
    Register stage (slots (querySlots f L Z l₀ D₀ M₀ h x o a b p q u s) R l c M) 12 x :=
  ⟨.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there .here)))))))))),rfl,rfl⟩

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTableInstSix

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTableInstRules
section


/-! # Closing the replacement and free-variable clauses of both logical scans -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Trail (Stage)
open Source.Forcing.Arithmetic.Test (numeralF)
open Special.Alignment (Directory)

namespace Special.Counter

def Fixed : Prop :=
  Need fun Γ L σ => Stage.Test Γ stage σ L Stage.Clause.fixed remainingPrice

def Insert : Prop :=
  Need fun Γ L σ => Stage.Test Γ stage σ L Stage.Clause.insert remainingPrice

theorem fixedRule : Fixed := by
  intro n Γ f k x z a b r l c M v data L Z l₀ D M₀ h o p q u w bounds _ _ _ _ _ _ sc _ σ m Δ g ext
  obtain ⟨i,j,sp⟩ := data.span
  have out := queryOutput (f:=f) (Z:=Z) (l₀:=l₀) (D:=D) (M₀:=M₀) (h:=h)
    (t:=if k = 0 then o else x) (o:=o) (a:=a) (b:=b) (p:=p) (q:=q) (u:=u) (w:=w)
    (lookupBase.map data.scope) bounds sp.nr data.size data.factor data.value data.succ
    data.length sc
  exact fixedTest (contextAt data.scope) (decoderGround.map data.scope)
    (Directory.plain data.table a b) out.1 out.2 ext

theorem insertRule : Insert := by
  intro n Γ f k x z a b r l c M v data L Z l₀ D M₀ h o p q u w bounds _ no lit _ _ _ sc _ σ m Δ g ext
  have hk := data.kind
  have split : k = 0 ∨ k = 1 := by omega
  rcases split with rfl|rfl
  · exact skipTest (L:=L) (lookupBase.map data.scope)
      (replacement (f:=f) (L:=L) (Z:=Z) (l₀:=l₀) (D₀:=D) (M₀:=M₀) (h:=h)
        (x:=o) (o:=o) (a:=a) (b:=b) (p:=p) (q:=q) (u:=u) (s:=w)
        (R:=r) (l:=l) (c:=c) (M:=M)) no lit ext
  obtain ⟨i,j,sp⟩ := data.span
  have out := queryOutput (f:=f) (Z:=Z) (l₀:=l₀) (D:=D) (M₀:=M₀) (h:=h)
    (t:=x) (o:=o) (a:=a) (b:=b) (p:=p) (q:=q) (u:=u) (w:=w)
    (lookupBase.map data.scope) bounds sp.nr data.size data.factor data.value data.succ
    data.length sc
  exact insertTest (contextAt data.scope) (decoderGround.map data.scope)
    (Directory.plain data.table a b) out.1 out.2 data.term
    (replacement (f:=f) (L:=L) (Z:=Z) (l₀:=l₀) (D₀:=D) (M₀:=M₀) (h:=h)
      (x:=x) (o:=o) (a:=a) (b:=b) (p:=p) (q:=q) (u:=u) (s:=w)
      (R:=r) (l:=l) (c:=c) (M:=M)) ext

end Special.Counter

namespace Vac
open Special.Counter (queryOutput remainingPrice fixedTest contextAt skipTest replacement)

def Fixed : Prop :=
  Need fun Γ L σ => Stage.Test Γ Special.Counter.stage σ L Stage.Clause.fixed remainingPrice

def Insert : Prop :=
  Need fun Γ L σ => Stage.Test Γ Special.Counter.stage σ L Stage.Clause.insert remainingPrice

theorem fixedRule : Fixed := by
  intro n Γ f e i x c r l M v b data len A L Z l₀ D M₀ h o a b₀ z w bounds _ _ _ _ _ _ sc _ m Δ g ext
  have out := queryOutput (f:=f) (Z:=Z) (l₀:=l₀) (D:=D) (M₀:=M₀) (h:=h) (t:=e) (o:=o)
    (a:=f 10) (b:=f 10) (p:=a) (q:=b₀) (u:=z) (w:=w)
    A bounds data.span.nr data.nl data.nm data.nb data.step len sc
  exact fixedTest (contextAt data.active) (decoderGround.map data.active)
    (Directory.filtered data.table data.path) out.1 out.2 ext

theorem insertRule : Insert := by
  intro n Γ f e i x c r l M v b data len A L Z l₀ D M₀ h o a b₀ z w _ _ _ _ _ _ _ _ _ m Δ g ext
  have zero : AddSeed.Pf Γ (numeralF e 0) 0 := by rw [numeralF]; exact data.zero
  exact skipTest (L:=L) A
    (replacement (f:=f) (L:=L) (Z:=Z) (l₀:=l₀) (D₀:=D) (M₀:=M₀) (h:=h)
      (x:=e) (o:=o) (a:=f 10) (b:=f 10) (p:=a) (q:=b₀) (u:=z) (s:=w)
      (R:=r) (l:=l) (c:=b) (M:=M)) data.nz zero ext

end Vac
end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTableInstRules

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTableClients
section









/-! # Completing the three comparison scans with their variable rules -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
open Q5Bounds.Q5.Lower
open LaverWA0
open Logic.Special.Counter (queryOutput shortRules Live Mode raiseTest)
open Logic.Special.Alignment (Directory)

namespace Logic.Special.Counter

theorem checkedRows : Checks := by
  apply ofClosure
  intro n Γ f k x z a b r l c M v data L Z l₀ D M₀ h o p q u w bounds hd no lit room sr sl sc sm
  obtain ⟨i,j,sp⟩ := data.span
  have out := queryOutput (f:=f) (Z:=Z) (l₀:=l₀) (D:=D) (M₀:=M₀) (h:=h)
    (t:=if k = 0 then o else x) (o:=o) (a:=a) (b:=b) (p:=p) (q:=q) (u:=u) (w:=w)
    (lookupBase.map data.scope) bounds sp.nr data.size data.factor data.value data.succ
    data.length sc
  have s := Live.shared (μ:=.inst false (k == 1) x a b) shortRules data.scope data.paid
    out.1 out.2 (Directory.plain data.table a b) data.stationary
  exact (s.inst out.1.lim
    (insertRule data L Z l₀ D M₀ h o p q u w bounds hd no lit room sr sl sc sm)
    (fixedRule data L Z l₀ D M₀ h o p q u w bounds hd no lit room sr sl sc sm)).pad (by simp only [Mode.cap]; decide)

end Logic.Special.Counter

namespace Logic.Vac

theorem checkedRows : Scan := by
  apply ofClosure
  intro n Γ f e i x c r l M v b data len A L Z l₀ D M₀ h o a b₀ z w bounds hd no lit room sr sl sc sm
  have out := queryOutput (f:=f) (Z:=Z) (l₀:=l₀) (D:=D) (M₀:=M₀) (h:=h) (t:=e) (o:=o)
    (a:=f 10) (b:=f 10) (p:=a) (q:=b₀) (u:=z) (w:=w)
    A bounds data.span.nr data.nl data.nm data.nb data.step len sc
  have s := Live.shared (μ:=.inst true false e (f 10) c) shortRules data.active data.fees
    out.1 out.2 (Directory.filtered data.table data.path) (by intro eq; cases eq)
  exact (s.inst out.1.lim
    (insertRule data len A L Z l₀ D M₀ h o a b₀ z w bounds hd no lit room sr sl sc sm)
    (fixedRule data len A L Z l₀ D M₀ h o a b₀ z w bounds hd no lit room sr sl sc sm)).pad (by simp only [Mode.cap]; decide)

end Logic.Vac

namespace One.Counter

theorem checkedRows : Row.Unary.Alignment.Countertables := by
  refine fromClosures auxiliary ?_
  intro n Γ f head c d v x y N R l C M w data L Z l₀ D M₀ a r bounds sr sl sc sm
  have out := data.output (Z:=Z) (l₀:=l₀) (D:=D) (M₀:=M₀) (a:=a) (r:=r) bounds sc
  have s := Live.shared (μ:=.one head N) shortRules data.scope data.paid
    out.1 out.2 data.data trivial
  exact (s.unary out.1.lim
    (raiseTest (headRule data L Z l₀ D M₀ a r bounds sr sl sc sm))
    (raiseTest (skipRule data L Z l₀ D M₀ a r bounds sr sl sc sm))
    (raiseTest (shiftRule data L Z l₀ D M₀ a r bounds sr sl sc sm))
    (raiseTest (noReplace data L Z l₀ D M₀ a r bounds sr sl sc sm))).pad (by simp only [Mode.cap]; decide)

end One.Counter
end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTableClients

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySelectWeaken
section



/-! # The weakening branch of the unary scanner

The arity of the conclusion is supplied to both arity registers, so
their equality is reflexive. The premise code contains the arity of
the old formula, which the separate shape test examines.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (numeralF)
open MP.Witness.Reach (Base)
open Trail (Fits Stage)
open Calc (Tree)
open AddSeed (Pf pad)

variable {n : Nat} {Γ : List (HF.Formula n)}
  {L Z X l D M i h k u c d v x y a r q : Fin n}

open MatrixEval (P E)
open MatrixEval.RejectPath.Unary (selectTest)
open MatrixEval.Coding (pair)

private def test30 : P :=
  .both (.eq (.var 7) (.lit 30)) <| .both (.eq (.var 6) (pair (E.var 9) (.var 13))) <|
  .both (.eq (.var 8) (pair (pair (E.var 22) (.var 21)) (.var 23))) <|
  .both (.eq (.var 10) (.var 9)) (.eq (.var 12) (.lit 0))

private theorem header30 (A : Base Γ) (nh : Pf Γ (number h) 0)
    (header : Parts Γ c x h) :
    Fits Γ (stage.view (slots L Z X l D M i h k u c c v x y a r)
      (.eq (.var 6) (pair (E.var 9) (.var 13)))) (2^230) := by
  let f := slots L Z X l D M i h k u c c v x y a r
  have t : Tree Γ stage.slots f stage.reg (.bin .pair (.var 9) (.var 13)) h 1 :=
    .node (pad nh (by decide)) header.eq
      (.reg ⟨.there (.there (.there (.there (.there (.there .here))))),rfl,rfl⟩
        (pad header.left (by decide)))
      (.reg ⟨.there (.there (.there .here)),rfl,rfl⟩ (pad header.right (by decide)))
  exact Tree.checkVar (t:=stage) (j:=6) A
    ⟨.there (.there (.there (.there (.there (.there (.there (.there (.there .here)))))))),rfl,rfl⟩
    (pad nh (by decide)) t (by decide)

private theorem body30 (A : Base Γ) (nu : Pf Γ (number u) 0)
    (child : Parts Γ a y q) (payload : Parts Γ q r u) :
    Fits Γ (stage.view (slots L Z X l D M i h k u c c v x y a r)
      (.eq (.var 8) (pair (pair (E.var 22) (.var 21)) (.var 23)))) (2^230) := by
  let f := slots L Z X l D M i h k u c c v x y a r
  have t : Tree Γ stage.slots f stage.reg
      (.bin .pair (.bin .pair (.var 22) (.var 21)) (.var 23)) u 2 :=
    .node (pad nu (by decide)) payload.eq
      (.node (pad payload.left (by decide)) child.eq
        (.reg ⟨.there .here,rfl,rfl⟩ (pad child.left (by decide)))
        (.reg ⟨.there (.there .here),rfl,rfl⟩ (pad child.right (by decide))))
      (.reg ⟨.here,rfl,rfl⟩ (pad payload.right (by decide)))
  exact Tree.checkVar (t:=stage) (j:=8) A
    ⟨.there (.there (.there (.there (.there (.there (.there .here)))))),rfl,rfl⟩
    (pad nu (by decide)) t (by decide)

private theorem same30 (A : Base Γ) (nc : Pf Γ (number c) 48) :
    Fits Γ (stage.view (slots L Z X l D M i h k u c c v x y a r)
      (.eq (.var 10) (.var 9))) (2^230) := by
  let f := slots L Z X l D M i h k u c c v x y a r
  have t : Tree Γ stage.slots f stage.reg (.var 9) c 0 :=
    .reg ⟨.there (.there (.there (.there (.there (.there .here))))),rfl,rfl⟩ (pad nc (by decide))
  exact Tree.checkVar (t:=stage) (j:=10) A
    ⟨.there (.there (.there (.there (.there .here)))),rfl,rfl⟩
    (pad nc (by decide)) t (by decide)

private theorem choose30 {f : Fin 17 → Fin n}
    (u : Fits Γ (stage.view f test30) (2^236)) :
    Fits Γ (stage.view f selectTest) (2^237) := by
  unfold selectTest
  refine Fits.pad (Stage.right _ (Stage.left _ u)) (by decide)

theorem select30 (A : Base Γ) (nh : Pf Γ (number h) 0) (nk : Pf Γ (number k) 0)
    (nu : Pf Γ (number u) 0) (tag : Strong.Pf Γ (numeralF k 30) 0)
    (nv : Pf Γ (number v) 0) (zero : Strong.Pf Γ (numeralF v 0) 0)
    (header : Parts Γ c x h) (child : Parts Γ a y q) (payload : Parts Γ q r u) :
    Fits Γ (stage.view (slots L Z X l D M i h k u c c v x y a r) selectTest) (2^237) := by
  apply choose30
  let f := slots L Z X l D M i h k u c c v x y a r
  have t : Fits Γ (stage.view f (.eq (.var 7) (.lit 30))) (2^230) :=
    tagLiteral A 30 (by decide) nk tag
  have z : Fits Γ (stage.view f (.eq (.var 12) (.lit 0))) (2^230) :=
    zeroLiteral A nv zero
  have b := Stage.both t (Stage.both (header30 A nh header) (Stage.both
    (body30 A nu child payload) (Stage.both (same30 A header.left) z)))
  exact b.pad (by decide)
end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySelectWeaken

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLimits30
section




/-! # A wrong weakening arity gives an actual failed shape test -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (numeralF)
open MP.Witness.Reach (Base)
open Trail (Fits Stage)
open Calc (Tree)
open AddSeed (Pf pad)

variable {n : Nat} {Γ : List (HF.Formula n)}
  {L Z X l D M i h k u c d v x y a r q : Fin n}

open MatrixEval.RejectPath.Unary (shapeTest)
open GraphKit (depth depth_and)
open Strong (get ap extra)
variable {b e : Fin n}

theorem limits30 (A : Base Γ) (B : Bounded Γ L X i h k u) (data : LineData Γ X b e i h k u)
    (nv : Pf Γ (number v) 0) (low : Pf Γ (.mem v L) 66000)
    (header : Parts Γ c x h) (child : Parts Γ a y q) (payload : Parts Γ q r u) :
    Limits Γ L c c v x y a r := by
  have hd := header.below A B.nl (pad data.head (by decide)) B.head
  have pl := payload.below A B.nl (pad data.payload (by decide)) B.payload
  have cd := child.below A B.nl payload.left pl.1
  have s := smallOf A B.nl header.left hd.1 (by decide)
  exact ⟨s,s,smallOf A B.nl (pad nv (by decide)) low (by decide),
    smallOf A B.nl header.right hd.2 (by decide),smallOf A B.nl child.right cd.2 (by decide),
    smallOf A B.nl child.left cd.1 (by decide),smallOf A B.nl payload.right pl.2 (by decide)⟩

private theorem lastWrong {α β γ : HF.Formula n}
    (tag : Fits Γ α (2^230)) (no : Fits Γ (β.imp .bot) (2^236)) :
    Fits Γ ((andF γ (α.imp β)).imp .bot) (2^238) := by
  intro sz
  let C := andF γ (α.imp β)
  have size : price C ≤ Strong.K ∧ price (C.imp .bot) ≤ Strong.K ∧
      depth α ≤ 2^245 ∧ depth (β.imp .bot) ≤ 2^245 := by
    simp only [price,Strong.K,C,depth,depth_and] at sz ⊢
    omega
  obtain ⟨sc,sr,sa,sb⟩ := size
  have z : Strong.Pf (C :: Γ) C 0 := get List.mem_cons_self
  have h := ap (z.right sc) (extra C (tag sa))
  exact (ap (extra C (no sb)) h).impI.enlarge (max_le le_rfl sr) (by decide)

theorem wrong30 (A : Base Γ) (nk : Pf Γ (number k) 0)
    (tag : Strong.Pf Γ (numeralF k 30) 0)
    (no : Strong.Pf Γ ((successor c a).imp .bot) 0) :
    Fits Γ ((stage.view (slots L Z X l D M i h k u c c v x y a r) shapeTest).imp .bot)
      (2^238) := by
  let f := slots L Z X l D M i h k u c c v x y a r
  have src : Flag.Register stage f 9 c := ⟨.there (.there (.there (.there (.there (.there .here))))),rfl,rfl⟩
  have dst : Flag.Register stage f 22 a := ⟨.there .here,rfl,rfl⟩
  have kt : Fits Γ (stage.view f (.eq (.var 7) (.lit 30))) (2^230) :=
    tagLiteral A 30 (by decide) nk tag
  exact lastWrong (γ:=stage.view f (.imp (.eq (.var 7) (.lit 29))
    (.both (.eq (.var 10) (.bin .add (.var 9) (.lit 1)))
      (.eq (.var 22) (.lit 9))))) kt (wrongStep A src dst no)

theorem reject30 (A : Base Γ) (B : Bounded Γ L X i h k u) (data : LineData Γ X b e i h k u)
    (nv : Pf Γ (number v) 0) (low : Pf Γ (.mem v L) 0)
    (zero : Strong.Pf Γ (numeralF v 0) 0) (tag : Strong.Pf Γ (numeralF k 30) 0)
    (header : Parts Γ c x h) (child : Parts Γ a y q) (payload : Parts Γ q r u)
    (no : Strong.Pf Γ ((successor c a).imp .bot) 0) :
    Strong.Pf Γ (bad MatrixEval.RejectPath.Unary.bad L Z X l D M i h k u) (2^238+4096) :=
  shapeSmall (limits30 A B data nv (pad low (by decide)) header child payload)
    (select30 A data.head data.label data.payload tag nv zero header child payload)
    (wrong30 A data.label tag no)
end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLimits30

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryArity
section




/-! # The weakening scanner enforces the old free arity -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Weaken
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open Source.Forcing.Arithmetic.Test (numeralF)
open GraphKit (depth depth_and)
open Strong (Pf pad get carry fit ap extra)
open MP.Witness.Reach (Base)
open MP.Witness (into fork)
open Rejection.Probe (Parts Tester)
open Row.Rejection (lookupBase rootNum)
open MatrixEval.RejectPath.Unary (bad)
open Alignment (takeBoth)
open private Line.rename_num from Hub.ClassCost

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin 17 → Fin n} {g : Fin 21 → Fin n} {c a q r y : Fin n}
  {Q : HF.Formula n}

private theorem reject (A : Base Γ) (test : Tester bad Γ f)
    (tag : Pf Γ (numeralF (f 5) 30) 0)
    (header : Parts Γ c (f 10) (f 6)) (child : Parts Γ a y q) (payload : Parts Γ q r (f 4))
    (no : Pf Γ ((successor c a).imp .bot) 0) : Pf Γ .bot (2^238+20000) := by
  have o := (DecoderArithmetic.Values.zero A.facts.data).enlarge
    (show AddSeed.K ≤ Strong.K by decide) le_rfl
  refine pad (takeBoth (Q:=.bot) (d:=2^238+4096+4096) o (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) ?_) (by decide)
  intro Δ e nv zero
  refine test.run (z:=0) (d:=2^238+4096) e nv.arithmetic ?_
  intro m Θ g i L Z l D M B data lim
  have h := Force.comp e i
  have z : Pf Θ (numeralF (g 0) 0) 0 := by rw [numeralF]; exact carry i zero
  have t := MP.Tag.mapLit h tag
  exact Rejection.Probe.One.reject30 (A.map h) B data (MP.numMap i nv).arithmetic lim
    z t (header.map h) (child.map h) (payload.map h) (carry h no)

theorem arity (e : Force.extend f Row.Rejection.seeded Γ) (test : Tester bad Γ f)
    (tag : Pf Γ (numeralF (f 5) 30) (2^224))
    (header : Parts Γ c (f 10) (f 6)) (child : Parts Γ a y q) (payload : Parts Γ q r (f 4)) :
    Pf Γ (successor c a) (2^238+2^226) := by
  let T := numeralF (f 5) 30
  let S := successor c a
  let N := S.imp .bot
  have h := Force.comp (Force.addContext Γ T) (Force.addContext (T::Γ) N)
  have w := reject (lookupBase.map (Force.comp e h)) (test.map h)
    (get (.tail _ List.mem_cons_self)) (header.map h) (child.map h) (payload.map h)
    (get List.mem_cons_self)
  have p : Pf (T :: Γ) S (2^238+20010) :=
    w.impI.classical.enlarge (of_decide_eq_true rfl) (by decide)
  exact pad (p.inlineProof tag) (by decide)

theorem lineParts : Parts hypotheses 1 0 3 ∧ Parts hypotheses 3 2 (loc 4) ∧
    Pf hypotheses (numeralF (loc 5) 30) (2^224) := by
  have first := into (initial 1) 4
  have second := into (fork (initial 1) 4) 1
  have e := Force.addContext (opened (initial 1) 4) (atAll loc 0)
  exact ⟨(Parts.atFork (fork (initial 1) 4) 1).map e,
    (Parts.atFork (initial 1) 4).map (Force.comp second e),
    MP.Tag.mapLit (Force.comp first (Force.comp second e)) Rejection.tagAt30⟩

end Q5Bounds.Frontend.SetProof.Row.Unary.Weaken
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryArity

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryWeakenOpen
section


/-! # Opening the arity and its successor in the same weakening row -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Weaken
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open Source.Forcing.Arithmetic.Test (numeralF)
open GraphKit (depth depth_and)
open Strong (Pf pad get carry fit ap extra)
open MP.Witness.Reach (Base)
open MP.Witness (into fork)
open Rejection.Probe (Parts Tester)
open Row.Rejection (lookupBase rootNum)
open MatrixEval.RejectPath.Unary (bad)
open Alignment (takeBoth)
open private Line.rename_num from Hub.ClassCost

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin 17 → Fin n} {g : Fin 21 → Fin n} {c a q r y : Fin n}
  {Q : HF.Formula n}

open MP.Witness.Mismatch (indexMap)

open Source.Forcing.Arithmetic.Test (pairF)

theorem withArity (e : Force.extend g hypotheses Γ)
    (test : Tester bad Γ (g ∘ loc)) (sm : depth Q ≤ 2000)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {k : Fin n → Fin m},
      Force.extend k Γ Δ → ∀ c,
      Parts Δ c (k (g (loc 10))) (k (g (loc 6))) →
      Pf Δ (successor c (k (g 1))) 0 → Pf Δ (rename k Q) d) :
    Pf Γ Q (max d (2^238+2^227)+2^230) := by
  have ext := Force.comp toRow e
  have hdr := carry ext Rejection.decoderHeader
  rw [indexMap] at hdr
  have num := MP.numMap ext rootNum
  obtain ⟨ch,pl,tag⟩ := lineParts
  refine pad (takeBoth (Q:=Q) (d:=max d (2^238+2^227)+8192) hdr
    ((MP.Witness.Mismatch.short ..).trans (by decide)) sm ?_) (by omega)
  intro Δ i nc pair
  let N := number (g (loc 10)).succ
  have j := Force.comp i (Force.addContext Δ N)
  have a : Parts (N :: Δ) 0 (g (loc 10)).succ (g (loc 6)).succ :=
    ⟨(extra N nc).arithmetic, AddSeed.get List.mem_cons_self, (extra N pair).arithmetic⟩
  have b := Force.comp e j
  have h := arity (Force.comp ext j) (test.map j) (MP.Tag.mapLit (f:=Fin.succ ∘ g) b tag)
    a (ch.map b) (pl.map b)
  let S := successor 0 (g 1).succ
  have v := Force.addContext (N::Δ) S
  have w := body (Force.comp j v) 0 (a.map v) (get List.mem_cons_self)
  have arm : Pf (N :: Δ) (S.imp (rename Fin.succ Q)) (d+2) := by
    refine w.impI.enlarge (max_le le_rfl (fit ?_)) le_rfl
    rw [depth,GraphKit.depth_rename]
    have ss : depth S = 7 := rfl
    omega
  exact pad ((ap arm h).inlineProof (MP.numMap i num)) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Unary.Weaken
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryWeakenOpen

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryWeakenData
section



/-! # All fields of the weakening test, at a single line -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Weaken
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open Source.Forcing.Arithmetic.Test (numeralF)
open GraphKit (depth depth_and)
open Strong (Pf pad get carry fit ap extra)
open MP.Witness.Reach (Base)
open MP.Witness (into fork)
open Rejection.Probe (Parts Tester)
open Row.Rejection (lookupBase rootNum)
open MatrixEval.RejectPath.Unary (bad)
open Alignment (takeBoth)
open private Line.rename_num from Hub.ClassCost

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin 17 → Fin n} {g : Fin 21 → Fin n} {c a q r y : Fin n}
  {Q : HF.Formula n}

open Rejection.Probe.One (sendSmall select30 limits30)
open Rejection.Probe.One.Counter (Missing zeroLess)

variable {z s : Fin n} {k : Fin n → Fin m}

structure Data (Γ : List (HF.Formula n)) (g : Fin 21 → Fin n) (c z : Fin n) : Prop where
  ctx : Force.extend g hypotheses Γ
  check : Tester bad Γ (g ∘ loc)
  tag : Pf Γ (numeralF (g (loc 5)) 30) 0
  header : Parts Γ c (g (loc 10)) (g (loc 6))
  step : Pf Γ (successor c (g 1)) 0
  nz : Pf Γ (number z) 0
  zero : Pf Γ (empty z) 0

theorem Data.map (t : Data Γ g c z) (e : Force.extend k Γ Δ) :
    Data Δ (k ∘ g) (k c) (k z) :=
  ⟨Force.comp t.ctx e,t.check.map e,MP.Tag.mapLit (f:=k) e t.tag,t.header.map e,
    carry e t.step,MP.numMap e t.nz,carry e t.zero⟩

theorem Data.seed (t : Data Γ g c z) : Force.extend (g ∘ loc) Rejection.seeded Γ :=
  Force.comp toRow t.ctx

theorem Data.parts (t : Data Γ g c z) :
    Parts Γ (g 1) (g 0) (g 3) ∧ Parts Γ (g 3) (g 2) (g (loc 4)) :=
  ⟨lineParts.1.map t.ctx,lineParts.2.1.map t.ctx⟩

abbrev missing30 (Γ : List (HF.Formula n)) (g : Fin 21 → Fin n) (c z s : Fin n) :=
  Missing Γ (g ∘ loc) c c z (g (loc 10)) (g 0) (g 1) (g 2) s

theorem refute30 (t : Data Γ g c z) (ns : AddSeed.Pf Γ (number s) 0)
    (miss : missing30 Γ g c z s) : Pf Γ .bot (2^238+4096+4096) := by
  refine t.check.refute ns ?_
  intro m Δ k e L Z l D M B line bound
  have w := t.map e
  have A := lookupBase.map w.seed
  have small := zeroLess A (DecoderArithmetic.Values.num e ns) w.zero.arithmetic B.nl bound
  have zero : Pf Δ (numeralF (k z) 0) 0 := by rw [numeralF]; exact w.zero
  have lim := limits30 A B line w.nz.arithmetic small w.header w.parts.1 w.parts.2
  exact sendSmall lim
    (select30 A line.head line.label line.payload w.tag w.nz.arithmetic zero w.header
      w.parts.1 w.parts.2) (miss e A L Z l D M B bound)

end Q5Bounds.Frontend.SetProof.Row.Unary.Weaken
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryWeakenData

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryCounter30
section



/-! # Reading the weakening comparison from the shared countertable criterion -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Weaken
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open Source.Forcing.Arithmetic.Test (numeralF)
open GraphKit (depth depth_and)
open Strong (Pf pad get carry fit ap extra)
open MP.Witness.Reach (Base)
open MP.Witness (into fork)
open Rejection.Probe (Parts Tester)
open Row.Rejection (lookupBase rootNum)
open MatrixEval.RejectPath.Unary (bad)
open Alignment (takeBoth)
open private Line.rename_num from Hub.ClassCost

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin 17 → Fin n} {g : Fin 21 → Fin n} {c a q r y : Fin n}
  {Q : HF.Formula n}

open Alignment (Countertables scanned scannedSize scannedMap)
open Recognize (site)

variable {z : Fin n}

abbrev target (g : Fin 21 → Fin n) (z : Fin n) :=
  scanned false true (g (loc (site 2))) (g (loc (site 4))) (g (loc (site 3)))
    (g 1) z (g (loc 10)) (g 0)

theorem Data.comparison (tables : Countertables) (t : Data Γ g c z) :
    Pf Γ (target g z) (2^238+2^237+2000) := by
  let N := (target g z).imp .bot
  have i := Force.addContext Γ N
  have w := t.map i
  have nc : Pf (N :: Γ) (number c) 512 := w.header.left.enlarge
    (show AddSeed.K ≤ Strong.K by decide) (by decide)
  have nx : Pf (N :: Γ) (number (g (loc 10))) 512 := w.header.right.enlarge
    (show AddSeed.K ≤ Strong.K by decide) (by decide)
  have ny : Pf (N :: Γ) (number (g 0)) 512 := w.parts.1.right.enlarge
    (show AddSeed.K ≤ Strong.K by decide) (by decide)
  have no : Pf (N :: Γ) N 0 := get List.mem_cons_self
  have u : Pf (N :: Γ) .bot (2^238+2^237) := by
    refine tables (f:=g ∘ loc) (head:=false) (a:=g 1) (r:=g 2)
      w.seed (fees.map w.ctx) w.tag w.nz w.zero nc nc nx ny w.step rfl (fun _ => rfl) no ?_
    intro m Δ k e s ns miss
    exact refute30 (w.map e) ns miss
  refine u.impI.classical.enlarge ?_ (by decide)
  have sm : depth (target g z) ≤ 1503 := scannedSize .. 
  simp only [price,Strong.K,N,depth]
  omega

theorem fromCountertables (tables : Countertables) : Rows := by
  intro Θ i _ _ test n Γ g j z nz ez
  have e : Force.extend g hypotheses Γ := Force.comp i j
  have t : Tester bad Γ (g ∘ loc) := test.map j
  have sm : depth (target g z) ≤ 2000 := (scannedSize ..).trans (by decide)
  refine pad (withArity (Q:=target g z) (d:=2^238+2^237+2^226) e t sm ?_) (by decide)
  intro m Δ k l c h step
  let T := numeralF (k (g (loc 5))) 30
  have u := Force.addContext Δ T
  have ext := Force.comp (Force.comp e l) u
  have v : Data (T::Δ) (k ∘ g) c (k z) :=
    ⟨ext,(t.map l).map u,get List.mem_cons_self,
      h.map u,extra T step,extra T (MP.numMap l nz),extra T (carry l ez)⟩
  have proof := v.comparison tables
  have tag : Pf Δ T (2^224) := MP.Tag.mapLit (f:=k ∘ g) (Force.comp e l) lineParts.2.2
  rw [target,scannedMap]
  exact pad (proof.inlineProof tag) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Unary.Weaken
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryCounter30
