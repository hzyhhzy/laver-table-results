import Hub.CodeRowUnarySubstVariable
import Hub.CodeRowBinderAlignVariables
import Hub.CodeRowLogicReflQuant
import Hub.CodeRowSubstGates
import Hub.CodeRowUnarySubstDecode
import Hub.CodeRowLogicVacuous
import Hub.CodeRowLogicMissingIndex
import Hub.CodeRowShiftRead
import Hub.CodeRowBinderAlignPush
import Hub.CodeRowShiftValue
import Hub.TermVector
import Hub.CodeRowUnaryLookupTag
import Hub.CodeRowDecoderWitness

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstLast
section





/-! # Extending lookups and assignments by one vector cell

Both clauses use the same computed pair and successor. The semantic
steps receive their exact arithmetic witnesses. The resulting row
is written at the coordinates of that computation.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter.Sub
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction
open Strong (Pf pad carry)
open GraphKit (depth depth_rename)
open SetArithmetic (rename)
open MatrixEval (P E)
open MatrixEval.Table (row)
open Trail (Fits Stage)
open Calc (Tree avoids)
open Logic.Special.Counter (Coordinate)
open Recognize (site)
open Row.Unary.Subst.Finite (fieldMap)
open Source.Forcing.Arithmetic.Test (tagged pairF)
open Source.Forcing.Arithmetic.Test.Terms.Vector (getF)
open Row.Unary.Subst (valid stable validMap stableMap getMap)
variable {B : SortContext sig} {n m d : Nat} {Γ : List (HF.Formula n)}
  {t : Stage B m} {f : Fin m → Fin n} {ρ : Fin 17 → Fin n}
  {N V L R z a b x y i c : Fin n} {p : P}

open Row.Unary.Subst.Leaf (tail more)

set_option maxHeartbeats 550000 in
private theorem Scan.withCons (w : Scan Γ t f ρ N V L R z a b x y)
    (body : ∀ {u : Nat} {Δ : List (HF.Formula u)} {g : Fin n → Fin u},
      Force.extend g Γ Δ → ∀ c h i, Pf Δ (number c) 512 → Pf Δ (tagged 1 c h) 0 →
      Pf Δ (pairF (g a) (g b) h) 0 → Pf Δ (successor (g x) i) 0 →
      Tree Δ t.slots (g ∘ f) t.reg consExpr c 3 → Tree Δ t.slots (g ∘ f) t.reg succExpr i 3 →
      Fits Δ (t.view (g ∘ f) p) d) :
    Fits Γ (t.view f p) (d+40000+14000) := by
  refine w.book.withCode (p:=p) (j:=1) (a:=a) (b:=b) (α:=.var 16) (β:=.var 17)
    (d:=d+40000) (by decide) (.reg w.ra w.na) (.reg w.rb w.nb) ?_
  intro u Δ g e c h nc _ tag pr cell
  have v := w.map e
  refine v.book.withNext (p:=p) (x:=g x) (d:=d) (.reg v.rx v.nx) ?_
  intro u' Θ l j i step next
  have code := MP.Tag.mapTag j tag
  have pair := MP.Tag.mapPair j pr
  have val := cell.map j
  rw [← Function.comp_assoc l g f] at val next ⊢
  exact body (g:=l ∘ g) (Force.comp e j) (l c) (l h) i (MP.numMap j nc) code pair step val next

theorem Scan.tailRow (w : Scan Γ t f ρ N V L R z a b x y) :
    Fits Γ (t.view f Aux.tail) (2^237+2^235+2^232) := by
  refine Fits.pad (w.book.premise (p:=Sub.tailResult) (j:=2) (z:=b) (a:=x) (b:=y) (α:=Aux.bE) (β:=Aux.xE) (γ:=Aux.yE)
    (d:=2^235+2^224+40006+40000+14000) (by decide)
    (Coordinate.reg w.rb (by decide)) (Coordinate.reg w.rx (by decide))
    (Coordinate.reg w.ry (by decide)) w.nb w.nx w.ny ?_) (by decide)
  intro Δ e slot
  have old : Pf Δ (getF b x y) 0 := slot
  refine (w.map e).withCons (p:=Sub.tailResult) (d:=2^235+2^224+40006) ?_
  intro u Θ g j c h i nc tag pr step cell next
  have v := w.map (Force.comp e j)
  have t := carry j old
  rw [getMap] at t
  have ok := tail v.book.scope v.book.paid (v.na.enlarge (by decide) le_rfl)
    (v.nb.enlarge (by decide) le_rfl) (v.nx.enlarge (by decide) le_rfl) nc tag pr step t
  exact v.tailResult cell next ok

private theorem Scan.extendRow (w : Scan Γ t f ρ N V L R z a b x y)
    (hd : Pf Γ (stable (ρ (site 2)) (ρ (site 4)) a) 0)
    (tl : Pf Γ (valid (ρ (site 2)) (ρ (site 4)) x b) 0) :
    Fits Γ (t.view f Sub.moreResult) (2^237+2^235+2^224+40004+40000+14000) := by
  refine w.withCons (p:=Sub.moreResult) (d:=2^237+2^235+2^224+40004) ?_
  intro u Δ g j c h i nc tag pr step cell next
  have v := w.map j
  have first := carry j hd
  have last := carry j tl
  rw [stableMap] at first
  rw [validMap] at last
  have ok := more v.book.scope v.book.paid (v.na.enlarge (by decide) le_rfl)
    (v.nb.enlarge (by decide) le_rfl) (v.nx.enlarge (by decide) le_rfl) nc tag pr step first last
  exact v.moreResult cell next ok

theorem Scan.moreRow (w : Scan Γ t f ρ N V L R z a b x y) :
    Fits Γ (t.view f Aux.more) (2^237+2^235+2^232) := by
  let H := P.imp (row 4 Aux.xE Aux.bE Aux.zE) Sub.moreResult
  refine Fits.pad (w.book.premise (p:=H) (j:=3) (z:=z) (a:=a) (b:=z) (α:=Aux.zE) (β:=Aux.aE) (γ:=Aux.zE)
    (d:=2^237+2^235+2^224+100000) (by decide)
    (Coordinate.lit w.literal (by decide)) (Coordinate.reg w.ra (by decide))
    (Coordinate.lit w.literal (by decide)) w.nz w.na w.nz ?_) (by decide)
  intro Δ e hd
  have v := w.map e
  refine Fits.pad (v.book.premise (p:=Sub.moreResult) (j:=4) (z:=x) (a:=b) (b:=z) (α:=Aux.xE) (β:=Aux.bE) (γ:=Aux.zE)
    (d:=2^237+2^235+2^224+40004+40000+14000) (by decide)
    (Coordinate.reg v.rx (by decide)) (Coordinate.reg v.rb (by decide))
    (Coordinate.lit v.literal (by decide)) v.nx v.nb v.nz ?_) (by decide)
  intro Θ j tl
  have first := carry j hd
  rw [entry,fieldMap] at first
  exact (v.map j).extendRow first tl

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter.Sub
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstLast

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTableBinderMode
section



/-! # Semantic prerequisites for a table of comparison rows -/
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
variable {B : SortContext sig} {n m j op d e : Nat} {Γ : List (HF.Formula n)}
  {t : Stage B m} {f : Fin m → Fin n} {L R a b x y z : Fin n}
  {α β γ : E} {p q : P}
  {u : Nat} {Δ : List (HF.Formula u)} {g : Fin n → Fin u}
variable {U T D N l M c v h i : Fin n}

open Recognize (site)
open Strong (ap get carry extra)
variable {ρ : Fin 17 → Fin n} {form : Bool} {w r : Fin n}

open DecoderArithmetic.Values (num)
variable {μ : Mode n}

variable {k K H : Fin n}

namespace Mode

def Stable (μ : Mode n) (Γ : List (HF.Formula n)) (ρ : Fin 17 → Fin n) : Prop :=
  match μ with
  | .subst .. | .one .. => True
  | .inst _ insert x _ _ =>
    Alignment.Stationary Γ insert (ρ (site 2)) (ρ (site 4)) (ρ (site 3)) x

def cap (μ : Mode n) : Nat :=
  match μ with
  | .subst .. | .one .. => 2^237
  | .inst .. => remainingPrice

@[simp] theorem cap_lift (g : Fin n → Fin u) (μ : Mode n) : (μ.lift g).cap = μ.cap := by
  cases μ <;> rfl

theorem Stable.map (s : μ.Stable Γ ρ) (e : Force.extend g Γ Δ) :
    (μ.lift g).Stable Δ (g ∘ ρ) := by
  cases μ with
  | subst | one => trivial
  | inst _ insert x _ _ =>
    exact Alignment.Stationary.map (insert:=insert) (x:=x)
      (U:=ρ (site 2)) (T:=ρ (site 4)) (D:=ρ (site 3)) s e

theorem Stable.keep {Δ : List (HF.Formula n)} (s : μ.Stable Γ ρ) (e : Force.extend id Γ Δ) :
    μ.Stable Δ ρ := by
  have h := s.map e
  rw [Mode.liftId] at h
  exact h

end Mode

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTableBinderMode

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTableAllBase
section


/-! # Contracts for the four fixed-label comparison rules -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction
open MatrixEval (P)
open Trail (Stage Fits)
open Calc (Tree)
open Recognize (site)

abbrev OneOperand (p : P) : Prop :=
  ∀ {B : SortContext sig} {n m : Nat} {Γ : List (HF.Formula n)}
    {t : Stage B m} {f : Fin m → Fin n} {ρ : Fin 17 → Fin n} {μ : Mode n}
    {z a x : Fin n}, Live Γ t f ρ μ z →
    Tree Γ t.slots f t.reg (.var 16) a 3 → Tree Γ t.slots f t.reg (.var 18) x 3 →
    Fits Γ (t.view f p) remainingPrice

abbrev TwoOperands (p : P) : Prop :=
  ∀ {B : SortContext sig} {n m : Nat} {Γ : List (HF.Formula n)}
    {t : Stage B m} {f : Fin m → Fin n} {ρ : Fin 17 → Fin n} {μ : Mode n}
    {z a b x y : Fin n}, Live Γ t f ρ μ z →
    Tree Γ t.slots f t.reg (.var 16) a 3 → Tree Γ t.slots f t.reg (.var 17) b 3 →
    Tree Γ t.slots f t.reg (.var 18) x 3 → Tree Γ t.slots f t.reg (.var 19) y 3 →
    Fits Γ (t.view f p) remainingPrice

structure ShortRules : Prop where
  app : OneOperand Stage.Clause.application
  relation : TwoOperands Stage.Clause.relation
  equality : TwoOperands Stage.Clause.equality
  negation : OneOperand Stage.Clause.negation

theorem Mode.Holds.contents {n : Nat} {Γ : List (HF.Formula n)}
    {ρ : Fin 17 → Fin n} {μ : Mode n} {l M v : Fin n}
    (h : μ.Holds Γ ρ l M v) :
    Contents Γ (ρ (site 2)) (ρ (site 4)) (ρ (site 3)) l M v := by
  cases μ with
  | subst N V => exact .subst (N:=N) (V:=V) h
  | one head N => exact .one (head:=head) (N:=N) h
  | inst e i a p q => exact .inst (erase:=e) (insert:=i) (x:=a) (p:=p) (q:=q) h

theorem Mode.room {n : Nat} (μ : Mode n) : remainingPrice ≤ μ.cap := by
  cases μ <;> simp only [cap] <;> decide

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTableAllBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTableAllSix
section


/-! # Running a comparison rule under the scanner's six registers

The output table, its radius, and the stability argument all travel
through the same extension. The rule sees the actual registers of
that extension and the price appropriate to its comparison mode.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction
open MatrixEval (P)
open Trail (Stage Fits)
open Calc (Tree)
open Recognize (site)

variable {B : SortContext sig} {n m : Nat} {Γ : List (HF.Formula n)}
  {t : Stage B m} {f : Fin m → Fin n} {ρ : Fin 17 → Fin n} {μ : Mode n}
  {L R l M c v : Fin n} {p : P}

abbrev SixOperands (p : P) : Prop :=
  ∀ {B : SortContext sig} {n m : Nat} {Γ : List (HF.Formula n)}
    {t : Stage B m} {f : Fin m → Fin n} {ρ : Fin 17 → Fin n} {μ : Mode n}
    {z a b x y k : Fin n}, Live Γ t f ρ μ z →
    Tree Γ t.slots f t.reg (.var 16) a 3 → Tree Γ t.slots f t.reg (.var 17) b 3 →
    Tree Γ t.slots f t.reg (.var 18) x 3 → Tree Γ t.slots f t.reg (.var 19) y 3 →
    Tree Γ t.slots f t.reg (.var 20) k 3 → μ.Stable Γ ρ → Fits Γ (t.view f p) μ.cap

theorem Live.launch (scope : Force.extend ρ seeded Γ) (paid : Paid Γ additional)
    (out : Output Γ t f L R l M c v) (radius : Tree Γ t.slots f t.reg (.var 14) R 3)
    (data : μ.Holds Γ ρ l M v) (stable : μ.Stable Γ ρ) (run : SixOperands p) :
    Stage.Test Γ t f L p μ.cap := by
  intro w Δ g e z a b x y k hz ha hb hx hy hk
  have i := Force.comp scope e
  have h := data.map e
  have s := atSix (out.map e) (radius.map e) (contextAt i) (decoderGround.map i)
    h.contents z a b x y k hz
  have ready : Live Δ t.six (Stage.args6 (g ∘ f) z a b x y k) (g ∘ ρ) (μ.lift g) z :=
    ⟨i,paid.map e,s.pos,g L,g R,g l,g M,g c,g v,(out.map e).six z a b x y k,s.radius,h⟩
  rw [← Mode.cap_lift g μ]
  refine run ready (a:=a) (b:=b) (x:=x) (y:=y) (k:=k) ?_ ?_ ?_ ?_ ?_ (stable.map e)
  · exact .reg ⟨.there (.there (.there (.there .here))),rfl,rfl⟩ ha.num.arithmetic
  · exact .reg ⟨.there (.there (.there .here)),rfl,rfl⟩ hb.num.arithmetic
  · exact .reg ⟨.there (.there .here),rfl,rfl⟩ hx.num.arithmetic
  · exact .reg ⟨.there .here,rfl,rfl⟩ hy.num.arithmetic
  · exact .reg ⟨.here,rfl,rfl⟩ hk.num.arithmetic

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTableAllSix

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTableBinaryCode
section





/-! # Assembling the two parent codes of a binary comparison

Each code uses the shared operation and its own pair of arguments.
The two child comparisons are taken from the same semantic table.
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
open Strong (Pf pad get carry extra ap)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open private Line.rename_comp from Hub.ClassCost
variable {B : SortContext sig} {n m j d e : Nat} {Γ : List (HF.Formula n)}
  {t : Stage B m} {f : Fin m → Fin n} {a b x y z k i r w q : Fin n}
  {u : Nat} {Δ : List (HF.Formula u)} {g : Fin n → Fin u}
  {ρ : Fin 17 → Fin n} {μ : Mode n}

namespace Binary

def expr (a b : Nat) : E := pair (.var 20) (pair (.var a) (.var b))

structure Code (Γ : List (HF.Formula n)) (k a b r i : Fin n) : Prop where
  result : Pf Γ (number i) 512
  left : Pf Γ (number a) 512
  right : Pf Γ (number b) 512
  outer : Pf Γ (pairF k r i) 0
  inner : Pf Γ (pairF a b r) 0

theorem Code.map (c : Code Γ k a b r i) (p : Force.extend g Γ Δ) :
    Code Δ (g k) (g a) (g b) (g r) (g i) :=
  ⟨MP.numMap p c.result,MP.numMap p c.left,MP.numMap p c.right,
    MP.Tag.mapPair p c.outer,MP.Tag.mapPair p c.inner⟩

private theorem leaf {h v : Nat} (a₀ : Tree Γ t.slots f t.reg (.var h) a 3) :
    Tree Γ t.slots f t.reg (.var h) a v := by
  cases a₀ with
  | reg p num => exact .reg p num

theorem build {h l : Nat} (A : Base Γ)
    (k₀ : Tree Γ t.slots f t.reg (.var 20) k 3)
    (a₀ : Tree Γ t.slots f t.reg (.var h) a 3)
    (b₀ : Tree Γ t.slots f t.reg (.var l) b 3)
    (body : ∀ {u : Nat} {Δ : List (HF.Formula u)} {g : Fin n → Fin u},
      Force.extend g Γ Δ → ∀ r i, Code Δ (g k) (g a) (g b) r i →
        Tree Δ t.slots (g ∘ f) t.reg (expr h l) i 3 → Pf Δ .bot d) :
    Pf Γ .bot (d+6600) := by
  refine join (d:=d+3300) A a₀.numeric b₀.numeric ?_
  intro Θ v nr inner
  refine join (d:=d) (A.map v) (DecoderArithmetic.Values.num v k₀.numeric)
    (AddSeed.pad nr (by decide)) ?_
  intro Ξ u ni outer
  have p := Force.comp v u
  have nested := MP.Tag.mapPair u (inner.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl)
  refine body p 1 0 ⟨ni.arithmetic.enlarge (by decide) le_rfl,
    (a₀.map p).numeric.enlarge (by decide) le_rfl,(b₀.map p).numeric.enlarge (by decide) le_rfl,
    outer.enlarge (by decide) le_rfl,nested⟩ ?_
  exact Tree.node (x:=k.succ.succ) (y:=1) ni.arithmetic outer.arithmetic
    (leaf (t:=t) (k₀.map p))
    (Tree.node (x:=a.succ.succ) (y:=b.succ.succ) (DecoderArithmetic.Values.num u nr).arithmetic
      nested.arithmetic (leaf (t:=t) (a₀.map p)) (leaf (t:=t) (b₀.map p)))

theorem compare (run : Live Γ t f ρ μ z) (hj : j ∈ [5,6,7,8])
    (tag : Pf Γ (numeralF k j) 0)
    (p : Code Γ k a b r i) (p' : Code Γ k x y w q)
    (left : Pf Γ (μ.cell ρ true z a x) 0)
    (right : Pf Γ (μ.cell ρ true z b y) 0) :
    Pf Γ (μ.cell ρ true z i q) (2^232+6800) := by
  cases μ with
  | subst N V =>
    exact pad (Row.Unary.Subst.stepBinary (N:=N) (V:=V) hj run.base run.ground
      p.result p.left p.right tag p.outer p.inner
      p'.result p'.left p'.right tag p'.outer p'.inner left right) (by decide)
  | one head N =>
    exact pad (Row.Unary.Alignment.scannedBinary (head:=head) hj run.base run.ground
      p.result p.left p.right tag p.outer p.inner
      p'.result p'.left p'.right tag p'.outer p'.inner left right) (by decide)
  | inst erase insert v s c =>
    obtain ⟨_,_,_,_,_,_,_,_,data⟩ := run.table
    have proof := Alignment.stepBinary hj run.base run.ground
      p.result p.left p.right tag p.outer p.inner
      p'.result p'.left p'.right tag p'.outer p'.inner
      (Alignment.entryRow left) (Alignment.entryRow right)
    exact pad (Alignment.Directory.binary data (contextAt run.scope)
      p.outer p.inner p'.outer p'.inner left right proof) (by decide)

end Binary
end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTableBinaryCode

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTableRangeBase
section



/-! # Elimination for finite intervals of literal codes

The upper numeral supplies a predecessor at each step. Either
the candidate is that predecessor, or it is strictly smaller.
The resulting exclusions use only the original candidate slot.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Strong (Pf pad get extra ap carry)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open MatrixEval (E P)
open Item1SchemaChallenge (sig)
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure (Mod Div)
open Trail (Fits Stage)
open Calc (Tree avoids)
open Row.Rejection.Flag (Register)
open Alignment (Address)
open private Line.rename_num Line.rename_comp
  from Hub.ClassCost
open private renameId from Hub.CodeSetBlock
variable {C : SortContext sig} {n m d e j : Nat} {Γ : List (HF.Formula n)}
  {t : Stage C m} {f : Fin m → Fin n}
  {x y z a r i h w v M q l L c b u s B o : Fin n} {Q : HF.Formula n}
  {α β γ : E}

variable {k : Fin n} {lo hi : Nat} {p : P}

namespace Range

private theorem descend (A : Base Γ) (hj : j ≤ 11)
    (val : AddSeed.Pf Γ (numeralF x j) 24)
    (eq : Pf Γ (.eq k x) 0) : Pf Γ (numeralF k j) 5000 := by
  have e := A.eq
  have agreement : Order.AtRank.Agree Strong.K Γ (fun _ : Fin 1 => x) (fun _ => k) 5 :=
    fun _ => ⟨Order.AtRank.symm (by decide) e eq, pad eq (by decide)⟩
  have sm := literalSizeAll (0 : Fin 1) j
  have h := Order.AtRank.congr e (numeralF 0 j) (by unfold Strong.K; omega)
    _ _ agreement (by decide)
  rw [Line.rename_num,Line.rename_num] at h
  exact pad (ap h (val.enlarge (by decide) le_rfl)) (by omega)

theorem excludes (A : Base Γ) (hj : j ≤ 11)
    (val : AddSeed.Pf Γ (numeralF x j) 24)
    (lt : Pf Γ (.mem k x) (2^231))
    (bad : ∀ r, r < j → Pf Γ ((numeralF k r).imp .bot) d) :
    Pf Γ .bot (max d (2^231) + 10000*(j+1)) := by
  induction j generalizing n with
  | zero =>
    rw [numeralF] at val
    have no : Pf Γ ((HF.Formula.mem k x).imp .bot) 26 :=
      (val.allE k).enlarge (of_decide_eq_true rfl) le_rfl
    exact pad (ap no lt) (by omega)
  | succ j ih =>
    let P := andF (numeralF 0 j) (successor 0 x.succ)
    let Δ := P :: Γ.map (rename Fin.succ)
    have e := Strong.bind Γ P
    have s := literalSizeAll x (j+1)
    rw [numeralF,depth_ex] at s
    have sm : price P ≤ AddSeed.K := Values.fit (by unfold P; omega)
    have src : AddSeed.Pf Δ P 0 := AddSeed.get List.mem_cons_self
    have lower := src.left sm
    have route := (AddAdvance.successorTest (AddSeed.pad (src.right sm) (by decide)) k.succ).1
    have split : Pf Δ (orF (.mem k.succ 0) (.eq k.succ 0)) (2^231+1) :=
      ap (route.enlarge (by decide) le_rfl) (carry e lt)
    let L := HF.Formula.mem k.succ 0
    let R := HF.Formula.eq k.succ 0
    have down (r : Nat) (hr : r < j+1) : Pf Δ ((numeralF k.succ r).imp .bot) d := by
      have u := carry e (bad r hr)
      rw [rename,Line.rename_num,rename] at u
      exact u
    have noL : Pf (L::Δ) .bot (max d (2^231) + 10000*(j+1)) :=
      ih (k:=k.succ) (x:=0) (A.map (Force.comp e (Force.addContext Δ L))) (by omega)
        (AddSeed.extra L lower) (get List.mem_cons_self)
        (fun r hr => extra L (down r (by omega)))
    have noR := ap (extra R (down j (by omega)))
      (descend (k:=k.succ) (x:=0) (A.map (Force.comp e (Force.addContext Δ R)))
        (by omega) (AddSeed.extra R lower) (get List.mem_cons_self))
    have elim : Pf Δ .bot (max d (2^231) + 10000*(j+1)+10) :=
      (noR.impI.mp (split.mp noL.impI)).enlarge (of_decide_eq_true rfl) (by omega)
    rw [numeralF] at val
    have v := val.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
    exact pad (v.exE (p:=P) (q:=.bot) elim (Strong.room (by rw [depth_ex]; unfold P; omega))
      (of_decide_eq_true rfl)) (by omega)

theorem below (A : Base Γ) (small : j ≤ lo) (upper : lo ≤ 11)
    (label : AddSeed.Pf Γ (numeralF x lo) 24)
    (lt : Pf Γ (.mem x k) (2^231)) : Pf Γ ((numeralF k j).imp .bot) (2^231+100) := by
  let T := numeralF k j
  have e := Force.addContext Γ T
  have env := (A.map e).facts.data.basis.env
  have no : Deriv (T::Γ) (.all (.all (.imp (.mem 1 0) (.imp (.mem 0 1) .bot)))) 0 0 :=
    .hyp (A.map e).facts.data.basis.reg
  have bad : Pf (T::Γ) .bot (2^231+40) := by
    rcases Nat.lt_or_eq_of_le small with hj|rfl
    · have cycle := literalLess (x:=k) (A.map e) hj (by omega)
        (AddSeed.get List.mem_cons_self) (AddSeed.extra T label)
      exact ((((no.allE x).allE k).mp (extra T lt)).mp cycle).enlarge
        (of_decide_eq_true rfl) (by omega)
    have eq := literalIdentity (y:=k) (A.map e) (by omega)
      (AddSeed.extra T label) (AddSeed.get List.mem_cons_self)
    have move := env.mem eq (env.refl k)
    have v := ap (move.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl) (extra T lt)
    exact ((((no.allE k).allE k).mp v).mp v).enlarge (of_decide_eq_true rfl) (by omega)
  have size := literalSizeAll k j
  exact bad.impI.enlarge (max_le le_rfl (Strong.fit (by rw [depth,depth]; unfold T; omega)))
    (by decide)

end Range
end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTableRangeBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTableRange
section




/-! # Reading the operation code in a guarded comparison clause

First obtain the exclusions at the original arity by applying each
branch under denial of the goal. These are ordinary formulas and
can follow both of the later literal witnesses under renaming.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Strong (Pf pad get extra ap carry)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open MatrixEval (E P)
open Item1SchemaChallenge (sig)
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure (Mod Div)
open Trail (Fits Stage)
open Calc (Tree avoids)
open Row.Rejection.Flag (Register)
open Alignment (Address)
open private Line.rename_num Line.rename_comp
  from Hub.ClassCost
open private renameId from Hub.CodeSetBlock
variable {C : SortContext sig} {n m d e j : Nat} {Γ : List (HF.Formula n)}
  {t : Stage C m} {f : Fin m → Fin n}
  {x y z a r i h w v M q l L c b u s B o : Fin n} {Q : HF.Formula n}
  {α β γ : E}

variable {k : Fin n} {lo hi : Nat} {p : P}

private theorem contradiction (A : Base Γ) (reg : Tree Γ t.slots f t.reg (.var 20) k 3)
    (hl : lo < hi) (hh : hi ≤ 11)
    (a : Pf Γ (t.view f (.lt (.lit lo) (.var 20))) 0)
    (b : Pf Γ (t.view f (.lt (.var 20) (.lit hi))) 0)
    (sa : depth (t.view f (.lt (.lit lo) (.var 20))) ≤ 2^245)
    (sb : depth (t.view f (.lt (.var 20) (.lit hi))) ≤ 2^245)
    (bad : ∀ i, lo < i → i < hi → Pf Γ ((numeralF k i).imp .bot) d) :
    Pf Γ .bot (max d (2^231)+300000) := by
  let cost := max d (2^231)
  refine pad (chooseLabel (j:=lo) (d:=cost+190000) A (by omega) (by rw [depth]; decide) ?_)
    (by unfold cost; omega)
  intro r Δ g w x nx tx
  change Pf Δ .bot _
  refine pad (chooseLabel (j:=hi) (d:=cost+130000) (A.map w) (by omega) (by rw [depth]; decide) ?_)
    (by omega)
  intro s Θ u v y ny ty
  have j := Force.comp w v
  have C := A.map j
  have ax := Values.carry v tx
  rw [Line.rename_num] at ax
  have l : Tree Θ t.slots ((u ∘ g) ∘ f) t.reg (.lit lo) (u x) 3 :=
    .lit (AddSeed.pad (Values.num v nx) (by decide)) (by omega) (AddSeed.pad ax (by decide))
  have h : Tree Θ t.slots ((u ∘ g) ∘ f) t.reg (.lit hi) y 3 :=
    .lit (AddSeed.pad ny (by decide)) (by omega) (AddSeed.pad ty (by decide))
  have av := carry j a
  have bv := carry j b
  rw [Stage.view,Line.rename_comp] at av bv
  have lt := Tree.readLess (t:=t) C l (reg.map j) av
    (by rw [Stage.view,depth_rename] at sa ⊢; exact sa)
  have gt := Tree.readLess (t:=t) C (reg.map j) h bv
    (by rw [Stage.view,depth_rename] at sb ⊢; exact sb)
  refine pad (Range.excludes (d:=cost+100) C hh (AddSeed.pad ty (by decide)) gt ?_)
    (by unfold cost; omega)
  intro i small
  by_cases low : i ≤ lo
  · exact pad (Range.below C low (by omega) (AddSeed.pad ax (by decide)) lt)
      (by unfold cost; omega)
  have deny := carry j (bad i (by omega) small)
  rw [rename,Line.rename_num,rename] at deny
  exact pad deny (by unfold cost; omega)

theorem rangeOf (A : Base Γ) (reg : Tree Γ t.slots f t.reg (.var 20) k 3)
    (lo hi : Nat) (h₀ : lo < hi) (h₁ : hi ≤ 11)
    (run : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ → ∀ j, lo < j → j < hi →
      Pf Δ (numeralF k j) 0 → Fits Δ (t.view f p) d) :
    Fits Γ (t.view f (Trail.Stage.Clause.range lo hi p)) (max d (2^231) + 2^219) := by
  intro size
  let lower := t.view f (.lt (.lit lo) (.var 20))
  let upper := t.view f (.lt (.var 20) (.lit hi))
  let result := t.view f p
  let deny := result.imp .bot
  let Δ := deny :: upper :: lower :: Γ
  change depth (lower.imp (upper.imp result)) ≤ 2^245 at size
  rw [depth,depth] at size
  have sl : depth lower ≤ 2^245 := by omega
  have sh : depth upper ≤ 2^245 := by omega
  have sr : depth result ≤ 2^245 := by omega
  have e : Force.extend id Γ Δ :=
    Force.comp (Force.addContext Γ lower) (Force.comp (Force.addContext (lower::Γ) upper)
      (Force.addContext (upper::lower::Γ) deny))
  have bad (j : Nat) (jl : lo < j) (jh : j < hi) :
      Pf Δ ((numeralF k j).imp .bot) (d+4) := by
    let tag := numeralF k j
    have u : Force.extend id Γ (tag::Δ) := Force.comp e (Force.addContext Δ tag)
    have no : Pf (tag::Δ) deny 0 := get (.tail _ List.mem_cons_self)
    have out := run u j jl jh (get List.mem_cons_self) sr
    have s := literalSizeAll k j
    exact (ap no out).impI.enlarge (max_le le_rfl (Strong.fit (by rw [depth,depth]; unfold tag; omega)))
      (by omega)
  have bot := contradiction (t:=t) (f:=f) (A.map e) (reg.map e) h₀ h₁
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self)) sl sh bad
  change Pf Γ (lower.imp (upper.imp result)) _
  refine bot.impI.classical.impI.impI.enlarge ?_ (by omega)
  simp only [price,Strong.K,deny,depth]
  omega

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTableRange

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTableBinary
section



/-! # The binary connective clause of every comparison scan

Read the two rows at their actual addresses. Both pairs of formula
codes are built in one extension, so the two semantic premises and
the operation label are available there when writing the parent.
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
open Strong (Pf pad get carry extra ap)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open private Line.rename_comp from Hub.ClassCost
variable {B : SortContext sig} {n m j d e : Nat} {Γ : List (HF.Formula n)}
  {t : Stage B m} {f : Fin m → Fin n} {a b x y z k i r w q : Fin n}
  {u : Nat} {Δ : List (HF.Formula u)} {g : Fin n → Fin u}
  {ρ : Fin 17 → Fin n} {μ : Mode n}

open private renameId from Hub.CodeSetBlock

private theorem Live.emitBinary (run : Live Γ t f ρ μ z)
    (a₀ : Tree Γ t.slots f t.reg (.var 16) a 3)
    (b₀ : Tree Γ t.slots f t.reg (.var 17) b 3)
    (x₀ : Tree Γ t.slots f t.reg (.var 18) x 3)
    (y₀ : Tree Γ t.slots f t.reg (.var 19) y 3)
    (k₀ : Tree Γ t.slots f t.reg (.var 20) k 3)
    (hj : j ∈ [5,6,7,8]) (tag : Pf Γ (numeralF k j) 0)
    (left : Pf Γ (μ.cell ρ true z a x) 0)
    (right : Pf Γ (μ.cell ρ true z b y) 0) :
    Fits Γ (t.view f (Stage.Clause.hit 1 (Binary.expr 16 17) (Binary.expr 18 19)))
      (2^232+2^224+2^220+40000) := by
  intro size
  let Q := t.view f (Stage.Clause.hit 1 (Binary.expr 16 17) (Binary.expr 18 19))
  let N := Q.imp .bot
  let cost := 2^232+2^224+2^220
  have w := Force.addContext Γ N
  suffices bad : Pf (N::Γ) .bot (cost+33000) by
    apply bad.impI.classical.enlarge _ (by unfold cost; decide)
    change depth Q ≤ 2^245 at size
    simp only [price,Strong.K,N,depth]
    omega
  refine pad (Binary.build (t:=t) (d:=cost+26000) (run.base.map w)
    (k₀.map w) (a₀.map w) (b₀.map w) ?_) (by unfold cost; decide)
  intro m Δ g e r i c₁ t₁
  have step := Force.comp w e
  refine pad (Binary.build (t:=t) (d:=cost+18801) (run.base.map step)
    (k₀.map step) (x₀.map step) (y₀.map step) ?_) (by unfold cost; decide)
  intro u Θ h l p q c₂ t₂
  have both := Force.comp e l
  have ext := Force.comp w both
  have v := run.map ext
  have lv := carry ext left
  have rv := carry ext right
  rw [Mode.cellMap] at lv rv
  have ok := Binary.compare v hj (MP.Tag.mapLit ext tag) (c₁.map l) c₂ lv rv
  have out := v.hit (form:=true) (t₁.map l) t₂
    ⟨show 20 ≠ (11:Nat) by decide,show 16 ≠ (11:Nat) by decide,show 17 ≠ (11:Nat) by decide⟩
    ⟨show 20 ≠ (11:Nat) by decide,show 18 ≠ (11:Nat) by decide,show 19 ≠ (11:Nat) by decide⟩ ok
  have no := carry both (get (Γ:=N::Γ) (p:=N) (d:=0) List.mem_cons_self)
  unfold N Q at no
  rw [rename,rename,Stage.view,Line.rename_comp] at no
  have ans := out (by rw [Stage.view,depth_rename] at size ⊢; exact size)
  exact pad (ap no ans) (by unfold cost;decide)

theorem Live.binary (run : Live Γ t f ρ μ z)
    (a₀ : Tree Γ t.slots f t.reg (.var 16) a 3)
    (b₀ : Tree Γ t.slots f t.reg (.var 17) b 3)
    (x₀ : Tree Γ t.slots f t.reg (.var 18) x 3)
    (y₀ : Tree Γ t.slots f t.reg (.var 19) y 3)
    (k₀ : Tree Γ t.slots f t.reg (.var 20) k 3) :
    Fits Γ (t.view f Stage.Clause.binary) remainingPrice := by
  let target := Stage.Clause.hit 1 (Binary.expr 16 17) (Binary.expr 18 19)
  let cost := 2^232+2^224+2^220+40000
  refine (rangeOf (t:=t) (p:=Stage.Clause.form2 target) (d:=cost+12) run.base k₀
    4 9 (by decide) (by decide) ?_).pad (by unfold remainingPrice cost; decide)
  intro Δ i j jl jh tag
  have op : j ∈ [5,6,7,8] := by simp; omega
  have v := run.keep i
  refine (v.premise (p:=.imp (Stage.Clause.check 1 (.var 17) (.var 19)) target)
    (d:=cost+6) true (Input.reg v.pos (by decide)) (Input.reg (a₀.map i) (by decide))
    (Input.reg (x₀.map i) (by decide)) ?_).pad (by unfold cost; decide)
  intro Θ e left
  have vs := v.keep e
  have both := Force.comp i e
  refine (vs.premise (p:=target) (d:=cost) true (Input.reg vs.pos (by decide))
    (Input.reg (b₀.map both) (by decide)) (Input.reg (y₀.map both) (by decide)) ?_).pad
    (by unfold cost; decide)
  intro Ξ l right
  have ext := Force.comp both l
  have w := carry l left
  rw [renameId] at w
  exact (run.keep ext).emitBinary (a₀.map ext) (b₀.map ext) (x₀.map ext) (y₀.map ext)
    (k₀.map ext) op (MP.Tag.mapLit (Force.comp e l) tag) w right
end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTableBinary

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowSubstQuantPush
section




/-! # Keeping a vector assignment under a new binder

The same vector entries work on both sides of the binder. Any stack
agreeing with the extended right stack on free variables also agrees
with its tail. The original slot contract therefore accepts that stack.
On the left, a free variable read can be passed to the tail unchanged.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Subst
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_rename)
open Strong (Pf pad get carry fit ap extra)
open Source.Forcing.Arithmetic.Test (tagged numeralF pairF)
open Source.Forcing.Arithmetic.Test.Terms.Vector (getF)
open Rejection.Probe.Logic.Special.Alignment (free freeMap freeSize same sameMap sameSize)
open private Line.rename_comp from Hub.ClassCost
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {U T D N i j w v a b x y z s t h l r s' t' : Fin n}
open Rejection.Probe.Logic.Special.Alignment (freeIntro atFree sameIntro sameUse bound extendBound)
open Alignment (Push equalAt equalMap equalUse)
open Rejection.Probe.Logic.Vac (explicitTail)
open DecoderArithmetic (done)
open private MP.parts from Hub.CodeRowMPContext

private theorem moveRead (p : Pf Γ (same T s t a b) d)
    (q : Pf Γ (equalAt T s' s a a) (2^232)) :
    Pf Γ (same T s' t a b) (max d (2^232)+32) := by
  refine sameIntro (d:=max d (2^232)+20) ?_
  intro m Δ g e u v left right
  have r := carry e p
  have z := carry e q
  rw [sameMap] at r
  rw [equalMap] at z
  exact pad (sameUse r (equalUse z left) right) (by omega)

private theorem freeTail (C : Push Γ U T h s t s' t') (p : Pf Γ (free T t' y) 0) :
    Pf Γ (free T t y) (2^232+46) := by
  refine freeIntro (d:=2^232+32) ?_
  intro m Δ g e i a ni na tag
  have F := C.map e
  have q := carry e p
  rw [freeMap] at q
  have l : Rejection.Term.SameLookup Δ (g t') (g t) a a :=
    explicitTail F.base F.ground (pad F.right (by decide)) F.paid ni tag
  exact moveRead (atFree q ni na tag) (F.liftVal (by decide) tag tag l)

theorem pushSlot (C : Push Γ U T h s t s' t') (p : Pf Γ (supply U T s t i w) 522)
    (ni : Pf Γ (number i) 0) :
    Pf Γ (supply U T s' t' i w) (2^232+104) := by
  refine Leaf.supplyIntro (d:=2^232+88) ?_
  intro m Δ g e a y na tag live agree
  have F := C.map e
  have q := carry e p
  rw [supplyMap] at q
  have l : Rejection.Term.SameLookup Δ (g s') (g s) a a :=
    explicitTail F.base F.ground (pad F.left (by decide)) F.paid (MP.numMap e ni) tag
  have z := supplyAt q (pad na (by decide)) tag (pad live (by decide)) (freeTail F agree)
  exact moveRead z (F.dropVal (by decide) tag tag l)

theorem pushSettled (C : Push Γ U T h s t s' t') (p : Pf Γ (settled U T N v s t) 24) :
    Pf Γ (settled U T N v s' t') (2^232+120) := by
  refine Leaf.settledIntro (d:=2^232+104) ?_
  intro m Δ g e i w ni lt nw row
  have q := carry e p
  rw [settledMap] at q
  exact pushSlot (C.map e) (settledAt q (pad ni (by decide)) lt (pad nw (by decide)) row) ni

theorem pushAligned (C : Push Γ U T h s t s' t') (p : Pf Γ (aligned U T N v z s t) 0)
    (nz : Pf Γ (number z) 512) (step : Pf Γ (successor z w) 0) :
    Pf Γ (aligned U T N v w s' t') (2^232+20286) := by
  have a₀ := MP.parts p ((alignedSize ..).trans (by decide))
  have a₁ := MP.parts a₀.2.1 a₀.2.2.2
  have a₂ := MP.parts a₁.2.1 a₁.2.2.2
  have f := pushSettled C a₀.1
  have b := extendBound C (pad a₂.2.1 (by decide)) nz step
  have out := (done f).and ((done C.us').and ((done C.ut').and (done b)))
  exact out (fit ((alignedSize ..).trans (by decide)))

end Q5Bounds.Frontend.SetProof.Row.Unary.Subst
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowSubstQuantPush

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowSubstQuant
section



/-! # Quantifier comparison for substitution by a vector

A common choice of the quantified element extends aligned stacks
one step. The stored vector and its length are unchanged. The
comparison for the body now works at the successor depth.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Subst
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_rename)
open Strong (Pf pad get carry fit ap extra)
open Source.Forcing.Arithmetic.Test (tagged numeralF pairF)
open Source.Forcing.Arithmetic.Test.Terms.Vector (getF)
open Rejection.Probe.Logic.Special.Alignment (free freeMap freeSize same sameMap sameSize)
open private Line.rename_comp from Hub.ClassCost
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {U T D N i j w v a b x y z s t h l r s' t' : Fin n}

open private MP.parts from Hub.CodeRowMPContext
open Alignment (Push)
open Alignment.Lift (Under allLaw someLaw)
open MP.Witness.Reach (Base)
open HistoryAgreement.Graph (Ground)
open Search.Reflection.Operation.Forward.Joint (adjoinF)

private theorem lives (p : Pf Γ (aligned U T N v z s t) 0) :
    Pf Γ (.mem s U) 8192 ∧ Pf Γ (.mem t U) 8192 := by
  have a₀ := MP.parts p ((alignedSize ..).trans (by decide))
  have a₁ := MP.parts a₀.2.1 a₀.2.2.2
  have a₂ := MP.parts a₁.2.1 a₁.2.2.2
  exact ⟨pad a₁.1 (by decide),pad a₂.1 (by decide)⟩

theorem compareUnder (A : Base Γ) (G : Ground Γ U)
    (add : Order.closed n adjoinF ∈ Γ)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (nz : Pf Γ (number z) 512) (step : Pf Γ (successor z w) 0)
    (parent : Pf Γ (aligned U T N v z s t) 0)
    (child : Pf Γ (compare true U T D N v w x y) d) :
    Under Γ U D s t x y (max d (2^232+20286)+10) := by
  intro m Δ f e h s' t' hs left right us' ut'
  have old := carry e parent
  rw [alignedMap] at old
  obtain ⟨us,ut⟩ := lives old
  have u := carry e terms
  rw [Line.rename_comp,SetArithmetic.two_map] at u
  have C : Push Δ (f U) (f T) h (f s) (f t) s' t' :=
    ⟨A.map e,G.map e,DecoderArithmetic.Values.closedMap e add,u,
      us,ut,us',ut',hs,left,right⟩
  have c := carry e child
  rw [compareMap] at c
  exact compareUse c (pushAligned C old (MP.numMap e nz) (carry e step))

theorem stepQuant (hk : k = 9 ∨ k = 10) (A : Base Γ) (G : Ground Γ U)
    (add : Order.closed n adjoinF ∈ Γ)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (nz : Pf Γ (number z) 512) (step : Pf Γ (successor z w) 0)
    (na : Pf Γ (number a) 512) (nl : Pf Γ (number l) 512) (nx : Pf Γ (number x) 512)
    (tag : Pf Γ (numeralF l k) 0) (outer : Pf Γ (pairF l x a) 0)
    (nb : Pf Γ (number b) 512) (nr : Pf Γ (number r) 512) (ny : Pf Γ (number y) 512)
    (label : Pf Γ (numeralF r k) 0) (other : Pf Γ (pairF r y b) 0)
    (child : Pf Γ (compare true U T D N v w x y) d) :
    Pf Γ (compare true U T D N v z a b) (max d (2^232)+200000) := by
  refine pad (compareIntro (d:=max (max d (2^232+20286)+10) (2^232) + 100000) ?_) (by omega)
  intro m Δ f e s t p
  obtain ⟨us,ut⟩ := lives p
  have u := carry e terms
  rw [Line.rename_comp,SetArithmetic.two_map] at u
  have c := carry e child
  rw [compareMap] at c
  have lift : Under Δ (f U) (f D) s t (f x) (f y) (max d (2^232+20286)+10) :=
    compareUnder (w:=f w) (A.map e) (G.map e) (DecoderArithmetic.Values.closedMap e add)
      u (MP.numMap e nz) (carry e step) p c
  rcases hk with rfl|rfl
  · exact allLaw (A.map e) (G.map e) us ut
      (MP.numMap e na) (MP.numMap e nl) (MP.numMap e nx)
      (MP.Tag.mapLit e tag) (MP.Tag.mapPair e outer)
      (MP.numMap e nb) (MP.numMap e nr) (MP.numMap e ny)
      (MP.Tag.mapLit e label) (MP.Tag.mapPair e other) lift
  exact someLaw (A.map e) (G.map e) us ut
    (MP.numMap e na) (MP.numMap e nl) (MP.numMap e nx)
    (MP.Tag.mapLit e tag) (MP.Tag.mapPair e outer)
    (MP.numMap e nb) (MP.numMap e nr) (MP.numMap e ny)
    (MP.Tag.mapLit e label) (MP.Tag.mapPair e other) lift

end Q5Bounds.Frontend.SetProof.Row.Unary.Subst
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowSubstQuant

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignPushed
section




/-! # Free ports and the newly bound head survive a common push

Read the variable under the left push, lower its code to the old
directory, use the stored comparison, then lift through the right
push. Only the right bound code needs to change in the head case.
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
open private Shifted.nextNumber from Hub.CodeRowShiftValue
variable {s' t' : Fin n}

namespace Push

private theorem dropFree (C : Push Γ U T h s t s' t') (ni : Pf Γ (number i) 0)
    (ta : Pf Γ (tagged 1 a i) 0) :
    Pf Γ (equalAt T s' s a a) (2^232) :=
  C.dropVal (by decide) ta ta
    (Lookup.freeTail C.base C.ground (pad C.left (by decide)) C.paid ni ta)

private theorem stayFree (C : Push Γ U T h s t s' t')
    (u : Pf Γ (port 1 1 T s t i j) 60)
    (ni : Pf Γ (number i) 0) (nj : Pf Γ (number j) 0)
    (ta : Pf Γ (tagged 1 a i) 0) (tb : Pf Γ (tagged 1 b j) 0)
    (p : Pf Γ (tripleF T a s' y) 0) :
    Pf Γ (tripleF T b t' y) (2^234) := by
  have a₀ := C.dropFree ni ta
  have eq := portUse (by decide) (by decide) u ta tb
  have b₀ := C.liftVal (by decide) tb tb
    (Lookup.freeTail C.base C.ground (pad C.right (by decide)) C.paid nj tb)
  exact pad (equalUse b₀ (equalUse eq (equalUse a₀ p))) (by decide)

theorem free (C : Push Γ U T h s t s' t') (u : Pf Γ (oldFree T s t N) 0) :
    Pf Γ (oldFree T s' t' N) (2^236) := by
  refine pad (freeIntro (d:=2^235+18) ?_) (by decide)
  intro m Δ f e i j nj step lt
  refine portIntro (d:=2^235) (by decide) (by decide) ?_
  intro l Θ g r a b y ta tb v
  let k := Force.comp e r
  let B := number (g i)
  have q := carry k u
  rw [freeMap] at q
  have w := oldFreeUse q (MP.numMap r nj) (i:=g i) (carry r step) (carry r lt)
  have p := (C.map (Force.comp k (Force.addContext Θ B))).stayFree
    (extra B w) (get List.mem_cons_self) (extra B (MP.numMap r nj))
    (extra B ta) (extra B tb) (extra B v)
  exact pad (p.inlineProof (Shifted.nextNumber (C.base.map k) (MP.numMap r nj)
    (i:=g i) (carry r step))) (by decide)

private theorem stayHead (C : Push Γ U T h s t s' t')
    (u : Pf Γ (port 1 0 T s t i z) 60)
    (ni : Pf Γ (number i) 0) (nz : Pf Γ (number z) 0)
    (step : Pf Γ (successor z w) 0)
    (ta : Pf Γ (tagged 1 a i) 0) (tb : Pf Γ (tagged 0 b w) 0)
    (p : Pf Γ (tripleF T a s' y) 0) :
    Pf Γ (tripleF T b t' y) (2^234+10000) := by
  refine withTagZero (i:=z) C.base (pad nz (by decide)) (of_decide_eq_true rfl) ?_
  intro m Δ f e c _ tc
  have W := C.map e
  have q := carry e u
  rw [portMap] at q
  have va := MP.Tag.mapTag e ta
  have vb := MP.Tag.mapTag e tb
  have a₀ := W.dropFree (MP.numMap e ni) va
  have eq := portUse (by decide) (by decide) q va tc
  have b₀ := W.liftVal (by decide) vb tc
    (Lookup.boundTail W.base W.ground (pad W.right (by decide)) W.paid (MP.numMap e nz)
      (carry e step) vb tc)
  have t := carry e p
  rw [tripleMap] at t ⊢
  exact pad (equalUse b₀ (equalUse eq (equalUse a₀ t))) (by decide)

theorem headPort (C : Push Γ U T h s t s' t') (u : Pf Γ (oldHead T s t z) 0)
    (nz : Pf Γ (number z) 512) (step : Pf Γ (successor z w) 0) :
    Pf Γ (oldHead T s' t' w) (2^236) := by
  refine pad (headIntro (d:=2^235+18) ?_) (by decide)
  intro m Δ f e i ei
  refine portIntro (d:=2^235) (by decide) (by decide) ?_
  intro l Θ g r a b y ta tb v
  let k := Force.comp e r
  let B := number (g i)
  let S := number (g (f z))
  have q := carry k u
  rw [headMap] at q
  have a₀ := oldHeadUse q (i:=g i) (carry r ei)
  have ni := (((C.base.map k).facts.data.basis.env.push (empty (g i))).zero
    (x:=g i) (AddSeed.get List.mem_cons_self)).enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
  have ext := Force.comp (Force.addContext Θ B) (Force.addContext (B::Θ) S)
  have p := (C.map (Force.comp k ext)).stayHead (extra S (extra B a₀))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
    (w:=g (f w)) (extra S (extra B (carry k step)))
    (extra S (extra B ta)) (extra S (extra B tb)) (extra S (extra B v))
  exact pad ((p.inlineProof (extra B (MP.numMap (f:=g ∘ f) k nz))).inlineProof
    (ni.inlineProof (carry r ei))) (by decide)

end Push
end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignPushed

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignPushTop
section



/-! # At index zero both stacks return their common head -/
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
open Search.Reflection.Operation.Forward.Joint (adjoinF)
variable {s' t' : Fin n}

open private Shifted.valueMap from Hub.CodeRowShiftValue

theorem Push.headEq (C : Push Γ U T h s t s' t') (ei : Pf Γ (empty i) 0)
    (ta : Pf Γ (tagged 0 a i) 0) (v : Pf Γ (tripleF T a s' y) 0) :
    Pf Γ (.eq y h) (2^233) := by
  let N := number a
  let V := tripleF T a s' h
  have B := C.map (Force.addContext Γ N)
  have out := Lookup.top B.base B.ground B.paid B.terms B.us' B.head B.left
    (a:=a) (get List.mem_cons_self) (extra N ta) (extra N ei)
  have F := B.map (Force.addContext _ V)
  have k := Rejection.Term.variableUnique (a:=a) (x:=h) F.base F.ground F.terms F.us'
    (get (.tail _ List.mem_cons_self)) (extra V (extra N ta)) (by decide)
    (extra V (extra N v)) (get List.mem_cons_self)
  exact pad ((k.inlineProof out).inlineProof (variableNumber (by decide) ta)) (by decide)

theorem Push.writeTop (C : Push Γ U T h s t s' t') (ei : Pf Γ (empty i) 0)
    (tb : Pf Γ (tagged 0 b i) 0) (q : Pf Γ (.eq y h) (2^233)) :
    Pf Γ (tripleF T b t' y) (2^234) := by
  let N := number b
  let R := tripleF T b t' h
  let P := HF.Formula.eq y h
  have B := C.map (Force.addContext Γ N)
  have out := Lookup.top B.base B.ground B.paid B.terms B.ut' B.head B.right
    (a:=b) (get List.mem_cons_self) (extra N tb) (extra N ei)
  have k := Shifted.valueMap ((C.base.eq.push R).push P) (T:=T) (b:=b) (t:=t') (h:=h)
    (get (.tail _ List.mem_cons_self)) (y:=y) (get List.mem_cons_self)
  exact pad ((k.inlineProof (extra R q)).inlineProof
    (out.inlineProof (variableNumber (by decide) tb))) (by decide)

theorem Push.topPort (C : Push Γ U T h s t s' t') (ei : Pf Γ (empty i) 0) :
    Pf Γ (port 0 0 T s' t' i i) (2^234+18) := by
  refine portIntro (d:=2^234) (by decide) (by decide) ?_
  intro m Δ f e a b y ta tb v
  have H := C.map e
  have z : Pf Δ (empty (f i)) 0 := carry e ei
  exact H.writeTop z tb (H.headEq z ta v)
end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignPushTop

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignPushBound
section




/-! # Preserving the bound band when both stacks are extended

Choose a code for the predecessor just once. The two tail equations and
the old comparison at that code deliver the value in the new right stack.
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
open Search.Reflection.Operation.Forward.Joint (adjoinF)
variable {s' t' : Fin n}

theorem Push.predPort (C : Push Γ U T h s t s' t')
    (p : Pf Γ (port 0 0 T s t i i) 60) (ni : Pf Γ (number i) 0)
    (step : Pf Γ (successor i j) 0) : Pf Γ (port 0 0 T s' t' j j) (2^234) := by
  refine pad (withTagZero (P:=port 0 0 T s' t' j j) (d:=2^233+18) C.base
    (pad ni (by decide)) ((portDepth (k:=0) (k':=0) (by decide) (by decide) _ _ _ _ _).trans (by decide)) ?_) (by decide)
  intro m Δ f e c _ tc
  rw [portMap]
  refine portIntro (d:=2^233) (by decide) (by decide) ?_
  intro l Θ g r a b x ta tb v
  have k := Force.comp e r
  have F := C.map k
  have d := MP.Tag.mapTag r tc
  have n := MP.numMap k ni
  have u : Pf Θ (successor (g (f i)) (g (f j))) 0 := carry k step
  have left : Rejection.Term.SameLookup Θ (g (f s')) (g (f s)) a (g c) :=
    Lookup.boundTail F.base F.ground (pad F.left (by decide)) F.paid n u ta d
  have right : Rejection.Term.SameLookup Θ (g (f t')) (g (f t)) b (g c) :=
    Lookup.boundTail F.base F.ground (pad F.right (by decide)) F.paid n u tb d
  have mid := carry k p
  rw [portMap] at mid
  have a' := equalUse (F.dropVal (by decide) ta d left) v
  have b' := equalUse (portUse (by decide) (by decide) mid d d) a'
  exact pad (equalUse (F.liftVal (by decide) tb d right) b') (by decide)

theorem Push.transferAt (C : Push Γ U T h s t s' t')
    (u : Pf Γ (oldBound T s t z) 0) (nz : Pf Γ (number z) 512)
    (step : Pf Γ (successor z w) 0) (lt : Pf Γ (.mem i w) 0) :
    Pf Γ (port 0 0 T s' t' i i) (2^235) := by
  have a := C.map (Force.addContext Γ (empty i))
  have o := a.topPort (i:=i) (get List.mem_cons_self)
  refine pad (belowCases (P:=port 0 0 T s' t' i i) (d:=2^234+18) C.base C.ground nz step lt
    ((portDepth (k:=0) (k':=0) (by decide) (by decide) _ _ _ _ _).trans (by decide)) o ?_) (by decide)
  intro Δ f nj st below
  have v := carry f u
  rw [boundMap] at v
  rw [portMap]
  exact pad ((C.map f).predPort (oldBoundUse v below) nj st) (by decide)

theorem Push.transfer (C : Push Γ U T h s t s' t')
    (u : Pf Γ (oldBound T s t z) 0) (nz : Pf Γ (number z) 512)
    (step : Pf Γ (successor z w) 0) : Pf Γ (oldBound T s' t' w) (2^236) := by
  let P := HF.Formula.mem 0 w.succ
  have e := bind Γ P
  have p := carry e u
  rw [boundMap] at p
  have small := matchSize U T z w s' t'
  simp only [matchAt,depth_and] at small
  have r := (C.map e).transferAt (w:=w.succ) (i:=0) p (MP.numMap e nz)
    (carry e step) (get List.mem_cons_self)
  exact pad (Fits.all (Fits.imp (done r))
    (show depth (oldBound T s' t' w) ≤ 2^245 by omega)) (by decide)
end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignPushBound

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowShiftPush
section




/-! # Extending both stacks by the same bound value -/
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

open Strong (extra carry)
open Rejection.Trail (Fits done)
variable {w h s' t' : Fin n}

private theorem Push.shiftHead (C : Push Γ U T h s t s' t')
    (u : Pf Γ (headSlot head T s t z) 96) (nz : Pf Γ (number z) 512)
    (step : Pf Γ (successor z w) 0) :
    Pf Γ (headSlot head T s' t' w) (96 + 2^236) := by
  cases head
  · change Pf Γ (.imp .bot .bot) _
    change Pf Γ (.imp .bot .bot) _ at u
    exact pad u (by decide)
  let H := oldHead T s t z
  let i := Force.addContext Γ H
  have r := (C.map i).headPort (z:=z) (w:=w) (get List.mem_cons_self)
    (extra H nz) (extra H step)
  change Pf Γ (oldHead T s t z) _ at u
  change Pf Γ (oldHead T s' t' w) _
  exact r.inlineProof u

theorem Push.matching (C : Push Γ U T h s t s' t')
    (u : Pf Γ (matchingAt head U T N z s t) 0) (nz : Pf Γ (number z) 512)
    (step : Pf Γ (successor z w) 0) :
    Pf Γ (matchingAt head U T N w s' t') (2^236 + 192) := by
  obtain ⟨_,_,fr,bd,hd⟩ := matchingParts u
  let F := oldFree T s t N
  let B := oldBound T s t z
  have free := (C.map (Force.addContext Γ F)).free (N:=N) (get List.mem_cons_self)
  have bound := (C.map (Force.addContext Γ B)).transfer (z:=z) (w:=w)
    (get List.mem_cons_self) (extra B nz) (extra B step)
  have x : Pf Γ (oldFree T s' t' N) (72+2^236) := free.inlineProof fr
  have y : Pf Γ (oldBound T s' t' w) (96+2^236) := bound.inlineProof bd
  have r := C.shiftHead hd nz step
  have l := (done C.us').and ((done C.ut').and ((done x).and ((done y).and (done r))))
  unfold matchingAt
  exact pad (l ((matchingSize head U T N w s' t').trans (by decide))) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowShiftPush

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowShiftQuant
section




/-! # Quantifier rows for both unary scope changes -/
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

open Search.Reflection.Operation.Forward.Joint (adjoinF)
open MP.Witness.Reach (Base)
open HistoryAgreement.Graph (Ground)
open Strong (carry)
open Source.Forcing.Arithmetic.Test (numeralF pairF)
variable {v w l r y : Fin n} {k : Nat}

theorem matchingUnder (A : Base Γ) (G : Ground Γ U)
    (add : Order.closed n adjoinF ∈ Γ)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (nz : Pf Γ (number z) 512) (step : Pf Γ (successor z w) 0)
    (parent : Pf Γ (matchingAt head U T N z s t) 0)
    (child : Pf Γ (matching head true U T D N w x y) d) :
    Lift.Under Γ U D s t x y (max d (2^236+192)+10) := by
  intro m Δ f e h s' t' hs left right us' ut'
  have old := carry e parent
  rw [matchingAtMap] at old
  obtain ⟨us,ut,_⟩ := matchingParts old
  have u := carry e terms
  rw [Line.rename_comp,SetArithmetic.two_map] at u
  have C : Push Δ (f U) (f T) h (f s) (f t) s' t' :=
    ⟨A.map e,G.map e,DecoderArithmetic.Values.closedMap e add,u,
      pad us (by decide),pad ut (by decide),us',ut',hs,left,right⟩
  have c := carry e child
  rw [matchingMap] at c
  exact matchingUse c (C.matching (w:=f w) old (MP.numMap e nz) (carry e step))

private theorem stepCost (d h k : Nat) (b : h+240 ≤ k) :
    max (max d (2^236+192)+10) (2^232) + h + 10 ≤ max d (2^236)+k := by omega

theorem matchingQuant (hk : k = 9 ∨ k = 10) (A : Base Γ) (G : Ground Γ U)
    (add : Order.closed n adjoinF ∈ Γ)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (nz : Pf Γ (number z) 512) (step : Pf Γ (successor z w) 0)
    (na : Pf Γ (number a) 512) (nl : Pf Γ (number l) 512) (nx : Pf Γ (number x) 512)
    (tag : Pf Γ (numeralF l k) 0) (outer : Pf Γ (pairF l x a) 0)
    (nb : Pf Γ (number b) 512) (nr : Pf Γ (number r) 512) (ny : Pf Γ (number y) 512)
    (label : Pf Γ (numeralF r k) 0) (other : Pf Γ (pairF r y b) 0)
    (child : Pf Γ (matching head true U T D N w x y) d) :
    Pf Γ (matching head true U T D N z a b) (max d (2^236)+120000) := by
  refine pad (matchingIntro (d:=max (max d (2^236+192)+10) (2^232) + 100000)
    ?_) (stepCost _ _ _ (by decide))
  intro m Δ f e s t p
  obtain ⟨us,ut,_⟩ := matchingParts p
  have u := carry e terms
  rw [Line.rename_comp,SetArithmetic.two_map] at u
  have c := carry e child
  rw [matchingMap] at c
  have lift : Lift.Under Δ (f U) (f D) s t (f x) (f y) (max d (2^236+192)+10) :=
    matchingUnder (w:=f w) (A.map e) (G.map e) (DecoderArithmetic.Values.closedMap e add)
    u (MP.numMap e nz) (carry e step) p c
  rcases hk with rfl|rfl
  · exact Lift.allLaw (A.map e) (G.map e) (pad us (by decide)) (pad ut (by decide))
      (MP.numMap e na) (MP.numMap e nl) (MP.numMap e nx)
      (MP.Tag.mapLit e tag) (MP.Tag.mapPair e outer)
      (MP.numMap e nb) (MP.numMap e nr) (MP.numMap e ny)
      (MP.Tag.mapLit e label) (MP.Tag.mapPair e other) lift
  exact Lift.someLaw (A.map e) (G.map e) (pad us (by decide)) (pad ut (by decide))
    (MP.numMap e na) (MP.numMap e nl) (MP.numMap e nx)
    (MP.Tag.mapLit e tag) (MP.Tag.mapPair e outer)
    (MP.numMap e nb) (MP.numMap e nr) (MP.numMap e ny)
    (MP.Tag.mapLit e label) (MP.Tag.mapPair e other) lift

theorem scannedQuant (hk : k = 9 ∨ k = 10) (A : Base Γ) (G : Ground Γ U)
    (add : Order.closed n adjoinF ∈ Γ)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (nz : Pf Γ (number z) 512) (step : Pf Γ (successor z w) 0)
    (na : Pf Γ (number a) 512) (nl : Pf Γ (number l) 512) (nx : Pf Γ (number x) 512)
    (tag : Pf Γ (numeralF l k) 0) (outer : Pf Γ (pairF l x a) 0)
    (nb : Pf Γ (number b) 512) (nr : Pf Γ (number r) 512) (ny : Pf Γ (number y) 512)
    (label : Pf Γ (numeralF r k) 0) (other : Pf Γ (pairF r y b) 0)
    (child : Pf Γ (scanned head true U T D N w x y) d) :
    Pf Γ (scanned head true U T D N z a b) (max d (2^236)+120000) := by
  cases head
  · exact matchingQuant (head:=false) hk A G add terms nz step nb nr ny label other
      na nl nx tag outer child
  exact matchingQuant (head:=true) hk A G add terms nz step na nl nx tag outer
    nb nr ny label other child

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowShiftQuant

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTableBinderCell
section





/-! # A quantifier introduction in the semantic comparison table

The filtered table also requires a proof that the output lies outside
the excluded implication rows. Both quantifier opcodes differ from
that of implication.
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
variable {B : SortContext sig} {n m j op d e : Nat} {Γ : List (HF.Formula n)}
  {t : Stage B m} {f : Fin m → Fin n} {L R a b x y z : Fin n}
  {α β γ : E} {p q : P}
  {u : Nat} {Δ : List (HF.Formula u)} {g : Fin n → Fin u}
variable {U T D N l M c v h i : Fin n}

open Recognize (site)
open Strong (ap get carry extra)
variable {ρ : Fin 17 → Fin n} {form : Bool} {w r : Fin n}

open DecoderArithmetic.Values (num)
variable {μ : Mode n}

variable {k K H : Fin n}

def Mode.binderPrice (μ : Mode n) :=
  match μ with
  | .subst .. | .one .. => 2^236 + 300000
  | .inst .. => 2^232 + 300000

@[simp] theorem Mode.binderPrice_lift (g : Fin n → Fin u) (μ : Mode n) :
    (μ.lift g).binderPrice = μ.binderPrice := by
  cases μ <;> rfl

theorem Live.binderCell (run : Live Γ t f ρ μ z) (stable : μ.Stable Γ ρ)
    (step : Pf Γ (successor z w) 0) (tag : Pf Γ (numeralF k op) 0)
    (hk : op = 9 ∨ op = 10)
    (nk : Pf Γ (number k) 512) (na : Pf Γ (number a) 512) (nx : Pf Γ (number x) 512)
    (nb : Pf Γ (number b) 512) (ny : Pf Γ (number y) 512)
    (left : Pf Γ (pairF k a b) 0) (right : Pf Γ (pairF k x y) 0)
    (child : Pf Γ (μ.cell ρ true w a x) 0) :
    Pf Γ (μ.cell ρ true z b y) μ.binderPrice := by
  have A := run.base
  have G := run.ground
  have terms := Refl.terms run.scope
  have nz : Pf Γ (number z) 512 := run.pos.numeric.enlarge (by decide) le_rfl
  cases μ with
  | subst N V =>
    have u := Row.Unary.Subst.stepQuant (N:=N) (v:=V)
      (D:=ρ (site 3)) (d:=0) hk A G run.paid.adjoin terms nz step
      nb nk na tag left ny nk nx tag right child
    exact pad u (by change _ ≤ 2^236+300000; decide)
  | one head N =>
    have u := Row.Unary.Alignment.scannedQuant (head:=head) (N:=N)
      (D:=ρ (site 3)) (d:=0) hk A G run.paid.adjoin terms nz step
      nb nk na tag left ny nk nx tag right child
    exact pad u (by change _ ≤ 2^236+300000; decide)
  | inst erase insert S P C =>
    have h : Pf Γ (Alignment.entry erase insert true
        (ρ (site 2)) (ρ (site 4)) (ρ (site 3)) S P C w a x) 0 := child
    have u := Alignment.stepQuant hk A G run.paid.adjoin
      (run.paid.tests _ List.mem_cons_self) terms stable nz step
      nb nk na tag left ny nk nx tag right (Alignment.entryRow h)
    cases erase
    · exact pad u (by change _ ≤ 2^232+300000; decide)
    obtain ⟨_,_,_,_,_,_,_,_,data⟩ := run.table
    obtain ⟨_,_,path⟩ := data
    have gone := path.noTag (z:=z) (b:=y) (contextAt run.scope) (by omega)
      (by omega) tag left
    have sm := Strong.fit ((Alignment.entrySize true insert true (ρ (site 2)) (ρ (site 4))
      (ρ (site 3)) S P C z b y).trans (by decide))
    exact pad (u.andI gone sm) (by change _ ≤ 2^232+300000; decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTableBinderCell

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTableBinder
section



/-! # Reading the child and writing the two prefixed formulas for a binder -/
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
variable {B : SortContext sig} {n m j op d e : Nat} {Γ : List (HF.Formula n)}
  {t : Stage B m} {f : Fin m → Fin n} {L R a b x y z : Fin n}
  {α β γ : E} {p q : P}
  {u : Nat} {Δ : List (HF.Formula u)} {g : Fin n → Fin u}
variable {U T D N l M c v h i : Fin n}

open Recognize (site)
open Strong (ap get carry extra)
variable {ρ : Fin 17 → Fin n} {form : Bool} {w r : Fin n}

open DecoderArithmetic.Values (num)
variable {μ : Mode n}

variable {k K H : Fin n}

private theorem lowerVar (r : Tree Γ t.slots f t.reg (.var j) a 3) :
    Tree Γ t.slots f t.reg (.var j) a 2 := by
  cases r with
  | reg i nx => exact .reg i nx

/-- Introduce the actual code of the new formula and its exact pair equation
as local hypotheses. The arithmetic graph and the semantic rule share this code. -/
private theorem atPair (A : Base Γ) (l : Tree Γ t.slots f t.reg (.var 20) k 3)
    (r : Tree Γ t.slots f t.reg (.var j) a 3)
    (body : ∀ {u : Nat} {Δ : List (HF.Formula u)} {g : Fin n → Fin u},
      Force.extend g Γ Δ → ∀ b, Tree Δ t.slots (g ∘ f) t.reg (pair (.var 20) (.var j)) b 3 →
      Pf Δ (pairF (g k) (g a) b) 0 → Fits Δ (t.view (g ∘ f) p) d) :
    Fits Γ (t.view f p) (d+3400) := by
  intro size
  let R := t.view f p
  let N := R.imp .bot
  let s := Force.addContext Γ N
  have o : Pf (N::Γ) .bot (d+3301) := by
    refine join (d:=d+1) (A.map s) (AddSeed.extra N l.numeric) (AddSeed.extra N r.numeric) ?_
    intro Δ e nb eq
    let w := Force.comp s e
    have tr : Tree Δ t.slots ((Fin.succ ∘ id) ∘ f) t.reg (pair (.var 20) (.var j)) 0 3 :=
      .node (AddSeed.pad nb (by decide)) (AddSeed.pad eq (by decide))
        ((lowerVar l).map w) ((lowerVar r).map w)
    have q := body w 0 tr (eq.enlarge (by decide) le_rfl)
    have no := carry e (get (Γ:=N::Γ) (p:=N) (d:=0) List.mem_cons_self)
    unfold N R at no
    rw [rename,rename,Stage.view,Line.rename_comp] at no
    exact ap no (q (by rw [Stage.view,depth_rename] at size ⊢; exact size))
  apply o.impI.classical.enlarge _ (by omega)
  change depth R ≤ _ at size
  simp only [price,Strong.K,N,depth]
  omega

private def binderResult := Stage.Clause.hit 1 (pair (.var 20) (.var 16)) (pair (.var 20) (.var 18))
private def binderTail := P.imp (row 1 (plus (.var 15) (.lit 1)) (.var 16) (.var 18)) binderResult
private def finishCost (μ : Mode n) := max μ.binderPrice (2^231)+2^224+2^220+12000

private theorem Live.emitBinder (run : Live Γ t f ρ μ z)
    (a₀ : Tree Γ t.slots f t.reg (.var 16) a 3)
    (x₀ : Tree Γ t.slots f t.reg (.var 18) x 3)
    (k₀ : Tree Γ t.slots f t.reg (.var 20) k 3)
    (stable : μ.Stable Γ ρ) (hk : op = 9 ∨ op = 10) (tag : Pf Γ (numeralF k op) 0)
    (step : Pf Γ (successor z w) 0)
    (child : Pf Γ (μ.cell ρ true w a x) 0)
    (b₀ : Tree Γ t.slots f t.reg (pair (.var 20) (.var 16)) b 3)
    (y₀ : Tree Γ t.slots f t.reg (pair (.var 20) (.var 18)) y 3)
    (left : Pf Γ (pairF k a b) 0) (right : Pf Γ (pairF k x y) 0) :
    Fits Γ (t.view f binderResult) (finishCost μ) := by
  have W := run.binderCell stable step tag hk
    (k₀.numeric.enlarge (by decide) le_rfl)
    (a₀.numeric.enlarge (by decide) le_rfl)
    (x₀.numeric.enlarge (by decide) le_rfl)
    (b₀.numeric.enlarge (by decide) le_rfl)
    (y₀.numeric.enlarge (by decide) le_rfl) left right child
  exact run.hit (form:=true) (d:=μ.binderPrice) b₀ y₀
    ⟨show 20 ≠ (11:Nat) by decide,show 16 ≠ (11:Nat) by decide⟩
    ⟨show 20 ≠ (11:Nat) by decide,show 18 ≠ (11:Nat) by decide⟩ W

private theorem Live.rightBinder (run : Live Γ t f ρ μ z)
    (a₀ : Tree Γ t.slots f t.reg (.var 16) a 3)
    (x₀ : Tree Γ t.slots f t.reg (.var 18) x 3)
    (k₀ : Tree Γ t.slots f t.reg (.var 20) k 3)
    (stable : μ.Stable Γ ρ) (hk : op = 9 ∨ op = 10) (tag : Pf Γ (numeralF k op) 0)
    (step : Pf Γ (successor z w) 0)
    (child : Pf Γ (μ.cell ρ true w a x) 0)
    (b₀ : Tree Γ t.slots f t.reg (pair (.var 20) (.var 16)) b 3)
    (left : Pf Γ (pairF k a b) 0) :
    Fits Γ (t.view f binderResult) (finishCost μ+3400) := by
  refine atPair (t:=t) (d:=finishCost μ) (p:=binderResult) run.base k₀ x₀ ?_
  intro u Δ g e y y₀ right
  have child' := carry e child
  rw [Mode.cellMap] at child'
  have step' : Pf Δ (successor (g z) (g w)) 0 := carry e step
  have act := (run.map e).emitBinder (a₀.map e) (x₀.map e) (k₀.map e)
    (stable.map e) hk (MP.Tag.mapLit e tag) step' child' (b₀.map e) y₀
    (MP.Tag.mapPair e left) right
  rw [finishCost,Mode.binderPrice_lift] at act
  exact act

private theorem Live.outputBinder (run : Live Γ t f ρ μ z)
    (a₀ : Tree Γ t.slots f t.reg (.var 16) a 3)
    (x₀ : Tree Γ t.slots f t.reg (.var 18) x 3)
    (k₀ : Tree Γ t.slots f t.reg (.var 20) k 3)
    (stable : μ.Stable Γ ρ) (hk : op = 9 ∨ op = 10) (tag : Pf Γ (numeralF k op) 0)
    (step : Pf Γ (successor z w) 0)
    (child : Pf Γ (μ.cell ρ true w a x) 0) :
    Fits Γ (t.view f binderResult) (finishCost μ+3400+3400) := by
  refine atPair (t:=t) (d:=finishCost μ+3400) (p:=binderResult) run.base k₀ a₀ ?_
  intro u Δ g e b b₀ left
  have child' := carry e child
  rw [Mode.cellMap] at child'
  have step' : Pf Δ (successor (g z) (g w)) 0 := carry e step
  have act := (run.map e).rightBinder (a₀.map e) (x₀.map e) (k₀.map e)
    (stable.map e) hk (MP.Tag.mapLit e tag) step' child' b₀ left
  rw [finishCost,Mode.binderPrice_lift] at act
  exact act

private def premiseCost (μ : Mode n) := max (finishCost μ+3400+3400) (2^232+25000)+6

private theorem Live.successorBinder (run : Live Γ t f ρ μ z)
    (a₀ : Tree Γ t.slots f t.reg (.var 16) a 3)
    (x₀ : Tree Γ t.slots f t.reg (.var 18) x 3)
    (k₀ : Tree Γ t.slots f t.reg (.var 20) k 3)
    (stable : μ.Stable Γ ρ) (hk : op = 9 ∨ op = 10) (tag : Pf Γ (numeralF k op) 0)
    (nw : AddSeed.Pf Γ (number w) 512) (step : Pf Γ (successor z w) 0) :
    Fits Γ (t.view f binderTail) (premiseCost μ) := by
  refine run.premise (p:=binderResult) (d:=finishCost μ+3400+3400) true
    (Input.next run.pos nw step) (Input.reg a₀ (by decide)) (Input.reg x₀ (by decide)) ?_
  intro Δ e child
  exact (run.keep e).outputBinder (a₀.map e) (x₀.map e) (k₀.map e)
    (stable.keep e) hk (MP.Tag.mapLit e tag) (carry e step) child

private theorem Live.tagBinder (run : Live Γ t f ρ μ z)
    (a₀ : Tree Γ t.slots f t.reg (.var 16) a 3)
    (x₀ : Tree Γ t.slots f t.reg (.var 18) x 3)
    (k₀ : Tree Γ t.slots f t.reg (.var 20) k 3)
    (stable : μ.Stable Γ ρ) (hk : op = 9 ∨ op = 10) (tag : Pf Γ (numeralF k op) 0) :
    Fits Γ (t.view f binderTail) (premiseCost μ+1600) := by
  intro size
  let i := Force.addContext Γ (number z)
  have h : Pf (number z :: Γ) (t.view f binderTail) (premiseCost μ+1000) := by
    refine Trail.nextNumber (d:=premiseCost μ) (run.base.map i)
      (AddSeed.get List.mem_cons_self) size ?_
    intro u Δ g e w nw step
    let E := Force.comp i e
    have act := (run.map E).successorBinder (a₀.map E) (x₀.map E) (k₀.map E)
      (stable.map E) hk (MP.Tag.mapLit E tag) (AddSeed.pad nw (by decide))
      (step.enlarge (by decide) le_rfl)
    simp only [premiseCost,finishCost,Mode.binderPrice_lift] at act
    rw [Stage.view,Line.rename_comp]
    exact act (by rw [Stage.view,depth_rename] at size ⊢; exact size)
  exact pad (h.inlineProof (run.pos.numeric.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl))
    (by omega)

theorem Live.binder (run : Live Γ t f ρ μ z)
    (a₀ : Tree Γ t.slots f t.reg (.var 16) a 3)
    (x₀ : Tree Γ t.slots f t.reg (.var 18) x 3)
    (k₀ : Tree Γ t.slots f t.reg (.var 20) k 3)
    (stable : μ.Stable Γ ρ) :
    Fits Γ (t.view f Stage.Clause.binder) μ.cap := by
  refine (rangeOf (t:=t) (p:=binderTail) (d:=premiseCost μ+1600) run.base k₀
    8 11 (by decide) (by decide) ?_).pad (by
      cases μ <;> simp only [premiseCost,finishCost,Mode.cap,Mode.binderPrice] <;> decide)
  intro Δ e m lo hi tag
  exact (run.keep e).tagBinder (a₀.map e) (x₀.map e) (k₀.map e)
    (stable.keep e) (by omega) tag

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTableBinder

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTableAll
section




/-! # All nine comparison rules in a shared table -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction
open MatrixEval (P)
open Trail (Stage Fits)
open Calc (Tree)
open Recognize (site)

variable {B : SortContext sig} {n m : Nat} {Γ : List (HF.Formula n)}
  {t : Stage B m} {f : Fin m → Fin n} {ρ : Fin 17 → Fin n} {μ : Mode n}
  {L R l M c v : Fin n} {p : P}

theorem Live.shared (rules : ShortRules)
    (scope : Force.extend ρ seeded Γ) (paid : Paid Γ additional)
    (out : Output Γ t f L R l M c v) (radius : Tree Γ t.slots f t.reg (.var 14) R 3)
    (data : μ.Holds Γ ρ l M v) (stable : μ.Stable Γ ρ) :
    Stage.Shared Γ t f L μ.cap := by
  have both (flag : Bool) : Stage.Test Γ t f L
      (Stage.Clause.hit 1 (constantExpr flag) (constantExpr flag)) μ.cap := by
    intro w Δ g e z a b x y k hz _ _ _ _ _
    have i := Force.comp scope e
    have s := atSix (out.map e) (radius.map e) (contextAt i) (decoderGround.map i)
      (data.contents.map e) z a b x y k hz
    exact (s.constant flag).pad μ.room
  have useRule {p : P} (run : SixOperands p) : Stage.Test Γ t f L p μ.cap :=
    Live.launch scope paid out radius data stable run
  refine ⟨?_,useRule ?_,both false,both true,useRule ?_,useRule ?_,useRule ?_,
    useRule ?_,useRule ?_⟩
  · intro w Δ g e z a b x y k hz ha hb hx hy hk
    exact (boundRule scope paid out radius data.contents e z a b x y k hz ha hb hx hy hk).pad μ.room
  · exact fun r a _ x _ _ _ => (rules.app r a x).pad (Mode.room _)
  · exact fun r a b x y _ _ => (rules.relation r a b x y).pad (Mode.room _)
  · exact fun r a b x y _ _ => (rules.equality r a b x y).pad (Mode.room _)
  · exact fun r a _ x _ _ _ => (rules.negation r a x).pad (Mode.room _)
  · exact fun r a b x y k _ => (r.binary a b x y k).pad (Mode.room _)
  · exact fun r a _ x _ k s => r.binder a x k s

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTableAll

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowShiftApplication
section



/-! # The parent application returns the very value of its child

The recursive test for a coded application is satisfied by the specified
child. This is the converse of the projection used by substitution.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Term
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (tagged numeralF pairF)
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf pad get ap extra carry fit room bind)
open GuardRewrite.Lookup (original originalDepth tripleDepth)
open DecoderLookup (iffF iffDepth child childDepth)
open HistoryAgreement.Graph (Ground originalView originalViewDepth)
open MP.Witness.Reach (Base)
open private Line.rename_and Line.rename_comp Line.rename_ex Line.rename_num Line.rename_pair
  from Hub.ClassCost
open private appRows childSyntax lessChild from Hub.CodeRowUnaryLookupTag
open private useChild from Hub.CodeRowDecoderWitness
open Probe.Logic.Special.Alignment (Application)
open Trail (Fits done)
variable {n d : Nat} {Γ : List (HF.Formula n)} {U T x a b σ L : Fin n}

private theorem explicitChild (A : Base Γ) (c : Application Γ a b) :
    Pf Γ (rename (two a b) child) (2^227) := by
  obtain ⟨r,z,na,nb,nr,tag,zero,eq⟩ := c
  have vars : Fits Γ (appRows a b) 72 := by
    apply Fits.some z
    rw [Line.rename_ex]
    apply Fits.some r
    rw [Line.rename_comp,Line.rename_and,Line.rename_and,Line.rename_pair]
    simp only [tagged,Line.rename_ex,Line.rename_and,Line.rename_num,Line.rename_pair]
    exact (done zero).and ((done eq).and (done tag))
  rw [childSyntax]
  have out := (done (lessChild A na nr tag zero eq)).and ((done nb).and vars)
  exact pad (out (by rw [←childSyntax,depth_rename,childDepth];decide)) (by decide)

private theorem fromChildAt (A : Base Γ) (G : Ground Γ U)
    (tb : Pf Γ (GuardRewrite.Lookup.table L U) 512)
    (h : Pf Γ (rename (two U T) Line.termsF) 8192) (live : Pf Γ (.mem σ U) 8192)
    (na : Pf Γ (number a) 512) (nb : Pf Γ (number b) 512)
    (ch : Pf Γ (rename (two a b) child) 0)
    (row : Pf Γ (tripleF T b σ x) 0) : Pf Γ (tripleF T a σ x) (2^230) := by
  have v := equation A G tb h live nb x
  have l := decode A G h live nb x
  have s := originalViewDepth U σ b x
  have w : price (iffF (tripleF T b σ x) (originalView U σ b x)) ≤ Strong.K :=
    fit (by rw [iffDepth,tripleDepth];omega)
  have r : price (iffF (tripleF T b σ x) (original.satF U σ b x)) ≤ Strong.K :=
    fit (by rw [iffDepth,tripleDepth,originalDepth];decide)
  have y := useChild ch ((ap (v.left w) row).left (fit (s.trans (by decide)))) (ap (l.left r) row)
  have p := equation A G tb h live na x
  have u := originalViewDepth U σ a x
  exact pad (ap (p.right (fit (by simp only [depth_and,depth,tripleDepth];omega))) (y (u.trans (by decide)))) (by decide)

theorem parentTriple (A : Base Γ) (G : Ground Γ U)
    (h : Pf Γ (rename (two U T) Line.termsF) 8192) (live : Pf Γ (.mem σ U) 8192)
    (c : Application Γ a b) (row : Pf Γ (tripleF T b σ x) 0) :
    Pf Γ (tripleF T a σ x) (2^232) := by
  have w : LookupRules := ⟨fun g a h => readLookup g a h,
    fun g a b u v h => writeLookup g a b u v h⟩
  refine pad (withLookup (d:=2^231) w G (by rw [tripleDepth];decide) ?_) (by decide)
  intro m Δ f e L tb
  have h' := carry e h
  rw [Line.rename_comp,SetArithmetic.two_map] at h'
  rw [tripleMap]
  have y := carry e row
  rw [tripleMap] at y
  let P := rename (two (f a) (f b)) child
  have B := A.map e
  have k := Force.addContext Δ P
  have z := explicitChild B (c.map e)
  obtain ⟨_,_,na,nb,_⟩ := c.map e
  have step := fromChildAt (a:=f a) (b:=f b) (B.map k) ((G.map e).map k)
    (extra _ tb) (extra _ h') (extra _ (carry e live)) (extra _ na) (extra _ nb)
    (get List.mem_cons_self) (extra _ y)
  exact pad (step.inlineProof z) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Term
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowShiftApplication
