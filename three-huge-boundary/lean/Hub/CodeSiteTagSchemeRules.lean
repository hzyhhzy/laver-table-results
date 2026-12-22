import Hub.CodeSiteTagReport
import Hub.CodeRowShiftRead
import Hub.CodeRowLogicMissingIndex
import Hub.CodeRowLogicVacuous
import Hub.CodeRowLogicSpecialKind
import Hub.CodeSitePositiveWitness
import Hub.CodeRowBinderAlignPush
import Hub.CodeRowUnaryLookupTag

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeRules
section




/-! # Independent finite deductions for the two variable schemas

The first four clauses check transfer of an open formula at arbitrary
binder depth. The last three certify sentences for every assignment.
Quantification over the decoder's numbers takes place inside the
deduction. Only the choice between the two shifts is external.
-/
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

open Trail (Fits Stage Small)
open MatrixEval.RejectPath
open MatrixEval.RejectPath.TheoryCode (eqAt memAt allAt sepAt collAt)
open MatrixEval (E op)
open MatrixEval.Coding (pair)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
variable {G : HF.Formula 1} {Λ : List (HF.Formula 0)} {S : Fin 6 → Fin n}
    {L R c : Fin n}

def testBody (k : Nat) (h : E) := MatrixEval.Table.row 0 (pair (.lit k) (pair (.var 15) h))
def guardBody (x : E) : MatrixEval.P := .lt (MatrixEval.Table.plus (MatrixEval.Table.plus (.var 15) (.var 16)) x) (.var 14)
def writeBody (k : Nat) (x y : E) : MatrixEval.P :=
  .imp (guardBody x) (.imp (guardBody y) (testBody k (.var 16) x y))

def baseTest (k : Nat) := writeBody k (.lit 0) (.lit 0)
def atomsTest (k : Nat) : MatrixEval.P :=
  let slot := TheoryCode.slots (.var 15) (.lit k) (.var 16)
  .imp (slot (.var 17) (.var 18)) (.imp (slot (.var 19) (.var 20))
    (.both (writeBody k (eqAt (.var 17) (.var 19)) (eqAt (.var 18) (.var 20)))
      (writeBody k (memAt (.var 17) (.var 19)) (memAt (.var 18) (.var 20)))))
def binaryTest (k : Nat) : MatrixEval.P :=
  .imp (testBody k (.var 16) (.var 17) (.var 18))
    (.imp (testBody k (.var 16) (.var 19) (.var 20))
      (writeBody k (op 7 (.var 17) (.var 19)) (op 7 (.var 18) (.var 20))))
def quantTest (k : Nat) : MatrixEval.P :=
  .imp (testBody k (MatrixEval.Table.plus (.var 16) (.lit 1)) (.var 17) (.var 18))
    (writeBody k (allAt (.var 17)) (allAt (.var 18)))
def grammar (k : Nat) : MatrixEval.P :=
  .both (baseTest k) (.both (atomsTest k) (.both (binaryTest k) (quantTest k)))

def testAxiom (h x : E) := MatrixEval.Table.row 1 h x (.lit 0)
def writeAxiom (x : E) : MatrixEval.P :=
  .imp (.lt (MatrixEval.Table.plus (.var 15) x) (.var 14)) (testAxiom (.var 15) x)

def sepTest : MatrixEval.P :=
  .imp (testBody 0 (.lit 0) (.var 16) (.var 16)) (writeAxiom (sepAt (.var 16)))
def collTest : MatrixEval.P :=
  .imp (testBody 1 (.lit 0) (.var 16) (.var 17)) (writeAxiom (collAt (.var 16) (.var 17)))
def closeTest : MatrixEval.P :=
  .imp (testAxiom (MatrixEval.Table.plus (.var 15) (.lit 1)) (.var 16)) (writeAxiom (allAt (.var 16)))

def Branch (G : HF.Formula 1) (Λ : List (HF.Formula 0)) (p : Nat → MatrixEval.P) : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {S : Fin 6 → Fin n}
    {L r R l M c v : Fin n}, Active Γ G Λ S L r R l M c v →
    ∀ ρ : Fin 12 → Fin n, Probe.Logic.stage.Limit ρ L → ∀ k : Bool,
    Stage.Test Γ runner (slots ρ r l c M) L (p (if k then 1 else 0)) (2^241)

def Clause (G : HF.Formula 1) (Λ : List (HF.Formula 0)) (p : MatrixEval.P) : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {S : Fin 6 → Fin n}
    {L r R l M c v : Fin n}, Active Γ G Λ S L r R l M c v →
    ∀ ρ : Fin 12 → Fin n, Probe.Logic.stage.Limit ρ L →
    ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → ∀ x y z,
    Small Δ (g L) x 0 → Small Δ (g L) y 0 → Small Δ (g L) z 0 →
    Fits Δ (((runner.push 15).two 16 17).view
      (Stage.args2 (Fin.cases x (g ∘ slots ρ r l c M)) y z) p) (2^241)

structure Rules (G : HF.Formula 1) (Λ : List (HF.Formula 0)) : Prop where
  bottom : Branch G Λ baseTest
  atoms : Branch G Λ atomsTest
  binary : Branch G Λ binaryTest
  quant : Branch G Λ quantTest
  sep : Clause G Λ sepTest
  collect : Clause G Λ collTest
  close : Clause G Λ closeTest

private theorem grammarChecks (hyp : Rules G Λ)
    (a : Active Γ G Λ S L r R l M c v) (ρ : Fin 12 → Fin n)
    (lim : Probe.Logic.stage.Limit ρ L) (k : Bool) :
    Fits Γ (runner.view (slots ρ r l c M) (TheoryCode.rules (if k then 1 else 0))) (2^241+120) := by
  have b : Stage.Test Γ runner (slots ρ r l c M) L (grammar (if k then 1 else 0)) (2^241+72) :=
    Stage.Test.both (hyp.bottom a ρ lim k) (Stage.Test.both (hyp.atoms a ρ lim k)
      (Stage.Test.both (hyp.binary a ρ lim k) (hyp.quant a ρ lim k)))
  have li : runner.Limit (slots ρ r l c M) L := (((lim.push r 14).push l 2).push c 3).push M 4
  exact Stage.sixChecks (p:=grammar (if k then 1 else 0)) li b

private theorem closeChecks (hyp : Rules G Λ)
    (a : Active Γ G Λ S L r R l M c v) (ρ : Fin 12 → Fin n)
    (lim : Probe.Logic.stage.Limit ρ L) :
    Fits Γ (runner.view (slots ρ r l c M) TheoryCode.closeRules) (2^241+72) := by
  have li : runner.Limit (slots ρ r l c M) L := (((lim.push r 14).push l 2).push c 3).push M 4
  let p : MatrixEval.P := .both sepTest (.both collTest closeTest)
  refine Stage.bounded (j:=15) (p:=.all 16 (.all 17 p)) (d:=2^241+64) li ?_
  intro m Δ g e x hx
  refine Stage.twice (i:=16) (j:=17) (p:=p) (d:=2^241+48) ((li.map g).push x 15) ?_
  intro l' Ξ h b y z hy hz
  have f := Force.comp e b
  have w : h ∘ Fin.cases x (g ∘ slots ρ r l c M) =
      Fin.cases (h x) ((h ∘ g) ∘ slots ρ r l c M) := funext (Fin.cases rfl fun _ => rfl)
  rw [w]
  exact Stage.both (hyp.sep a ρ lim f (h x) y z (hx.map b) hy hz)
    (Stage.both (hyp.collect a ρ lim f (h x) y z (hx.map b) hy hz)
      (hyp.close a ρ lim f (h x) y z (hx.map b) hy hz))

theorem Rules.checks (hyp : Rules G Λ) : Checks G Λ := by
  intro n Γ S L r R l M c v a ρ lim
  exact (Stage.both (grammarChecks hyp a ρ lim false)
    (Stage.both (grammarChecks hyp a ρ lim true) (closeChecks hyp a ρ lim))).pad (by decide)

theorem Rules.theory (hyp : Rules G Λ) {Ω : List (HF.Formula 1)}
    (inc : ∀ u ∈ Parse.extras, u ∈ Ω) (laws : ∀ u ∈ Λ, closedAtInput u ∈ Ω)
    (small : depth G ≤ 2^245) (k : Available G Λ) (p : adjoinF ∈ Λ)
    (h₁ : RawSeparate.sepF Probe.Logic.Finite.multipleTest ∈ Λ)
    (h₂ : RawSeparate.sepF Probe.Logic.Finite.productTest ∈ Λ)
    (h₃ : RawSeparate.sepF code ∈ Λ) :
    Pf (history (HistoryAgreement.background Ω) G)
      (rename (SetArithmetic.two 0 1) Line.theoryF) stageCost :=
  Prepared.Tag.theory inc laws small k p (finish hyp.checks h₁ h₂ h₃)

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeRules

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeWrite
section



/-! # Reading and writing the schema table at its actual scanner registers -/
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

open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open MatrixEval (E)
open Trail (Fits Stage)
open Probe.Calc (Tree avoids)
open Row.Rejection.Flag (Register)
open Probe.Logic.Special.Counter (Input Output Issue)
variable {G : HF.Formula 1} {Λ : List (HF.Formula 0)} {S : Fin 6 → Fin n}
    {L R c : Fin n} {C : SortContext sig} {st : Stage C m} {ρ : Fin m → Fin n}
    {α β γ : E}

structure Placed (Γ : List (HF.Formula n)) (G : HF.Formula 1) (Λ : List (HF.Formula 0))
    (S : Fin 6 → Fin n) (st : Stage C m) (ρ : Fin m → Fin n) (L r R l M c v : Fin n) : Prop
    extends Active Γ G Λ S L r R l M c v where
  lim : st.Limit ρ L
  top : Register st ρ 14 r
  len : Register st ρ 2 l
  val : Register st ρ 3 c
  factor : Register st ρ 4 M

theorem Active.place (a : Active Γ G Λ S L r R l M c v) {σ : Fin 12 → Fin n}
    (lim : Probe.Logic.stage.Limit σ L) :
    Placed Γ G Λ S runner (slots σ r l c M) L r R l M c v :=
  ⟨a,(((lim.push r 14).push l 2).push c 3).push M 4,
    ⟨.there (.there (.there .here)),rfl,rfl⟩,⟨.there (.there .here),rfl,rfl⟩,
    ⟨.there .here,rfl,rfl⟩,⟨.here,rfl,rfl⟩⟩

theorem Placed.map {o} {Θ : List (HF.Formula o)} {g : Fin n → Fin o}
    (a : Placed Γ G Λ S st ρ L r R l M c v) (e : Force.extend g Γ Θ) :
    Placed Θ G Λ (g ∘ S) st (g ∘ ρ) (g L) (g r) (g R) (g l) (g M) (g c) (g v) :=
  ⟨a.toActive.map e,a.lim.map g,a.top.map g,a.len.map g,a.val.map g,a.factor.map g⟩

theorem Placed.push (a : Placed Γ G Λ S st ρ L r R l M c v)
    (x : Fin n) (j : Nat) (hj : 15 ≤ j) :
    Placed Γ G Λ S (st.push j) (Fin.cases x ρ) L r R l M c v :=
  ⟨a.toActive,a.lim.push x j,a.top.push x (by omega),a.len.push x (by omega),
    a.val.push x (by omega),a.factor.push x (by omega)⟩

theorem Placed.read (a : Placed Γ G Λ S st ρ L r R l M c v)
    (inZ : Input Γ st ρ α z) (inX : Input Γ st ρ β x) (inY : Input Γ st ρ γ y)
    (sm : depth (st.view ρ (MatrixEval.Table.row (if form then 1 else 0) α β γ)) ≤ 2^245) :
    Pf (st.view ρ (MatrixEval.Table.row (if form then 1 else 0) α β γ) :: Γ)
       (row form (S 2) (S 4) (S 3) z x y) (2^232+25000) :=
  fromRow (form:=form) a.book.basis a.sheet.packed a.sheet.step a.sheet.nm
    a.len a.val a.factor inZ inX inY sm

theorem Active.issue (a : Active Γ G Λ S L r R l M c v)
    (p : Pf Γ (row form (S 2) (S 4) (S 3) z x y) d) :
    Issue Γ (if form then 1 else 0) z x y h l M v (max d (2^225)+3500) := by
  intro m Δ g i id r w s u B addr md low
  have t := carry i p
  rw [rowMap] at t
  let A := a.map i
  exact Table.write A.sheet.packed addr (Gate.baseContext A.book.basis A.book.ground) md low t

theorem Placed.output (a : Placed Γ G Λ S st ρ L r R l M c v) :
    Output Γ st ρ L R l M c v :=
  ⟨a.book.basis,a.lim,a.len,a.val,a.factor,AddSeed.pad a.sheet.nl (by decide),
    AddSeed.pad a.sheet.nm (by decide),AddSeed.pad a.sheet.nc (by decide),
    AddSeed.pad a.nL (by decide),a.sc,a.sheet.step,a.sheet.capacity⟩

theorem Placed.write (a : Placed Γ G Λ S st ρ L r R l M c v)
    (nh : AddSeed.Pf Γ (number h) 512)
    (tag : AddSeed.Pf Γ (numeralF h (if form then 1 else 0)) 24)
    (az : Tree Γ st.slots ρ st.reg α z 16)
    (aa : Tree Γ st.slots ρ st.reg β x 16) (ab : Tree Γ st.slots ρ st.reg γ y 16)
    (fz : avoids 11 α) (fa : avoids 11 β) (fb : avoids 11 γ)
    (lz : Pf Γ (.mem z R) e) (la : Pf Γ (.mem x r) e) (lb : Pf Γ (.mem y r) e)
    (p : Pf Γ (row form (S 2) (S 4) (S 3) z x y) d) :
    Fits Γ (st.view ρ (MatrixEval.Table.row (if form then 1 else 0) α β γ))
      (max (max d e) (2^231)+2^228) := by
  have f := a.box.plain a.book.basis la
  have g := a.box.plain a.book.basis lb
  exact (a.output.writeWide (by split <;> decide) nh tag az aa ab fz fa fb
    (pad lz (by omega)) f g (a.toActive.issue p)).pad (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeWrite

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeGuard
section




/-! # Bounds extracted from the two-term guards of the schema scanner -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open Strong (Pf get pad ap carry extra)
open MatrixEval (E)
open MatrixEval.Limited (wks)
open GraphKit (depth)
open MP.Witness.Reach (Base)
open Item1SchemaChallenge (sig)
open private Logic.Special.Counter.knownTree Logic.Special.Counter.amount from Hub.CodeRowLogicVacuous
variable {B : SortContext sig} {n m : Nat} {Γ : List (HF.Formula n)}
  {t : Trail.Stage B m} {f : Fin m → Fin n} {a b : E} {x y : Fin n}

/-- Each operand may be a 24-level tree. Specialising the proof of the
right operand uses the extra slot introduced by the left operand. -/
theorem Tree.read24 (A : Base Γ) (l : Tree Γ t.slots f t.reg a x 24)
    (r : Tree Γ t.slots f t.reg b y 24)
    (u : Pf Γ (t.view f (.lt a b)) 0) (sm : depth (t.view f (.lt a b)) ≤ 2^245) :
    Pf Γ (.mem x y) (2^233) := by
  let N := (HF.Formula.mem x y).imp .bot
  let e := Force.addContext Γ N
  have bad : Pf (N::Γ) .bot (25*2^228+500) := by
    have v := extra N u
    change Pf _ (test t.slots f (MatrixEval.Limited.compareAt t.reg a b true)) 0 at v
    change depth (test t.slots f (MatrixEval.Limited.compareAt t.reg a b true)) ≤ _ at sm
    rw [MatrixEval.Limited.compareAt] at v sm
    refine openBound (d:=25*2^228+260) v sm le_rfl ?_
    intro m₁ Δ g j₁ x' _ left tail size small
    refine openBound (d:=25*2^228+20) tail small le_rfl ?_
    intro m₂ Θ k j₂ y' _ right cmp size' _
    let j := Force.comp j₁ j₂
    let w := Force.comp e j
    have A' := A.map w
    rw [test,if_pos rfl,MatrixEval.Limited.prev,MatrixEval.Limited.top,Probe.less,Probe.ltAtMap] at cmp
    have raw := Probe.ltTo (x:=k x') (y:=y') A'.facts cmp.arithmetic
    have bound : Pf Θ (.mem (k x') y') (2^220) := raw.enlarge (by decide) le_rfl
    have lx := Logic.Special.Counter.knownTree l (Force.comp e j₁) (A.map (Force.comp e j₁)) t.slots
      (g ∘ f) t.reg x' (fun p => Unread.Reg.map p g) left size
    have hx : Pf Θ (.eq (k x') (k (g x))) (Logic.Special.Counter.amount 24) := carry j₂ lx
    let F : Fin (m+1) → Fin m₂ := k ∘ Fin.cases x' (g ∘ f)
    have hy := Logic.Special.Counter.knownTree r w A' t.slots.bind F (wks t.reg) y'
      (fun p => Unread.Reg.map (Unread.Reg.push (Unread.Reg.map p g) x') k) right size'
    have direct := ap (Order.AtRank.mem (by decide) A'.eq hx hy) bound
    have no : Pf Θ ((HF.Formula.mem (k (g x)) (k (g y))).imp .bot) 0 :=
      carry j (get List.mem_cons_self)
    exact pad (ap no direct) (by unfold Logic.Special.Counter.amount;decide)
  exact bad.impI.classical.enlarge (of_decide_eq_true rfl) (by decide)

theorem Tree.readWideAt {j k : Nat} (A : Base Γ) (l : Tree Γ t.slots f t.reg a x j)
    (r : Tree Γ t.slots f t.reg b y k)
    (u : Pf Γ (t.view f (.lt a b)) 0) (sm : depth (t.view f (.lt a b)) ≤ 2^245)
    (hj : j ≤ 24) (hk : k ≤ 24) : Pf Γ (.mem x y) (2^233) :=
  Tree.read24 A (l.raise hj) (r.raise hk) u sm

theorem Tree.readWide (A : Base Γ) (l : Tree Γ t.slots f t.reg a x 17)
    (r : Tree Γ t.slots f t.reg b y 17)
    (u : Pf Γ (t.view f (.lt a b)) 0) (sm : depth (t.view f (.lt a b)) ≤ 2^245) :
    Pf Γ (.mem x y) (2^233) :=
  Tree.readWideAt A l r u sm (by decide) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
end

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

open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open MatrixEval (E)
open Trail (Fits Stage)
open Probe.Calc (Tree avoids)
open Row.Rejection.Flag (Register)
open Probe.Logic.Special.Counter (Input Output Issue)
variable {G : HF.Formula 1} {Λ : List (HF.Formula 0)} {S : Fin 6 → Fin n}
    {L R c : Fin n} {C : SortContext sig} {st : Stage C m} {ρ : Fin m → Fin n}
    {α β γ : E}

open Probe.Logic.Special.Counter (chooseLabel)
open MatrixEval (E)
open MatrixEval.Coding (pair)
variable {goal : MatrixEval.P} {j : Nat} {o : Nat} {Θ : List (HF.Formula o)} {g : Fin n → Fin o}

/-- Any bound on a sum bounds both summands. -/
theorem Placed.sum (a : Placed Γ G Λ S st ρ L r R l M c v)
    (u : Tree Γ st.slots ρ st.reg α x 16)
    (w : Tree Γ st.slots ρ st.reg β y 16)
    (test : Pf Γ (st.view ρ (.lt (MatrixEval.Table.plus α β) (.var 14))) 0)
    (small : depth (st.view ρ (.lt (MatrixEval.Table.plus α β) (.var 14))) ≤ 2^245) :
    Pf Γ (.mem x r) (2^234) ∧ Pf Γ (.mem y r) (2^234) := by
  let P := andF (.mem x r) (.mem y r)
  let N := P.imp .bot
  let i := Force.addContext Γ N
  have denied : Pf (N :: Γ) .bot (2^233+2^226+3300) := by
    refine Probe.Logic.Special.Counter.add (d:=2^233+2^226) (a.book.basis.map i)
      (DecoderArithmetic.Values.num i u.numeric) (DecoderArithmetic.Values.num i w.numeric) ?_
    intro Θ e nz val
    let b := Force.comp i e
    let C := a.map b
    have s := carry b test
    rw [Stage.view,Line.rename_comp] at s
    have tr := Tree.add (AddSeed.pad nz (by decide)) (AddSeed.pad val (by decide))
      (u.map b) (w.map b)
    have head : Tree Θ st.slots (Fin.succ ∘ ρ) st.reg (.var 14) r.succ 17 :=
      .reg C.top (AddSeed.pad C.box.nr (by decide))
    have lt := Tree.readWide (t:=st) C.book.basis tr head s
      (by rw [Stage.view,depth_rename] at small ⊢; exact small)
    let Q := HF.Formula.mem (0 : Fin (n+1)) r.succ
    have h := Force.addContext Θ Q
    let F := (C.book.basis.map h).facts
    have nr := AddSeed.pad (DecoderArithmetic.Values.num h C.box.nr) (by decide : 0 ≤ 512)
    have nv := AddSeed.pad (DecoderArithmetic.Values.num h nz) (by decide : 0 ≤ 512)
    have plus := AddSeed.pad (AddSeed.extra Q val) (by decide : 0 ≤ 48)
    have l := MP.Strict.weakStrict F nv nr
      (DecoderArithmetic.Commutative.firstSum F.data F.compare F.difference plus) (AddSeed.get (d:=0) List.mem_cons_self)
    have r' := MP.Strict.weakStrict F nv nr
      (DecoderArithmetic.Commutative.secondSum F.data F.compare F.left F.addInd F.ind F.difference plus)
      (AddSeed.get (d:=0) List.mem_cons_self)
    have out : Pf (Q :: Θ) (rename Fin.succ P) (2^225) := by
      simp only [P,Line.rename_and,rename]
      apply (l.andI r' (of_decide_eq_true rfl)).enlarge (by decide) (by decide)
    have no := carry e (get (Γ:=N::Γ) (p:=N) (d:=0) List.mem_cons_self)
    rw [show N = P.imp .bot from rfl,rename,rename] at no
    exact pad (ap no (out.inlineProof lt)) (by decide)
  have ok : Pf Γ P (2^233+2^226+3310) :=
    denied.impI.classical.enlarge (of_decide_eq_true rfl) le_rfl
  exact ⟨pad (ok.left (of_decide_eq_true rfl)) (by decide),
    pad (ok.right (of_decide_eq_true rfl)) (by decide)⟩

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeGuard

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteSemanticRows
section





/-! # Reading and writing the numerical evaluation table

The address is a genuine arithmetic expression. At a bounded quantifier
its first field contains the full source comparison. Check the same
expression both in the length test and under the fresh quotient slot.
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
open Row.Rejection.Probe
open Row.Rejection.Probe.Logic.Special.Alignment (Address)
open Row.MP (sat satMap)
open HistoryAgreement (background)

variable {G : HF.Formula 1} {σ : Fin 6 → Fin n}
  {ν z p u o τ S H W : Fin n}

open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open Row.Rejection
open Row.Rejection.Probe.Logic.Special
open Row.MP.Witness.Reach.Pure (Mod Div divSizeSmall divRename)
open Counter (Known addressExpr divisor payload)
open private Counter.knownTree Counter.amount
  from Hub.CodeRowLogicVacuous
open private renameId from Hub.CodeSetBlock
open Calc (avoids)
open GraphKit (depth_and)
open Strong (extra)
variable {B₀ : SortContext sig} {k : Nat} {t : Stage B₀ m} {f : Fin m → Fin n}
   {α β γ : E} {good : HF.Formula 1}

private theorem divisorKnown (rm : Flag.Register t f 4 M) (md : Mod Γ M i s u B)
    (ix : Tree Γ t.slots f t.reg α i 20) :
    Known Γ t.slots f t.reg (divisor α) B (2^233) := by
  have a : Pf Γ (successor i s) 24 := md.first.enlarge (by decide) (by decide)
  have b := md.product.enlarge (show AddSeed.K ≤ Strong.K by decide) (show 0 ≤ 24 by decide)
  have c : Pf Γ (successor u B) 24 := md.last.enlarge (by decide) (by decide)
  intro _ _ _ ext
  exact Known.pad (e:=2^233) (Known.next
    (Known.mul (Known.reg rm) (Known.next (Counter.knownTree ix) a) b) c)
    (by unfold Counter.amount;decide) ext

private theorem divisorAt (A : Base Γ) (sc : AddSeed.Pf Γ (successor v c) 0)
    (md : Mod Γ M i s u B)
    (rc : Flag.Register t f 3 c) (rm : Flag.Register t f 4 M)
    (ix : Tree Γ t.slots f t.reg α i 20) (fresh : avoids 11 α)
    (src : Pf Γ (t.view f (.ex 11 (payload (divisor α)))) 24)
    (sm : depth (t.view f (.ex 11 (payload (divisor α)))) ≤ 2^245) :
    Pf Γ (Div B v) (2^233+2^231+200) := by
  refine Counter.openAccount (d:=2^233+2^231) src sm ((divSizeSmall ..).trans (by decide)) ?_
  intro m' Δ g e q nq h size
  rw [divRename]
  let f' : Fin (m+1) → Fin m' := Fin.cases q (g ∘ f)
  have a : Flag.Register (t.push 11) f' 11 q := ⟨.here,rfl,rfl⟩
  have mod : Known Δ (t.push 11).slots f' (t.push 11).reg (divisor α) (g B) (2^233) :=
    divisorKnown (t:=t.push 11) (f:=f') ((rm.map g).push q (by decide))
      (md.map e) ((ix.map e).install q fresh)
  exact Known.divide (st:=t.push 11) (f:=f') (d:=2^233) (A.map e) (md.map e) nq
    (DecoderArithmetic.Values.succMap e sc) ((rc.map g).push q (by decide)) a mod h size

/-- Obtain membership in W even when the length test was discharged
    against a compound expression rather than a bare register. -/
theorem readMember (A : Base Γ) (sc : AddSeed.Pf Γ (successor v c) 0)
    (laws : Pf Γ (TableInduction.rows member (fun _ => W) l M v) 0)
    (nl : AddSeed.Pf Γ (number l) 0)
    (rl : Flag.Register t f 2 l) (rc : Flag.Register t f 3 c) (rm : Flag.Register t f 4 M)
    (az : Tree Γ t.slots f t.reg α z 17)
    (aa : Tree Γ t.slots f t.reg β a 17) (ab : Tree Γ t.slots f t.reg γ b 17)
    (fz : avoids 11 α) (fa : avoids 11 β) (fb : avoids 11 γ) (tag : k ≤ 31)
    (addr : Address Γ k i z a b h r w) (md : Mod Γ M i s u B)
    (src : Pf Γ (t.view f (MatrixEval.Table.row k α β γ)) 0)
    (sm : depth (t.view f (MatrixEval.Table.row k α β γ)) ≤ 2^245) : Pf Γ (.mem i W) (2^235) := by
  refine pad (Counter.withAddress (t:=t) (d:=2^234+2^232) A tag az aa ab addr ?_) (by decide)
  intro Δ e ix
  let idx := addressExpr k α β γ
  let low := t.view f (.lt idx (.var 2))
  let check := t.view f (.ex 11 (payload (divisor idx)))
  have q := carry e src
  rw [renameId] at q
  change Pf Δ (andF low check) 0 at q
  change depth (andF low check) ≤ 2^245 at sm
  have cost : price (andF low check) ≤ Strong.K := by unfold price Strong.K;omega
  rw [depth_and] at sm
  have fresh : avoids 11 idx := ⟨trivial,fz,fa,fb⟩
  have lit := divisorAt (A.map e) (DecoderArithmetic.Values.succMap e sc) (md.map e)
    rc rm ix fresh (q.right cost) (by change depth check ≤ 2^245;omega)
  have j := Force.addContext Δ low
  have le : Pf (low::Δ) (.mem i l) (2^233) :=
    Tree.readWideAt (t:=t) (f:=f) (k:=0) (A.map (Force.comp e j)) (ix.map j)
      (.reg rl (AddSeed.pad (DecoderArithmetic.Values.num (Force.comp e j) nl) (by decide)))
      (get List.mem_cons_self) (by change depth low ≤ 2^245; omega) (by decide) (by decide)
  let H := HF.Formula.mem i l
  have ad := Force.addContext Δ H
  have tr : Force.extend id Γ (H::Δ) := Force.comp e ad
  have saved := carry tr laws
  rw [renameId] at saved
  have proof := TableInduction.read (of_decide_eq_true rfl) saved (md.map tr)
    (AddSeed.get List.mem_cons_self)
  have small : depth member ≤ 1000 := of_decide_eq_true rfl
  have size := TableInduction.equationSize (σ:=fun _ => W) small v i B
  have u : Pf (H::Δ) (.mem i W) (2^233+2^231+201) :=
    ap (proof.left (Strong.fit (size.trans (by decide)))) (extra H lit)
  exact pad (u.inlineProof (le.inlineProof (q.left cost))) (by decide)

theorem Bounded.writeMember (bound : Bounded Γ good W l)
    (A : Base Γ) (lim : t.Limit f L)
    (laws : Pf Γ (TableInduction.rows member (fun _ => W) l M v) 0)
    (rl : Flag.Register t f 2 l) (rc : Flag.Register t f 3 c) (rm : Flag.Register t f 4 M)
    (nm : AddSeed.Pf Γ (number M) 0)
    (nc : AddSeed.Pf Γ (number c) 0) (nL : AddSeed.Pf Γ (number L) 0)
    (cl : AddSeed.Pf Γ (.mem c L) 0) (sc : AddSeed.Pf Γ (successor v c) 0)
    (az : Tree Γ t.slots f t.reg α z 16)
    (aa : Tree Γ t.slots f t.reg β a 16) (ab : Tree Γ t.slots f t.reg γ b 16)
    (fz : avoids 11 α) (fa : avoids 11 β) (fb : avoids 11 γ) (tag : k ≤ 31)
    (addr : Address Γ k i z a b h r w) (md : Mod Γ M i s u B)
    (hit : Pf Γ (.mem i W) 0) : Fits Γ (t.view f (MatrixEval.Table.row k α β γ)) (2^231) := by
  intro size
  let H := HF.Formula.mem i l
  have e := Force.addContext Γ H
  have low : AddSeed.Pf (H::Γ) H 0 := AddSeed.get List.mem_cons_self
  have proof := TableInduction.read (of_decide_eq_true rfl) (extra H laws) (md.map e) low
  have small : depth member ≤ 1000 := of_decide_eq_true rfl
  have cost := TableInduction.equationSize (σ:=fun _ => W) small v i B
  have div := ap (proof.right (Strong.fit (cost.trans (by decide)))) (extra H hit)
  have out := Counter.writeWide (A.map e) lim rl rc rm
    (AddSeed.pad (AddSeed.extra H bound.nl) (by decide))
    (AddSeed.pad (AddSeed.extra H nm) (by decide))
    (AddSeed.pad (AddSeed.extra H nc) (by decide))
    (AddSeed.pad (AddSeed.extra H nL) (by decide))
    (AddSeed.extra H cl) (AddSeed.extra H sc) tag
    (az.map e) (aa.map e) (ab.map e) fz fa fb (addr.map e) (md.map e) low div size
  exact pad (out.inlineProof (bound.low md.ni hit)) (by decide)
end Root

end Q5Bounds.Frontend.SetProof.Prepared.Comparison
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteSemanticRows

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteSemanticBridge
section



/-! # Reducing a comparison to a single internal evaluation row

The variable values, the number of the output, the stack code, and
the address are introduced by ordinary arithmetic rules. Their values
do not depend on the concrete product chosen to encode the answer.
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
open Row.Rejection.Probe
open Row.Rejection.Probe.Logic.Special.Alignment (Address)
open Row.MP (sat satMap)
open HistoryAgreement (background)

variable {G : HF.Formula 1} {σ : Fin 6 → Fin n}
  {ν z p u o τ S H W : Fin n}

open Row.Rejection.Probe.Logic.Special
open DecoderArithmetic.Values (num)
open private Line.rename_pair
  from Hub.ClassCost

variable {good : HF.Formula 1}

structure Point (Γ : List (HF.Formula n)) (x z o w y i : Fin n) : Prop where
  ny : AddSeed.Pf Γ (number y) 0
  stack : AddSeed.Pf Γ (pairF w z y) 0
  ni : AddSeed.Pf Γ (number i) 0
  entry : ∃ r b, Address Γ 1 i x y o o r b

theorem Point.map (pt : Point Γ x z o w y i) (e : Force.extend g Γ Δ) :
    Point Δ (g x) (g z) (g o) (g w) (g y) (g i) := by
  obtain ⟨r,b,t⟩ := pt.entry
  have p := DecoderArithmetic.Values.carry e pt.stack
  rw [Line.rename_pair] at p
  exact ⟨num e pt.ny,p,num e pt.ni,g r,g b,t.map e⟩

theorem withPoint (A : Base Γ)
    (nx : AddSeed.Pf Γ (number x) 0) (nz : AddSeed.Pf Γ (number z) 0)
    (nw : AddSeed.Pf Γ (number w) 0) (no : AddSeed.Pf Γ (number o) 0)
    (one : AddSeed.Pf Γ (numeralF o 1) 0)
    (use : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ y i, Point Δ (g x) (g z) (g o) (g w) y i → Pf Δ .bot d) :
    Pf Γ .bot (d+13200) := by
  refine Counter.join (d:=d+9900) A (AddSeed.pad nw (by decide)) (AddSeed.pad nz (by decide)) ?_
  intro Θ e ny sy
  refine Counter.join (d:=d+6600) (A.map e) (AddSeed.pad ny (by decide))
    (AddSeed.pad (num e no) (by decide)) ?_
  intro Θ₁ j nb pb
  have x₁ := Force.comp e j
  refine Counter.join (d:=d+3300) (A.map x₁) (AddSeed.pad (num x₁ nx) (by decide))
    (AddSeed.pad nb (by decide)) ?_
  intro Θ₂ k nr pr
  have x₂ := Force.comp x₁ k
  refine Counter.join (d:=d) (A.map x₂) (AddSeed.pad (num x₂ no) (by decide))
    (AddSeed.pad nr (by decide)) ?_
  intro Θ₃ t ni pi
  have x₃ := Force.comp x₂ t
  have k' := Force.comp k t
  have j' := Force.comp j k'
  have inner := DecoderArithmetic.Values.carry k' pb
  have middle := DecoderArithmetic.Values.carry t pr
  have stack := DecoderArithmetic.Values.carry j' sy
  rw [Line.rename_pair] at inner middle stack
  exact use x₃ 3 0 ⟨num j' ny,stack,ni,1,2,
    (Index.liftNum x₃ one).enlarge (by decide) (by decide),
    pi.enlarge (by decide) (by decide),middle.enlarge (by decide) (by decide),
    inner.enlarge (by decide) (by decide)⟩

/-- A checker deals with a bounded address set and its row laws.
    The conclusion has no dependency on its arithmetic compression. -/
def Checks (Γ : List (HF.Formula n)) (good : HF.Formula 1) (X x r w : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → ∀ W l, Bounded Δ good W l →
      Evaluates Δ member (fun _ => W) (g X) (g x) (g r) (g w) l

/-- What remains of the internal semantic induction after both scans.
    This contract uses only literal membership of syntax and emission
    addresses, and concludes an existential in the object language. -/
def Decode (Γ : List (HF.Formula n)) (good : HF.Formula 1) (H S x z b w : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → Observed Δ (g H) (g S) (g x) (g z) (g b) →
    ∀ o y i, AddSeed.Pf Δ (number o) 0 → AddSeed.Pf Δ (numeralF o 1) 0 →
    Point Δ (g x) (g z) o (g w) y i → Pf Δ (can good i) (2^244)

theorem Scans.provide (a₀ : Scans Γ H S (σ 1) x (σ 5) b u w)
    (C : Input Γ G σ x z p u a ν) (zero : AddSeed.Pf Γ (numeralF z 0) 0)
    (tree : Logic.Read Γ b b b b (shell .x) a)
    (nr : Pf Γ (number (σ 5)) 0) (nb : Pf Γ (number b) 0)
    (nw : Pf Γ (number w) 0)
    (small : depth good ≤ 1000)
    (decode : Decode Γ good H S x z b w)
    (checks : Checks Γ good (σ 1) x (σ 5) w)
    (use : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ F η l, Registered Δ F →
        Result Δ F η (g x) (g w) l → Evaluates Δ F η (g (σ 1)) (g x) (g (σ 5)) (g w) l →
        Pf Δ .bot (2^244+2^237)) :
    Pf Γ .bot (2^244+2^237+2^236+15000) := by
  refine pad (a₀.inspect (d:=2^244+2^237+14200) C zero tree nr nb nw ?_) (by decide)
  intro m Δ f e seen
  obtain ⟨o,no,one,_⟩ := seen.grammar
  refine withPoint (d:=2^244+2^237+1000) (C.book.basis.map e) (C.map e).nx.arithmetic
    (C.map e).nz.arithmetic (Row.MP.numMap e nw).arithmetic no one ?_
  intro k Θ g j y i pt
  have t := Force.comp e j
  have verified := decode t (seen.map j) (g o) y i (num j no) (Index.liftNum j one) pt
  refine pad (withCan (d:=2^244+2^237) small pt.ni verified ?_) (by decide)
  intro k' Ξ q t' W l bounded hit low
  have h := Force.comp t t'
  have h' := Force.comp j t'
  have ready := pt.map t'
  obtain ⟨r,s,addr⟩ := ready.entry
  have nZero := Deriv.arithmetic (e:=0) (C.map h).nz
  have eZero := Index.liftNum h zero
  have nOne := num h' no
  have eOne := Index.liftNum h' one
  refine use h member (fun _ => W) l (a₀.paid.map h) ?_ (checks h W l bounded)
  exact ⟨bounded.nl,(q ∘ g ∘ f) z,q (g o),q y,q i,q (g o),r,s,
    AddSeed.pad nZero (by decide),AddSeed.pad eZero (by decide),
    AddSeed.pad nOne (by decide),AddSeed.pad eOne (by decide),
    AddSeed.pad ready.ny (by decide),AddSeed.pad ready.stack (by decide),
    addr,ready.ni,low,pad hit (by decide)⟩

/-- Choose the two sets and prove their finite closure tests. Only
    those choices have to be shared across the two inspections. -/
def Prepare (Ω : List (HF.Formula 1)) (G good : HF.Formula 1) : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {ρ : Fin 7 → Fin n} {x z p u a ν : Fin n},
    Force.extend ρ (history (background Ω) G) Γ →
    Input Γ G (ρ ∘ Prepared.slots) x z p u a ν →
    Pf Γ (number (ρ 6)) 0 → Pf Γ (number (ρ 3)) 0 →
    ∀ b, Pf Γ (number b) 0 → AddSeed.Pf Γ (numeralF z 0) 0 →
    Logic.Read Γ b b b b (shell .x) a →
    ∀ w τ, Pf Γ (.mem w (ρ 0)) 0 → Pf Γ (ordered w ν τ) 0 →
    Pf Γ (.mem τ (ρ 0)) 0 → Pf Γ (number w) 0 → Pf Γ (sat (ρ 0) (ρ 1) b τ) 0 →
    (∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
      ∀ H S, Scans Δ H S (g (ρ 6)) (g x) (g (ρ 3)) (g b) (g u) (g w) →
        Decode Δ good H S (g x) (g z) (g b) (g w) →
        Pf Δ .bot (2^244+2^238)) → Pf Γ .bot (2^244+2^239)

def Tests (Ω : List (HF.Formula 1)) (G good : HF.Formula 1) : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {ρ : Fin 7 → Fin n} {x z p u a ν : Fin n},
    Force.extend ρ (history (background Ω) G) Γ →
    Input Γ G (ρ ∘ Prepared.slots) x z p u a ν →
    Pf Γ (number (ρ 6)) 0 → Pf Γ (number (ρ 3)) 0 →
    ∀ w, Pf Γ (number w) 0 → Checks Γ good (ρ 6) x (ρ 3) w

theorem semanticOfScans {Ω : List (HF.Formula 1)}
    (small : depth good ≤ 1000) (prepare : Prepare Ω G good) (tests : Tests Ω G good) :
    Semantic Ω G := by
  intro n Γ ρ x z p u a ν i core nX nr b nb zero tree w τ live head st nw pos use
  have valid : Checks Γ good (ρ 6) x (ρ 3) w := tests i core nX nr w nw
  refine prepare i core nX nr b nb zero tree w τ live head st nw pos ?_
  intro m Δ f e H S scan decode
  have r := Row.MP.numMap e nr
  have e₀ := core.map e
  have tr := tree.map e
  have z₀ := Index.liftNum e zero
  have b₀ := Row.MP.numMap e nb
  have w₀ := Row.MP.numMap e nw
  refine pad (Scans.provide (σ:=f ∘ ρ ∘ Prepared.slots) scan e₀ z₀ tr r b₀ w₀ small decode ?_ ?_) (by decide)
  · change Checks Δ good (f (ρ 6)) (f x) (f (ρ 3)) (f w)
    intro k Θ g j W l bound
    exact valid (Force.comp e j) W l bound
  · intro k Θ g j F η l reg ans test
    exact use (Force.comp e j) F η l reg ans test

/-- The two remaining deductions share the same first-order definition
    of a good table. The definition is fixed before the request arrives. -/
def Verification (Ω : List (HF.Formula 1)) (G : HF.Formula 1) : Prop :=
  ∃ good : HF.Formula 1, depth good ≤ 1000 ∧ Prepare Ω G good ∧ Tests Ω G good

theorem Verification.semantic {Ω : List (HF.Formula 1)}
    (h : Verification Ω G) : Semantic Ω G := by
  obtain ⟨_,sm,prepare,tests⟩ := h
  exact semanticOfScans sm prepare tests
end Root

end Q5Bounds.Frontend.SetProof.Prepared.Comparison
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteSemanticBridge

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeEntry
section



/-! # Witness choices and row assumptions in the schema scanner -/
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

open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open MatrixEval (E)
open Trail (Fits Stage)
open Probe.Calc (Tree avoids)
open Row.Rejection.Flag (Register)
open Probe.Logic.Special.Counter (Input Output Issue)
variable {G : HF.Formula 1} {Λ : List (HF.Formula 0)} {S : Fin 6 → Fin n}
    {L R c : Fin n} {C : SortContext sig} {st : Stage C m} {ρ : Fin m → Fin n}
    {α β γ : E}

open Probe.Logic.Special.Counter (chooseLabel)
open MatrixEval (E)
open MatrixEval.Coding (pair)
variable {goal : MatrixEval.P} {j : Nat} {o : Nat} {Θ : List (HF.Formula o)} {g : Fin n → Fin o}

theorem mapped {p : MatrixEval.P} (q : Fits Θ (st.view (g ∘ ρ) p) d)
    (sm : depth (st.view ρ p) ≤ 2^245) :
    Pf Θ (rename g (st.view ρ p)) d := by
  rw [Stage.view,Line.rename_comp]
  exact q (by rw [Stage.view,depth_rename] at sm ⊢;exact sm)

theorem labelAt (A : Base Γ) (hj : j ≤ 31)
    (go : ∀ {o} {Θ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Θ → ∀ z,
      AddSeed.Pf Θ (number z) 0 → AddSeed.Pf Θ (numeralF z j) 0 →
      Fits Θ (st.view (g ∘ ρ) goal) d) :
    Fits Γ (st.view ρ goal) (d+50000) := by
  intro size
  refine pad (chooseLabel (d:=d) A hj size ?_) (by omega)
  intro o Θ g i z nz lab
  exact mapped (go i z nz lab) size

theorem successorAt (A : Base Γ) (nx : AddSeed.Pf Γ (number x) 0)
    (go : ∀ {o} {Θ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Θ → ∀ z,
      AddSeed.Pf Θ (number z) 0 → AddSeed.Pf Θ (successor (g x) z) 0 →
      Fits Θ (st.view (g ∘ ρ) goal) d) :
    Fits Γ (st.view ρ goal) (d+1000) := by
  intro size
  refine Trail.nextNumber A nx size ?_
  intro o Θ g i z nz step
  exact mapped (go i z nz step) size

theorem pairAt (A : Base Γ)
    (nx : AddSeed.Pf Γ (number x) 512) (ny : AddSeed.Pf Γ (number y) 512)
    (go : ∀ {o} {Θ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Θ → ∀ z,
      AddSeed.Pf Θ (number z) 0 → AddSeed.Pf Θ (pairF (g x) (g y) z) 0 →
      Fits Θ (st.view (g ∘ ρ) goal) d) :
    Fits Γ (st.view ρ goal) (d+3400) := by
  intro size
  let P := st.view ρ goal
  let N := P.imp .bot
  let i := Force.addContext Γ N
  have no : Pf (N::Γ) .bot (d+1+3300) := by
    refine Probe.Logic.Special.Counter.join (d:=d+1) (A.map i)
      (DecoderArithmetic.Values.num i nx) (DecoderArithmetic.Values.num i ny) ?_
    intro Θ j nz pair
    let e := Force.comp i j
    have w := mapped (g:=Fin.succ) (ρ:=ρ) (go e 0 nz pair) size
    exact ap (carry j (get (Γ:=N::Γ) (p:=N) (d:=0) List.mem_cons_self)) w
  apply no.impI.classical.enlarge _ (by omega)
  change depth P ≤ _ at size
  simp only [price,Strong.K,N,depth]
  omega

theorem Placed.premise (a : Placed Γ G Λ S st ρ L r R l M c v)
    (form : Bool) (cw : Input Γ st ρ α w) (ca : Input Γ st ρ β x) (cb : Input Γ st ρ γ y)
    (go : ∀ {Θ : List (HF.Formula n)}, Force.extend id Γ Θ →
      Pf Θ (row form (S 2) (S 4) (S 3) w x y) 0 → Fits Θ (st.view ρ goal) d) :
    Fits Γ (st.view ρ (.imp (MatrixEval.Table.row (if form then 1 else 0) α β γ) goal))
      (max d (2^232+25000)+6) := by
  let H := st.view ρ (MatrixEval.Table.row (if form then 1 else 0) α β γ)
  let D := row form (S 2) (S 4) (S 3) w x y
  change Fits Γ (H.imp (st.view ρ goal)) _
  intro size
  have hs := size
  rw [depth] at hs
  have low := a.read (form:=form) cw ca cb (by change depth H ≤ _; omega)
  have hd : depth D ≤ 203 := rowSize ..
  have act := (go (Force.addContext Γ D) (get List.mem_cons_self)).imp
    (by rw [depth];omega)
  exact (ap (extra H act) low).impI.enlarge (max_le le_rfl
    (by unfold price Strong.K;omega)) (by omega)

theorem litTree {j d : Nat} (nx : AddSeed.Pf Γ (number x) 0)
    (lab : AddSeed.Pf Γ (numeralF x j) 0) (hj : j ≤ 31) :
    Tree Γ st.slots ρ st.reg (.lit j) x d :=
  .lit (AddSeed.pad nx (by decide)) hj (AddSeed.pad lab (by decide))

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeEntry

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveProof
section





/-! # A live arithmetic table for the answer checks

The term and formula tests start in the same frame. Each new argument
is installed above the slots holding the length, value and multiplier.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction Row.Rejection
open Strong (Pf K pad fit carry ap extra get)
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_and depth_rename)
open Probe.Logic.Special.Alignment (Address index indexMap indexSize)
open Probe.Logic.Special
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Row.MP.Witness.Reach (Base)
open Trail (Stage Fits Small done)
open Probe.Calc (Tree avoids)
open Row.Rejection.Flag (Register)
open MatrixEval (E P)
open MatrixEval.Coding (pair)
open DecoderArithmetic.Values (num)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_num Line.rename_pair
  Line.rename_comp from Hub.ClassCost
variable {n m o d e k j : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula o)}
    {g : Fin n → Fin o} {C : SortContext sig} {t : Stage C m} {f : Fin m → Fin n}
    {good : HF.Formula 1} {W L l M v c a b x y z h r w i : Fin n}
    {α β γ : E} {p q : P}

def entryF (k : Nat) (W x a b : Fin n) : HF.Formula n :=
  ex (andF (.mem 0 W.succ) (index k 0 x.succ a.succ b.succ))

theorem entryMap (g : Fin n → Fin o) :
    rename g (entryF k W x a b) = entryF k (g W) (g x) (g a) (g b) := by
  rw [entryF,Line.rename_ex,Line.rename_and,indexMap,rename]
  rfl

theorem entrySize (hk : k ≤ 1) (W x a b : Fin n) :
    depth (entryF k W x a b) ≤ 190 := by
  have h := indexSize hk (0 : Fin (n+1)) x.succ a.succ b.succ
  rw [entryF,depth_ex,depth_and,depth]
  omega

theorem entered (hk : k ≤ 1) (addr : Address Γ k i x a b h r w)
    (hit : Pf Γ (.mem i W) d) : Pf Γ (entryF k W x a b) (max d 132 + 36) := by
  have out : Fits Γ (entryF k W x a b) (max d 132 + 36) := by
    unfold entryF
    apply Fits.some i
    rw [Line.rename_and,rename,indexMap]
    exact (done hit).and (done (addr.read hk))
  exact out ((entrySize hk ..).trans (by decide))

structure Frame (Γ : List (HF.Formula n)) (good : HF.Formula 1) (W L l M v c : Fin n)
    (t : Stage C m) (f : Fin m → Fin n) : Prop where
  base : Base Γ
  ready : Bounded Γ good W l
  nL : AddSeed.Pf Γ (number L) 0
  nm : AddSeed.Pf Γ (number M) 0
  nc : AddSeed.Pf Γ (number c) 0
  step : AddSeed.Pf Γ (successor v c) 0
  ll : AddSeed.Pf Γ (.mem l L) 0
  lc : AddSeed.Pf Γ (.mem c L) 0
  laws : Pf Γ (TableInduction.rows member (fun _ => W) l M v) 0
  lim : t.Limit f L
  rl : Register t f 2 l
  rc : Register t f 3 c
  rm : Register t f 4 M

theorem Frame.map (B : Frame Γ good W L l M v c t f) (e : Force.extend g Γ Δ) :
    Frame Δ good (g W) (g L) (g l) (g M) (g v) (g c) t (g ∘ f) := by
  have h := carry e B.laws
  rw [TableInduction.renameRows] at h
  exact ⟨B.base.map e,B.ready.map e,num e B.nL,num e B.nm,num e B.nc,
    DecoderArithmetic.Values.succMap e B.step,DecoderArithmetic.Values.carry e B.ll,
    DecoderArithmetic.Values.carry e B.lc,h,B.lim.map g,B.rl.map g,B.rc.map g,B.rm.map g⟩

theorem Frame.push (B : Frame Γ good W L l M v c t f) (x : Fin n) (hj : 4 < j) :
    Frame Γ good W L l M v c (t.push j) (Fin.cases x f) :=
  ⟨B.base,B.ready,B.nL,B.nm,B.nc,B.step,B.ll,B.lc,B.laws,B.lim.push x j,
    B.rl.push x (by omega),B.rc.push x (by omega),B.rm.push x (by omega)⟩

/-- This proof obligation is independent of all registers of the original
request. The table encodes the meaning of each positive numerical row. -/
def Check (good : HF.Formula 1) (p : P) (d : Nat) : Prop :=
  ∀ {n m : Nat} {Γ : List (HF.Formula n)} {C : SortContext sig}
    {t : Stage C m} {f : Fin m → Fin n} {W L l M v c : Fin n},
    Frame Γ good W L l M v c t f → Fits Γ (t.view f p) d

theorem Check.both (u : Check good p d) (s : Check good q e) :
    Check good (.both p q) (max d e + 24) :=
  fun B => Stage.both (u B) (s B)

theorem Check.pad (u : Check good p d) (de : d ≤ e) : Check good p e :=
  fun B => (u B).pad de

theorem tests {Ω : List (HF.Formula 1)} {G : HF.Formula 1}
    (terms : Check good MatrixEval.Table.testTerms (2^243))
    (formulas : Check good MatrixEval.Table.testFormulas (2^243)) :
    Tests Ω G good := by
  intro n Γ ρ x z p u a ν i core nX nr w nw m Δ f e W l bound
    k Θ g j L M v c nL nM nv nc step ll lc _ packed
  let cells' := cells (g (f (ρ 6))) (g (f x)) (g (f (ρ 3))) (g (f w)) L (g l) c M
  have B : Frame Θ good (g W) L (g l) M v c scan cells' :=
    ⟨core.book.basis.map (Force.comp e j),bound.map j,nL,nM,nc,step,ll,lc,packed,
      scanLimit ..,⟨.there (.there .here),rfl,rfl⟩,⟨.there .here,rfl,rfl⟩,⟨.here,rfl,rfl⟩⟩
  exact ⟨terms B,formulas B⟩

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveProof

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveProofRead
section


/-! # Reading an arbitrary term or formula row of an evaluation

A bounded divisibility test implies membership of its address in the
chosen set. Introduce the address existential before returning to the
semantic rule, so the implication uses only the original fields.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction Row.Rejection
open Strong (Pf K pad fit carry ap extra get)
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_and depth_rename)
open Probe.Logic.Special.Alignment (Address index indexMap indexSize)
open Probe.Logic.Special
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Row.MP.Witness.Reach (Base)
open Trail (Stage Fits Small done)
open Probe.Calc (Tree avoids)
open Row.Rejection.Flag (Register)
open MatrixEval (E P)
open MatrixEval.Coding (pair)
open DecoderArithmetic.Values (num)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_num Line.rename_pair
  Line.rename_comp from Hub.ClassCost
variable {n m o d e k j : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula o)}
    {g : Fin n → Fin o} {C : SortContext sig} {t : Stage C m} {f : Fin m → Fin n}
    {good : HF.Formula 1} {W L l M v c a b x y z h r w i : Fin n}
    {α β γ : E} {p q : P}

theorem Frame.read (B : Frame Γ good W L l M v c t f) (hk : k ≤ 1)
    (tx : Tree Γ t.slots f t.reg α x 17)
    (ta : Tree Γ t.slots f t.reg β a 17)
    (tb : Tree Γ t.slots f t.reg γ b 17)
    (fx : avoids 11 α) (fa : avoids 11 β) (fb : avoids 11 γ)
    (src : Pf Γ (t.view f (MatrixEval.Table.row k α β γ)) 0)
    (size : depth (t.view f (MatrixEval.Table.row k α β γ)) ≤ 2^245) :
    Pf Γ (entryF k W x a b) (2^236) := by
  let N := (entryF k W x a b).imp .bot
  let e := Force.addContext Γ N
  have no : Pf (N::Γ) N 0 := get List.mem_cons_self
  have bad : Pf (N::Γ) .bot (2^235+100000) := by
    refine pad (Counter.chooseLabel (Q:=.bot) (j:=k) (d:=2^235+16000)
      (B.base.map e) (by omega) (of_decide_eq_true rfl) ?_) (by omega)
    intro m₁ Δ₁ g₁ j₁ h nh tag
    let j := Force.comp e j₁
    refine pad (Counter.locate (k:=k) (d:=2^235+100) (B.base.map j)
      (AddSeed.pad (num j B.nm) (by decide)) (AddSeed.pad nh (by decide))
      (AddSeed.pad tag (by decide)) (num j tx.numeric) (num j ta.numeric) (num j tb.numeric) ?_)
      (by omega)
    intro o Θ r j₂ i u y s p q addr md
    let all := Force.comp j j₂
    have D := B.map all
    have source := carry all src
    rw [Stage.view,Line.rename_comp] at source
    have hit := readMember (t:=t) D.base D.step D.laws D.ready.nl D.rl D.rc D.rm
      (tx.map all) (ta.map all) (tb.map all) fx fa fb (by omega : k ≤ 31)
      addr md source (by rw [Stage.view,depth_rename] at size ⊢;exact size)
    have h := carry (Force.comp j₁ j₂) no
    unfold N at h
    rw [rename,entryMap,rename] at h
    exact pad (ap h (entered hk addr hit)) (by omega)
  have small := entrySize hk W x a b
  apply bad.impI.classical.enlarge _ (by decide)
  simp only [N,price,K,depth]
  omega

theorem Frame.require (B : Frame Γ good W L l M v c t f) (hk : k ≤ 1)
    (tx : Tree Γ t.slots f t.reg α x 17)
    (ta : Tree Γ t.slots f t.reg β a 17)
    (tb : Tree Γ t.slots f t.reg γ b 17)
    (fx : avoids 11 α) (fa : avoids 11 β) (fb : avoids 11 γ)
    (go : ∀ {Θ : List (HF.Formula n)}, Force.extend id Γ Θ →
      Pf Θ (entryF k W x a b) 0 → Fits Θ (t.view f p) d) :
    Fits Γ (t.view f (.imp (MatrixEval.Table.row k α β γ) p)) (max d (2^236)+6) := by
  let H := t.view f (MatrixEval.Table.row k α β γ)
  let D := entryF k W x a b
  change Fits Γ (H.imp (t.view f p)) _
  intro size
  have hs := size
  rw [depth] at hs
  let e := Force.addContext Γ H
  have z := (B.map e).read hk (tx.map e) (ta.map e) (tb.map e) fx fa fb
    (get List.mem_cons_self) (by change depth H ≤ _;omega)
  have hd : depth D ≤ 190 := entrySize hk W x a b
  have act := (go (Force.addContext Γ D) (get List.mem_cons_self)).imp
    (by rw [depth];omega)
  exact (ap (extra H act) z).impI.enlarge (max_le le_rfl
    (by unfold price Strong.K;omega)) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveProofRead

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveProofBind
section


/-! # Installing the universally tested fields of an answer table

Both numeric checks use registers 7 and 8 for the stack and proposed
output. The constructor fields, if present, occupy registers 5 and 6.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction Row.Rejection
open Strong (Pf K pad fit carry ap extra get)
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_and depth_rename)
open Probe.Logic.Special.Alignment (Address index indexMap indexSize)
open Probe.Logic.Special
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Row.MP.Witness.Reach (Base)
open Trail (Stage Fits Small done)
open Probe.Calc (Tree avoids)
open Row.Rejection.Flag (Register)
open MatrixEval (E P)
open MatrixEval.Coding (pair)
open DecoderArithmetic.Values (num)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_num Line.rename_pair
  Line.rename_comp from Hub.ClassCost
variable {n m o d e k j : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula o)}
    {g : Fin n → Fin o} {C : SortContext sig} {t : Stage C m} {f : Fin m → Fin n}
    {good : HF.Formula 1} {W L l M v c a b x y z h r w i : Fin n}
    {α β γ : E} {p q : P}

/-- A proof after installing all the fields referenced by this rule. -/
def Values (good : HF.Formula 1) (p : P) (d : Nat) (j : Nat) : Prop :=
  ∀ {n m : Nat} {Γ : List (HF.Formula n)} {C : SortContext sig}
    {t : Stage C m} {f : Fin m → Fin n} {W L l M v c : Fin n},
    Frame Γ good W L l M v c t f → ∀ x y a b,
    (0 < j → Register t f 5 x) → (1 < j → Register t f 6 y) →
    Register t f 7 a → Register t f 8 b →
    Small Γ L x 0 → Small Γ L y 0 → Small Γ L a 0 → Small Γ L b 0 →
      Fits Γ (t.view f p) d

theorem under (u : Values good p d 0) : Check good (MatrixEval.Table.under p) (d+16) := by
  intro n m Γ C t f W L l M v c B
  refine Stage.twice (i:=7) (j:=8) B.lim ?_
  intro r Δ g e a b sa sb
  have b' := ((B.map e).push a (show 4 < 7 by decide)).push b (show 4 < 8 by decide)
  exact u b' a b a b (by intro h;omega) (by intro h;omega)
    ⟨.there .here,rfl,rfl⟩ ⟨.here,rfl,rfl⟩ sa sb sa sb

theorem unary (u : Values good p d 1) : Check good (MatrixEval.Table.unary p) (d+24) := by
  intro n m Γ C t f W L l M v c B
  refine Stage.bounded (p:=MatrixEval.Table.under p) (j:=5) (d:=d+16) B.lim ?_
  intro r Δ g e x sx
  let B' := (B.map e).push x (show 4 < 5 by decide)
  refine Stage.twice (i:=7) (j:=8) B'.lim ?_
  intro o Θ h i a b sa sb
  have b' := ((B'.map i).push a (show 4 < 7 by decide)).push b (show 4 < 8 by decide)
  exact u b' (h x) b a b (fun _ => ⟨.there (.there .here),rfl,rfl⟩) (by intro h;omega)
    ⟨.there .here,rfl,rfl⟩ ⟨.here,rfl,rfl⟩ (sx.map i) sb sa sb

theorem binary (u : Values good p d 2) : Check good (MatrixEval.Table.two p) (d+32) := by
  intro n m Γ C t f W L l M v c B
  refine Stage.twice (p:=MatrixEval.Table.under p) (i:=5) (j:=6) (d:=d+16) B.lim ?_
  intro r Δ g e x y sx sy
  let B' := ((B.map e).push x (show 4 < 5 by decide)).push y (show 4 < 6 by decide)
  refine Stage.twice (i:=7) (j:=8) B'.lim ?_
  intro o Θ h i a b sa sb
  have b' := ((B'.map i).push a (show 4 < 7 by decide)).push b (show 4 < 8 by decide)
  exact u b' (h x) (h y) a b (fun _ => ⟨.there (.there (.there .here)),rfl,rfl⟩)
    (fun _ => ⟨.there (.there .here),rfl,rfl⟩) ⟨.there .here,rfl,rfl⟩ ⟨.here,rfl,rfl⟩
    (sx.map i) (sy.map i) sa sb

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveProofBind

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveProofHead
section



/-! # The first term test

The variable at position zero must return the head of the stack.
Both occurrences of zero in its syntax use a single numeral witness.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction Row.Rejection
open Strong (Pf K pad fit carry ap extra get)
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_and depth_rename)
open Probe.Logic.Special.Alignment (Address index indexMap indexSize)
open Probe.Logic.Special
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Row.MP.Witness.Reach (Base)
open Trail (Stage Fits Small done)
open Probe.Calc (Tree avoids)
open Row.Rejection.Flag (Register)
open MatrixEval (E P)
open MatrixEval.Coding (pair)
open DecoderArithmetic.Values (num)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_num Line.rename_pair
  Line.rename_comp from Hub.ClassCost
variable {n m o d e k j : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula o)}
    {g : Fin n → Fin o} {C : SortContext sig} {t : Stage C m} {f : Fin m → Fin n}
    {good : HF.Formula 1} {W L l M v c a b x y z h r w i : Fin n}
    {α β γ : E} {p q : P}

open Prepared.Tag.Scheme (labelAt pairAt litTree)
open SetArithmetic (three)

def Clause (good law : HF.Formula 1) : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {W : Fin n},
    Pf Γ (accepts good W) 0 → Pf Γ (accepts law W) 2048

private def headBody : HF.Formula 7 :=
  .imp (numeralF 2 0) (.imp (pairF 2 2 1) (.imp (pairF 5 4 0)
    (.imp (entryF 0 6 1 0 3) (.eq 3 5))))

def headLaw := universals 1 6 headBody

theorem headSize : depth headLaw ≤ 205 := by
  have sm := entrySize (k:=0) (by decide) (6 : Fin 7) 1 0 3
  rw [headLaw,universalsDepth,headBody,depth,depth,depth,depth,depth,
    Row.MP.Tag.size,Row.MP.Tag.size]
  rw [numeralF]
  have e : depth (empty (2 : Fin 7)) ≤ 5 := of_decide_eq_true rfl
  omega

theorem useHead (h : Pf Γ (accepts headLaw W) 2048)
    (zz : AddSeed.Pf Γ (numeralF z 0) 0)
    (vr : AddSeed.Pf Γ (pairF z z y) 0)
    (st : AddSeed.Pf Γ (pairF x a w) 0)
    (src : Pf Γ (entryF 0 W y w b) 0) :
    Pf Γ (.eq b x) 2064 := by
  let ρ : Fin 7 → Fin n := Fin.cases w (Fin.cases y (Fin.cases z (Fin.cases b (three a x W))))
  have t := Deriv.specialiseBlock (n:=1) (m:=6) (ρ:=fun _ => W) (p:=headBody)
    h ρ (Fin.cases rfl fun i => i.elim0) (by
      have sm := headSize
      rw [headLaw,universalsDepth] at sm
      unfold price K
      omega)
  simp only [headBody,rename,Line.rename_num,Line.rename_pair,entryMap] at t
  exact ap (ap (ap (ap t (zz.enlarge (by decide) le_rfl)) (vr.enlarge (by decide) le_rfl))
    (st.enlarge (by decide) le_rfl)) src

def headTest : P :=
  MatrixEval.Table.unary (.imp (MatrixEval.Table.t (MatrixEval.bvar MatrixEval.Table.z)
    (pair MatrixEval.Table.x MatrixEval.Table.a) MatrixEval.Table.b)
      (.eq MatrixEval.Table.b MatrixEval.Table.x))

theorem checkHead (cl : Clause good headLaw) :
    Check good headTest (2^237) := by
  refine Check.pad (unary (d:=2^236+80000) ?_) (by decide)
  intro n m Γ C t f W L l M v c B x _ a b rx _ ra rb sx _ sa sb
  refine Fits.pad (labelAt (j:=0) (d:=2^236+30000) B.base (by decide) ?_) le_rfl
  intro n₁ Δ g e z nz zero
  refine Fits.pad (pairAt (x:=z) (y:=z) (d:=2^236+20000) (B.base.map e)
    (AddSeed.pad nz (by decide)) (AddSeed.pad nz (by decide)) ?_) (by decide)
  intro n₂ Θ h u y ny vr
  have j := Force.comp e u
  refine Fits.pad (pairAt (d:=2^236+10000) (B.base.map j)
    ((sx.map j).num.arithmetic) ((sa.map j).num.arithmetic) ?_) (by decide)
  intro n₃ Ξ r o w nw st
  have ext := Force.comp j o
  have rest := Force.comp u o
  let g' := r ∘ h ∘ g
  let f' := g' ∘ f
  have vx : Tree Ξ t.slots f' t.reg (.var 5) (g' x) 0 :=
    .reg ((rx (by decide)).map g') (sx.map ext).num.arithmetic
  have va : Tree Ξ t.slots f' t.reg (.var 7) (g' a) 16 :=
    .reg (ra.map g') (sa.map ext).num.arithmetic
  have vb : Tree Ξ t.slots f' t.reg (.var 8) (g' b) 0 :=
    .reg (rb.map g') (sb.map ext).num.arithmetic
  have vz : Tree Ξ t.slots f' t.reg (.lit 0) (r (h z)) 16 :=
    (litTree (st:=t) (ρ:=g ∘ f) (d:=16) nz zero (by decide)).map rest
  have vr₀ := DecoderArithmetic.Values.carry o vr
  rw [Line.rename_pair] at vr₀
  have vcode := Tree.node (AddSeed.pad (num o ny) (by decide))
    (AddSeed.pad vr₀ (by decide)) vz vz
  have vstack := Tree.node (AddSeed.pad nw (by decide))
    (AddSeed.pad st (by decide)) (vx.raise (by decide : 0 ≤ 16)) va
  refine Fits.pad ((B.map ext).require (d:=2^231) (by decide : 0 ≤ 1)
    vcode vstack (vb.raise (by decide : 0 ≤ 17)) ⟨trivial,trivial⟩ ⟨(by decide : 5 ≠ 11),(by decide : 7 ≠ 11)⟩ (by decide : 8 ≠ 11) ?_) (by decide)
  intro Ω i prem
  have h₀ := DecoderArithmetic.Values.carry (Force.comp rest i) zero
  have h₁ := DecoderArithmetic.Values.carry (Force.comp o i) vr
  have h₂ := DecoderArithmetic.Values.carry i st
  rw [Line.rename_num] at h₀
  rw [Line.rename_pair] at h₁ h₂
  have ans := useHead (cl ((B.map ext).map i).ready.valid) h₀ h₁ h₂ prem
  let D := HF.Formula.eq (g' b) (g' x)
  let k := Force.addContext Ω D
  have passed := Force.comp i k
  have lit := Tree.checkEq (t:=t) ((B.map ext).base.map passed)
    (vb.map passed) (vx.map passed)
    (AddSeed.get List.mem_cons_self) (by decide) (by decide)
  exact fun size => pad ((lit size).inlineProof ans) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveProofHead

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeBoolean
section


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

open MP.Tag (mapPair mapLit)
open GuardRewrite (Bi)
open Propositional (law)
open Probe.Logic.Special.Alignment (paired linkage)
open HistoryAgreement.Graph (Ground)
open private Probe.Logic.Special.Alignment.constantTo from Hub.CodeRowBinderAlignPush
open Source.Forcing.Arithmetic (prodF)
open private DecoderArithmetic.Unpair.LeftProof.initial from Hub.CodeDecoderReachOpen
open private DecoderArithmetic.Values.upper from Hub.CodePathSeparate
variable {g : Fin n → Fin m} {τ : Fin n}

theorem zeroPair (A : Base Γ) (nx : AddSeed.Pf Γ (number x) 0)
    (lit : AddSeed.Pf Γ (numeralF x 0) 0) :
    Pf Γ (pairF x x x) 6000 := by
  rw [numeralF] at lit
  have env := A.facts.data.basis.env
  have add := DecoderArithmetic.Unpair.sumZero env (AddSeed.pad nx (by decide))
    (AddSeed.pad lit (by decide))
  have mul := DecoderArithmetic.Unpair.LeftProof.initial env (AddSeed.pad nx (by decide))
    (AddSeed.pad lit (by decide))
  have empty : AddSeed.Pf Γ ((HF.Formula.mem x x).imp .bot) 2 :=
    (lit.allE x).enlarge (of_decide_eq_true rfl) le_rfl
  let P := (HF.Formula.mem x x).imp .bot
  let Q := prodF x x x
  let R := plus x x x
  have sq := DecoderArithmetic.Values.upper (Γ:=R::Q::P::Γ) (x:=x) (y:=x) (u:=x) (v:=x) (z:=x)
    (AddSeed.get (.tail _ (.tail _ List.mem_cons_self)))
    (AddSeed.get (.tail _ List.mem_cons_self)) (AddSeed.get List.mem_cons_self)
    (AddSeed.get List.mem_cons_self)
  rw [DecoderArithmetic.Values.asPair] at sq
  have j := ((sq.inlineProof (AddSeed.extra Q (AddSeed.extra P add))).inlineProof
    (AddSeed.extra P mul)).inlineProof empty
  exact j.enlarge (by decide) (by decide)

theorem below {s t : Fin m} (g₁ : Force.extend g Γ Δ) (w : Pf Δ (agrees k (g U) (g T) s t (g z)) 0)
    (child : Pf Γ (body k U T D z a b) d) :
    Bi Δ (sat (g U) (g D) (g a) s) (sat (g U) (g D) (g b) t) Strong.K (d+34) := by
  have c := carry g₁ child
  rw [bodyMap] at c
  have u : Pf Δ (law (sat (g U) (g D) (g a) s) (sat (g U) (g D) (g b) t)) (d+10) :=
    pad (bodyUse c w) (by omega)
  have h := fit (p:=law (sat (g U) (g D) (g a) s) (sat (g U) (g D) (g b) t))
    (by simp only [law,depth_and,depth,satDepth];decide)
  exact Bi.ofProofs (u.left h) (u.right h)

variable {j' i' : Fin n}

theorem stepBinary {op : Nat} (hop : op ∈ [5,6,7,8]) (A : Base Γ) (G : Ground Γ U)
    (na : Pf Γ (number a) 512) (ni : Pf Γ (number i) 512) (nj : Pf Γ (number j) 512)
    (label : Pf Γ (numeralF h op) 0) (outer : Pf Γ (pairF h r a) 0) (inner : Pf Γ (pairF i j r) 0)
    (nb : Pf Γ (number b) 512) (ni' : Pf Γ (number i') 512) (nj' : Pf Γ (number j') 512)
    (label' : Pf Γ (numeralF w op) 0) (outer' : Pf Γ (pairF w τ b) 0) (inner' : Pf Γ (pairF i' j' τ) 0)
    (child₁ : Pf Γ (body k U T D z i i') d)
    (child₂ : Pf Γ (body k U T D z j j') d) :
    Pf Γ (body k U T D z a b) (max d (2^232)+2400) := by
  refine bodyIntro (d:=max d (2^232)+2390) ?_
  intro m Δ g e s t u
  obtain ⟨l,r,_⟩ := unpack u
  have p := Gate.binaryShort (D:=g D) op hop (A.map e) (G.map e) (pad l (by decide))
    (MP.numMap e na) (MP.numMap e ni) (MP.numMap e nj)
    (mapLit e label) (mapPair e outer) (mapPair e inner)
  have q := Gate.binaryShort (D:=g D) op hop (A.map e) (G.map e) (pad r (by decide))
    (MP.numMap e nb) (MP.numMap e ni') (MP.numMap e nj')
    (mapLit e label') (mapPair e outer') (mapPair e inner')
  have bv := paired hop (below e u child₁) (below e u child₂)
  exact pad (linkage ((Gate.satCombineSize ..).trans (by decide))
    ((Gate.satCombineSize ..).trans (by decide)) p q bv) (by omega)

theorem bottom (A : Base Γ) (G : Ground Γ U)
    (nx : AddSeed.Pf Γ (number x) 0) (lit : AddSeed.Pf Γ (numeralF x 0) 0) :
    Pf Γ (body k U T D z x x) (2^232+10000) := by
  let P := pairF x x x
  have e := Force.addContext Γ P
  have base : Pf (P::Γ) (body k U T D z x x) (2^232+2400) := by
    refine bodyIntro (d:=2^232+2390) ?_
    intro m Δ g j s t u
    obtain ⟨l,r,_⟩ := unpack u
    have f := Force.comp e j
    have nx' : Pf Δ (number (g x)) 512 := (DecoderArithmetic.Values.num f nx).enlarge (by decide) (by decide)
    have n : Pf Δ (numeralF (g x) 0) 0 := mapLit f (lit.enlarge (by decide) le_rfl)
    have b := MP.Tag.mapPair j (get (d:=0) (p:=P) List.mem_cons_self)
    have p := Gate.constantShort (D:=g D) false (A.map f) (G.map f) (pad l (by decide))
      nx' nx' nx' n b n
    have q := Gate.constantShort (D:=g D) false (A.map f) (G.map f) (pad r (by decide))
      nx' nx' nx' n b n
    exact pad ((Probe.Logic.Special.Alignment.constantTo p q).andI (Probe.Logic.Special.Alignment.constantTo q p)
      (fit (by simp only [depth_and,depth,satDepth];decide))) (by decide)
  exact pad (base.inlineProof (zeroPair A nx lit)) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeBoolean

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveProofZero
section



/-! # The constant term has output zero -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction Row.Rejection
open Strong (Pf K pad fit carry ap extra get)
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_and depth_rename)
open Probe.Logic.Special.Alignment (Address index indexMap indexSize)
open Probe.Logic.Special
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Row.MP.Witness.Reach (Base)
open Trail (Stage Fits Small done)
open Probe.Calc (Tree avoids)
open Row.Rejection.Flag (Register)
open MatrixEval (E P)
open MatrixEval.Coding (pair)
open DecoderArithmetic.Values (num)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_num Line.rename_pair
  Line.rename_comp from Hub.ClassCost
variable {n m o d e k j : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula o)}
    {g : Fin n → Fin o} {C : SortContext sig} {t : Stage C m} {f : Fin m → Fin n}
    {good : HF.Formula 1} {W L l M v c a b x y z h r w i : Fin n}
    {α β γ : E} {p q : P}

open Prepared.Tag.Scheme (labelAt pairAt litTree zeroPair)
open SetArithmetic (three)

private def zeroBody : HF.Formula 6 :=
  .imp (numeralF 4 0) (.imp (numeralF 3 2)
    (.imp (pairF 3 4 2) (.imp (entryF 0 5 2 1 0) (.eq 0 4))))

def zeroLaw := universals 1 5 zeroBody

theorem zeroSize : depth zeroLaw ≤ 205 := by
  have sm := entrySize (k:=0) (by decide) (5 : Fin 6) 2 1 0
  have a : depth (numeralF (4 : Fin 6) 0) ≤ 40 := by decide +kernel
  have b : depth (numeralF (3 : Fin 6) 2) ≤ 40 := by decide +kernel
  rw [zeroLaw,universalsDepth,zeroBody,depth,depth,depth,depth,depth,Row.MP.Tag.size]
  omega

theorem useZero (h : Pf Γ (accepts zeroLaw W) 2048)
    (zz : AddSeed.Pf Γ (numeralF z 0) 0) (tag : AddSeed.Pf Γ (numeralF y 2) 0)
    (pair : AddSeed.Pf Γ (pairF y z x) 0)
    (src : Pf Γ (entryF 0 W x a b) 0) : Pf Γ (.eq b z) 2062 := by
  let ρ : Fin 6 → Fin n := Fin.cases b (Fin.cases a (Fin.cases x (three y z W)))
  have t := Deriv.specialiseBlock (n:=1) (m:=5) (ρ:=fun _ => W) (p:=zeroBody)
    h ρ (Fin.cases rfl fun i => i.elim0) (by
      have sm := zeroSize
      rw [zeroLaw,universalsDepth] at sm
      unfold price K
      omega)
  simp only [zeroBody,rename,Line.rename_num,Line.rename_pair,entryMap] at t
  exact ap (ap (ap (ap t (zz.enlarge (by decide) le_rfl)) (tag.enlarge (by decide) le_rfl))
    (pair.enlarge (by decide) le_rfl)) src

def zeroTest : P :=
  MatrixEval.Table.under (.imp (MatrixEval.Table.t (MatrixEval.zero E)
    MatrixEval.Table.a MatrixEval.Table.b) (.eq MatrixEval.Table.b (.lit 0)))

theorem checkZero (cl : Clause good zeroLaw) :
    Check good zeroTest (2^237) := by
  refine Check.pad (under (d:=2^236+120000) ?_) (by decide)
  intro n m Γ C t f W L l M v c B _ _ a b _ _ ra rb _ _ sa sb
  refine Fits.pad (labelAt (j:=0) (d:=2^236+70000) B.base (by decide) ?_) le_rfl
  intro n₁ Δ g e z nz zero
  refine Fits.pad (labelAt (j:=2) (d:=2^236+20000) (B.base.map e) (by decide) ?_) le_rfl
  intro n₂ Θ h u y ny tag
  have j := Force.comp e u
  refine Fits.pad (pairAt (d:=2^236+10000) (B.base.map j)
    (AddSeed.pad ny (by decide)) (AddSeed.pad (num u nz) (by decide)) ?_) (by decide)
  intro n₃ Ξ r o x nx eq
  let g' := r ∘ h ∘ g
  let f' := g' ∘ f
  let P := pairF (r (h z)) (r (h z)) (r (h z))
  let i := Force.addContext Ξ P
  have ext := Force.comp j (Force.comp o i)
  have z₀ := Force.comp u o
  have vac := DecoderArithmetic.Values.carry z₀ zero
  rw [Line.rename_num] at vac
  have emptyPair := zeroPair (B.base.map (Force.comp j o)) (num z₀ nz) vac
  have va : Tree (P::Ξ) t.slots f' t.reg (.var 7) (g' a) 17 :=
    .reg (ra.map g') (sa.map ext).num.arithmetic
  have vb : Tree (P::Ξ) t.slots f' t.reg (.var 8) (g' b) 17 :=
    .reg (rb.map g') (sb.map ext).num.arithmetic
  have ty := (litTree (st:=t) (ρ:=h ∘ g ∘ f) (d:=16) ny tag (by decide)).map (Force.comp o i)
  have tz := (litTree (st:=t) (ρ:=g ∘ f) (d:=15) nz zero (by decide)).map (Force.comp z₀ i)
  have nz' := num z₀ nz
  have inner := Tree.node (x:=r (h z)) (y:=r (h z)) (z:=r (h z))
    (AddSeed.pad (AddSeed.extra P nz') (by decide)) (AddSeed.get List.mem_cons_self) tz tz
  have code := Tree.node (AddSeed.pad (AddSeed.extra P nx) (by decide))
    (AddSeed.pad (AddSeed.extra P eq) (by decide)) ty inner
  intro size
  refine pad ((show Fits (P::Ξ) (t.view f' (.imp (MatrixEval.Table.t (MatrixEval.zero E)
    MatrixEval.Table.a MatrixEval.Table.b) (.eq MatrixEval.Table.b (.lit 0)))) (max (2^234) (2^236)+6)
    from (B.map ext).require (d:=2^234) (by decide : 0 ≤ 1)
      code va vb ⟨trivial,trivial,trivial⟩ (by decide : 7 ≠ 11) (by decide : 8 ≠ 11) ?_)
        size |>.inlineProof emptyPair) (by decide)
  intro Ω k prem
  have h₀ := DecoderArithmetic.Values.carry k (AddSeed.extra P vac)
  have tag' := DecoderArithmetic.Values.carry (Force.comp o (Force.comp i k)) tag
  have h₂ := DecoderArithmetic.Values.carry k (AddSeed.extra P eq)
  rw [Line.rename_num] at h₀ tag'
  rw [Line.rename_pair] at h₂
  have ans := useZero (cl ((B.map ext).map k).ready.valid) h₀ tag' h₂ prem
  let D := HF.Formula.eq (g' b) (r (h z))
  let l' := Force.addContext Ω D
  let j' := Force.comp k l'
  have rr := (litTree (st:=t) (ρ:=g ∘ f) (d:=0) nz zero (by decide)).map
    (Force.comp z₀ (Force.comp i j'))
  have ll : Tree (D::Ω) t.slots f' t.reg (.var 8) (g' b) 0 :=
    .reg (rb.map g') (sb.map (Force.comp ext j')).num.arithmetic
  have lit := Tree.checkEq (t:=t) ((B.map ext).base.map j') ll rr
    (AddSeed.get List.mem_cons_self) (by decide) (by decide)
  exact fun size => pad ((lit size).inlineProof ans) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveProofZero
