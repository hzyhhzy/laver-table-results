import Hub.CodeSiteTagSchemeRules
import Hub.CodeRowUnaryLookupTag
import Hub.CodeSitePositiveProofTail
import Hub.CodeRowBinderAlignVariables
import Hub.CodeRowShiftValue
import Hub.CodeRowFlagLow
import Hub.CodeRowUnaryLookupBase
import Hub.CodeRowLogicReflQuant
import Hub.CodeSiteTagReport
import Hub.CodeRowGateRejectKey

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeGeneralize
section



/-! # Generalising a sentence at every live assignment -/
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

theorem generalize (a : Supplied Γ G S Λ)
    (nz : Pf Γ (number z) 512) (nx : Pf Γ (number x) 512) (nh : Pf Γ (number h) 512)
    (tag : Pf Γ (numeralF h 9) 0) (pair : Pf Γ (pairF h x z) 0)
    (child : Pf Γ (valid (S 2) (S 3) x) d) :
    Pf Γ (valid (S 2) (S 3) z) (max d (2^233) + 10000) := by
  refine validIntro (d:=max d (2^233)+9992) ?_
  intro m Δ g e σ live
  let U := g (S 2)
  let D := g (S 3)
  let H := HF.Formula.mem 0 U.succ
  let J := ordered 1 σ.succ.succ 0
  let Ω := H :: Δ.map (rename Fin.succ)
  let Ξ := J :: Ω.map (rename Fin.succ)
  have b := Strong.bind Δ H
  have i := Force.comp b (Strong.bind Ω J)
  have ord : Pf Ξ J 0 := get List.mem_cons_self
  have v : Pf Ξ (.mem 1 U.succ.succ) 0 :=
    Strong.raise J (get (Γ:=Ω) List.mem_cons_self)
  let G₀ := a.ground.map e
  have l := liveStack (h:=1) (x:=σ.succ.succ) (τ:=0) (G₀.map i)
    (pad (carry i live) (by decide)) v ord
  have sub := carry (Force.comp e i) child
  rw [validMap] at sub
  have target : Pf Δ (onStacks U D (g x) σ) (max d 8448 + 16) := by
    apply (validUse sub l).impI.allI.impI.allI.enlarge _ le_rfl
    simp only [price,depth,J,H,satDepth,DecoderLookup.orderedDepth,Strong.K]
    decide
  have u := Gate.universal (D:=D) (a.basis.map e) G₀ (pad live (by decide))
    (MP.numMap e nz) (MP.numMap e nh) (MP.numMap e nx)
    (MP.Tag.mapLit e tag) (MP.Tag.mapPair e pair)
  have cost := onStacksSize (g (S 2)) D (g x) σ
  have p := u.right (fit (by simp only [depth_and,depth,satDepth];omega))
  exact pad (ap p target) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeGeneralize

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeSentence
section




/-! # Writing any of the three sentence cases -/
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
variable {goal : MatrixEval.P} {o : Nat} {Θ : List (HF.Formula o)} {g : Fin n → Fin o}

open private DecoderArithmetic.Unpair.beforeStart DecoderArithmetic.Unpair.beforeStep from Hub.CodeDecoderReachOpen

private theorem zeroSmall (A : Base Γ)
    (nx : AddSeed.Pf Γ (number x) 512) (nr : AddSeed.Pf Γ (number r) 0)
    (zero : AddSeed.Pf Γ (numeralF i 0) 0) (low : Pf Γ (.mem x r) d) :
    Pf Γ (.mem i r) (d+100000) := by
  rw [numeralF] at zero
  have c : DecoderArithmetic.Values.Cases Γ (DecoderArithmetic.Unpair.before 1 0) i 320 := by
    refine ⟨by decide +kernel,?_,?_⟩
    · intro m Δ f k u e
      exact DecoderArithmetic.Unpair.beforeStart (A.facts.data.map k).basis.env
        (AddSeed.pad (DecoderArithmetic.Values.carry k zero) (by decide)) e
    intro m Δ f k u v s h
    exact DecoderArithmetic.Unpair.beforeStep (a:=f i) s h
  let N := HF.Formula.mem x r
  let e := Force.addContext Γ N
  have C := MP.Witness.Reach.Grow.comparisons A
  have t : AddSeed.Pf Γ (DecoderArithmetic.Unpair.before i x) 1016 :=
    c.induct A.facts.data.seed C.empty nx
  have s := MP.Strict.weakStrict (A.map e).facts (AddSeed.extra N nx)
    (AddSeed.pad (AddSeed.extra N nr) (by decide)) (AddSeed.extra N t)
    (AddSeed.get (d:=0) List.mem_cons_self)
  exact pad ((s.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof low) (by omega)

theorem Placed.sentence (a : Placed Γ G Λ S st ρ L r R l M c v)
    (pos : Tree Γ st.slots ρ st.reg (.var 15) z 16)
    (one : AddSeed.Pf Γ (number h) 0) (label : AddSeed.Pf Γ (numeralF h 1) 0)
    (ni : AddSeed.Pf Γ (number i) 0) (zero : AddSeed.Pf Γ (numeralF i 0) 0)
    (arg : Tree Γ st.slots ρ st.reg α x 16)
    (fresh : avoids 11 α) (p : Pf Γ (valid (S 2) (S 3) x) d) :
    Fits Γ (st.view ρ (writeAxiom α)) (max d (2^235)+2^229) := by
  let H := st.view ρ (.lt (MatrixEval.Table.plus (.var 15) α) (.var 14))
  let Q := st.view ρ (testAxiom (.var 15) α)
  change Fits Γ (H.imp Q) _
  intro size
  have hs := size
  rw [depth] at hs
  let e := Force.addContext Γ H
  let b := a.map e
  have u := b.sum (pos.map e) (arg.map e) (get List.mem_cons_self)
    (by change depth H ≤ _;omega)
  have key := b.box.plain b.book.basis u.1
  have small := zeroSmall b.book.basis (pos.map e).numeric b.box.nr (AddSeed.extra H zero) u.1
  have q := b.write (form:=true) (h:=h) (AddSeed.pad (AddSeed.extra H one) (by decide))
    (AddSeed.pad (AddSeed.extra H label) (by decide)) (pos.map e) (arg.map e)
    (litTree (AddSeed.extra H ni) (AddSeed.extra H zero) (by decide))
    (by rw [avoids];decide) fresh trivial (pad key (by omega : _ ≤ 2^235))
    (pad u.2 (by decide)) (pad small (by decide)) (extra H p)
  have y : Pf (H :: Γ) Q (max d (2^235)+2^228) := pad (q (by change depth Q ≤ _;omega)) (by omega)
  exact y.impI.enlarge (max_le le_rfl (by unfold price Strong.K;omega)) (by omega)
open DecoderArithmetic.Values (num)
open Source.Forcing.Arithmetic.Test (numeralF)

private theorem closedStep (a : Placed Γ G Λ S st ρ L r R l M c v)
    (pos : Tree Γ st.slots ρ st.reg (.var 15) z 3)
    (arg : Tree Γ st.slots ρ st.reg (.var 16) x 3)
    (one : AddSeed.Pf Γ (number h) 0) (label : AddSeed.Pf Γ (numeralF h 1) 0)
    (ni : AddSeed.Pf Γ (number i) 0) (zero : AddSeed.Pf Γ (numeralF i 0) 0)
    (nj : AddSeed.Pf Γ (number j) 0) (tag : AddSeed.Pf Γ (numeralF j 9) 0)
    (ny : AddSeed.Pf Γ (number y) 0) (p : AddSeed.Pf Γ (pairF j x y) 0)
    (nw : AddSeed.Pf Γ (number w) 0) (step : AddSeed.Pf Γ (successor z w) 0) :
    Fits Γ (st.view ρ closeTest) (2^237) := by
  refine (a.premise (d:=2^236) true (Input.next pos (AddSeed.pad nw (by decide))
    (step.enlarge (by decide) le_rfl)) (Input.reg arg (by decide)) (literal ni zero (by decide))
    (goal:=writeAxiom (MatrixEval.RejectPath.TheoryCode.allAt (.var 16 : E))) ?_).pad (by decide)
  intro Θ e child
  have q := generalize (d:=0) (a.book.map e)
    ((num e ny).enlarge (by decide) (by decide)) ((num e arg.numeric).enlarge (by decide) le_rfl)
    ((num e nj).enlarge (by decide) (by decide))
    (MP.Tag.mapLit e (tag.enlarge (by decide) le_rfl))
    (MP.Tag.mapPair e (p.enlarge (by decide) le_rfl)) child
  have next : Tree Γ st.slots ρ st.reg (MatrixEval.RejectPath.TheoryCode.allAt (.var 16 : E)) y 16 :=
    .node (AddSeed.pad ny (by decide)) (AddSeed.pad p (by decide))
      (litTree nj tag (by decide)) (arg.raise (by decide))
  exact ((a.map e).sentence ((pos.map e).raise (by decide)) (num e one)
    (MP.Tag.mapLit e (label.enlarge (by decide) le_rfl) |>.arithmetic)
    (num e ni) (MP.Tag.mapLit e (zero.enlarge (by decide) le_rfl) |>.arithmetic)
    (next.map e) ⟨trivial,show (16:Nat) ≠ 11 by decide⟩ q).pad (by decide)

private theorem placeClose (a : Placed Γ G Λ S st ρ L r R l M c v)
    (pos : Register st ρ 15 z) (arg : Register st ρ 16 x)
    (nz : AddSeed.Pf Γ (number z) 0) (nx : AddSeed.Pf Γ (number x) 0) :
    Fits Γ (st.view ρ closeTest) (2^241) := by
  refine (successorAt (d:=2^238+153400) a.book.basis nz ?_).pad (by decide)
  intro o₁ Θ₁ g₁ e₁ w nw step
  refine labelAt (d:=2^238+103400) (a.book.basis.map e₁) (j:=0) (by decide) ?_
  intro o₂ Θ₂ g₂ e₂ i ni zero
  let b := Force.comp e₁ e₂
  refine labelAt (d:=2^238+53400) (a.book.basis.map b) (j:=1) (by decide) ?_
  intro o₃ Θ₃ g₃ e₃ h nh one
  let t := Force.comp b e₃
  refine labelAt (d:=2^238+3400) (a.book.basis.map t) (j:=9) (by decide) ?_
  intro o₄ Θ₄ g₄ e₄ j nj nine
  let l := Force.comp t e₄
  refine pairAt (d:=2^238) (a.book.basis.map l) (AddSeed.pad nj (by decide))
    (AddSeed.pad (num l nx) (by decide)) ?_
  intro o₅ Θ₅ g₅ e₅ y ny p
  let s := Force.comp e₄ e₅
  let u := Force.comp e₃ s
  let k := Force.comp e₂ u
  let b := Force.comp e₁ k
  have lit := DecoderArithmetic.Values.carry u zero
  have lab := DecoderArithmetic.Values.carry s one
  have tag := DecoderArithmetic.Values.carry e₅ nine
  rw [Line.rename_num] at lab lit tag
  exact (closedStep (a.map b) (.reg (pos.map _) (AddSeed.pad (num b nz) (by decide)))
    (.reg (arg.map _) (AddSeed.pad (num b nx) (by decide))) (num s nh) lab (num u ni) lit
    (num e₅ nj) tag ny p (num k nw) (DecoderArithmetic.Values.succMap k step)).pad (by decide)

theorem close : Clause G Λ closeTest := by
  intro n Γ S L r R l M c v a ρ lim m Δ g i z x w nz nx _
  have b := ((a.place lim).map i).push z 15 (by decide)
  have t := (b.push x 16 (by decide)).push w 17 (by decide)
  exact placeClose t ⟨.there (.there .here),rfl,rfl⟩ ⟨.there .here,rfl,rfl⟩
    nz.num.arithmetic nx.num.arithmetic

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeSentence

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeEmitRow
section



/-! # Emitting the Separation and Collection axiom rows

Read an agreement at depth zero. The sentence code is built from the same
two registers used to read the body. The semantic proof is applied at the
actual code in the extended context before testing the output bound.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction Row Row.Rejection
open Source.Forcing.Arithmetic.Test (numeralF)
open Item1SchemaChallenge (sig)
open Trail (Fits Stage)
open Probe.Calc (Tree)
open Row.Rejection.Flag (Register)
open DecoderArithmetic.Values (num)
variable {n m : Nat} {Γ : List (HF.Formula n)}
    {x y t z i h w p q a b L r R l M c v : Fin n} {k : Bool}
    {C : SortContext sig} {st : Stage C m} {ρ : Fin m → Fin n}
    {G : HF.Formula 1} {Λ : List (HF.Formula 0)} {S : Fin 6 → Fin n}

namespace Emit

def test (k : Bool) : MatrixEval.P := .imp (antecedent k) (writeAxiom (outline k))

theorem emit (sem : Semantic G Λ k)
    (run : Placed Γ G Λ S st ρ L r R l M c v)
    (pos : Register st ρ 15 x) (rx : Register st ρ 16 p) (ry : Register st ρ 17 q)
    (nx : AddSeed.Pf Γ (number x) 0)
    (np : AddSeed.Pf Γ (number p) 0) (nq : AddSeed.Pf Γ (number q) 0)
    (s : Stamp Γ k x y i h w t z)
    (ny : AddSeed.Pf Γ (number y) 0) (zero : AddSeed.Pf Γ (numeralF y 0) 0)
    (na : AddSeed.Pf Γ (number a) 0) (one : AddSeed.Pf Γ (numeralF a 1) 0)
    (nb : AddSeed.Pf Γ (number b) 0) (rd : Probe.Logic.Read Γ p q p q (wrapped k) b)
    (tree : Tree Γ st.slots ρ st.reg (outline k) b 16) :
    Fits Γ (st.view ρ (test k)) (2^239+2^230) := by
  refine (read (d:=2^239+2^229) (goal:=writeAxiom (outline k)) run s zero
    pos rx ry np nq ?_).pad (by decide)
  intro Θ e child
  have u := sem (run.book.map e) ((num e ny).enlarge (by decide) le_rfl)
    ((labelMap e zero).enlarge (by decide) le_rfl)
    ((num e np).enlarge (by decide) le_rfl) ((num e nq).enlarge (by decide) le_rfl)
    ((num e nb).enlarge (by decide) le_rfl) (rd.map e) child
  exact (run.map e).sentence (.reg (pos.map id) (AddSeed.pad (num e nx) (by decide)))
    (num e na) (labelMap e one) (num e ny) (labelMap e zero)
    (tree.map e) (avoidsOutline k) u

end Emit
end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeEmitRow

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTableExact
section


/-! # Generating a pair code and its semantic decomposition together -/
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
open private Line.rename_num Line.rename_pair from Hub.ClassCost
open private Calc.uniqueReg from Hub.CodeRowShiftRead

/-- Keep the pair and literal equations at height zero, even when
a term is generated deep inside another operation. The same objects
then work in the satisfaction laws and the address computation. -/
inductive Exact (Γ : List (HF.Formula n)) (t : Stage B m) (f : Fin m → Fin n) :
    E → Fin n → Nat → Prop where
  | reg {x : Fin n} {j k : Nat} (h : Tree Γ t.slots f t.reg (.var j) x k) :
      Exact Γ t f (.var j) x k
  | lit {x : Fin n} {j k : Nat} (nx : AddSeed.Pf Γ (number x) 0) (hj : j ≤ 31)
      (p : AddSeed.Pf Γ (numeralF x j) 0) : Exact Γ t f (.lit j) x k
  | node {x y z : Fin n} {a b : E} {k : Nat} (nz : AddSeed.Pf Γ (number z) 0)
      (eq : AddSeed.Pf Γ (pairF x y z) 0)
      (l : Exact Γ t f a x k) (r : Exact Γ t f b y k) :
      Exact Γ t f (.bin .pair a b) z (k+1)

theorem Exact.tree (p : Exact Γ t f α x k) : Tree Γ t.slots f t.reg α x k := by
  induction p with
  | reg h => exact h
  | lit n j h => exact .lit (AddSeed.pad n (by decide)) j (AddSeed.pad h (by decide))
  | node n h _ _ l r => exact .node (AddSeed.pad n (by decide)) (AddSeed.pad h (by decide)) l r

theorem Exact.regEq (p : Exact Γ t f (.var j) x k) (h : Tree Γ t.slots f t.reg (.var j) y 3) :
    x = y := Calc.uniqueReg (t:=t) p.tree h

theorem Exact.number (p : Exact Γ t f α x k) : Pf Γ (VonNeumannArithmetic.number x) 512 :=
  p.tree.numeric.enlarge (by decide) le_rfl

theorem Exact.map (p : Exact Γ t f α x k) (e : Force.extend g Γ Δ) :
    Exact Δ t (g ∘ f) α (g x) k := by
  induction p with
  | reg h => exact .reg (h.map e)
  | lit n j h =>
    have p := DecoderArithmetic.Values.carry e h
    rw [Line.rename_num] at p
    exact .lit (num e n) j p
  | node n h _ _ l r =>
    have p := DecoderArithmetic.Values.carry e h
    rw [Line.rename_pair] at p
    exact .node (num e n) p l r

/-- A short expression builds a certificate for the particular code
it computes. Height accounting adds the two operand costs. -/
def Generate (Γ : List (HF.Formula n)) (t : Stage B m) (f : Fin m → Fin n)
    (α : E) (k cost : Nat) : Prop :=
  ∀ {u : Nat} {Δ : List (HF.Formula u)} {g : Fin n → Fin u} {d : Nat},
    Force.extend g Γ Δ → Base Δ →
    (∀ {w : Nat} {Θ : List (HF.Formula w)} {h : Fin u → Fin w},
      Force.extend h Δ Θ → ∀ z, Exact Θ t (h ∘ g ∘ f) α z k →
      Pf Θ .bot d) → Pf Δ .bot (d+cost)

theorem Generate.reg (v : Tree Γ t.slots f t.reg (.var j) x 3) :
    Generate Γ t f (.var j) k 0 := by
  intro u Δ g d i _ body
  have h : Tree Γ t.slots f t.reg (.var j) x k := by
    cases v with | reg r n => exact .reg r n
  exact body (Force.sameContext Δ) (g x) (.reg (h.map i))

theorem Generate.lit (hj : j ≤ 31) : Generate Γ t f (.lit j) k (1500*j+1000) := by
  intro u Δ g d i A body
  refine chooseLabel (Q:=.bot) (d:=d) A hj (of_decide_eq_true rfl) ?_
  intro w Θ h e z nz tag
  exact body e z (.lit nz hj tag)

theorem Generate.node (l : Generate Γ t f α k d) (r : Generate Γ t f β k e) :
    Generate Γ t f (pair α β) (k+1) (3300+e+d) := by
  intro u Δ g s i A body
  rw [← Nat.add_assoc,← Nat.add_assoc]
  apply l i A
  intro w Θ h j x hx
  apply r (Force.comp i j) (A.map j)
  intro v Ξ b r' y hy
  refine join ((A.map j).map r') ((hx.map r').tree.numeric) hy.tree.numeric ?_
  intro Ω a nz eq
  exact body (Force.comp j (Force.comp r' a)) 0
    (.node nz eq ((hx.map r').map a) (hy.map a))

theorem Generate.atValue {Q : HF.Formula n} (v : Generate Γ t f α k e)
    (A : Base Γ) (sq : depth Q ≤ 2^245)
    (run : ∀ {u : Nat} {Δ : List (HF.Formula u)} {g : Fin n → Fin u},
      Force.extend g Γ Δ → ∀ x, Exact Δ t (g ∘ f) α x k → Pf Δ (rename g Q) d) :
    Pf Γ Q (d+e+20) := by
  let N := Q.imp .bot
  let i := Force.addContext Γ N
  have p : Pf (N::Γ) .bot (d+2+e) := by
    refine v i (A.map i) ?_
    intro w Θ j s z hz
    have no := carry s (get (Γ:=N::Γ) (p:=N) (d:=0) List.mem_cons_self)
    unfold N at no
    rw [rename,rename] at no
    exact pad (ap no (run (Force.comp i s) _ hz)) (by omega)
  apply p.impI.classical.enlarge _ (by omega)
  simp only [Strong.K,price,N,depth]
  omega

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTableExact

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemePattern
section



/-! # Generate the wrapper code and its parse in the same extension

Every node in the arithmetic expression names the actual code used by
the semantic derivation. The two holes retain their register addresses.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row Row.Rejection
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open MatrixEval (E)
open MatrixEval.RejectPath (Pattern)
open Trail (Fits Stage)
open Probe.Calc (Tree)
open Row.Rejection.Flag (Register)
open MP.Witness.Reach (Base)
open Probe.Logic (Read)
open Probe.Logic.Special.Counter (Exact Generate)
variable {n m d h : Nat} {Γ : List (HF.Formula n)}
  {C : SortContext sig} {st : Stage C m} {ρ : Fin m → Fin n}
  {p q x : Fin n} {goal : MatrixEval.P}

private def fee : Pattern → Nat
  | .x | .y | .z | .w => 0
  | .lit i => 1500 * i + 1000
  | .node l r => 3300 + fee r + fee l

private def shallow : Pattern → Nat → Bool
  | .x, _ | .y, _ | .z, _ | .w, _ => true
  | .lit i, _ => decide (i ≤ 31)
  | .node .., 0 => false
  | .node l r, h+1 => shallow l h && shallow r h

private theorem buildCode (a : Pattern) (ok : shallow a h = true)
    (rx : Tree Γ st.slots ρ st.reg (.var 16) p 3)
    (ry : Tree Γ st.slots ρ st.reg (.var 17) q 3) :
    Generate Γ st ρ (atRegisters a) h (fee a) := by
  induction a generalizing h with
  | x | z => exact Generate.reg rx
  | y | w => exact Generate.reg ry
  | lit i => exact Generate.lit (of_decide_eq_true ok)
  | node l r left right =>
    cases h with
    | zero => contradiction
    | succ j =>
      rw [shallow,Bool.and_eq_true] at ok
      exact Generate.node (left ok.left) (right ok.right)

private theorem parseCode (a : Pattern)
    (rx : Tree Γ st.slots ρ st.reg (.var 16) p 3)
    (ry : Tree Γ st.slots ρ st.reg (.var 17) q 3)
    (np : AddSeed.Pf Γ (number p) 0) (nq : AddSeed.Pf Γ (number q) 0)
    (e : Exact Γ st ρ (atRegisters a) x h) :
    AddSeed.Pf Γ (number x) 0 ∧ Read Γ p q p q a x := by
  induction a generalizing x h with
  | x =>
    change Exact Γ st ρ (.var 16) x h at e
    rw [e.regEq rx]; exact ⟨np,.x⟩
  | y =>
    change Exact Γ st ρ (.var 17) x h at e
    rw [e.regEq ry]; exact ⟨nq,.y⟩
  | z =>
    change Exact Γ st ρ (.var 16) x h at e
    rw [e.regEq rx]; exact ⟨np,.z⟩
  | w =>
    change Exact Γ st ρ (.var 17) x h at e
    rw [e.regEq ry]; exact ⟨nq,.w⟩
  | lit i =>
    change Exact Γ st ρ (.lit i) x h at e
    cases e with
    | lit n _ tag => exact ⟨n,.lit (tag.enlarge (by decide) le_rfl)⟩
  | node l r left right =>
    change Exact Γ st ρ (.bin .pair (atRegisters l) (atRegisters r)) x h at e
    cases e with
    | node n eq u v =>
      obtain ⟨ni,i⟩ := left u
      obtain ⟨nj,j⟩ := right v
      exact ⟨n,.pair (ni.enlarge (by decide) le_rfl) (nj.enlarge (by decide) le_rfl)
        (eq.enlarge (by decide) le_rfl) i j⟩

theorem wrapAt (A : Base Γ) (k : Bool) (rx : Register st ρ 16 p) (ry : Register st ρ 17 q)
    (np : AddSeed.Pf Γ (number p) 0) (nq : AddSeed.Pf Γ (number q) 0)
    (go : ∀ {o : Nat} {Θ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Θ →
      ∀ x, AddSeed.Pf Θ (number x) 0 → Read Θ (g p) (g q) (g p) (g q) (wrapped k) x →
      Tree Θ st.slots (g ∘ ρ) st.reg (outline k) x 16 →
      Fits Θ (st.view (g ∘ ρ) goal) d) :
    Fits Γ (st.view ρ goal) (d+2^230) := by
  have u : Tree Γ st.slots ρ st.reg (.var 16) p 3 := .reg rx (AddSeed.pad np (by decide))
  have v : Tree Γ st.slots ρ st.reg (.var 17) q 3 := .reg ry (AddSeed.pad nq (by decide))
  have b : Generate Γ st ρ (atRegisters (wrapped k)) 16 (fee (wrapped k)) :=
    buildCode (st:=st) (h:=16) (wrapped k) (by cases k <;> decide) u v
  have cost : fee (wrapped k) ≤ 1000000 := by cases k <;> decide
  intro sm
  refine Strong.pad (b.atValue (d:=d) A sm ?_) (by omega)
  intro o Θ g l x h
  obtain ⟨nx,r⟩ := parseCode (st:=st) (wrapped k) (u.map l) (v.map l)
    (DecoderArithmetic.Values.num l np) (DecoderArithmetic.Values.num l nq) h
  rw [wrapEq] at h
  exact mapped (go l x nx r h.tree) sm

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemePattern

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeEmit
section



/-! # Assembling the two fixed axiom clauses from their semantic deductions -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction Row Row.Rejection
open Source.Forcing.Arithmetic.Test (numeralF)
open Item1SchemaChallenge (sig)
open Trail (Fits Stage)
open Probe.Calc (Tree)
open Row.Rejection.Flag (Register)
open DecoderArithmetic.Values (num)
variable {n m : Nat} {Γ : List (HF.Formula n)}
    {x y t z i h w p q a b L r R l M c v : Fin n} {k : Bool}
    {C : SortContext sig} {st : Stage C m} {ρ : Fin m → Fin n}
    {G : HF.Formula 1} {Λ : List (HF.Formula 0)} {S : Fin 6 → Fin n}

namespace Emit
private theorem atStage (sem : Semantic G Λ k)
    (run : Placed Γ G Λ S st ρ L r R l M c v)
    (pos : Register st ρ 15 x) (rx : Register st ρ 16 p) (ry : Register st ρ 17 q)
    (nx : AddSeed.Pf Γ (number x) 0)
    (np : AddSeed.Pf Γ (number p) 0) (nq : AddSeed.Pf Γ (number q) 0) :
    Fits Γ (st.view ρ (test k)) (2^241) := by
  refine (labelAt (j:=0) (goal:=test k) (d:=2^240+160200)
    run.book.basis (by decide) ?_).pad (by decide)
  intro m₁ Δ₁ g₁ e₁ y ny zero
  refine labelAt (j:=1) (goal:=test k) (d:=2^240+110200)
    (run.book.basis.map e₁) (by decide) ?_
  intro m₂ Δ₂ g₂ e₂ a na one
  let r := Force.comp e₁ e₂
  refine withStamp (d:=2^240) (goal:=test k) (run.book.basis.map r) k
    (AddSeed.pad (num r nx) (by decide)) (AddSeed.pad (num e₂ ny) (by decide)) ?_
  intro m₃ Δ₃ g₃ e₃ i h w t z s
  let u := Force.comp r e₃
  refine (wrapAt (d:=2^239+2^230) (goal:=test k) (run.book.basis.map u) k
    (rx.map (g₃ ∘ g₂ ∘ g₁)) (ry.map (g₃ ∘ g₂ ∘ g₁)) (num u np) (num u nq) ?_).pad (by decide)
  intro m₄ Δ₄ g₄ e₄ b nb rd tree
  let v := Force.comp u e₄
  let j := Force.comp e₃ e₄
  let l := Force.comp e₂ j
  have keepY := num l ny
  have litY := labelMap l zero
  exact emit sem (run.map v) (pos.map (g₄ ∘ g₃ ∘ g₂ ∘ g₁)) (rx.map (g₄ ∘ g₃ ∘ g₂ ∘ g₁)) (ry.map (g₄ ∘ g₃ ∘ g₂ ∘ g₁))
    (num v nx) (num v np) (num v nq) (s.map e₄)
    keepY litY (num j na) (labelMap j one) nb rd tree

theorem clause (sem : Semantic G Λ k) : Clause G Λ (test k) := by
  intro n Γ S L r R l M c v a ρ lim m Δ g i z x y nz nx ny
  have b := ((a.place lim).map i).push z 15 (by decide)
  have t := (b.push x 16 (by decide)).push y 17 (by decide)
  exact atStage sem t ⟨.there (.there .here),rfl,rfl⟩ ⟨.there .here,rfl,rfl⟩
    ⟨.here,rfl,rfl⟩ nz.num.arithmetic nx.num.arithmetic ny.num.arithmetic

end Emit

theorem Semantic.sep (h : Semantic G Λ false) : Clause G Λ sepTest := Emit.clause h

theorem Semantic.collect (h : Semantic G Λ true) : Clause G Λ collTest := Emit.clause h

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeEmit

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeLive
section




/-! # Carrying the test of the body through the outer binders -/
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
variable {X R Y W Z σ : Fin n} {G : HF.Formula 1} {S : Fin 6 → Fin n}
  {Λ : List (HF.Formula 0)} {l : Nat} {ρ : Fin l → Fin n}
open GuardRewrite (Bi)
open Row.Propositional (law combine)
open MatrixEval.RejectPath (Pattern)
open MatrixEval.RejectPath.TheoryCode (memAt allAt someAt)
open MatrixEval (op)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Probe.Logic (Read)
attribute [local instance] instCodingPattern

structure Mark (Γ : List (HF.Formula n)) (k : Bool) (S : Fin 6 → Fin n)
    (z p q : Fin n) : Prop where
  nz : Pf Γ (number z) 0
  zero : Pf Γ (empty z) 0
  step : Pf Γ (body k (S 2) (S 4) (S 3) z p (if k then q else p)) 120

theorem Mark.map (h : Mark Γ k S z p q) (i : Force.extend f Γ Δ) :
    Mark Δ k (f ∘ S) (f z) (f p) (f q) := by
  have a := carry i h.step
  rw [bodyMap,apply_ite f] at a
  exact ⟨MP.numMap i h.nz,carry i h.zero,a⟩

def outer (k : Bool) : Pattern :=
  if k then op 7
    (allAt (op 7 (memAt (.lit 0) (.lit 1)) (someAt .x)))
    (someAt (allAt (op 7 (memAt (.lit 0) (.lit 2)) (someAt (markedBody true)))))
  else someAt (allAt sepLine)

theorem semanticOfOuter
    (go : ∀ {n} {Γ : List (HF.Formula n)} {S : Fin 6 → Fin n} {z p q s x X a : Fin n},
      Supplied Γ G S Λ → Mark Γ k S z p q → Pf Γ (.mem s (S 2)) 0 →
      Pf Γ (.mem x (S 2)) 0 → Pf Γ (ordered x s X) 0 → Pf Γ (.mem X (S 2)) 0 →
      Pf Γ (number a) 0 → Read Γ p q p q (outer k) a → Pf Γ (sat (S 2) (S 3) a X) (2^238)) :
    Semantic G Λ k := by
  intro n Γ S z p q a B nz zero _ _ na read step
  rw [numeralF] at zero
  have M : Mark Γ k S z p q := ⟨nz,zero,step⟩
  rw [show wrapped k = allAt (outer k) by cases k <;> rfl] at read
  refine pad (validIntro (d:=2^238+40000) ?_) (by decide)
  intro m Δ f i s ls
  refine pad (underAll (d:=2^238) (B.map i) ls (MP.numMap i na) (read.map i) ?_) (by decide)
  intro r Θ g j x X b lx o lX nb rb
  exact go ((B.map i).map j) ((M.map i).map j) (carry j ls) lx o lX nb rb

def threeSlots (a b c : Fin n) (i : Fin 3) := if i = 0 then a else if i = 1 then b else c

theorem stackThree (ls : Pf Γ (.mem s U) 0)
    (lx : Pf Γ (.mem x U) 0) (rx : Pf Γ (ordered x s t) 0) (lt : Pf Γ (.mem t U) 0)
    (ly : Pf Γ (.mem y U) 0) (ry : Pf Γ (ordered y t v) 0) (lv : Pf Γ (.mem v U) 0)
    (lz : Pf Γ (.mem z U) 0) (rz : Pf Γ (ordered z v w) 0) :
    Stack Γ U w (threeSlots z y x) := by
  simp only [Stack]
  exact ⟨v,lv,lz,rz,t,lt,ly,ry,s,ls,lx,rx,trivial⟩

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeLive

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeSepFilter
section



/-! # A single Separation predicate for arbitrary internal formula codes

The assignment B already contains the duplicate input x. The only
witness to be constructed at a member y is the stack with y on top.
-/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row Row.Rejection
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K fit room pad carry get extra ap)
open SetArithmetic (rename)
open Row.MP (sat satMap satDepth)
open Row.Propositional (law lawSize)
open Source.Forcing.Decoder (four four_map)
open DecoderLookup (orderedDepth)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open private Line.rename_and Line.rename_ex Line.rename_number Line.rename_comp
  from Hub.ClassCost
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {Q : HF.Formula n}
    {G : HF.Formula 1} {Λ : List (HF.Formula 0)} {S : Fin 6 → Fin n}
    {U D X B x y p b z t u v : Fin n}

def sepPoint (y U D p B : Fin n) :=
  ex (andF (sat U.succ D.succ p.succ 0) (ordered y.succ B.succ 0))

def sepFilter : HF.Formula 5 := sepPoint 0 1 2 3 4

theorem sepPointSize (y U D p B : Fin n) : depth (sepPoint y U D p B) ≤ 210 := by
  simp only [sepPoint,depth_ex,depth_and,satDepth,orderedDepth]
  decide

theorem sepFilterSize : depth sepFilter ≤ 210 := sepPointSize ..

theorem sepPointMap (f : Fin n → Fin m) :
    rename f (sepPoint y U D p B) = sepPoint (f y) (f U) (f D) (f p) (f B) := by
  rw [sepPoint,Line.rename_ex,Line.rename_and,satMap,Order.renameOrdered]
  rfl

theorem sepTestEq (y U D p B : Fin n) :
    Strong.test sepFilter (four U D p B) y = sepPoint y U D p B := by
  rw [Strong.test,sepFilter,sepPointMap]
  rfl

theorem sepRow (w : Pf Γ (Strong.law sepFilter x b (four U D p B)) 0) (y : Fin n) :
    Pf Γ (law (.mem y b) (andF (.mem y x) (sepPoint y U D p B))) 2 := by
  let σ := four U D p B
  have small := sepFilterSize.trans (show 210 ≤ 1000 by decide)
  have h := Strong.rowSize small x.succ b.succ (Fin.succ ∘ σ) 0
  have t := (w.allE y).enlarge (max_le le_rfl (fit (by
    change depth (.all (Strong.row sepFilter x.succ b.succ (Fin.succ ∘ σ) 0)) ≤ 4000
    rw [depth]; omega))) le_rfl
  rw [Strong.renameRow] at t
  have a : Pf Γ (Strong.row sepFilter x b σ y) 2 := t
  simp only [Strong.row,Strong.part,σ,sepTestEq] at a
  exact a

theorem sepPartSize (y x U D p B : Fin n) :
    depth (andF (.mem y x) (sepPoint y U D p B)) ≤ 220 := by
  have i := sepPointSize y U D p B
  rw [depth_and,depth]
  omega

theorem sepRowSize (y b x U D p B : Fin n) :
    depth (law (.mem y b) (andF (.mem y x) (sepPoint y U D p B))) ≤ 814 :=
  lawSize (of_decide_eq_true rfl) ((sepPartSize ..).trans (by decide))

theorem sepSubset (w : Pf Γ (Strong.law sepFilter x b (four U D p B)) 0) :
    Pf Γ (Superhuge.subset b x) 2048 := by
  let P := HF.Formula.mem 0 b.succ
  have h := carry (Strong.bind Γ P) w
  rw [Strong.renameLaw,four_map] at h
  have t := ap ((sepRow h 0).left (fit ((sepRowSize ..).trans (by decide))))
    (get (d:=0) List.mem_cons_self)
  have i := t.left (fit ((sepPartSize ..).trans (by decide)))
  exact i.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeSepFilter

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeSep
section



/-! # The filtered set is itself a possible answer in the rank

The filter and the original assignment remain available when the
decoder chooses y. Downward closure of the power set supplies the
new set as an admissible witness.
-/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row Row.Rejection
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K fit room pad carry get extra ap)
open SetArithmetic (rename)
open Row.MP (sat satMap satDepth)
open Row.Propositional (law lawSize)
open Source.Forcing.Decoder (four four_map)
open DecoderLookup (orderedDepth)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open private Line.rename_and Line.rename_ex Line.rename_number Line.rename_comp
  from Hub.ClassCost
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {Q : HF.Formula n}
    {G : HF.Formula 1} {Λ : List (HF.Formula 0)} {S : Fin 6 → Fin n}
    {U D X B x y p b z t u v : Fin n}

open HistoryAgreement.Graph (Ground)
open private Row.Rejection.chooseStack from Hub.CodeRowGateRejectKey

theorem withLivePair (a : Ground Γ U) (hx : Pf Γ (.mem x U) 0)
    (hX : Pf Γ (.mem X U) 0) (sm : depth Q ≤ 2^245)
    (run : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ B, Pf Δ (.mem B (f U)) 0 → Pf Δ (ordered (f x) (f X) B) 0 →
        Pf Δ (rename f Q) d) : Pf Γ Q (max d 10000 + 128) := by
  let P := HF.Formula.mem 0 U.succ
  let R := ordered x.succ X.succ 0
  let H := andF P R
  let Θ := H :: Γ.map (rename Fin.succ)
  have e : Force.extend Fin.succ Γ (R::P::Θ) :=
    fun _ i => .tail _ (.tail _ (.tail _ (List.mem_map_of_mem i)))
  have i := run e 0 (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have l : Pf Θ H 0 := get List.mem_cons_self
  have t := (i.inlineProof (extra P (l.right (of_decide_eq_true rfl)))).inlineProof
    (l.left (of_decide_eq_true rfl))
  have z := Row.Rejection.chooseStack a (pad hX (by decide)) hx
  exact pad (z.exE (p:=H) (q:=Q) t (of_decide_eq_true rfl)
    (by unfold price Strong.K; omega)) (by omega)

def Separated (Γ : List (HF.Formula n)) (S : Fin 6 → Fin n) (x X p b : Fin n) : Prop :=
  Pf Γ (.mem X (S 2)) 0 ∧ Pf Γ (.mem x (S 2)) 0 ∧ Pf Γ (.mem b (S 2)) 0 ∧
  ∃ B, Pf Γ (.mem B (S 2)) 0 ∧ Pf Γ (ordered x X B) 0 ∧
    Pf Γ (Strong.law sepFilter x b (four (S 2) (S 3) p B)) 0

theorem Separated.map (w : Separated Γ S x X p b) (e : Force.extend f Γ Δ) :
    Separated Δ (f ∘ S) (f x) (f X) (f p) (f b) := by
  obtain ⟨lX,lx,lb,B,lB,o,r⟩ := w
  have z := carry e r
  have u := carry e o
  rw [Strong.renameLaw,four_map] at z
  rw [Order.renameOrdered] at u
  exact ⟨carry e lX,carry e lx,carry e lb,f B,carry e lB,u,z⟩

private theorem withFilter (a : Supplied Γ G S Λ) (paid : RawSeparate.sepF sepFilter ∈ Λ)
    (lX : Pf Γ (.mem X (S 2)) 0) (lx : Pf Γ (.mem x (S 2)) 0)
    (lB : Pf Γ (.mem B (S 2)) 0) (ord : Pf Γ (ordered x X B) 0)
    (sm : depth Q ≤ 2^245)
    (run : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ b, Pf Δ (.mem b (f (S 2))) 0 → Separated Δ (f ∘ S) (f x) (f X) (f p) b →
        Pf Δ (rename f Q) d) : Pf Γ Q (max d 10000 + 128) := by
  let σ := four (S 2) (S 3) p B
  let P := Strong.law sepFilter x.succ 0 (Fin.succ ∘ σ)
  let M := HF.Formula.mem 0 (S 2).succ
  let Θ := P :: Γ.map (rename Fin.succ)
  have i := Strong.bind Γ P
  have h := sepFilterSize.trans (show 210 ≤ 1000 by decide)
  have w := Strong.separate (a.laws _ paid) h x σ
  have t : Pf Θ (Strong.law sepFilter x.succ 0
      (four (S 2).succ (S 3).succ p.succ B.succ)) 0 := by
    unfold Θ P σ
    rw [four_map]
    exact get List.mem_cons_self
  have j := Row.Unary.Lookup.subsetLive (a.ground.map i) (pad (carry i lx) (by decide))
    (sepSubset t)
  have g : Force.extend Fin.succ Γ (M::Θ) := fun _ q => .tail _ (i _ q)
  have r := carry g ord
  rw [Order.renameOrdered] at r
  have L : Pf (M::Θ) M 0 := get List.mem_cons_self
  have k := run g 0 L ⟨carry g lX,carry g lx,L,B.succ,carry g lB,r,extra M t⟩
  have a' : Pf Θ (rename Fin.succ Q) (max (d+2) 9000 + 1) := by
    apply (j.cut k).enlarge _ le_rfl
    simp only [price,depth_rename,depth,Strong.K]
    omega
  exact pad (w.exE (p:=P) (q:=Q) a'
    (room ((Strong.subsetSize h x σ).trans (by decide)))
    (by unfold price Strong.K; omega)) (by omega)

theorem withSeparation (a : Supplied Γ G S Λ) (paid : RawSeparate.sepF sepFilter ∈ Λ)
    (lX : Pf Γ (.mem X (S 2)) 0) (lx : Pf Γ (.mem x (S 2)) 0)
    (sm : depth Q ≤ 2^245)
    (run : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ b, Pf Δ (.mem b (f (S 2))) 0 → Separated Δ (f ∘ S) (f x) (f X) (f p) b →
        Pf Δ (rename f Q) d) : Pf Γ Q (max d (2^228)+4096) := by
  refine pad (withLivePair (d:=max d 10000 + 128) a.ground lx lX sm ?_) (by omega)
  intro m Δ f e B lB o
  refine withFilter (d:=d) (p:=f p) (a.map e) paid (carry e lX) (carry e lx)
    lB o (by rw [depth_rename]; exact sm) ?_
  intro r Θ g i b j w
  rw [Line.rename_comp]
  exact run (Force.comp e i) b j w

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeSep

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeSepRead
section



/-! # Reading the predicate of a filtered set at an arbitrary later stack -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row Row.Rejection
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K fit room pad carry get extra ap)
open SetArithmetic (rename)
open Row.MP (sat satMap satDepth)
open Row.Propositional (law lawSize)
open Source.Forcing.Decoder (four four_map)
open DecoderLookup (orderedDepth)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open private Line.rename_and Line.rename_ex Line.rename_number Line.rename_comp
  from Hub.ClassCost
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {Q : HF.Formula n}
    {G : HF.Formula 1} {Λ : List (HF.Formula 0)} {S : Fin 6 → Fin n}
    {U D X B x y p b z t u v : Fin n}

open HistoryAgreement.Graph (Ground)
open Unary.Alignment (takeBoth)
open Row.Rejection.Trail (Fits done)

/-- A comparison at every stack actually chosen by the existential. -/
def SepShift (Γ : List (HF.Formula n)) (U D p y B v : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ u, Pf Δ (ordered (f y) (f B) u) 0 →
      Pf Δ (law (sat (f U) (f D) (f p) u) (sat (f U) (f D) (f p) (f v))) (2^236)

theorem SepShift.map (h : SepShift Γ U D p y B v) (e : Force.extend f Γ Δ) :
    SepShift Δ (f U) (f D) (f p) (f y) (f B) (f v) :=
  fun j => h (Force.comp e j)

private theorem satRoom (U D p u v : Fin n) :
    price (law (sat U D p u) (sat U D p v)) ≤ Strong.K :=
  fit ((lawSize (by rw [satDepth]; decide) (by rw [satDepth]; decide)).trans (by decide))

theorem SepShift.send (h : SepShift Γ U D p y B v) (w : Pf Γ (sepPoint y U D p B) 51) :
    Pf Γ (sat U D p v) (2^236+1000) := by
  refine pad (takeBoth (d:=2^236+100) w ((sepPointSize ..).trans (by decide))
    (by rw [satDepth]; decide) ?_) (by decide)
  intro Δ e s o
  rw [satMap]
  exact pad (ap ((h e 0 o).left (satRoom ..)) s) (by decide)

theorem SepShift.pull (h : SepShift Γ U D p y B v) (a : Ground Γ U)
    (ly : Pf Γ (.mem y U) 0) (lB : Pf Γ (.mem B U) 0) (s : Pf Γ (sat U D p v) 24) :
    Pf Γ (sepPoint y U D p B) (2^236+10000) := by
  refine pad (withLivePair (d:=2^236+256) a ly lB ((sepPointSize ..).trans (by decide)) ?_)
    (by decide)
  intro m Δ f e u _ o
  have t := carry e s
  rw [satMap] at t
  have l := ap ((h e u o).right (satRoom ..)) t
  rw [sepPointMap]
  have k : Fits Δ (sepPoint (f y) (f U) (f D) (f p) (f B)) (2^236+256) := by
    unfold sepPoint
    refine (Fits.some (d:=2^236+80) u ?_).pad (by decide)
    rw [Line.rename_and,satMap,Order.renameOrdered]
    exact ((done l).and (done o)).pad (by decide)
  exact k ((sepPointSize ..).trans (by decide))

private theorem partSize (y x U D p v : Fin n) :
    depth (andF (.mem y x) (sat U D p v)) ≤ 220 := by
  rw [depth_and,depth,satDepth]; decide

theorem SepShift.result (h : SepShift Γ U D p y B v) (a : Ground Γ U)
    (ly : Pf Γ (.mem y U) 0) (lB : Pf Γ (.mem B U) 0)
    (w : Pf Γ (Strong.law sepFilter x b (four U D p B)) 0) :
    Pf Γ (law (.mem y b) (andF (.mem y x) (sat U D p v))) (2^236+2^228) := by
  let P := HF.Formula.mem y b
  let Q := andF (.mem y x) (sat U D p v)
  have r := sepRow w y
  have s := fit ((sepRowSize y b x U D p B).trans (by decide))
  have t := fit ((sepPartSize y x U D p B).trans (by decide))
  have l := ap (extra P (r.left s)) (get (d:=0) List.mem_cons_self)
  have l' := SepShift.send (h.map (Force.addContext Γ P)) (l.right t)
  have a₁ : Fits Γ (P.imp Q) (2^236+1100) :=
    (((done (l.left t)).and (done l')).imp).pad (by decide)
  have e := Force.addContext Γ Q
  have q : Pf (Q::Γ) Q 0 := get List.mem_cons_self
  have z := fit ((partSize y x U D p v).trans (by decide))
  have t' := SepShift.pull (h.map e) (a.map e) (extra Q ly) (extra Q lB) (q.right z)
  have i := ap (extra Q (r.right s)) ((q.left z).andI t' t)
  have a₂ : Fits Γ (Q.imp P) (2^236+11000) := (done i).imp.pad (by decide)
  have sq : depth (law P Q) ≤ 814 := lawSize (of_decide_eq_true rfl)
    ((partSize ..).trans (by decide))
  exact ((a₁.and a₂).pad (by decide)) (sq.trans (by decide))

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeSepRead

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeSepLaw
section



/-! # Separation on all subsequent assignments

Choose the observation stack after filtering. Its head and tail arrive
from the two universal quantifiers of the Separation instance. The window
law transfers between this stack and every possible filtering witness.
-/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row Row.Rejection
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K fit room pad carry get extra ap)
open SetArithmetic (rename)
open Row.MP (sat satMap satDepth)
open Row.Propositional (law lawSize)
open Source.Forcing.Decoder (four four_map)
open DecoderLookup (orderedDepth)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open private Line.rename_and Line.rename_ex Line.rename_number Line.rename_comp
  from Hub.ClassCost
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {Q : HF.Formula n}
    {G : HF.Formula 1} {Λ : List (HF.Formula 0)} {S : Fin 6 → Fin n}
    {U D X B x y p b z t u v : Fin n}

theorem Separated.law (w : Separated Γ S x X p b) (a : Supplied Γ G S Λ)
    (paid : adjoinF ∈ Λ)
    (nz : Pf Γ (number z) 0) (zero : Pf Γ (empty z) 0)
    (mark : Pf Γ (body false (S 2) (S 4) (S 3) z p p) 120)
    (ly : Pf Γ (.mem y (S 2)) 0)
    (rt : Pf Γ (ordered b X t) 0) (ry : Pf Γ (ordered y t v) 0) :
    Pf Γ (Row.Propositional.law (.mem y b)
      (andF (.mem y x) (sat (S 2) (S 3) p v))) (2^236+2^228) := by
  obtain ⟨lX,lx,lb,B,lB,ls,r⟩ := w
  have h : SepShift Γ (S 2) (S 3) p y B v := by
    intro m Δ f e u o
    have j := carry e mark
    have k := carry e ls
    have q := carry e rt
    have t' := carry e ry
    rw [bodyMap] at j
    rw [Order.renameOrdered] at k q t'
    exact sepLaw (a.map e) paid (MP.numMap e nz) (carry e zero) j
      (carry e lX) (carry e lx) (carry e lb) (carry e ly) k q o t'
  exact h.result a.ground ly lB r

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeSepLaw

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeSeparation
section



/-! # Verification of an arbitrary Separation instance -/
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
variable {X R Y W Z σ : Fin n} {G : HF.Formula 1} {S : Fin 6 → Fin n}
  {Λ : List (HF.Formula 0)} {l : Nat} {ρ : Fin l → Fin n}
open GuardRewrite (Bi)
open Row.Propositional (law combine)
open MatrixEval.RejectPath (Pattern)
open MatrixEval.RejectPath.TheoryCode (memAt allAt someAt)
open MatrixEval (op)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Probe.Logic (Read)
attribute [local instance] instCodingPattern

theorem separationSemantic (paid : adjoinF ∈ Λ) (sep : RawSeparate.sepF sepFilter ∈ Λ) :
    Semantic G Λ false := by
  apply semanticOfOuter
  intro n Γ S z p q s x X a B M ls lx rx lX na read
  change Read Γ p q p q (someAt (allAt sepLine)) a at read
  refine pad (withSeparation (p:=p) (d:=2^237+90000) B sep lX lx
    (by rw [satDepth]; decide) ?_) (by decide)
  intro m Δ f i b lb w
  rw [satMap]
  refine pad (underSome (d:=2^237+40000) (B.map i) (carry i lX) (MP.numMap i na)
    (read.map i) lb ?_) (by decide)
  intro l Θ g j t c rt lt nc rc
  refine pad (underAll (d:=2^237) ((B.map i).map j) lt nc rc ?_) (by decide)
  intro k Ξ h u y v a' ly ry lv na' ra'
  have e := Force.comp i (Force.comp j u)
  have T := B.map e
  have m' := M.map e
  have r := carry e rx
  have t' := carry u rt
  rw [Order.renameOrdered] at r t'
  have stack := stackThree (carry e ls) (carry e lx) r (carry e lX) (carry (Force.comp j u) lb)
    t' (carry u lt) ly ry
  have step := (w.map (Force.comp j u)).law T paid m'.nz m'.zero m'.step ly t' ry
  exact pad (atSepLine T paid lv stack na' ra' step) (by decide)

theorem separationClause (paid : adjoinF ∈ Λ) (sep : RawSeparate.sepF sepFilter ∈ Λ) :
    Clause G Λ sepTest := Semantic.sep (separationSemantic paid sep)

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeSeparation

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeCover
section




/-! # Applying the rank's Collection law to a filtered relation

The rows form an ambient subset of the rank. Only the parameter set
and the resulting cover have to belong to the rank. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme.Coll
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
variable {X R : Fin n}

variable {G : HF.Formula 1} {Λ : List (HF.Formula 0)} {S : Fin 6 → Fin n}

private theorem lastLaw (ps : List (HF.Formula 1))
    (small : depth (ps.foldr andF collectionF) ≤ 1024)
    (ρ : Fin 1 → Fin n) (h : Pf Γ (rename ρ (ps.foldr andF collectionF)) d) :
    Pf Γ (rename ρ collectionF) (d+24*ps.length) := by
  induction ps generalizing d with
  | nil => exact h
  | cons p ps ih =>
    have k : price (rename ρ ((p :: ps).foldr andF collectionF)) ≤ Strong.K := by
      rw [price,depth_rename,Strong.K]
      omega
    rw [List.foldr_cons,Line.rename_and] at h k
    rw [List.foldr_cons,depth_and] at small
    rw [List.length_cons]
    exact pad (ih (by omega) (h.right k)) (by omega)

theorem collectMap (f : Fin n → Fin m) (R x b : Fin n) :
    rename f (collectOn R x b) = collectOn (f R) (f x) (f b) := by
  simp only [collectOn,rename,Line.rename_ex,Line.rename_and,Order.renameEntry]
  rfl

theorem collectSize (R x b : Fin n) : depth (collectOn R x b) ≤ 64 := by
  simp only [collectOn,depth,depth_ex,depth_and,DecoderLookup.entryDepth]
  decide

def meet (R b y : Fin n) := ex (andF (.mem 0 b.succ) (entry R.succ y.succ 0))

theorem meetMap (f : Fin n → Fin m) (R b y : Fin n) :
    rename f (meet R b y) = meet (f R) (f b) (f y) := by
  simp only [meet,Line.rename_ex,Line.rename_and,rename,Order.renameEntry]
  rfl

theorem meetSize (R b y : Fin n) : depth (meet R b y) ≤ 60 := by
  simp only [meet,depth,depth_ex,depth_and,DecoderLookup.entryDepth]
  decide

open Row.Rejection.Trail (Fits done)

theorem meetIntro (l : Pf Γ (.mem z b) 0) (r : Pf Γ (entry R y z) d) :
    Pf Γ (meet R b y) (d+48) := by
    have a : Fits Γ (meet R b y) (d+48) := by
      unfold meet
      apply Fits.some z
      rw [Line.rename_and,rename,Order.renameEntry]
      exact ((done l).and (done r)).pad (by omega)
    exact a ((meetSize ..).trans (by decide))

theorem coverIntro (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ y, Pf Δ (.mem y (f x)) 0 → Pf Δ (meet (f R) (f b) y) d) :
    Pf Γ (collectOn R x b) (d+20) := by
  have t := go (Strong.bind Γ (.mem 0 x.succ)) 0 (get List.mem_cons_self)
  apply t.impI.allI.enlarge _ (by omega)
  have z := meetSize R.succ b.succ 0
  simp only [price,depth,Strong.K] at *
  omega

theorem withMember (h : Pf Γ (collectOn R x b) 0) (l : Pf Γ (.mem y x) 0)
    (sm : depth Q ≤ 500)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ z, Pf Δ (.mem z (f b)) 0 →
      Pf Δ (entry (f R) (f y) z) 0 → Pf Δ (rename f Q) d) :
    Pf Γ Q (d+120) := by
  have t := (h.allE y).enlarge (max_le le_rfl (fit ((collectSize ..).trans (by decide)))) le_rfl
  change Pf Γ (rename _ (.imp (.mem 0 _) (meet R.succ b.succ 0))) 2 at t
  rw [rename,rename,meetMap] at t
  have a : Pf Γ (meet R b y) 3 := ap t l
  exact pad (Row.Unary.Alignment.takeBoth a ((meetSize R b y).trans (by decide))
    (sm.trans (by decide)) (fun i z r => go i 0 z r)) (by omega)

private def covers (R x U : Fin n) :=
  ex (andF (.mem 0 U.succ) (collectOn R.succ x.succ 0))

private theorem coversMap (f : Fin n → Fin m) (R x U : Fin n) :
    rename f (covers R x U) = covers (f R) (f x) (f U) := by
  simp only [covers,Line.rename_ex,Line.rename_and,rename,collectMap]
  rfl

private theorem coversSize (R x U : Fin n) : depth (covers R x U) ≤ 100 := by
  rw [covers,depth_ex,depth_and,depth]
  have := collectSize R.succ x.succ 0
  omega

theorem withCover (available : Available G Λ) (B : Supplied Γ G S Λ)
    (h : Pf Γ (Superhuge.subset R (S 2)) 300) (l : Pf Γ (.mem x (S 2)) 0)
    (total : Pf Γ (collectOn R x (S 2)) e) (sm : depth Q ≤ 500)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ b, Pf Δ (.mem b (f (S 2))) 0 →
      Pf Δ (collectOn (f R) (f x) b) 0 → Pf Δ (rename f Q) d) :
    Pf Γ Q (e+d+2000) := by
  have c : Pf Γ (rename (fun _ => S 2) collectionF) 704 :=
    lastLaw fixedLaws rankDepth _ (available B)
  have t := (c.allE R).enlarge (max_le le_rfl (fit (by rw [depth,depth_rename]; decide +kernel))) le_rfl
  have r : Pf Γ (.all (.imp (.mem 0 (S 2).succ) (.imp (collectOn R.succ 0 (S 2).succ)
      (covers R.succ 0 (S 2).succ)))) 707 := ap t h
  have v := (r.allE x).enlarge (max_le le_rfl (fit (by
    rw [depth,depth,depth,depth]
    have u := collectSize R.succ 0 (S 2).succ
    have := coversSize R.succ 0 (S 2).succ
    omega))) le_rfl
  rw [rename,rename,rename,collectMap,coversMap] at v
  have a : Pf Γ (covers R x (S 2)) (max 710 e+1) := ap (ap v l) total
  exact pad (Row.Unary.Alignment.takeBoth a ((coversSize R x (S 2)).trans (by decide))
    (sm.trans (by decide)) (fun i z r => go i 0 z r)) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme.Coll
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeCover

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeCollEnter
section



/-! If the body holds of h at the stack extending y, its ordered
pair with y gives an entry in the filtered relation. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme.Coll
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
variable {X R : Fin n}

open DecoderArithmetic (Build done)
open HistoryAgreement.Graph (Ground)
open private Row.Rejection.chooseStack from Hub.CodeRowGateRejectKey

theorem writeCheck (g : Pf Γ (ordered y z r) 24)
    (j : Pf Γ (ordered y X a) 0) (k : Pf Γ (ordered z a b) 0)
    (m : Pf Γ (sat U D p b) 0) : Pf Γ (check U D p X r) 120 := by
  have goal : Build Γ (check U D p X r) Strong.K 120 := by
    unfold check
    refine Build.two y z ?_
    rw [Line.rename_ex,Line.rename_ex]
    refine Build.two a b ?_
    rw [matrixMap,matrixMap]
    exact (done m).and ((done g).and ((done j).and (done k)))
  exact goal (fit (by rw [checkDepth];decide))

private theorem issue (s : Rows Γ U D p X R) (inU : Pf Γ (.mem r U) 24)
    (g : Pf Γ (ordered y z r) 24)
    (j : Pf Γ (ordered y X a) 0) (k : Pf Γ (ordered z a b) 0)
    (m : Pf Γ (sat U D p b) 0) : Pf Γ (entry R y z) 256 := by
  have h := writeCheck g j k m
  have i := ap (s.atPair r).2 (inU.andI h (fit (by rw [depth_and,depth,checkDepth];decide)))
  have w := g.andI i (of_decide_eq_true rfl)
  exact pad (Deriv.exI (p:=andF (ordered y.succ z.succ 0) (.mem 0 R.succ)) r w
    (of_decide_eq_true rfl)) (by decide)

theorem Rows.enter (s : Rows Γ U D p X R) (G : Ground Γ U)
    (ly : Pf Γ (.mem y U) 0) (lz : Pf Γ (.mem z U) 0)
    (j : Pf Γ (ordered y X a) 0) (k : Pf Γ (ordered z a b) 0)
    (m : Pf Γ (sat U D p b) 0) : Pf Γ (entry R y z) 20000 := by
  let P := andF (.mem 0 U.succ) (ordered y.succ z.succ 0)
  let Δ := P :: Γ.map (rename Fin.succ)
  have v := Strong.bind Γ P
  have t := carry v m
  rw [satMap] at t
  have u : Pf Δ P 0 := get List.mem_cons_self
  have w := issue (s.map v) (r:=0) (a:=a.succ) (b:=b.succ) (y:=y.succ) (z:=z.succ)
    (u.left (of_decide_eq_true rfl)) (u.right (of_decide_eq_true rfl))
    (carry v j) (carry v k) t
  have g : Pf Δ (rename Fin.succ (entry R y z)) 256 := by
    rw [Order.renameEntry]
    exact w
  exact pad ((Row.Rejection.chooseStack G (pad lz (by decide)) ly).exE (p:=P) g
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme.Coll
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeCollEnter

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeAntecedent
section





/-! # The antecedent of Collection covers the parameter set

For each member y of x, open the decoded implication on the actual
assignment with y at the head. Insert its existential witness into the
filtered ambient graph, retaining the two stacks on which it was proved.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme.Coll
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row Row.Rejection
open GraphKit (depth)
open Strong (Pf fit pad carry get extra ap)
open SetArithmetic (rename two)
open Row.MP (sat satMap satDepth)
open Probe.Logic (Read)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open MatrixEval (op)
open MatrixEval.RejectPath (Pattern)
open MatrixEval.RejectPath.TheoryCode (allAt memAt someAt)
local instance anteCodingPattern : MatrixEval.Coding Pattern := ⟨.lit, .node⟩

variable {n : Nat} {Γ : List (HF.Formula n)} {G : HF.Formula 1}
    {Λ : List (HF.Formula 0)} {S : Fin 6 → Fin n}
    {X x y s a p q R u : Fin n}

def premise : Pattern := allAt (op 7 (memAt (.lit 0) (.lit 1)) (someAt .x))

private theorem atMember (B : Supplied Γ G S Λ) (paid : adjoinF ∈ Λ)
    (lX : Pf Γ (.mem X (S 2)) 0) (lx : Pf Γ (.mem x (S 2)) 0)
    (ls : Pf Γ (.mem s (S 2)) 0) (ord : Pf Γ (ordered x s X) 0)
    (na : Pf Γ (number a) 0) (read : Read Γ p q p q premise a)
    (ante : Pf Γ (sat (S 2) (S 3) a X) 0) (rows : Rows Γ (S 2) (S 3) p X R)
    (mem : Pf Γ (.mem y x) 0) (ly : Pf Γ (.mem y (S 2)) 0)
    (lu : Pf Γ (.mem u (S 2)) 0) (uy : Pf Γ (ordered y X u) 0) :
    Pf Γ (meet R (S 2) y) (2^235+80000) := by
  unfold premise at read
  obtain ⟨i,ni,code,v⟩ := readAllAt B lX na read ante ly uy
  obtain ⟨j,k,nj,nk,left,right,e⟩ := literalOp B lu ni code
  have stack : Stack Γ (S 2) u (two y x) := ⟨X,lX,ly,uy,s,ls,lx,ord,trivial⟩
  have eq := literalMember B paid lu stack 0 1 nj left
  have test : Pf Γ (sat (S 2) (S 3) j u) (2^235+25) :=
    eq.symm.use mem (fit (by rw [depth,depth,satDepth]; decide))
  have arrow : Pf Γ ((sat (S 2) (S 3) j u).imp (sat (S 2) (S 3) k u)) (2^233+40001) :=
    e.use v (fit (by simp only [Propositional.combine,depth,satDepth]; decide))
  refine pad (readSome (Q:=meet R (S 2) y) (d:=20048) B lu nk right (ap arrow test)
    ((meetSize ..).trans (by decide)) ?_) (by decide)
  intro m Δ f ext z w t lz zw _ _ head holds
  rw [meetMap]
  have lifted := carry ext uy
  rw [Order.renameOrdered] at lifted
  cases head
  exact meetIntro lz ((rows.map ext).enter (B.ground.map ext) (carry ext ly) lz lifted zw holds)

theorem total (B : Supplied Γ G S Λ) (paid : adjoinF ∈ Λ)
    (lX : Pf Γ (.mem X (S 2)) 0) (lx : Pf Γ (.mem x (S 2)) 0)
    (ls : Pf Γ (.mem s (S 2)) 0) (ord : Pf Γ (ordered x s X) 0)
    (na : Pf Γ (number a) 0) (read : Read Γ p q p q premise a)
    (ante : Pf Γ (sat (S 2) (S 3) a X) 0) (rows : Rows Γ (S 2) (S 3) p X R) :
    Pf Γ (collectOn R x (S 2)) (2^236) := by
  refine pad (coverIntro (d:=2^235+81000) ?_) (by decide)
  intro m Δ f i y mem
  have ly := Unary.Lookup.lower (B.ground.map i) (pad (carry i lx) (by decide)) mem
  let L := HF.Formula.mem y (f (S 2))
  let Q := meet (f R) (f (S 2)) y
  have l : Pf (L::Δ) L 0 := get List.mem_cons_self
  have b : Pf (L::Δ) Q (2^235+80128) := by
    refine withLivePair (Q:=Q) (d:=2^235+80000) ((B.ground.map i).map (Force.addContext Δ L))
      l (extra L (carry i lX)) ((meetSize ..).trans (by decide)) ?_
    intro o Θ g j u lu uy
    let e := Force.comp (Force.comp i (Force.addContext Δ L)) j
    have order := carry e ord
    have yes := carry e ante
    rw [Order.renameOrdered] at order
    rw [satMap] at yes
    unfold Q
    rw [meetMap]
    exact atMember (B.map e) paid (carry e lX) (carry e lx) (carry e ls)
      order (MP.numMap e na) (read.map e) yes (rows.map e) (carry j (extra L mem))
      (carry j l) lu uy
  exact pad (b.inlineProof ly) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme.Coll
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeAntecedent

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeCollectLine
section



/-! # Binding the input and output of the covering relation -/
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
variable {X R Y W Z σ : Fin n} {G : HF.Formula 1} {S : Fin 6 → Fin n}
  {Λ : List (HF.Formula 0)} {l : Nat} {ρ : Fin l → Fin n}
open GuardRewrite (Bi)
open Row.Propositional (law combine)
open MatrixEval.RejectPath (Pattern)
open MatrixEval.RejectPath.TheoryCode (memAt allAt someAt)
open MatrixEval (op)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Probe.Logic (Read)
attribute [local instance] instCodingPattern

namespace Coll

theorem Rows.sub (h : Rows Γ U D p X R) : Pf Γ (Superhuge.subset R U) 300 := by
  have t := (h.map (Strong.bind Γ (.mem 0 R.succ))).contained (r:=0) (get List.mem_cons_self)
  exact t.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)

def line := op 7 (memAt (.lit 0) (.lit 2)) (someAt (markedBody true))

theorem lineIntro (B : Supplied Γ G S Λ) (paid : adjoinF ∈ Λ)
    (live : Pf Γ (.mem v (S 2)) 0) (stk : Stack Γ (S 2) v (threeSlots y b x))
    (na : Pf Γ (number a) 0) (read : Read Γ p q p q line a)
    (go : ∀ c, Pf Γ (number c) 0 → Read Γ p q p q (someAt (markedBody true)) c →
      Pf ((HF.Formula.mem y x)::Γ) (sat (S 2) (S 3) c v) d) :
    Pf Γ (sat (S 2) (S 3) a v) (max d (2^235)+200) := by
  unfold line at read
  obtain ⟨i,c,ni,nc,left,right,h⟩ := literalOp B live na read
  have eq := literalMember B paid live stk 0 2 ni left
  have step : Pf Γ ((HF.Formula.mem y x).imp (sat (S 2) (S 3) c v)) (d+2) :=
    (go c nc right).impI.enlarge (max_le le_rfl (fit (by rw [depth,depth,satDepth];decide))) le_rfl
  have g := (eq.imp (Bi.refl (sat (S 2) (S 3) c v))).symm.use step
    (fit (by simp only [depth,satDepth];decide))
  exact pad (h.symm.use g (fit (by simp only [combine,depth,satDepth];decide))) (by omega)

structure Query (Γ : List (HF.Formula n)) (U X b t y v : Fin n) : Prop where
  lX : Pf Γ (.mem X U) 0
  lb : Pf Γ (.mem b U) 0
  rt : Pf Γ (ordered b X t) 0
  lt : Pf Γ (.mem t U) 0
  ly : Pf Γ (.mem y U) 0
  ry : Pf Γ (ordered y t v) 0
  lv : Pf Γ (.mem v U) 0

theorem Query.map (w : Query Γ U X b t y v) (i : Force.extend f Γ Δ) :
    Query Δ (f U) (f X) (f b) (f t) (f y) (f v) := by
  have r := carry i w.rt
  have s := carry i w.ry
  rw [Order.renameOrdered] at r s
  exact ⟨carry i w.lX,carry i w.lb,r,carry i w.lt,carry i w.ly,s,carry i w.lv⟩

theorem Query.expose (w : Query Γ U X b t y v) (A : HistoryAgreement.Graph.Ground Γ U)
    (z : Pf Γ (.mem h b) 0)
    (go : Pf ((HF.Formula.mem h U)::Γ) Q d) :
    Pf Γ Q (d+150) := by
  exact pad (go.inlineProof (Unary.Lookup.lower A (pad w.lb (by decide)) z)) (by omega)

end Coll

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeCollectLine

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeCollectAnswer
section



/-! # Returning the witness from the covering set at the right stack -/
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
variable {X R Y W Z σ : Fin n} {G : HF.Formula 1} {S : Fin 6 → Fin n}
  {Λ : List (HF.Formula 0)} {l : Nat} {ρ : Fin l → Fin n}
open GuardRewrite (Bi)
open Row.Propositional (law combine)
open MatrixEval.RejectPath (Pattern)
open MatrixEval.RejectPath.TheoryCode (memAt allAt someAt)
open MatrixEval (op)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Probe.Logic (Read)
attribute [local instance] instCodingPattern

namespace Coll

theorem answerOn (B : Supplied Γ G S Λ) (paid : adjoinF ∈ Λ)
    (M : Mark Γ true S z p q) (rows : Rows Γ (S 2) (S 3) p X R)
    (u : Query Γ (S 2) X b t y v)
    (na : Pf Γ (number a) 0) (read : Read Γ p q p q (someAt (markedBody true)) a)
    (mb : Pf Γ (.mem h b) 0) (src : Pf Γ (entry R y h) 0) (lh : Pf Γ (.mem h (S 2)) 0) :
    Pf Γ (sat (S 2) (S 3) a v) (2^237+40200) := by
  refine pad (underSome (d:=2^237+200) B u.lv na read lh ?_) (by decide)
  intro m Δ f i w a' rw' lw na' read'
  have W := u.map i
  have N := M.map i
  have stack := stackThree W.lX W.lb W.rt W.lt W.ly W.ry W.lv (carry i lh) rw'
  have e := carry i src
  rw [Order.renameEntry] at e
  have step := (rows.map i).leave (B.map i) paid N.nz N.zero N.step
    W.lX W.lb W.ly (carry i lh) W.rt W.ry rw' e
  exact pad (atCollLine (B.map i) paid lw stack na' read' (carry i mb) step) (by decide)

theorem answer (B : Supplied Γ G S Λ) (paid : adjoinF ∈ Λ)
    (M : Mark Γ true S z p q) (rows : Rows Γ (S 2) (S 3) p X R)
    (u : Query Γ (S 2) X b t y v)
    (na : Pf Γ (number a) 0) (read : Read Γ p q p q (someAt (markedBody true)) a)
    (m : Pf Γ (.mem y x) 0) (cover : Pf Γ (collectOn R x b) 0) :
    Pf Γ (sat (S 2) (S 3) a v) (2^237+41000) := by
  refine pad (withMember (d:=2^237+40350) cover m (by rw [satDepth]; decide) ?_) (by decide)
  intro l Δ f i h mb e
  rw [satMap]
  let j := Force.addContext Δ (.mem h (f (S 2)))
  let k := Force.comp i j
  refine (u.map i).expose (B.map i).ground mb ?_
  exact answerOn (B.map k) paid (M.map k) (rows.map k) (u.map k)
    (MP.numMap k na) (read.map k) (extra _ mb) (extra _ e) (get List.mem_cons_self)

end Coll

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeCollectAnswer

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeCollection
section


/-! # Verification of an arbitrary Collection instance

The antecedent supplies totality on the parameter set. The rank's own
Collection law gives a cover. Its entries are read at the shifted codes
using the same relation and the same old assignment throughout.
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
variable {X R Y W Z σ : Fin n} {G : HF.Formula 1} {S : Fin 6 → Fin n}
  {Λ : List (HF.Formula 0)} {l : Nat} {ρ : Fin l → Fin n}
open GuardRewrite (Bi)
open Row.Propositional (law combine)
open MatrixEval.RejectPath (Pattern)
open MatrixEval.RejectPath.TheoryCode (memAt allAt someAt)
open MatrixEval (op)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Probe.Logic (Read)
attribute [local instance] instCodingPattern

namespace Coll

theorem consequent (B : Supplied Γ G S Λ) (paid : adjoinF ∈ Λ)
    (M : Mark Γ true S z p q) (rows : Rows Γ (S 2) (S 3) p X R)
    (ls : Pf Γ (.mem s (S 2)) 0) (lx : Pf Γ (.mem x (S 2)) 0)
    (rx : Pf Γ (ordered x s X) 0) (lX : Pf Γ (.mem X (S 2)) 0)
    (lb : Pf Γ (.mem b (S 2)) 0) (cover : Pf Γ (collectOn R x b) 0)
    (na : Pf Γ (number a) 0) (read : Read Γ p q p q (someAt (allAt line)) a) :
    Pf Γ (sat (S 2) (S 3) a X) (2^237+130000) := by
  refine pad (underSome (d:=2^237+82000) B lX na read lb ?_) (by decide)
  intro m Δ f i t c rt lt nc rc
  refine pad (underAll (d:=2^237+42000) (B.map i) lt nc rc ?_) (by decide)
  intro l Θ g j y v a' ly ry lv na' read'
  have e := Force.comp i j
  have r := carry e rx
  have o := carry j rt
  rw [Order.renameOrdered] at r o
  have stk := stackThree (carry e ls) (carry e lx) r (carry e lX) (carry e lb) o
    (carry j lt) ly ry
  have u : Query Θ (g (f (S 2))) (g (f X)) (g (f b)) (g t) y v :=
    ⟨carry e lX,carry e lb,o,carry j lt,ly,ry,lv⟩
  refine pad (lineIntro (d:=2^237+41000) (B.map e) paid lv stk na' read' ?_) (by decide)
  intro a'' na'' read''
  let h := Force.addContext Θ (.mem y (g (f x)))
  let k := Force.comp e h
  have cov := carry k cover
  rw [collectMap] at cov
  exact answer (B.map k) paid (M.map k) (rows.map k) (u.map h)
    (MP.numMap h na'') (read''.map h) (get List.mem_cons_self) cov

end Coll

theorem collectionSemantic (available : Available G Λ)
    (paid : adjoinF ∈ Λ) (filter : RawSeparate.sepF Coll.H ∈ Λ) :
    Semantic G Λ true := by
  apply semanticOfOuter
  intro n Γ S z p q s x X a B M ls lx rx lX na read
  change Read Γ p q p q (op 7 Coll.premise (someAt (allAt Coll.line))) a at read
  obtain ⟨c,u,nc,nu,rc,ru,h⟩ := literalOp B lX na read
  let V := sat (S 2) (S 3) c X
  let W := sat (S 2) (S 3) u X
  let i := Force.addContext Γ V
  have out : Pf (V::Γ) W (2^236+2^237+140000) := by
    refine pad (Coll.filter (d:=2^236+(2^237+130000)+2000)
      ((B.map i).laws _ filter) (S 2) (S 3) p X (by unfold W; rw [satDepth]; decide) ?_) (by decide)
    intro m Δ f j R w
    have k := Force.comp i j
    have r := carry k rx
    rw [Order.renameOrdered] at r
    have antecedent := carry j (get List.mem_cons_self : Pf (V::Γ) V 0)
    unfold V at antecedent
    rw [satMap] at antecedent
    have t := Coll.total (B.map k) paid (carry k lX) (carry k lx) (carry k ls) r
      (MP.numMap k nc) (rc.map k) antecedent w
    unfold W
    rw [satMap]
    refine Coll.withCover (d:=2^237+130000) available (B.map k) w.sub (carry k lx) t
      (by rw [satDepth]; decide) ?_
    intro l Θ g a' b lb cover
    rw [satMap]
    have e := Force.comp k a'
    have o := carry e rx
    rw [Order.renameOrdered] at o
    have ne := MP.numMap e nu
    have re := ru.map e
    exact Coll.consequent (B.map e) paid (M.map e) (w.map a')
      (carry e ls) (carry e lx) o (carry e lX) lb cover ne re
  have arr : Pf Γ (.imp V W) (2^236+2^237+140000+2) :=
    out.impI.enlarge (max_le le_rfl (fit (by simp only [V,W,depth,satDepth]; decide))) le_rfl
  exact pad (h.symm.use arr (fit (by simp only [combine,depth,satDepth]; decide))) (by decide)

theorem collectionClause (available : Available G Λ) (paid : adjoinF ∈ Λ)
    (filter : RawSeparate.sepF Coll.H ∈ Λ) :
    Clause G Λ collTest := Semantic.collect (collectionSemantic available paid filter)

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeCollection

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeBase
section

/-! # The paired key used for transfer rows -/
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

open DecoderArithmetic.Values (num)
open private Line.rename_plus from Hub.ClassCost

theorem Stamp.bounds (p : Stamp Γ k x y i h w t z) (A : Base Γ)
    (nr : AddSeed.Pf Γ (number r) 0) (lt : Pf Γ (.mem z r) (2^234)) :
    Pf Γ (.mem x r) (2^235) ∧ Pf Γ (.mem y r) (2^235) := by
  let Q := HF.Formula.mem z r
  let F := (A.map (Force.addContext Γ Q)).facts
  have nr := AddSeed.pad (AddSeed.extra Q nr) (by decide : 0 ≤ 512)
  have nv := AddSeed.pad (AddSeed.extra Q p.nz) (by decide : 0 ≤ 512)
  have s := AddSeed.pad (AddSeed.extra Q p.sum) (by decide : 0 ≤ 48)
  have l := MP.Strict.weakStrict F nv nr
    (DecoderArithmetic.Commutative.firstSum F.data F.compare F.difference s)
    (AddSeed.get (d:=0) List.mem_cons_self)
  have v := MP.Strict.weakStrict F nv nr
    (DecoderArithmetic.Commutative.secondSum F.data F.compare F.left F.addInd F.ind F.difference s)
    (AddSeed.get (d:=0) List.mem_cons_self)
  exact ⟨pad ((l.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof lt) (by decide),
    pad ((v.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof lt) (by decide)⟩

theorem Placed.transfer (a : Placed Γ G Λ S st ρ L r R l M c v)
    (p : Stamp Γ k x y i h w t z)
    (pos : Tree Γ st.slots ρ st.reg (.var 15) x 3)
    (dep : Tree Γ st.slots ρ st.reg (.var 16) y 3)
    (l₁ : Tree Γ st.slots ρ st.reg α u 16)
    (l₂ : Tree Γ st.slots ρ st.reg β b 16)
    (fl : avoids 11 α) (fr : avoids 11 β)
    (src : Pf Γ (body k (S 2) (S 4) (S 3) y u b) d) :
    Fits Γ (st.view ρ (writeBody (if k then 1 else 0) α β)) (max d (2^236)+2^230) := by
  let P := st.view ρ (guardBody α)
  let Q := st.view ρ (guardBody β)
  let T := st.view ρ (testBody (if k then 1 else 0) (.var 16) α β)
  change Fits Γ (P.imp (Q.imp T)) _
  intro size
  have hs := size
  simp only [depth] at hs
  let e := Force.comp (Force.addContext Γ P) (Force.addContext (P::Γ) Q)
  let a' := a.map e
  let q := p.map e
  let A := a'.book.basis
  have n := AddSeed.pad q.nz (by decide : 0 ≤ 512)
  have plus := Tree.add n (AddSeed.pad q.sum (by decide)) (pos.map e) (dep.map e)
  have lo := a'.sum (plus.raise (by decide)) (l₁.map e)
    (get (.tail _ List.mem_cons_self)) (by change depth P ≤ _;omega)
  have hi := a'.sum (plus.raise (by decide)) (l₂.map e)
    (get List.mem_cons_self) (by change depth Q ≤ _;omega)
  obtain ⟨lx,ly⟩ := q.bounds A a'.box.nr lo.1
  have key := a'.box.key A (j:=if k then 1 else 0) (by split <;> decide)
    (q.bit.enlarge (by decide) (by decide)) (q.outer.enlarge (by decide) (by decide))
    (q.inner.enlarge (by decide) (by decide)) lx ly
  have proof := bodyInto (k:=k) (Gate.baseContext A a'.book.ground)
    (q.bit.enlarge (by decide) (by decide)) (q.outer.enlarge (by decide) (by decide))
    (q.inner.enlarge (by decide) (by decide)) (extra Q (extra P src))
  have idx : Tree Γ st.slots ρ st.reg
      (pair (.lit (if k then 1 else 0)) (pair (.var 15) (.var 16))) t 16 :=
    .node (AddSeed.pad p.nt (by decide)) (AddSeed.pad p.outer (by decide))
      (litTree p.nh p.bit (by split <;> decide))
      (.node (AddSeed.pad p.nw (by decide)) (AddSeed.pad p.inner (by decide))
        (pos.raise (by decide)) (dep.raise (by decide)))
  have hit := a'.write (form:=false) (h:=i)
    (AddSeed.pad q.ni (by decide)) (AddSeed.pad q.empty (by decide))
    (idx.map e) (l₁.map e) (l₂.map e)
    ⟨trivial,show (15:Nat) ≠ 11 by decide,show (16:Nat) ≠ 11 by decide⟩ fl fr key
    (pad lo.2 (by decide)) (pad hi.2 (by decide)) proof
  have o : Pf (Q::P::Γ) T (max d (2^236)+2^229) :=
    pad (hit (by change depth T ≤ _;omega)) (by omega)
  apply o.impI.impI.enlarge _ (by omega)
  simp only [price,Strong.K,depth]
  omega

private theorem baseAt (a : Placed Γ G Λ S st ρ L r R l M c v)
    (pos : Tree Γ st.slots ρ st.reg (.var 15) x 3)
    (dep : Tree Γ st.slots ρ st.reg (.var 16) y 3) (k : Bool) :
    Fits Γ (st.view ρ (baseTest (if k then 1 else 0))) (2^241) := by
  refine (withStamp (d:=2^238) a.book.basis k pos.numeric dep.numeric ?_).pad (by decide)
  intro o Θ g e i h w t z stamp
  let b := a.map e
  have q := bottom (k:=k) (z:=g y) (D:=g (S 3)) (T:=g (S 4)) b.book.basis b.book.ground
    stamp.ni stamp.empty
  exact (b.transfer stamp (pos.map e) (dep.map e)
    (litTree stamp.ni stamp.empty (by decide)) (litTree stamp.ni stamp.empty (by decide))
    trivial trivial q).pad (by decide)

theorem base : Branch G Λ baseTest := by
  intro n Γ S L r R l M c v a ρ lim k m Δ g i x y u w z p nx ny _ _ _ _
  let b := ((a.place lim).map i).push x 15 (by decide)
  let b' := (b.push y 16 (by decide)).push u 17 (by decide)
  let j := ((b'.push w 18 (by decide)).push z 19 (by decide)).push p 20 (by decide)
  exact baseAt (x:=x) (y:=y) j
    (.reg ⟨.there (.there (.there (.there (.there .here)))),rfl,rfl⟩ nx.num.arithmetic)
    (.reg ⟨.there (.there (.there (.there .here))),rfl,rfl⟩ ny.num.arithmetic) k

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeBase
