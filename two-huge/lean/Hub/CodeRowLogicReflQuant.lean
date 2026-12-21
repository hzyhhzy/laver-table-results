import Hub.CodeRowBinderAlignPush
import Hub.CodeRowReportAssemble
import Hub.CodeRowFlagLow
import Hub.CodeRowUnaryLookupTag
import Hub.CodeRowLogicSpecialDiv
import Hub.CodeRowUnaryLookupBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflQuant
section



/-! # The two quantified substitution rows

At each common fresh head, the parent alignment advances by one
depth and satisfies the body comparison. This is uniform both in
the future context and in the two concrete stack addresses.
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
open Unary.Alignment (equalAt equalMap equalUse Push readAgree belowCases withTagZero)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
variable {h w s' t' : Fin n}

open Unary.Alignment.Lift (Under allLaw someLaw)
variable {l : Fin n} {op : Nat}

theorem alignedUnder (A : Base Γ) (G : Ground Γ U)
    (add : Order.closed n adjoinF ∈ Γ) (paid : Order.closed n Term.law ∈ Γ)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (stationary : Stationary Γ insert U T D x)
    (nz : Pf Γ (number z) 512) (step : Pf Γ (successor z w) 0)
    (parent : Pf Γ (aligned insert U T x z s t) 0)
    (child : Pf Γ (row insert true U T D x w i j) d) :
    Under Γ U D s t i j (max d (2^232+20310)+10) := by
  intro m Δ f e h s' t' hs left right us' ut'
  have old := carry e parent
  rw [alignedMap] at old
  obtain ⟨us,ut,_⟩ := unpack old
  have u := carry e terms
  rw [Line.rename_comp,SetArithmetic.two_map] at u
  have C : Push Δ (f U) (f T) h (f s) (f t) s' t' :=
    ⟨A.map e,G.map e,DecoderArithmetic.Values.closedMap e add,u,
      pad us (by decide),pad ut (by decide),us',ut',hs,left,right⟩
  have c := carry e child
  rw [rowMap] at c
  have r := extendAligned (w:=f w) C (DecoderArithmetic.Values.closedMap e paid)
    (stationary.map e) old (MP.numMap e nz) (carry e step)
  exact rowUse c r

theorem stepQuant (hk : op = 9 ∨ op = 10) (A : Base Γ) (G : Ground Γ U)
    (add : Order.closed n adjoinF ∈ Γ) (paid : Order.closed n Term.law ∈ Γ)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (stationary : Stationary Γ insert U T D x)
    (nz : Pf Γ (number z) 512) (step : Pf Γ (successor z w) 0)
    (na : Pf Γ (number a) 512) (nl : Pf Γ (number l) 512) (ni : Pf Γ (number i) 512)
    (tag : Pf Γ (numeralF l op) 0) (outer : Pf Γ (pairF l i a) 0)
    (nb : Pf Γ (number b) 512) (nr : Pf Γ (number r) 512) (nj : Pf Γ (number j) 512)
    (label : Pf Γ (numeralF r op) 0) (other : Pf Γ (pairF r j b) 0)
    (child : Pf Γ (row insert true U T D x w i j) d) :
    Pf Γ (row insert true U T D x z a b) (max d (2^232)+200000) := by
  refine pad (rowIntro (d:=max (max d (2^232+20310)+10) (2^232) + 100000) ?_) (by omega)
  intro m Δ f e s t p
  obtain ⟨us,ut,_⟩ := unpack p
  have u := carry e terms
  rw [Line.rename_comp,SetArithmetic.two_map] at u
  have c := carry e child
  rw [rowMap] at c
  have lifted : Under Δ (f U) (f D) s t (f i) (f j) (max d (2^232+20310)+10) :=
    alignedUnder (w:=f w) (A.map e) (G.map e) (DecoderArithmetic.Values.closedMap e add)
    (DecoderArithmetic.Values.closedMap e paid) u (stationary.map e) (MP.numMap e nz)
    (carry e step) p c
  rcases hk with rfl|rfl
  · exact allLaw (A.map e) (G.map e) (pad us (by decide)) (pad ut (by decide))
      (MP.numMap e na) (MP.numMap e nl) (MP.numMap e ni) (mapLit e tag) (mapPair e outer)
      (MP.numMap e nb) (MP.numMap e nr) (MP.numMap e nj) (mapLit e label) (mapPair e other) lifted
  exact someLaw (A.map e) (G.map e) (pad us (by decide)) (pad ut (by decide))
    (MP.numMap e na) (MP.numMap e nl) (MP.numMap e ni) (mapLit e tag) (mapPair e outer)
    (MP.numMap e nb) (MP.numMap e nr) (MP.numMap e nj) (mapLit e label) (mapPair e other) lifted

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflQuant

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryRegisters
section


/-! # The seven witnesses shared by all unary tests

The registers are arity, test arity, substitution, left formula, right
formula, parser auxiliary and remainder. The stack is in reverse order.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One
open Q5Bounds.Q5.Lower.MatrixEval (P)
open LaverWA0
open Trail.Loaded (loaded)

variable {n : Nat}

def stage := (((((((loaded.push 9).push 10).push 12).push 13).push 21).push 22).push 23)

def pushSeven (f : Fin 10 → Fin n) (c d v x y a r : Fin n) : Fin 17 → Fin n :=
  Fin.cases r (Fin.cases a (Fin.cases y (Fin.cases x
    (Fin.cases v (Fin.cases d (Fin.cases c f))))))

def slots (L Z X l D M i h k u c d v x y a r : Fin n) : Fin 17 → Fin n :=
  pushSeven (pack u k h i M D l L Z X) c d v x y a r

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryRegisters

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryReport
section



/-! # A shared rejection test for the three unary branches

All seven witnesses come from the line under consideration. The table
used to refute a transfer can be chosen before the scanner supplies its
limit. Only the upper bound on this table has to be fixed at that cut.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open MatrixEval (P)
open Trail (Fits Stage Small)
open Trail.Loaded (loaded)
open MP.Witness.Reach (Base)
open Strong (Pf pad)
open private Probe.localUnary from Hub.CodeRowReportRequest
variable {n : Nat} {Γ : List (HF.Formula n)}
  {L Z X l D M i h k u c d v x y a r : Fin n}

structure Limits (Γ : List (HF.Formula n)) (L c d v x y a r : Fin n) : Prop where
  arity : Small Γ L c (2^230)
  count : Small Γ L d (2^230)
  terms : Small Γ L v (2^230)
  source : Small Γ L x (2^230)
  target : Small Γ L y (2^230)
  aux : Small Γ L a (2^230)
  tail : Small Γ L r (2^230)

private theorem packet (lim : Limits Γ L c d v x y a r)
    (sel : Fits Γ (stage.view (slots L Z X l D M i h k u c d v x y a r)
      MatrixEval.RejectPath.Unary.selectTest) (2^237))
    (reason : Fits Γ (stage.view (slots L Z X l D M i h k u c d v x y a r)
      (.either (.neg MatrixEval.RejectPath.Unary.shapeTest) MatrixEval.RejectPath.Unary.missing)) (2^238+24)) :
    Pf Γ (bad MatrixEval.RejectPath.Unary.bad L Z X l D M i h k u) (2^238+4096) := by
  let σ := pack u k h i M D l L Z X
  let q := MatrixEval.RejectPath.Unary.inspect
  have body := Stage.both sel reason
  have H : loaded.Limit σ L :=
    ((((Trail.onPath L Z X l D M).push i 5).push h 6).push k 7).push u 8
  have e := H.push c 9
  have f := e.push d 10
  have g := f.push v 12
  have j := g.push x 13
  have m := j.push y 21
  have t₇ := Stage.pick (j:=23) (p:=q) (m.push a 22) lim.tail body
  have t₆ := Stage.pick (j:=22) (p:=.ex 23 q) m lim.aux t₇
  have t₅ := Stage.pick (j:=21) (p:=.ex 22 (.ex 23 q)) j lim.target t₆
  have t₄ := Stage.pick (j:=13) (p:=.ex 21 (.ex 22 (.ex 23 q))) g lim.source t₅
  have t₃ := Stage.pick (j:=12) (p:=.ex 13 (.ex 21 (.ex 22 (.ex 23 q)))) f lim.terms t₄
  have t₂ := Stage.pick (j:=10) (p:=.ex 12 (.ex 13 (.ex 21 (.ex 22 (.ex 23 q))))) e lim.count t₃
  have t₁ := Stage.pick (j:=9) (p:=.ex 10 (.ex 12 (.ex 13 (.ex 21 (.ex 22 (.ex 23 q))))))
    H lim.arity t₂
  have w : Fits Γ (bad MatrixEval.RejectPath.Unary.bad L Z X l D M i h k u) (2^238+4096) :=
    t₁.pad (by decide)
  apply w
  have ready : Trail.Prepared loaded :=
    (((((((Trail.Prepared.start.push 2).push 3).push 4).push 5).push 6).push 7).push 8)
  have costs := Probe.localUnary
  unfold Trail.Local at costs
  exact (ready.bound σ MatrixEval.RejectPath.Unary.bad).trans (by omega)

theorem sendSmall (lim : Limits Γ L c d v x y a r)
    (sel : Fits Γ (stage.view (slots L Z X l D M i h k u c d v x y a r)
      MatrixEval.RejectPath.Unary.selectTest) (2^237))
    (miss : Fits Γ (stage.view (slots L Z X l D M i h k u c d v x y a r)
      MatrixEval.RejectPath.Unary.missing) (2^238)) :
    Pf Γ (bad MatrixEval.RejectPath.Unary.bad L Z X l D M i h k u) (2^238+4096) :=
  packet lim sel ((Stage.right (.neg MatrixEval.RejectPath.Unary.shapeTest) miss).pad (by decide))

theorem shapeSmall (lim : Limits Γ L c d v x y a r)
    (sel : Fits Γ (stage.view (slots L Z X l D M i h k u c d v x y a r)
      MatrixEval.RejectPath.Unary.selectTest) (2^237))
    (wrong : Fits Γ (stage.view (slots L Z X l D M i h k u c d v x y a r)
      (.neg MatrixEval.RejectPath.Unary.shapeTest)) (2^238)) :
    Pf Γ (bad MatrixEval.RejectPath.Unary.bad L Z X l D M i h k u) (2^238+4096) :=
  packet lim sel ((Stage.left MatrixEval.RejectPath.Unary.missing wrong).pad (by decide))

theorem send (lim : Limits Γ L c d v x y a r)
    (sel : Fits Γ (stage.view (slots L Z X l D M i h k u c d v x y a r)
      MatrixEval.RejectPath.Unary.selectTest) (2^237))
    (miss : Fits Γ (stage.view (slots L Z X l D M i h k u c d v x y a r)
      MatrixEval.RejectPath.Unary.missing) (2^238)) :
    Pf Γ (bad MatrixEval.RejectPath.Unary.bad L Z X l D M i h k u) (2^239) :=
  pad (sendSmall lim sel miss) (by decide)

theorem shape (lim : Limits Γ L c d v x y a r)
    (sel : Fits Γ (stage.view (slots L Z X l D M i h k u c d v x y a r)
      MatrixEval.RejectPath.Unary.selectTest) (2^237))
    (wrong : Fits Γ (stage.view (slots L Z X l D M i h k u c d v x y a r)
      (.neg MatrixEval.RejectPath.Unary.shapeTest)) (2^238)) :
    Pf Γ (bad MatrixEval.RejectPath.Unary.bad L Z X l D M i h k u) (2^239) :=
  pad (shapeSmall lim sel wrong) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryReport

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryCounter
section


/-! # Supplying a comparison candidate to all unary scanners

Choose the table bound before the scanner chooses its search limit.
The original assignment fixes the seven fields for the comparison test.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open MP.Witness.Reach (Base)
open Trail (Fits)
open AddSeed (Pf pad)
open DecoderArithmetic
open private Unpair.beforeStart Unpair.beforeStep
  from Hub.CodeDecoderReachOpen
variable {n : Nat} {Γ : List (HF.Formula n)} {v L s : Fin n}

def Missing (Γ : List (HF.Formula n)) (f : Fin 17 → Fin n)
    (c d v x y a r s : Fin n) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → Base Δ → ∀ L Z l D M,
    Bounded Δ L (g (f 12)) (g (f 11)) (g (f 6)) (g (f 5)) (g (f 4)) →
    Pf Δ (.mem (g s) L) 0 →
    Fits Δ (stage.view (slots L Z (g (f 12)) l D M (g (f 11)) (g (f 6)) (g (f 5))
      (g (f 4)) (g c) (g d) (g v) (g x) (g y) (g a) (g r))
      MatrixEval.RejectPath.Unary.missing) (2^238)

/-- The unused substitution register can still be filled with zero
when the scanner is requested above a table code instead of zero. -/
theorem zeroLess (A : Base Γ) (ns : Pf Γ (number s) 0) (zero : Pf Γ (empty v) 0)
    (nl : Pf Γ (number L) 0) (bound : Pf Γ (.mem s L) 0) :
    Pf Γ (.mem v L) 66000 := by
  have c : Values.Cases Γ (Unpair.before 1 0) v 320 := by
    refine ⟨by decide +kernel,?_,?_⟩
    · intro m Δ f k i e
      exact Unpair.beforeStart (A.facts.data.map k).basis.env
        (Values.carry k (pad zero (by decide))) e
    intro m Δ f k i j t h
    exact Unpair.beforeStep (a:=f v) t h
  have w := c.induct A.facts.data.seed (MP.Witness.Reach.Grow.comparisons A).empty
    (pad ns (by decide))
  exact pad (MP.Strict.weakStrict A.facts (pad ns (by decide)) (pad nl (by decide)) w bound)
    (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryCounter

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeFar
section




/-! # The quantified agreement condition on distant variable indices -/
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

open Probe.Logic.Special.Alignment (extendBound shiftSame)
open Unary.Alignment (Push readAgree withTagZero takeBoth)
open HistoryAgreement.Graph (Ground)
open DecoderArithmetic.Commutative (pred decompose casesF)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
variable {s' t' c L R : Fin n}

theorem farRead (p : Pf Γ (far k T s t z) d)
    (nx : Pf Γ (number x) 0) (out : Pf Γ ((HF.Formula.mem x z).imp .bot) 0)
    (sh : Pf Γ (shift k x y) 0) :
    Pf Γ (pairOf T s t x y) (d+20) := by
  have sz := farSize k T s t z
  have a := (p.allE x).enlarge (max_le le_rfl (fit (sz.trans (by decide)))) le_rfl
  rw [rename] at a
  have b := (a.allE y).enlarge (max_le le_rfl (fit (by
    simp only [depth,depth_rename]
    simp only [far,depth] at sz
    omega))) le_rfl
  rw [Line.rename_comp] at b
  simp only [rename,Line.rename_number,shiftMap,pairOfMap] at b
  exact pad (ap (ap (ap b nx) out) sh) (by omega)

theorem pairRead (p : Pf Γ (pairOf T s t x y) d)
    (na : Pf Γ (number a) 0) (nb : Pf Γ (number b) 0)
    (ta : Pf Γ (tagged 0 a x) 0) (tb : Pf Γ (tagged 0 b y) 0) :
    Pf Γ (same T s t a b) (d+20) := by
  have sz := pairOfSize T s t x y
  have l := (p.allE a).enlarge (max_le le_rfl (fit (sz.trans (by decide)))) le_rfl
  rw [rename] at l
  have r := (l.allE b).enlarge (max_le le_rfl (fit (by
    simp only [depth,depth_rename]
    simp only [pairOf,depth] at sz
    omega))) le_rfl
  rw [Line.rename_comp] at r
  simp only [rename,Line.rename_number,tagged,Line.rename_ex,Line.rename_and,
    Line.rename_num,Line.rename_pair,sameMap] at r
  exact pad (ap (ap (ap (ap r na) nb) ta) tb) (by omega)

theorem farIntro (go : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → ∀ x y, Pf Δ (number x) 0 →
    Pf Δ ((HF.Formula.mem x (g z)).imp .bot) 0 → Pf Δ (shift k x y) 0 →
    Pf Δ (pairOf (g T) (g s) (g t) x y) d) :
    Pf Γ (far k T s t z) (d+14) := by
  let X := number (1 : Fin (n+2))
  let Y := (HF.Formula.mem (1 : Fin (n+2)) z.succ.succ).imp .bot
  let Z := shift k (1 : Fin (n+2)) 0
  let H := Γ.map (rename Fin.succ)
  let K := X :: H.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ H := fun _ h => List.mem_map_of_mem h
  have j := Force.comp i (Force.comp (Strong.bind H X)
    (Force.comp (Force.addContext K Y) (Force.addContext (Y::K) Z)))
  have h := go j 1 0 (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have u : depth Z ≤ 7 := by cases k <;> exact of_decide_eq_true rfl
  have sm := pairOfSize T.succ.succ s.succ.succ t.succ.succ 1 0
  change Pf _ (pairOf T.succ.succ s.succ.succ t.succ.succ 1 0) _ at h
  apply h.impI.impI.impI.allI.allI.enlarge _ le_rfl
  simp only [price,depth,X,Y,Strong.K,DecoderLookup.numberDepth]
  omega

theorem pairIntro (go : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → ∀ a b, Pf Δ (number a) 0 → Pf Δ (number b) 0 →
    Pf Δ (tagged 0 a (g x)) 0 → Pf Δ (tagged 0 b (g y)) 0 →
    Pf Δ (same (g T) (g s) (g t) a b) d) :
    Pf Γ (pairOf T s t x y) (d+16) := by
  let X := number (1 : Fin (n+2))
  let Y := number (0 : Fin (n+2))
  let P := tagged 0 (1 : Fin (n+2)) x.succ.succ
  let Q := tagged 0 (0 : Fin (n+2)) y.succ.succ
  let H := Γ.map (rename Fin.succ)
  let K := X :: H.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ H := fun _ h => List.mem_map_of_mem h
  have j := Force.comp i (Force.comp (Strong.bind H X)
    (Force.comp (Force.addContext K Y) (Force.comp (Force.addContext (Y::K) P)
      (Force.addContext (P::Y::K) Q))))
  have h := go j 1 0 (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  have l : depth P ≤ 150 := tagSmall 0 (by decide) 1 x.succ.succ
  have r : depth Q ≤ 150 := tagSmall 0 (by decide) 0 y.succ.succ
  apply h.impI.impI.impI.impI.allI.allI.enlarge _ le_rfl
  simp only [price,depth,X,Y,Strong.K,DecoderLookup.numberDepth,sameSize]
  omega

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeFar

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeFarPair
section


/-! # Shifting two variable queries over a common stack head -/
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

open Probe.Logic.Special.Alignment (extendBound shiftSame)
open Unary.Alignment (Push readAgree withTagZero takeBoth)
open HistoryAgreement.Graph (Ground)
open DecoderArithmetic.Commutative (pred decompose casesF)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
variable {s' t' c L R : Fin n}

open SetArithmetic (two)
theorem shiftPair (C : Push Γ U T h s t s' t') (p : Pf Γ (pairOf T s t x y) 100)
    (nx : Pf Γ (number x) 0) (ny : Pf Γ (number y) 0)
    (sx : Pf Γ (successor x i) 0) (sy : Pf Γ (successor y j) 0) :
    Pf Γ (pairOf T s' t' i j) (2^232+30000) := by
  refine pad (withTagZero (P:=pairOf T s' t' i j) (d:=2^232+19000) C.base
    (pad nx (by decide)) ((pairOfSize ..).trans (by decide)) ?_) (by decide)
  intro m Δ f e c nc tc
  rw [pairOfMap]
  refine pad (withTagZero (P:=pairOf (f T) (f s') (f t') (f i) (f j)) (d:=2^232+100)
    (C.base.map e) (pad (MP.numMap e ny) (by decide)) ((pairOfSize ..).trans (by decide)) ?_)
    (by decide)
  intro o Θ g r b nb tb
  rw [pairOfMap]
  refine pad (pairIntro (d:=2^232+32) ?_) (by decide)
  intro k Ξ u a l m _ _ tl tm
  let w := Force.comp e (Force.comp r a)
  have F := C.map w
  have v := carry w p
  rw [pairOfMap] at v
  have l₁ := MP.Tag.mapTag (Force.comp r a) tc
  have r₁ := MP.Tag.mapTag a tb
  have e₁ := pairRead v (MP.numMap (Force.comp r a) nc) (MP.numMap a nb) l₁ r₁
  have lx := MP.numMap w nx
  have ry := MP.numMap w ny
  have lz : Pf Ξ (successor (u (g (f x))) (u (g (f i)))) 0 := carry w sx
  have rz : Pf Ξ (successor (u (g (f y))) (u (g (f j)))) 0 := carry w sy
  have left : Term.SameLookup Ξ (u (g (f s'))) (u (g (f s))) l (u (g c)) := Unary.Lookup.boundTail F.base F.ground (pad F.left (by decide)) F.paid lx lz tl l₁
  have right : Term.SameLookup Ξ (u (g (f t'))) (u (g (f t))) m (u b) := Unary.Lookup.boundTail F.base F.ground (pad F.right (by decide)) F.paid ry rz tm r₁
  exact shiftSame e₁ (F.dropVal (by decide) tl l₁ left)
    (readAgree F.base F.ground F.terms F.ut' F.ut (by decide) tm r₁ right)

theorem otherStep (A : Base Γ) (h : Pf Γ (.eq i j) 0) (sx : Pf Γ (successor x i) 0) :
    Pf Γ (successor x j) 1024 := by
  have l : Order.AtRank.Agree Strong.K Γ (two x i) (two x j) 5 := by
    refine Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)
    · have r := pad (Order.AtRank.refl (k:=Strong.K) (by decide) A.eq x) (by decide : _ ≤ 5)
      exact ⟨r,r⟩
    · exact ⟨pad h (by decide),Order.AtRank.symm (by decide) A.eq h⟩
  have t := Order.AtRank.congr A.eq (successor 0 1) (of_decide_eq_true rfl) _ _ l (by decide)
  exact pad (ap t sx) (of_decide_eq_true rfl)

theorem farStep (C : Push Γ U T h s t s' t') (p : Pf Γ (far k T s t z) 80)
    (nx : Pf Γ (number x) 0) (ni : Pf Γ (number i) 0)
    (sx : Pf Γ (successor x i) 0) (out : Pf Γ ((HF.Formula.mem x z).imp .bot) 0)
    (sh : Pf Γ (shift k i j) 0) :
    Pf Γ (pairOf T s' t' i j) (2^232+33000) := by
  cases k
  · let P := HF.Formula.eq x x
    let Q := successor x j
    let e := Force.comp (Force.addContext Γ P) (Force.addContext (P::Γ) Q)
    have v := farRead (extra Q (extra P p)) (extra Q (extra P nx)) (extra Q (extra P out))
      (y:=x) (get (.tail _ List.mem_cons_self))
    have u := shiftPair (j:=j) (C.map e) v (extra Q (extra P nx)) (extra Q (extra P nx))
      (extra Q (extra P sx)) (get List.mem_cons_self)
    exact pad ((u.inlineProof (extra P (otherStep C.base sh sx))).inlineProof
      (Order.AtRank.refl (by decide) C.base.eq x)) (by decide)
  · have q := farRead p nx out (y:=i) sx
    exact pad (shiftPair (j:=j) C q nx ni sx sh) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeFarPair

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeFarStep
section


/-! # The predecessor of a distant index is distant in the previous window -/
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

open Probe.Logic.Special.Alignment (extendBound shiftSame)
open Unary.Alignment (Push readAgree withTagZero takeBoth)
open HistoryAgreement.Graph (Ground)
open DecoderArithmetic.Commutative (pred decompose casesF)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
variable {s' t' c L R : Fin n}

open Rejection.Trail.Native (casesAt)
open DecoderArithmetic
open MP.Witness.Reach
private theorem beforePred (A : Base Γ) (nz : Pf Γ (number z) 0) (sz : Pf Γ (successor z w) 0)
    (sx : Pf Γ (successor x i) 0) (out : Pf Γ ((HF.Formula.mem i w).imp .bot) 0) :
    Pf Γ ((HF.Formula.mem x z).imp .bot) 5000 := by
  let P := HF.Formula.mem x z
  let Q := successor z w
  let H := successor x i
  let N := number z
  have E := Force.comp (Force.comp (Force.addContext Γ P) (Force.addContext (P::Γ) Q))
    (Force.comp (Force.addContext (Q::P::Γ) H) (Force.addContext (H::Q::P::Γ) N))
  have F := A.map E
  have v := Unpair.successorBelow F.facts.data (Grow.comparisons F)
    (x:=x) (a:=i) (y:=z) (AddSeed.get (.tail _ List.mem_cons_self))
    (AddSeed.get List.mem_cons_self) (AddSeed.get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
  have h := AddSeed.ap (AddAdvance.successorTest (a:=z) (b:=w)
    (AddSeed.get (Γ:=N::H::Q::P::Γ) (.tail _ (.tail _ List.mem_cons_self))) i).2 v
  have t := ((h.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof
    (extra H (extra Q (extra P nz))))
  have p := (t.inlineProof (extra Q (extra P sx))).inlineProof (extra P sz)
  exact (ap (extra P out) p).impI.enlarge (of_decide_eq_true rfl) (by decide)

private theorem beforeZero (A : Base Γ) (nz : Pf Γ (number z) 0) (sz : Pf Γ (successor z w) 0)
    (out : Pf Γ ((HF.Formula.mem i w).imp .bot) 0) :
    Pf (empty i :: Γ) .bot 3000 := by
  let P := empty i
  let Q := successor z w
  let N := number z
  have E := Force.comp (Force.addContext Γ P)
    (Force.comp (Force.addContext (P::Γ) Q) (Force.addContext (Q::P::Γ) N))
  have F := A.map E
  have v := Unpair.emptyBelow F.facts.data (Grow.comparisons F)
    (a:=i) (x:=z) (b:=w) (AddSeed.get (.tail _ (.tail _ List.mem_cons_self)))
    (AddSeed.get List.mem_cons_self) (AddSeed.get (.tail _ List.mem_cons_self))
  have h := ((v.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof
    (extra Q (extra P nz))).inlineProof (extra P sz)
  exact pad (ap (extra P out) h) (by decide)

theorem farPred (A : Base Γ) (nz : Pf Γ (number z) 0) (sz : Pf Γ (successor z w) 0)
    (ni : Pf Γ (number i) 0) (out : Pf Γ ((HF.Formula.mem i w).imp .bot) 0)
    (small : depth P ≤ 2000)
    (go : ∀ {Δ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Δ →
       Pf Δ (number 0) 0 → Pf Δ (successor 0 i.succ) 0 →
       Pf Δ ((HF.Formula.mem 0 z.succ).imp .bot) 0 → Pf Δ (rename Fin.succ P) d) :
    Pf Γ P (d+2^222) := by
  let N := number i
  have F := (A.map (Force.addContext Γ N)).facts
  have r := decompose (x:=i) F.data F.compare F.left F.addInd F.ind
    (AddSeed.get List.mem_cons_self)
  have cases := (r.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof ni
  let R := pred i
  have b : Pf (R::Γ) P (d+11000) := by
    refine pad (takeBoth (Q:=P) (d:=d+10000) (e:=0) (get List.mem_cons_self)
      (of_decide_eq_true rfl) small ?_) (by omega)
    intro Δ f nj st
    have e := Force.comp (Force.addContext Γ R) f
    let B := (HF.Formula.mem 0 z.succ).imp .bot
    have lt := beforePred (A.map e) (MP.numMap e nz) (w:=w.succ) (carry e sz)
      (i:=i.succ) st (carry e out)
    have u := go (Force.comp e (Force.addContext Δ B)) (extra B nj) (extra B st)
      (get List.mem_cons_self)
    exact pad (u.inlineProof lt) (by omega)
  let C := casesF i
  have zero : Pf (empty i :: Γ) P (d+11000) := by
    have h := beforeZero A nz sz out
    apply (extra (P.imp .bot) h).impI.classical.enlarge _ (by omega)
    simp only [price,depth,Strong.K]
    omega
  have left : Pf (empty i :: C :: Γ) P (d+11000) := zero.weaken (by
    intro p m; rcases List.mem_cons.mp m with rfl | u
    · exact List.mem_cons_self
    · exact .tail _ (.tail _ u))
  have right : Pf (R :: C :: Γ) P (d+11000) := b.weaken (by
    intro p m; rcases List.mem_cons.mp m with rfl | u
    · exact List.mem_cons_self
    · exact .tail _ (.tail _ u))
  have c := casesAt (P:=empty i) (R:=R) (Γ:=C::Γ) (Q:=P) (d:=d+11000)
    (get List.mem_cons_self) (of_decide_eq_true rfl)
    (by unfold price Strong.K; omega) left right
  exact pad (c.inlineProof cases) (by omega)

theorem extendFar (C : Push Γ U T h s t s' t') (p : Pf Γ (far k T s t z) 80)
    (nz : Pf Γ (number z) 0) (sz : Pf Γ (successor z w) 0) :
    Pf Γ (far k T s' t' w) (2^233) := by
  refine pad (farIntro (d:=2^232+33000+2^222) ?_) (by decide)
  intro m Δ f e i j ni out sh
  refine farPred (C.base.map e) (MP.numMap e nz) (w:=f w) (carry e sz) ni out
    ((pairOfSize ..).trans (by decide)) ?_
  intro Ξ u nx sx lt
  rw [pairOfMap]
  have v := carry (Force.comp e u) p
  rw [farMap] at v
  have s := carry u sh
  rw [shiftMap] at s
  exact farStep (C.map (Force.comp e u)) v nx (MP.numMap u ni) sx lt s

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeFarStep

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeWindow
section


/-! # Preparing the two index intervals for a quantified premise -/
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

open Probe.Logic.Special.Alignment (extendBound shiftSame)
open Unary.Alignment (Push readAgree withTagZero takeBoth)
open HistoryAgreement.Graph (Ground)
open DecoderArithmetic.Commutative (pred decompose casesF)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
variable {s' t' c L R : Fin n}

theorem windowRead (p : Pf Γ (window k T s t z) 48)
    (zi : Pf Γ (successor z i) 0) (ij : Pf Γ (successor i j) 0)
    (jh : Pf Γ (successor j h) 0) :
    Pf Γ (halves k T s t i j h) 64 := by
  have sz := windowSize k T s t z
  have u := (p.allE i).enlarge (max_le le_rfl (fit (sz.trans (by decide)))) le_rfl
  rw [rename] at u
  simp only [window,depth] at sz
  have v := (u.allE j).enlarge (max_le le_rfl (fit (by
    simp only [depth,depth_rename];omega))) le_rfl
  rw [Line.rename_comp,rename] at v
  have l := (v.allE h).enlarge (max_le le_rfl (fit (by
    simp only [depth,depth_rename];omega))) le_rfl
  rw [Line.rename_comp] at l
  simp only [rename,halvesMap] at l
  exact pad (ap (ap (ap l zi) ij) jh) (by decide)

theorem windowIntro (go : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → ∀ i j h, Pf Δ (successor (g z) i) 0 → Pf Δ (successor i j) 0 →
    Pf Δ (successor j h) 0 → Pf Δ (halves k (g T) (g s) (g t) i j h) d) :
    Pf Γ (window k T s t z) (d+18) := by
  let P := successor z.succ.succ.succ 2
  let Q := successor (2 : Fin (n+3)) 1
  let V := successor (1 : Fin (n+3)) 0
  let H := Γ.map (rename Fin.succ)
  let B := H.map (rename Fin.succ)
  let C := P :: B.map (rename Fin.succ)
  have j : Force.extend Fin.succ Γ H := fun _ h => List.mem_map_of_mem h
  have l : Force.extend Fin.succ H B := fun _ h => List.mem_map_of_mem h
  have e := Force.comp j (Force.comp l (Force.comp (Strong.bind B P)
    (Force.comp (Force.addContext C Q) (Force.addContext (Q::C) V))))
  have u := go e 2 1 0 (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  change Pf _ (halves k T.succ.succ.succ s.succ.succ.succ t.succ.succ.succ 2 1 0) _ at u
  have sz := halvesSize k T.succ.succ.succ s.succ.succ.succ t.succ.succ.succ 2 1 0
  apply u.impI.impI.impI.allI.allI.allI.enlarge _ le_rfl
  have ds {o} (a b : Fin o) : depth (successor a b) = 7 := rfl
  simp only [price,depth,Strong.K,P,Q,V,ds]
  omega

theorem numericStep (A : Base Γ) (ni : Pf Γ (number i) 0) (step : Pf Γ (successor i j) 0) :
    Pf Γ (number j) 750 := by
  let P := number i
  let Q := successor i j
  have a := AddAdvance.isSuccNumber (x:=i) (a:=j) ((A.facts.data.basis.env.push P).push Q)
    (AddSeed.get (.tail _ List.mem_cons_self)) (AddSeed.get List.mem_cons_self)
  exact pad (((a.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof
    (extra P step)).inlineProof ni) (by decide)

private theorem halvesStep (C : Push Γ U T x s t s' t') (u : Pf Γ (halves k T s t w i j) 64)
    (nw : Pf Γ (number w) 0) (wi : Pf Γ (successor w i) 0)
    (ni : Pf Γ (number i) 0) (ij : Pf Γ (successor i j) 0)
    (nj : Pf Γ (number j) 0) (jh : Pf Γ (successor j h) 0) :
    Pf Γ (halves k T s' t' i j h) (2^233+2000) := by
  have sz := fit ((halvesSize k T s t w i j).trans (by decide))
  have b := u.left sz
  have r := u.right sz
  let L := far k T s t j
  let e := Force.addContext Γ L
  have v := extendFar (k:=k) (C.map e) (z:=j) (get List.mem_cons_self)
    (extra L nj) (extra L jh)
  have m := v.inlineProof r
  have d : Pf Γ (bound T s' t' (if k then j else i)) (2^232+20214) := by
    cases k
    · exact extendBound C (z:=w) (pad b (by decide)) (pad nw (by decide)) wi
    · exact extendBound C (z:=i) (pad b (by decide)) (pad ni (by decide)) ij
  exact pad (d.andI m (fit ((halvesSize k T s' t' i j h).trans (by decide)))) (by decide)

theorem pushWindow (C : Push Γ U T x s t s' t')
    (p : Pf Γ (window k T s t z) 48) (nw : Pf Γ (number w) 0)
    (zw : Pf Γ (successor z w) 0) :
    Pf Γ (window k T s' t' w) (2^233+5000) := by
  refine pad (windowIntro (d:=2^233+4900) ?_) (by decide)
  intro m Δ f e i j h wi ij jh
  have v := carry e p
  rw [windowMap] at v
  have wt := MP.numMap e nw
  have u := windowRead v (i:=f w) (carry e zw) wi ij
  let B := number i
  let D := number j
  let b := Force.addContext Δ B
  let l := Force.comp b (Force.addContext (B::Δ) D)
  have n := numericStep (C.base.map e) wt wi
  have q := numericStep ((C.base.map e).map b) (get List.mem_cons_self) (extra B ij)
  have y := halvesStep ((C.map e).map l) (extra D (extra B u)) (extra D (extra B wt))
    (extra D (extra B wi)) (get (.tail _ List.mem_cons_self)) (extra D (extra B ij))
    (get List.mem_cons_self) (extra D (extra B jh))
  exact pad ((y.inlineProof q).inlineProof n) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeWindow

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeUnder
section



/-! # An open transfer under a fresh pair of stacks -/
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

open Probe.Logic.Special.Alignment (extendBound shiftSame)
open Unary.Alignment (Push readAgree withTagZero takeBoth)
open HistoryAgreement.Graph (Ground)
open DecoderArithmetic.Commutative (pred decompose casesF)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
variable {s' t' c L R : Fin n}

open Unary.Alignment.Lift (Under allLaw)
open MP.Tag (mapLit mapPair)
variable {G : HF.Formula 1} {Λ : List (HF.Formula 0)} {S : Fin 6 → Fin n}

theorem pushUnder (u : Supplied Γ G S Λ) (paid : adjoinF ∈ Λ)
    (nw : Pf Γ (number w) 0) (step : Pf Γ (successor z w) 0)
    (parent : Pf Γ (agrees k (S 2) (S 4) s t z) 0)
    (child : Pf Γ (body k (S 2) (S 4) (S 3) w i j) d) :
    Under Γ (S 2) (S 3) s t i j (max d (2^233+5500)+10) := by
  intro m Δ f e h s' t' hs left right us' ut'
  have old := carry e parent
  rw [agreesMap] at old
  obtain ⟨us,ut,p⟩ := unpack old
  let a := u.map e
  have C : Push Δ (f (S 2)) (f (S 4)) h (f s) (f t) s' t' :=
    ⟨a.basis,a.ground,a.laws _ paid,pad a.terms (by decide),
      pad us (by decide),pad ut (by decide),us',ut',hs,left,right⟩
  have c := carry e child
  rw [bodyMap] at c
  have r := pushWindow (w:=f w) C p (MP.numMap e nw) (carry e step)
  have l : Pf Δ (agrees k (f (S 2)) (f (S 4)) s' t' (f w)) (2^233+5500) := by
    have v := (DecoderArithmetic.done us').and
      ((DecoderArithmetic.done ut').and (DecoderArithmetic.done r))
    exact pad (v (fit ((agreesSize ..).trans (by decide)))) (by decide)
  exact bodyUse c l

theorem stepQuant (u : Supplied Γ G S Λ) (paid : adjoinF ∈ Λ)
    (nw : Pf Γ (number w) 0) (step : Pf Γ (successor z w) 0)
    (na : Pf Γ (number a) 512) (nh : Pf Γ (number h) 512) (ni : Pf Γ (number i) 512)
    (tag : Pf Γ (numeralF h 9) 0) (outer : Pf Γ (pairF h i a) 0)
    (nb : Pf Γ (number b) 512) (nj : Pf Γ (number j) 512)
    (other : Pf Γ (pairF h j b) 0)
    (child : Pf Γ (body k (S 2) (S 4) (S 3) w i j) d) :
    Pf Γ (body k (S 2) (S 4) (S 3) z a b) (max d (2^233)+200000) := by
  refine pad (bodyIntro (d:=max (max d (2^233+5500)+10) (2^232)+100000) ?_) (by omega)
  intro m Δ f e s t p
  obtain ⟨us,ut,_⟩ := unpack p
  have c := carry e child
  rw [bodyMap] at c
  let g := u.map e
  have v : Under Δ (f (S 2)) (f (S 3)) s t (f i) (f j) (max d (2^233+5500)+10) :=
    pushUnder (z:=f z) g paid (MP.numMap e nw) (carry e step) p c
  exact allLaw g.basis g.ground (pad us (by decide)) (pad ut (by decide))
    (MP.numMap e na) (MP.numMap e nh) (MP.numMap e ni) (mapLit e tag) (mapPair e outer)
    (MP.numMap e nb) (MP.numMap e nh) (MP.numMap e nj) (mapLit e tag) (mapPair e other) v

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeUnder

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeCollFilter
section


/-! The binary relation filtered from the region for one Collection axiom.
The graph input is a coded ordered pair; the last two existentials
store the two actual stack extensions for evaluating the body. -/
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

def matrix (U D p X r y z a b : Fin n) :=
  andF (sat U D p b) (andF (ordered y z r) (andF (ordered y X a) (ordered z a b)))

def check (U D p X r : Fin n) :=
  ex (ex (ex (ex (matrix U.succ.succ.succ.succ D.succ.succ.succ.succ
    p.succ.succ.succ.succ X.succ.succ.succ.succ r.succ.succ.succ.succ 3 2 1 0))))

def H : HF.Formula 5 := check 1 2 3 4 0

theorem matrixMap (f : Fin n → Fin m) (U D p X r y z a b : Fin n) :
    rename f (matrix U D p X r y z a b) =
      matrix (f U) (f D) (f p) (f X) (f r) (f y) (f z) (f a) (f b) := by
  simp only [matrix,Line.rename_and,satMap,Order.renameOrdered]

theorem checkMap (f : Fin n → Fin m) (U D p X r : Fin n) :
    rename f (check U D p X r) = check (f U) (f D) (f p) (f X) (f r) := by
  simp only [check,Line.rename_ex,matrixMap]
  rfl

theorem matrixDepth (U D p X r y z a b : Fin n) : depth (matrix U D p X r y z a b) = 191 := by
  simp only [matrix,depth_and,satDepth,DecoderLookup.orderedDepth]
  rfl

theorem checkDepth (U D p X r : Fin n) : depth (check U D p X r) = 203 := by
  simp only [check,depth_ex,matrixDepth]

theorem Hdepth : depth H ≤ 210 := (checkDepth (1 : Fin 5) 2 3 4 0).le.trans (by decide)

theorem testH (U D p X r : Fin n) :
    Strong.test H (four U D p X) r = check U D p X r := by
  rw [Strong.test,H,checkMap]
  rfl

def Rows (Γ : List (HF.Formula n)) (U D p X R : Fin n) : Prop :=
  Pf Γ (Strong.law H U R (four U D p X)) 0

theorem Rows.map (h : Rows Γ U D p X R) (i : Force.extend f Γ Δ) :
    Rows Δ (f U) (f D) (f p) (f X) (f R) := by
  have a := carry i h
  rw [Strong.renameLaw,four_map] at a
  exact a

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme.Coll
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeCollFilter

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeCollRows
section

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

theorem filter (h : Order.closed n (RawSeparate.sepF H) ∈ Γ) (U D p X : Fin n)
    (sm : depth Q ≤ 2^245)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ R, Rows Δ (f U) (f D) (f p) (f X) R → Pf Δ (rename f Q) d) :
    Pf Γ Q (d+100) := by
  let σ := four U D p X
  let P := Strong.law H U.succ 0 (Fin.succ ∘ σ)
  have j := Strong.bind Γ P
  have g : Rows (P :: Γ.map (rename Fin.succ)) U.succ D.succ p.succ X.succ 0 := by
    unfold P σ
    rw [four_map]
    exact get List.mem_cons_self
  have s := Hdepth.trans (by decide : 210 ≤ 1000)
  exact pad ((Strong.separate h s U σ).exE (p:=P) (q:=Q) (go j 0 g)
    (Strong.room ((Strong.subsetSize s U σ).trans (by decide)))
    (by unfold Strong.K price; omega)) (by omega)

theorem Rows.atPair (h : Rows Γ U D p X R) (r : Fin n) :
    Pf Γ ((HF.Formula.mem r R).imp (andF (.mem r U) (check U D p X r))) 26 ∧
    Pf Γ ((andF (.mem r U) (check U D p X r)).imp (.mem r R)) 26 := by
  let σ := four U D p X
  have small := Hdepth.trans (by decide : 210 ≤ 1000)
  have b := Strong.rowSize small U.succ R.succ (Fin.succ ∘ σ) 0
  unfold Rows at h
  have t := (h.allE r).enlarge (max_le le_rfl (fit (by
    change depth (.all (Strong.row H U.succ R.succ (Fin.succ ∘ σ) 0)) ≤ 4000
    rw [depth]; omega))) le_rfl
  rw [Strong.renameRow] at t
  have u := fit ((Strong.rowSize small U R σ r).trans (by decide))
  have a : Pf Γ (Strong.row H U R σ r) 2 := t
  have z := And.intro (a.left u) (a.right u)
  simp only [Strong.part,σ,testH] at z
  exact z

theorem Rows.contained (h : Rows Γ U D p X R) (m : Pf Γ (.mem r R) 0) :
    Pf Γ (.mem r U) 256 := by
  exact pad ((ap (h.atPair r).1 m).left (fit (p:=andF (.mem r U) (check U D p X r)) (by rw [depth_and,depth,checkDepth]; decide))) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme.Coll
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeCollRows

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeCollAlign
section



/-! # Recover the two witnesses identified by the same filtered row -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme.Coll
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Strong (Pf pad get extra ap)
open SetArithmetic (three)
variable {n : Nat} {Γ : List (HF.Formula n)} {x y z r y' z' X a b : Fin n}

private theorem changeHead (E : AddSeed.Env Γ) (e : Pf Γ (.eq x y) 568)
    (h : Pf Γ (ordered x a b) 72) : Pf Γ (ordered y a b) 5000 := by
  have change : Order.AtRank.Agree Strong.K Γ (three x a b) (three y a b) 573 := by
    have self (t : Fin n) := pad (Order.AtRank.refl (k:=Strong.K) (by decide) E.toEqEnv t)
      (by decide : 2 ≤ 573)
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))
    · exact ⟨pad e (by decide),Order.AtRank.symm (by decide) E.toEqEnv e⟩
    · exact ⟨self a,self a⟩
    · exact ⟨self b,self b⟩
  have move := Order.AtRank.congr E.toEqEnv (ordered (0 : Fin 3) 1 2)
    (by rw [DecoderLookup.orderedDepth]; decide) _ _ change (by decide)
  rw [Order.renameOrdered,Order.renameOrdered,DecoderLookup.orderedDepth] at move
  exact pad (ap move h) (by decide)

theorem align (E : AddSeed.Env Γ) (c : Pf Γ (ordered y z r) 24)
    (c' : Pf Γ (ordered y' z' r) 48)
    (j : Pf Γ (ordered y' X a) 72) (k : Pf Γ (ordered z' a b) 72) :
    Pf Γ (ordered y X a) 5000 ∧ Pf Γ (ordered z a b) 5000 := by
  let P := ordered y z r
  let Q := ordered y' z' r
  have parts := ((E.push P).push Q).graphComponents
    (x:=y') (y:=z') (u:=y) (v:=z) (w:=r)
    (AddSeed.get List.mem_cons_self) (AddSeed.get (.tail _ List.mem_cons_self))
  have eq : Pf Γ (andF (.eq y' y) (.eq z' z)) 544 :=
    ((parts.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof
      (extra P c')).inlineProof c
  exact ⟨changeHead E (eq.left (of_decide_eq_true rfl)) j,
    changeHead E (eq.right (of_decide_eq_true rfl)) k⟩

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme.Coll
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeCollAlign

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeCollRead
section




/-! Opening a Collection row yields the two source stack extensions and
a proof of the body there. The two coordinates are identified using
the same graph pair, so the witness and its evidence stay together. -/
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

open private renameId from Hub.CodeSetBlock

private theorem useSlot {A : HF.Formula (n+1)} (h : Pf Γ (ex A) d)
    (small : depth (ex A) ≤ 4000) (goal : depth P ≤ 4000)
    (go : ∀ {Δ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Δ →
       Pf Δ A 0 → Pf Δ (rename Fin.succ P) e) :
    Pf Γ P (max d e + 48) :=
  h.exE (p:=A) (q:=P) (go (Strong.bind Γ A) (get List.mem_cons_self)) (Strong.room small)
    (Strong.room goal)

private theorem useFour {A : HF.Formula (n+4)} (h : Pf Γ (ex (ex (ex (ex A)))) d)
    (small : depth A ≤ 1000) (goal : depth P ≤ 1000)
    (go : ∀ {Δ : List (HF.Formula (n+4))},
       Force.extend (Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ) Γ Δ →
       Pf Δ A 0 → Pf Δ (rename (Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ) P) e) :
    Pf Γ P (max d e + 192) := by
  refine pad (useSlot (P:=P) (e:=e+144) h (by simp only [depth_ex];omega) (by omega) ?_) (by omega)
  intro Δ i x
  refine pad (useSlot (P:=rename Fin.succ P) (e:=e+96) x (by simp only [depth_ex];omega)
    (by rw [depth_rename];omega) ?_) (by omega)
  intro Θ k y
  refine pad (useSlot (P:=rename Fin.succ (rename Fin.succ P)) (e:=e+48) y (by simp only [depth_ex];omega)
    (by simp only [depth_rename];omega) ?_) (by omega)
  intro Ω l z
  refine pad (useSlot (P:=rename Fin.succ (rename Fin.succ (rename Fin.succ P))) (e:=e) z (by simp only [depth_ex];omega)
    (by simp only [depth_rename];omega) ?_) (by omega)
  intro Ξ m t
  simp only [Line.rename_comp]
  exact go (Force.comp (Force.comp (Force.comp i k) l) m) t

theorem openCheck (c : Pf Γ (check U D p X r) 51)
    (sm : depth P ≤ 1000)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ y z a b, Pf Δ (matrix (f U) (f D) (f p) (f X) (f r) y z a b) 0 →
        Pf Δ (rename f P) d) :
    Pf Γ P (d+300) := by
  refine pad (useFour (P:=P) (e:=d) c (by rw [matrixDepth];decide) sm ?_) (by omega)
  intro Δ i t
  exact go i 3 2 1 0 t

def Found (Γ : List (HF.Formula n)) (U D p X y z : Fin n)
    (Q : HF.Formula n) (d : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ a b, Pf Δ (ordered (f y) (f X) a) 0 → Pf Δ (ordered (f z) a b) 0 →
      Pf Δ (sat (f U) (f D) (f p) b) 24 → Pf Δ (rename f Q) d

private theorem useMatrix {y' z' : Fin n}
    (E : AddSeed.Env Γ) (s : Pf Γ (ordered y z r) 24)
    (row : Pf Γ (matrix U D p X r y' z' a b) 0)
    (go : Found Γ U D p X y z Q d) :
    Pf Γ Q (d+10000) := by
  have price := fit ((matrixDepth U D p X r y' z' a b).le.trans (by decide))
  unfold matrix at row price
  have k := row.right price
  have ck := fit (p:=andF (ordered y' z' r) (andF (ordered y' X a) (ordered z' a b))) (by
    simp only [depth_and,DecoderLookup.orderedDepth]; decide)
  have cj := fit (p:=andF (ordered y' X a) (ordered z' a b)) (by
    simp only [depth_and,DecoderLookup.orderedDepth]; decide)
  have j := k.right ck
  have w := align E s (k.left ck) (j.left cj) (j.right cj)
  let L := ordered y X a
  let R := ordered z a b
  have i : Force.extend id Γ (R :: L :: Γ) := Force.comp (Force.addContext Γ L) (Force.addContext _ R)
  have v := go i a b (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
    (extra R (extra L (row.left price)))
  have h := (v.inlineProof (extra L w.2)).inlineProof w.1
  rw [renameId] at h
  exact pad h (by clear * - d; omega)

theorem Found.map (h : Found Γ U D p X y z Q d) (i : Force.extend f Γ Δ) :
    Found Δ (f U) (f D) (f p) (f X) (f y) (f z) (rename f Q) d := by
  intro o Θ g j a b w u t
  rw [Line.rename_comp]
  exact h (Force.comp i j) a b w u t

theorem Rows.useEntry (h : Rows Γ U D p X R) (E : AddSeed.Env Γ)
    (s : Pf Γ (entry R y z) 0)
    (sm : depth Q ≤ 1000) (go : Found Γ U D p X y z Q d) :
    Pf Γ Q (d+11000) := by
  refine pad (useSlot (e:=d+10500) (P:=Q) (A:=andF (ordered y.succ z.succ 0) (.mem 0 R.succ)) s (of_decide_eq_true rfl) (by omega) ?_) (by omega)
  intro Δ i row
  have m : Pf Δ (.mem 0 R.succ) 24 := row.right (of_decide_eq_true rfl)
  have r := row.left (of_decide_eq_true rfl)
  have v := ap ((h.map i).atPair 0).1 m
  have sz : depth (andF (.mem 0 U.succ) (check U.succ D.succ p.succ X.succ 0)) ≤ 4000 := by
    rw [depth_and,depth,checkDepth];decide
  have a := v.right (fit sz)
  refine pad (openCheck (P:=rename Fin.succ Q) (d:=d+10000) a (by rw [depth_rename];exact sm) ?_) (by omega)
  intro k Θ g j u v a b t
  have l := carry j r
  rw [Order.renameOrdered] at l
  exact useMatrix (Unary.Lookup.envMap E (Force.comp i j)) l t (Found.map (Found.map go i) j)

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme.Coll
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeCollRead

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeWindowTail
section



/-! # Agreement beyond the unobserved schema slots -/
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

open Probe.Logic.Special.Alignment (extendBound shiftSame)
open Unary.Alignment (Push readAgree withTagZero takeBoth)
open HistoryAgreement.Graph (Ground)
open DecoderArithmetic.Commutative (pred decompose casesF)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
variable {s' t' c L R : Fin n}

open Probe.Logic.Special.Alignment (sameIntro zeroBound)
open Unary.Alignment (equalAt)
open Propositional (law)
variable {X : Fin n}
variable {G : HF.Formula 1} {Λ : List (HF.Formula 0)} {S : Fin 6 → Fin n}

private theorem identical (A : Supplied Γ G S Λ) (lX : Pf Γ (.mem X (S 2)) 0)
    (na : Pf Γ (number a) 0) (ta : Pf Γ (tagged 0 a i) 0) :
    Pf Γ (same (S 4) X X a a) (2^231+12) := by
  refine sameIntro (d:=2^231) ?_
  intro m Δ g e u v left right
  let B := A.map e
  exact Term.variableUnique B.basis B.ground (pad B.terms (by decide))
    (pad (carry e lX) (by decide)) (pad (MP.numMap e na) (by decide))
    (MP.Tag.mapTag e ta) (by decide) left right

private theorem popAt (A : Supplied Γ G S Λ) (paid : adjoinF ∈ Λ)
    (lX : Pf Γ (.mem X (S 2)) 0) (lt : Pf Γ (.mem t (S 2)) 0)
    (stack : Pf Γ (ordered h X t) 0)
    (ni : Pf Γ (number i) 0) (step : Pf Γ (successor i j) 0)
    (ta : Pf Γ (tagged 0 a i) 0) (tb : Pf Γ (tagged 0 b j) 0) :
    Pf Γ (equalAt (S 4) t X b a) (2^232) :=
  readAgree A.basis A.ground (pad A.terms (by decide)) (pad lt (by decide)) (pad lX (by decide))
    (by decide) tb ta (Unary.Lookup.boundTail A.basis A.ground (pad stack (by decide))
      (A.laws _ paid) ni step tb ta)

/-- An extra slot on the right moves every old stack index up by one. -/
theorem collectTail (A : Supplied Γ G S Λ) (paid : adjoinF ∈ Λ)
    (lX : Pf Γ (.mem X (S 2)) 0) (lt : Pf Γ (.mem t (S 2)) 0)
    (rt : Pf Γ (ordered b X t) 0) (i : Fin n) :
    Pf Γ (far true (S 4) X t i) (2^232+62) := by
  refine farIntro (d:=2^232+48) ?_
  intro m Δ f e x y nx _ sh
  refine pairIntro (d:=2^232+32) ?_
  intro o Θ g k a c na _ ta tc
  let j := Force.comp e k
  have stack := carry j rt
  rw [Order.renameOrdered] at stack
  have left := identical (A.map j) (carry j lX) na ta
  have right := popAt (A.map j) paid (carry j lX) (carry j lt) stack
    (MP.numMap k nx) (j:=g y) (carry k sh) ta tc
  have drop : Term.SameLookup Θ (g (f X)) (g (f X)) a a := by
    intro n' Ξ u ie m
    exact (GuardRewrite.Bi.refl _).pad (by decide)
  let R := A.map j
  have live := pad (carry j lX) (by decide : 0 ≤ 8192)
  exact shiftSame left (readAgree R.basis R.ground (pad R.terms (by decide)) live live
    (by decide) ta ta drop) right

private theorem twoPops (A : Supplied Γ G S Λ) (paid : adjoinF ∈ Λ)
    (lX : Pf Γ (.mem X (S 2)) 0) (lu : Pf Γ (.mem s (S 2)) 0)
    (lv : Pf Γ (.mem t (S 2)) 0)
    (ls : Pf Γ (ordered x X s) 0) (rt : Pf Γ (ordered b X t) 0)
    (nw : Pf Γ (number w) 0) (wi : Pf Γ (successor w i) 0)
    (wj : Pf Γ (successor w j) 0) :
    Pf Γ (pairOf (S 4) s t i j) (2^232+10048) := by
  refine withTagZero (P:=pairOf (S 4) s t i j) (d:=2^232+48) A.basis
    (pad nw (by decide)) ((pairOfSize ..).trans (by decide)) ?_
  intro m Δ f e a na ta
  rw [pairOfMap]
  refine pairIntro (d:=2^232+32) ?_
  intro o Θ g k c d _ _ tc td
  let l := Force.comp e k
  have L := carry l ls
  have R := carry l rt
  rw [Order.renameOrdered] at L R
  have root := MP.Tag.mapTag k ta
  have base := identical (A.map l) (carry l lX) (MP.numMap k na) root
  have left := popAt (A.map l) paid (carry l lX) (carry l lu) L (MP.numMap l nw)
    (j:=g (f i)) (carry l wi) root tc
  have right := popAt (A.map l) paid (carry l lX) (carry l lv) R (MP.numMap l nw)
    (j:=g (f j)) (carry l wj) root td
  exact shiftSame base left right

/-- Two possibly different heads on the same tail agree beyond the head. -/
theorem separateTail (A : Supplied Γ G S Λ) (paid : adjoinF ∈ Λ)
    (lX : Pf Γ (.mem X (S 2)) 0) (lu : Pf Γ (.mem s (S 2)) 0)
    (lv : Pf Γ (.mem t (S 2)) 0)
    (ls : Pf Γ (ordered x X s) 0) (rt : Pf Γ (ordered b X t) 0)
    (ni : Pf Γ (number i) 0) (ij : Pf Γ (successor i j) 0) :
    Pf Γ (far false (S 4) s t j) (2^233) := by
  refine pad (farIntro (d:=2^232+11072+2^222) ?_) (by decide)
  intro m Δ f e a c na out sh
  refine farPred (A.basis.map e) (MP.numMap e ni) (w:=f j) (carry e ij)
    na out ((pairOfSize ..).trans (by decide)) ?_
  intro Θ k nw step _
  rw [pairOfMap]
  let H := successor (0 : Fin (m+1)) c.succ
  let l := Force.comp e (Force.comp k (Force.addContext Θ H))
  have L := carry l ls
  have R := carry l rt
  rw [Order.renameOrdered] at L R
  have eq : Pf Θ (.eq a.succ c.succ) 0 := carry k sh
  have both := twoPops (A.map l) paid (carry l lX) (carry l lu) (carry l lv) L R
    (extra H nw) (extra H step) (j:=c.succ) (get List.mem_cons_self)
  exact both.inlineProof (otherStep ((A.basis.map e).map k) eq step)

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeWindowTail

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeWindowStart
section


/-! # The initial stack windows for Separation and Collection -/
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

open Probe.Logic.Special.Alignment (extendBound shiftSame)
open Unary.Alignment (Push readAgree withTagZero takeBoth)
open HistoryAgreement.Graph (Ground)
open DecoderArithmetic.Commutative (pred decompose casesF)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
variable {s' t' c L R : Fin n}

open Probe.Logic.Special.Alignment (sameIntro zeroBound)
open Unary.Alignment (equalAt)
open Propositional (law)
variable {X : Fin n}
variable {G : HF.Formula 1} {Λ : List (HF.Formula 0)} {S : Fin 6 → Fin n}



/-- Both schemas have one final common variable. The prefix lemma receives
the actual successor witnesses supplied by the formula for the window. -/
private theorem endPrefix (C : Push Γ U T h s t u v) (nz : Pf Γ (number z) 0)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ i j, Pf Δ (number i) 0 → Pf Δ (successor (f z) i) 0 →
      Pf Δ (successor i j) 0 → Pf Δ (halves k (f T) (f s) (f t) (f z) i j) (2^234)) :
    Pf Γ (window k T u v z) (2^235) := by
  refine pad (windowIntro (d:=2^234+2^233+3600) ?_) (by decide)
  intro m Δ f e i j b zi ij jb
  let B := number i
  let D := number j
  let H := halves k (f T) (f s) (f t) (f z) i j
  let l := Force.addContext Δ B
  let r := Force.comp l (Force.addContext (B::Δ) D)
  let a := Force.comp r (Force.addContext (D::B::Δ) H)
  have ni := numericStep (C.base.map e) (MP.numMap e nz) zi
  have nj := numericStep ((C.base.map e).map l) (get List.mem_cons_self) (extra B ij)
  have first : Pf (B::Δ) H (2^234) :=
    go (Force.comp e l) i j (get List.mem_cons_self) (extra B zi) (extra B ij)
  have next := halvesStep (k:=k) (w:=f z) (i:=i) (j:=j) (h:=b) ((C.map e).map a)
    (get List.mem_cons_self) (extra H (extra D (extra B (MP.numMap e nz))))
    (extra H (extra D (extra B zi))) (get (.tail _ (.tail _ List.mem_cons_self)))
    (extra H (extra D (extra B ij))) (get (.tail _ List.mem_cons_self))
    (extra H (extra D (extra B jb)))
  exact pad (((next.inlineProof (extra D first)).inlineProof nj).inlineProof ni) (by decide)

private theorem sepWindow (A : Supplied Γ G S Λ) (paid : adjoinF ∈ Λ)
    (nz : Pf Γ (number z) 0) (zero : Pf Γ (empty z) 0)
    (lX : Pf Γ (.mem X (S 2)) 0) (lu : Pf Γ (.mem s (S 2)) 0)
    (lv : Pf Γ (.mem t (S 2)) 0)
    (ls : Pf Γ (ordered x X s) 0) (rt : Pf Γ (ordered b X t) 0)
    (C : Push Γ (S 2) (S 4) y s t u v) :
    Pf Γ (window false (S 4) u v z) (2^235) := by
  refine endPrefix C nz ?_
  intro m Δ f e i j ni _ ij
  have L := carry e ls
  have R := carry e rt
  rw [Order.renameOrdered] at L R
  have ez : Pf Δ (empty (f z)) 0 := carry e zero
  have tail := separateTail (A.map e) paid (carry e lX) (carry e lu) (carry e lv)
    L R ni ij
  exact pad ((zeroBound ez (f (S 4)) (f s) (f t)).andI tail
    (fit ((halvesSize false (f (S 4)) (f s) (f t) (f z) i j).trans (by decide)))) (by decide)

private theorem collWindow (A : Supplied Γ G S Λ) (paid : adjoinF ∈ Λ)
    (nz : Pf Γ (number z) 0) (zero : Pf Γ (empty z) 0)
    (lX : Pf Γ (.mem X (S 2)) 0) (lt : Pf Γ (.mem t (S 2)) 0)
    (rt : Pf Γ (ordered b X t) 0)
    (C : Push Γ (S 2) (S 4) y X t u v) (B : Push Γ (S 2) (S 4) h u v r w) :
    Pf Γ (window true (S 4) r w z) (2^235) := by
  refine endPrefix B nz ?_
  intro m Δ f e i j ni zi ij
  have R := carry e rt
  rw [Order.renameOrdered] at R
  have ez : Pf Δ (empty (f z)) 0 := carry e zero
  let F := far true (f (S 4)) (f X) (f t) i
  let l := Force.addContext Δ F
  have start : Pf Δ F (2^232+62) := collectTail (A.map e) paid (carry e lX) (carry e lt) R i
  have near := extendBound (C.map e) (pad (zeroBound ez _ _ _) (by decide))
    (pad (MP.numMap e nz) (by decide)) zi
  have tail := extendFar (k:=true) (z:=i) ((C.map e).map l) (get List.mem_cons_self)
    (extra F ni) (extra F ij)
  exact pad (near.andI (tail.inlineProof start)
    (fit ((halvesSize true (f (S 4)) (f u) (f v) (f z) i j).trans (by decide)))) (by decide)

/-- Cut the liveness of the actual ordered stack into the following argument.
Each new application can use its membership assumption at height zero. -/
private theorem withStack (A : Supplied Γ G S Λ)
    (lX : Pf Γ (.mem X (S 2)) 0) (lx : Pf Γ (.mem x (S 2)) 0)
    (o : Pf Γ (ordered x X s) 0)
    (go : ∀ {Δ : List (HF.Formula n)}, (∀ t ∈ Γ, t ∈ Δ) →
      Supplied Δ G S Λ → Pf Δ (.mem s (S 2)) 0 → Pf Δ P d) :
    Pf Γ P (8448+d) := by
  let V := HF.Formula.mem s (S 2)
  have i := Force.addContext Γ V
  have t := go (Δ:=V::Γ) (fun _ h => .tail _ h) (A.map i) (get List.mem_cons_self)
  exact t.inlineProof (liveStack A.ground (pad lX (by decide)) lx o)

private theorem pushing (A : Supplied Γ G S Λ) (paid : adjoinF ∈ Λ)
    (us : Pf Γ (.mem s (S 2)) 0) (ut : Pf Γ (.mem t (S 2)) 0)
    (uu : Pf Γ (.mem u (S 2)) 0) (uv : Pf Γ (.mem v (S 2)) 0)
    (ly : Pf Γ (.mem y (S 2)) 0)
    (left : Pf Γ (ordered y s u) 0) (right : Pf Γ (ordered y t v) 0) :
    Push Γ (S 2) (S 4) y s t u v :=
  ⟨A.basis,A.ground,A.laws _ paid,pad A.terms (by decide),pad us (by decide),
    pad ut (by decide),pad uu (by decide),pad uv (by decide),ly,left,right⟩

private theorem resultAt (mark : Pf Γ (body k U T D z p q) 120)
    (lu : Pf Γ (.mem u U) 0) (lv : Pf Γ (.mem v U) 0)
    (w : Pf Γ (window k T u v z) (2^235)) :
    Pf Γ (law (sat U D p u) (sat U D q v)) (2^235+100) := by
  have a := (DecoderArithmetic.done lu).and
    ((DecoderArithmetic.done lv).and (DecoderArithmetic.done w))
  have b : Pf Γ (agrees k U T u v z) (2^235+48) :=
    a (fit ((agreesSize ..).trans (by decide)))
  exact pad (bodyUse mark b) (by decide)

/-- Separation can replace the filler x by the separated subset b at
slot one, since the tested body ignores that slot. -/
theorem sepLaw (A : Supplied Γ G S Λ) (paid : adjoinF ∈ Λ)
    (nz : Pf Γ (number z) 0) (zero : Pf Γ (empty z) 0)
    (mark : Pf Γ (body false (S 2) (S 4) (S 3) z p p) 120)
    (lX : Pf Γ (.mem X (S 2)) 0) (lx : Pf Γ (.mem x (S 2)) 0)
    (lb : Pf Γ (.mem b (S 2)) 0) (ly : Pf Γ (.mem y (S 2)) 0)
    (ls : Pf Γ (ordered x X s) 0) (rt : Pf Γ (ordered b X t) 0)
    (ly₁ : Pf Γ (ordered y s u) 0) (ly₂ : Pf Γ (ordered y t v) 0) :
    Pf Γ (law (sat (S 2) (S 3) p u) (sat (S 2) (S 3) p v)) (2^236) := by
  refine pad (withStack (d:=2^235+50000) A lX lx ls ?_) (by decide)
  intro Δ i B us
  refine pad (withStack (d:=2^235+40000) B (lX.weaken i) (lb.weaken i) (rt.weaken i) ?_)
    (by decide)
  intro Θ j C ut
  have a : ∀ p ∈ Γ, p ∈ Θ := fun p h => j p (i p h)
  refine pad (withStack (d:=2^235+30000) C (us.weaken j) (ly.weaken a) (ly₁.weaken a) ?_)
    (by decide)
  intro Ξ k' E uu
  have g : ∀ p ∈ Γ, p ∈ Ξ := fun p h => k' p (a p h)
  refine pad (withStack (d:=2^235+100) E (ut.weaken k') (ly.weaken g) (ly₂.weaken g) ?_)
    (by decide)
  intro Ψ r' F uv
  have f : ∀ p ∈ Γ, p ∈ Ψ := fun p h => r' p (g p h)
  have l := us.weaken (fun p h => r' p (k' p (j p h)))
  have r := ut.weaken (fun p h => r' p (k' p h))
  have pr := pushing F paid l r (uu.weaken r') uv (ly.weaken f) (ly₁.weaken f) (ly₂.weaken f)
  exact resultAt (mark.weaken f) (uu.weaken r') uv
    (sepWindow F paid (nz.weaken f) (zero.weaken f) (lX.weaken f)
      l r (ls.weaken f) (rt.weaken f) pr)

/-- Collection inserts the collecting set b below y and the witness h,
hence the old tail starts one position later on the right. -/
theorem collLaw (A : Supplied Γ G S Λ) (paid : adjoinF ∈ Λ)
    (nz : Pf Γ (number z) 0) (zero : Pf Γ (empty z) 0)
    (mark : Pf Γ (body true (S 2) (S 4) (S 3) z p q) 120)
    (lX : Pf Γ (.mem X (S 2)) 0) (lb : Pf Γ (.mem b (S 2)) 0)
    (ly : Pf Γ (.mem y (S 2)) 0) (lh : Pf Γ (.mem h (S 2)) 0)
    (rt : Pf Γ (ordered b X t) 0)
    (ly₁ : Pf Γ (ordered y X u) 0) (ly₂ : Pf Γ (ordered y t v) 0)
    (lh₁ : Pf Γ (ordered h u r) 0) (lh₂ : Pf Γ (ordered h v w) 0) :
    Pf Γ (law (sat (S 2) (S 3) p r) (sat (S 2) (S 3) q w)) (2^236) := by
  refine pad (withStack (d:=2^235+50000) A lX lb rt ?_) (by decide)
  intro Δ i B ut
  refine pad (withStack (d:=2^235+40000) B (lX.weaken i) (ly.weaken i) (ly₁.weaken i) ?_)
    (by decide)
  intro Θ j C uu
  have a : ∀ p ∈ Γ, p ∈ Θ := fun p h => j p (i p h)
  refine pad (withStack (d:=2^235+30000) C (ut.weaken j) (ly.weaken a) (ly₂.weaken a) ?_)
    (by decide)
  intro Ξ k' E uv
  have g : ∀ p ∈ Γ, p ∈ Ξ := fun p h => k' p (a p h)
  refine pad (withStack (d:=2^235+20000) E (uu.weaken k') (lh.weaken g) (lh₁.weaken g) ?_)
    (by decide)
  intro Ψ r' F ur
  have f : ∀ p ∈ Γ, p ∈ Ψ := fun p h => r' p (g p h)
  refine pad (withStack (d:=2^235+100) F (uv.weaken r') (lh.weaken f) (lh₂.weaken f) ?_)
    (by decide)
  intro Φ l' H uw
  have e : ∀ p ∈ Γ, p ∈ Φ := fun p h => l' p (f p h)
  have v' := uv.weaken (fun p h => l' p (r' p h))
  have u' := uu.weaken (fun p h => l' p (r' p (k' p h)))
  have t' := ut.weaken (fun p h => l' p (r' p (k' p (j p h))))
  have one := pushing H paid (lX.weaken e) t' u' v' (ly.weaken e) (ly₁.weaken e) (ly₂.weaken e)
  have two := pushing H paid u' v' (ur.weaken l') uw (lh.weaken e) (lh₁.weaken e) (lh₂.weaken e)
  exact resultAt (mark.weaken e) (ur.weaken l') uw
    (collWindow H paid (nz.weaken e) (zero.weaken e) (lX.weaken e) t' (rt.weaken e) one two)

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeWindowStart

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeCollLaw
section



/-! Open a row in the caller's current context. Recreate the two stack
extensions of the original assignment, then apply the Collection window
to transfer the proof to the assignment with the new collection set. -/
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

open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Propositional (lawSize)
variable {G : HF.Formula 1} {Λ : List (HF.Formula 0)} {S : Fin 6 → Fin n}

private theorem satShiftRoom (U D p q u v : Fin n) :
    price (Propositional.law (sat U D p u) (sat U D q v)) ≤ Strong.K :=
  fit ((lawSize (by rw [satDepth]; decide) (by rw [satDepth]; decide)).trans (by decide))

theorem Rows.leave (s : Rows Γ (S 2) (S 3) p X R) (A : Supplied Γ G S Λ) (paid : adjoinF ∈ Λ)
    (nz : Pf Γ (number z) 0) (zero : Pf Γ (empty z) 0)
    (mark : Pf Γ (body true (S 2) (S 4) (S 3) z p q) 120)
    (lX : Pf Γ (.mem X (S 2)) 0) (lb : Pf Γ (.mem b (S 2)) 0)
    (ly : Pf Γ (.mem y (S 2)) 0) (lh : Pf Γ (.mem h (S 2)) 0)
    (rt : Pf Γ (ordered b X t) 0)
    (ly₂ : Pf Γ (ordered y t v) 0)
    (lh₂ : Pf Γ (ordered h v w) 0)
    (src : Pf Γ (entry R y h) 0) :
    Pf Γ (sat (S 2) (S 3) q w) (2^237) := by
  refine pad (s.useEntry (Q:=sat (S 2) (S 3) q w) (d:=2^236+1000) A.ground.env src (by rw [satDepth]; decide) ?_) (by decide)
  intro m Δ f i u r ly₁ lh₁ given
  have j := carry i mark
  have k := carry i rt
  have o := carry i ly₂
  have t' := carry i lh₂
  rw [bodyMap] at j
  rw [Order.renameOrdered] at k o t'
  have result := collLaw (A.map i) paid (MP.numMap i nz) (carry i zero) j
    (carry i lX) (carry i lb) (carry i ly) (carry i lh) k ly₁ o lh₁ t'
  have z := result.left (satShiftRoom ..)
  rw [satMap]
  exact pad (ap z given) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme.Coll
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeCollLaw
