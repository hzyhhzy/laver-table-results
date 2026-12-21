import Hub.CodeRowInputBook
import Hub.CodePathSeparate

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDecoderDifferenceInduction
section


/-! # Numerical induction for order and positive differences

Advance a witnessed sum and use the successor test to retain the
order bound on its output. Read off membership and subset inclusion
from the other conjunct of the same inductive predicate.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Difference
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_plus
  Line.rename_prod Line.rename_pair Line.rename_comp
  from Hub.ClassCost
open AddSeed
open Values (Data carry closedMap bind room fit num succMap)
open AddAdvance (successorTest sameSucc congrFull)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q : HF.Formula n}
    {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    {x y z w a b i j t u v r s : Fin n}
open private Unpair.plusDepth Unpair.prodDepth from Hub.CodeAddSeedMul
open Unpair (before plusMap plusNumber left right splitAt)

private theorem initial (A : Data Γ) (nx : Pf Γ (number x) 512) (h : Pf Γ (empty i) 24) :
    Pf Γ (point x i) 4158 := by
  have r : Pf Γ (before x x) 4 :=
    right (A.basis.env.refl x) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  have g := emitSum (Unpair.sumZero A.basis.env (pad nx (by decide)) h) (pad r (by decide))
  let q := HF.Formula.mem x i
  let p := positive x i
  have e : Pf Γ (q.imp .bot) 26 := (h.allE x).enlarge (of_decide_eq_true rfl) le_rfl
  have m : Pf (q :: Γ) q 0 := get List.mem_cons_self
  have t := extra (p.imp .bot) (ap (extra _ e) m)
  have u : Pf Γ (q.imp p) 64 := by
    apply t.impI.classical.impI.enlarge _ (by decide)
    have a := posSize x i
    simp only [q,p,price,depth,K,GroundMatrix.Terms.Addition.cap]
    omega
  exact g.andI u (fit ((pointSize ..).trans (by decide)))

private theorem sumStep (A : Data Γ) (s : Pf Γ (successor i j) 24) (h : Pf Γ (sum x i) 75) :
    Pf Γ (sum x j) 1452 := by
  refine takeSum (p:=sum x j) (e:=1404) h ((sumSize ..).trans (by decide)) ?_
  intro m Δ f k y a b
  rw [sumMap]
  have ny := plusNumber a
  refine Values.pickSucc (p:=sum (f x) (f j)) (e:=1356) (A.map k) (pad ny (by decide))
    ((sumSize ..).trans (by decide)) ?_
  intro l Θ g h' z nz sy
  rw [sumMap]
  have p := Unpair.advanceSum ((A.map k).map h') (pad (plusMap h' a) (by decide))
    (succMap h' (succMap k s)) sy
  have q := ap (successorTest (pad sy (by decide)) (g (f x))).2 (carry h' b)
  have v : Pf Θ (before (g (f x)) z) 296 :=
    left q (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact emitSum p (pad v (by decide))

private theorem step (A : Data Γ) (nx : Pf Γ (number x) 512) (s : Pf Γ (successor i j) 24)
    (h : Pf Γ (point x i) 51) : Pf Γ (point x j) 6760 := by
  have r := fit ((pointSize x i).trans (by decide))
  exact (sumStep A s (h.left r)).andI (positiveStep A nx s (h.right r))
    (fit ((pointSize x j).trans (by decide)))

theorem induct (A : Data Γ) (I : Ind Γ) (nx : Pf Γ (number x) 512)
    (ny : Pf Γ (number y) 512) : Pf Γ (point x y) 7456 := by
  have c : Values.Cases Γ (point 1 0) x 6760 := by
    refine ⟨(pointSize ..).trans (by decide),?_,?_⟩
    · intro m Δ f k i e
      rw [testAt]
      exact pad (initial (A.map k) (num k nx) e) (by decide)
    intro m Δ f k i j s h
    rw [testAt] at h ⊢
    exact step (A.map k) (num k nx) s h
  rw [← testAt]
  exact c.induct A.seed I ny

theorem strict (A : Data Γ) (I : Ind Γ) (nx : Pf Γ (number x) 512)
    (ny : Pf Γ (number y) 512) (h : Pf Γ (.mem x y) 48) :
    Pf Γ (positive x y) 7481 :=
  ap ((induct A I nx ny).right (fit ((pointSize ..).trans (by decide)))) h

theorem forward (A : Data Γ) (I : Ind Γ) (nx : Pf Γ (number x) 512)
    (ny : Pf Γ (number y) 512) (h : Pf Γ (.mem x y) 48) : Pf Γ (gap x y) 65536 :=
  pad ((strict A I nx ny h).left (fit ((posSize ..).trans (by decide)))) (by decide)

theorem trans (A : Data Γ) (I : Ind Γ) (ny : Pf Γ (number y) 512)
    (nz : Pf Γ (number z) 512) (l : Pf Γ (.mem x y) 48) (r : Pf Γ (.mem y z) 48) :
    Pf Γ (.mem x z) 65536 :=
  pad (atMember ((strict A I ny nz r).right (fit ((posSize ..).trans (by decide)))) l) (by decide)

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Difference
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDecoderDifferenceInduction

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDecoderDifference
section


/-! # Strict comparison from a positive difference

Open an output of x+i together with the bound on x. The successor
test gives membership in the successor output. Its identification
with the given endpoint uses uniqueness of addition. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Difference
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_plus
  Line.rename_prod Line.rename_pair Line.rename_comp
  from Hub.ClassCost
open AddSeed
open Values (Data carry closedMap bind room fit num succMap)
open AddAdvance (successorTest sameSucc congrFull)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q : HF.Formula n}
    {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    {x y z w a b i j t u v r s : Fin n}
open private Unpair.plusDepth Unpair.prodDepth from Hub.CodeAddSeedMul
open Unpair (before plusMap plusNumber left right splitAt)

open Unpair.LeftProof (Compare sameAdd)

private theorem update (A : Data Γ) (h : Pf Γ (plus x i u) 24)
    (s : Pf Γ (successor i t) 48) (w : Pf Γ (successor u v) 24) :
    Pf Γ (plus x t v) 1368 := by
  let p := successor i t
  have q := Unpair.advanceSum (v:=v) (j:=t) (A.map (Force.addContext Γ p))
    (pad (extra _ h) (by decide)) (get List.mem_cons_self) (extra _ w)
  exact q.inlineProof s

private theorem endMember (A : Data Γ) (C : Compare Γ) (s : Pf Γ (successor i t) 48)
    (p : Pf Γ (plus x t y) 48) (a : Pf Γ (plus x i u) 24) (b : Pf Γ (before x u) 24) :
    Pf Γ (.mem x y) 22061 := by
  refine Values.pickSucc (p:=.mem x y) (e:=22013) A (pad (plusNumber a) (by decide))
    (of_decide_eq_true rfl) ?_
  intro m Δ f k v nv w
  have E := (A.map k).basis.env
  have q := update (A.map k) (plusMap k a) (succMap k s) w
  have h := sameAdd (A.map k) (closedMap k C) (pad q (by decide)) (plusMap k p)
  have l := ap (successorTest (pad w (by decide)) (f x)).2 (carry k b)
  exact ap (E.mem (E.refl (f x)) h) l

theorem reverseSmall (A : Data Γ) (C : Compare Γ) (I : Ind Γ)
    (nn : Pf Γ (number i) 512) (s : Pf Γ (successor i t) 48) (p : Pf Γ (plus x t y) 48) :
    Pf Γ (.mem x y) 22109 := by
  have l := induct A I (guards p).1 nn
  have u := l.left (fit ((pointSize ..).trans (by decide)))
  refine takeSum (p:=.mem x y) (e:=22061) u (of_decide_eq_true rfl) ?_
  intro m Δ f k z a b
  exact endMember (A.map k) (closedMap k C) (succMap k s) (plusMap k p) a b

theorem reverse (A : Data Γ) (C : Compare Γ) (I : Ind Γ)
    (nn : Pf Γ (number i) 512) (s : Pf Γ (successor i t) 48) (p : Pf Γ (plus x t y) 48) :
    Pf Γ (.mem x y) 65536 :=
  pad (reverseSmall A C I nn s p) (by decide)

theorem backward (A : Data Γ) (C : Compare Γ) (I : Ind Γ)
    (g : Pf Γ (gap x y) 48) : Pf Γ (.mem x y) 22205 := by
  refine takeGap (p:=.mem x y) (e:=22109) g (of_decide_eq_true rfl) ?_
  intro m Δ f k i t ni s p
  exact reverseSmall (A.map k) (closedMap k C) (closedMap k I)
    (pad ni (by decide)) (pad s (by decide)) (pad p (by decide))

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Difference
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDecoderDifference

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDecoderDifferenceRow
section



/-! # The extra order induction at the proof row

The new row adds one closed instance of Separation. The book still
supplies the inductive set, and the old row contains every other
arithmetic premise. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Difference
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_plus
  Line.rename_prod Line.rename_pair Line.rename_comp
  from Hub.ClassCost
open AddSeed
open Values (Data carry closedMap bind room fit num succMap)
open AddAdvance (successorTest sameSucc congrFull)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q : HF.Formula n}
    {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    {x y z w a b i j t u v r s : Fin n}
open private Unpair.plusDepth Unpair.prodDepth from Hub.CodeAddSeedMul
open Unpair (before plusMap plusNumber left right splitAt)

open Row.Input
open Search.Reflection Search.Reflection.Operation
open private Force.trRename from Hub.CodeSiteTagRank
variable {Ξ : List (HF.Formula 5)} {Ω : List (HF.Formula 1)}

structure Facts (Γ : List (HF.Formula n)) : Prop where
  data : Data Γ
  compare : Unpair.LeftProof.Compare Γ
  ind : Ind Γ

theorem Facts.map (F : Facts Γ) (k : Force.extend f Γ Δ) : Facts Δ :=
  ⟨F.data.map k,closedMap k F.compare,closedMap k F.ind⟩

def rowTheory (n : Nat) := Order.closed n separation :: exchangeTheory n

theorem rowDepth (n : Nat) : ∀ p ∈ rowTheory n, depth p ≤ 2^246 := by
  intro p h
  rcases List.mem_cons.mp h with rfl | u
  · rw [Order.closed,depth_rename]
    decide +kernel
  exact exchangeDepth n p u

theorem rowFacts (i : ∀ p ∈ rowTheory 5, p ∈ Ξ) : Facts (augmented Ξ) := by
  have j : ∀ p ∈ combined 5, p ∈ Ξ := fun p h => i p (.tail _ (.tail _ (.tail _ h)))
  have a : ∀ p ∈ arithmetic 5, p ∈ Ξ :=
    fun p h => j p (.tail _ (.tail _ (.tail _ h)))
  obtain ⟨_,_,A,_⟩ := rowData a
  exact ⟨A,.tail _ (j _ (.tail _ List.mem_cons_self)),.tail _ (i _ List.mem_cons_self)⟩

theorem fromRow (i : ∀ p ∈ rowTheory 5, p ∈ Ξ) (r : Remaining Ξ) : Row.Shared Ξ :=
  fromArithmeticLaws (fun p h => i p (.tail _ h)) r

theorem forcedRow (h : Forward.Fixed (site Ω) Force.progressSite)
    (s : ExchangeSeparated Ω)
    (d : Force.Pf (contextAt Ω) (Force.tr Force.progressSite 0 Fin.elim0 separation) (2^253)) :
    ∀ u ∈ rowTheory 5, Force.Pf (contextAt Ω)
      (Force.tr Force.progressSite 0 Force.progressSlots u) (2^253) := by
  intro u i
  rcases List.mem_cons.mp i with rfl | i
  · rw [Order.closed,Force.trRename,show Force.progressSlots ∘ Fin.elim0 = Fin.elim0 from
      funext fun j => j.elim0]
    exact d
  exact forcedExchange h s u i

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Difference
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDecoderDifferenceRow

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDecoderCommutativeSetup
section


/-! # One induction for zero on the left and commutativity

The rightmost implication waits for the two left zero equations.
The middle implication supplies these equations when the parameter
is empty. The first field records a predecessor for positive indices.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Commutative
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_plus
  Line.rename_prod Line.rename_pair Line.rename_comp
  from Hub.ClassCost
open AddSeed
open Values (Data carry closedMap bind room fit num succMap)
open AddAdvance (successorTest sameSucc congrFull)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q : HF.Formula n}
    {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    {x y z w a b i j t u v r s c : Fin n}
open private Unpair.plusDepth Unpair.prodDepth from Hub.CodeAddSeedMul
open Unpair (before plusMap plusNumber left right splitAt)

open Unpair (prodMap sumZero advanceSum)
open Unpair.LeftProof (Compare AddInd)
open Values (rel renRel relMap)

def pred (i : Fin n) := ex (andF (number 0) (successor 0 i.succ))
def casesF (i : Fin n) := orF (empty i) (pred i)
def stage (i : Fin n) := andF (number i) (casesF i)
def zero (x i : Fin n) := andF (plus x i i) (prodF x i x)
def starts (x : Fin n) := HF.Formula.all (.imp (empty 0) (zero 0 x.succ))
def both (F : HF.Formula 3) (x i : Fin n) :=
  ex (andF (rel F x.succ i.succ 0) (rel F i.succ x.succ 0))
def agree (x i : Fin n) := andF (both symbols.add x i) (both symbols.mul x i)
def ifZero (x i : Fin n) := (empty x).imp (zero x i)
def ifReady (x i : Fin n) := (starts x).imp (agree x i)
def point (x i : Fin n) := andF (stage i) (andF (ifZero x i) (ifReady x i))

def separation := Values.sep (point 1 0)
abbrev Ind (Γ : List (HF.Formula n)) := Order.closed n separation ∈ Γ

theorem zeroMap (f : Fin n → Fin m) (x i : Fin n) :
    rename f (zero x i) = zero (f x) (f i) := by
  rw [zero,Line.rename_and,Line.rename_plus,Line.rename_prod,zero]

theorem startsMap (f : Fin n → Fin m) (x : Fin n) :
    rename f (starts x) = starts (f x) := by
  rw [starts,rename,rename,zeroMap]; rfl

theorem bothMap (f : Fin n → Fin m) (F : HF.Formula 3) (x i : Fin n) :
    rename f (both F x i) = both F (f x) (f i) := by
  rw [both,Line.rename_ex,Line.rename_and,renRel,renRel]; rfl

theorem pointMap (f : Fin n → Fin m) (x i : Fin n) :
    rename f (point x i) = point (f x) (f i) := by
  simp only [point,ifZero,ifReady,Line.rename_and,rename,zeroMap,startsMap,agree,bothMap]
  rfl

theorem testAt (x i : Fin n) : Values.test (point 1 0) x i = point x i := by
  rw [Values.test,pointMap];rfl

theorem casesDepth (i : Fin n) : depth (casesF i) ≤ 30 := by
  simp only [casesF,orF,pred,depth,depth_ex,depth_and,AddAdvance.numDepth,AddAdvance.succDepth]
  exact of_decide_eq_true rfl

theorem zeroDepth (x i : Fin n) : depth (zero x i) = 132 := by
  rw [zero,depth_and,Unpair.plusDepth,Unpair.prodDepth]; rfl

theorem startsDepth (x : Fin n) : depth (starts x) = 134 := by
  rw [starts,depth,depth,zeroDepth,AddAdvance.emptyDepth];rfl

theorem bothDepth (F : HF.Formula 3) (x i : Fin n) :
    depth (both F x i) = depth F + 6 := by
  simp only [both,depth_ex,depth_and,rel,depth_rename]
  omega

theorem sumDepth : depth symbols.add = 77 := by decide +kernel
theorem productDepth : depth symbols.mul = 129 := by decide +kernel

theorem agreeDepth (x i : Fin n) : depth (agree x i) = 138 := by
  simp only [agree,depth_and,bothDepth,sumDepth,productDepth];rfl

theorem implicationDepth (x i : Fin n) :
    depth (andF (ifZero x i) (ifReady x i)) = 142 := by
  simp only [depth_and,ifZero,ifReady,depth,AddAdvance.emptyDepth,zeroDepth,startsDepth,agreeDepth]
  rfl

theorem stageSize (i : Fin n) : depth (stage i) ≤ 33 := by
  have h := casesDepth i
  rw [stage,depth_and,AddAdvance.numDepth]
  omega

theorem pointDepth (x i : Fin n) : depth (point x i) = 145 := by
  have h := stageSize i
  rw [point,depth_and,implicationDepth]
  omega

theorem small : depth (Values.test (point 1 0) (1 : Fin 5) 0) ≤ 210 := by
  rw [testAt,pointDepth];decide

theorem takeStage (h : Pf Γ (point x i) 51) : Pf Γ (stage i) 75 :=
  h.left (by change price (point x i) ≤ K;rw [price,pointDepth];decide)

theorem takeZero (h : Pf Γ (point x i) d) : Pf Γ (ifZero x i) (d+48) :=
  (h.right (by change price (point x i) ≤ K;rw [price,pointDepth];decide)).left
    (by rw [price,implicationDepth];decide)

theorem takeReady (h : Pf Γ (point x i) d) : Pf Γ (ifReady x i) (d+48) :=
  (h.right (by change price (point x i) ≤ K;rw [price,pointDepth];decide)).right
    (by rw [price,implicationDepth];decide)

theorem combine (a : Pf Γ (stage i) d) (b : Pf Γ (ifZero x i) d)
    (c : Pf Γ (ifReady x i) d) : Pf Γ (point x i) (d+48) := by
  have g := b.andI c (by rw [price,implicationDepth];decide)
  exact pad (a.andI g (by change price (point x i) ≤ K;rw [price,pointDepth];decide)) (by omega)

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Commutative
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDecoderCommutativeSetup

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDecoderCommutativeStep
section


/-! # Zero equations and common outputs at a successor

At a successor index advance both graphs to the same proposed
result using the corresponding left successor law. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Commutative
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_plus
  Line.rename_prod Line.rename_pair Line.rename_comp
  from Hub.ClassCost
open AddSeed
open Values (Data carry closedMap bind room fit num succMap)
open AddAdvance (successorTest sameSucc congrFull)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q : HF.Formula n}
    {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    {x y z w a b i j t u v r s c : Fin n}
open private Unpair.plusDepth Unpair.prodDepth from Hub.CodeAddSeedMul
open Unpair (before plusMap plusNumber left right splitAt)

open Unpair (prodMap sumZero advanceSum)
open Unpair.LeftProof (Compare AddInd)
open Values (rel renRel relMap)

open private Unpair.LeftProof.initial from Hub.CodeDecoderReachOpen

theorem productSeed (E : Env Γ) (nx : Pf Γ (number x) 512) (e : Pf Γ (empty i) 24) :
    Pf Γ (prodF x i i) 826 := Unpair.LeftProof.initial E (pad nx (by decide)) e

theorem moveAdd (E : Env Γ) (l : Pf Γ (.eq u v) 24000) (g : Pf Γ (plus x i u) d) :
    Pf Γ (plus x i v) (d+26000) := by
  let p := plus x i u
  have a := Unpair.LeftProof.moveOutput (i:=x) (j:=i) (E.push p) (extra p l)
    (get List.mem_cons_self)
  exact a.inlineProof g

theorem moveMul (E : Env Γ) (l : Pf Γ (.eq u v) 22002) (g : Pf Γ (prodF x i u) d) :
    Pf Γ (prodF x i v) (d+26000) := by
  let p := prodF x i u
  have a := Unpair.LeftProof.moveProduct (b:=x) (i:=i) (E.push p) (extra p l)
    (get List.mem_cons_self)
  exact a.inlineProof g

theorem initialZero (E : Env Γ) (nx : Pf Γ (number x) 512) (e : Pf Γ (empty i) 24) :
    Pf Γ (ifZero x i) 30124 := by
  let p := empty x
  have eq := (E.push p).emptyEq (x:=x) (get List.mem_cons_self) (extra p e)
  have a := moveAdd (E.push p) (pad eq (by decide))
    (extra p (sumZero E (pad nx (by decide)) e))
  have b := moveMul (E.push p) (pad ((E.push p).symm eq) (by decide))
    (extra p (productSeed E nx e))
  have h := a.andI b (by change price (zero x i) ≤ K;rw [price,zeroDepth];decide)
  apply h.impI.enlarge _ le_rfl
  change max K (price (ifZero x i)) ≤ K
  rw [price,ifZero,depth,AddAdvance.emptyDepth,zeroDepth]
  decide

private theorem plusNext (A : Data Γ) (h : Pf Γ (plus x i i) 124)
    (s : Pf Γ (successor i j) 24) : Pf Γ (plus x j j) 1444 := by
  let p := plus x i i
  have v := advanceSum (x:=x) (A.map (Force.addContext Γ p)) (get List.mem_cons_self)
    (extra p s) (extra p s)
  exact v.inlineProof h

private theorem timesNext (A : Data Γ) (h : Pf Γ (prodF x i x) 124)
    (s : Pf Γ (successor i j) 24) (g : Pf Γ (plus x x x) 4098) :
    Pf Γ (prodF x j x) 5918 := by
  let p := prodF x i x
  have v := Unpair.LeftProof.move (x:=x) (t:=x) (A.map (Force.addContext Γ p))
    (get List.mem_cons_self) (extra p s) (extra p g)
  exact v.inlineProof h

theorem stepZero (A : Data Γ) (nx : Pf Γ (number x) 512)
    (h : Pf Γ (ifZero x i) 99) (s : Pf Γ (successor i j) 24) :
    Pf Γ (ifZero x j) 5944 := by
  let p := empty x
  have k := Force.addContext Γ p
  have m : Pf (p :: Γ) p 0 := get List.mem_cons_self
  have old := ap (extra p h) m
  have r : price (zero x i) ≤ K := by rw [price,zeroDepth];decide
  have g := sumZero (A.map k).basis.env (pad (extra p nx) (by decide)) (pad m (by decide))
  have a := plusNext (A.map k) (old.left r) (extra p s)
  have b := timesNext (A.map k) (old.right r) (extra p s) g
  have v := a.andI b (by change price (zero x j) ≤ K;rw [price,zeroDepth];decide)
  apply v.impI.enlarge _ le_rfl
  change max K (price (ifZero x j)) ≤ K
  rw [price,ifZero,depth,AddAdvance.emptyDepth,zeroDepth]
  decide

theorem emptyNumber (E : Env Γ) (h : Pf Γ (empty i) 24) : Pf Γ (number i) 184 :=
  ((E.push (empty i)).zero (get List.mem_cons_self)).inlineProof h

theorem stageZero (E : Env Γ) (h : Pf Γ (empty i) 24) : Pf Γ (stage i) 208 := by
  have b : Pf Γ (casesF i) 37 :=
    left h (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact (emptyNumber E h).andI b (fit ((stageSize ..).trans (by decide)))

theorem stageNext (E : Env Γ) (h : Pf Γ (stage i) 75) (s : Pf Γ (successor i j) 24) :
    Pf Γ (stage j) 624 := by
  have ni := h.left (fit ((stageSize ..).trans (by decide)))
  have nj := AddAdvance.isSuccNumber E (pad ni (by decide)) s
  have v : Pf Γ (pred j) 135 :=
    Deriv.exI i (ni.andI s (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
  have b : Pf Γ (casesF j) 137 :=
    right v (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact nj.andI b (fit ((stageSize ..).trans (by decide)))

variable {F : HF.Formula 3}

theorem emit (sm : depth F ≤ 140) (a : Pf Γ (rel F x i t) d) (b : Pf Γ (rel F i x t) d) :
    Pf Γ (both F x i) (d+36) := by
  have v : Build Γ (both F x i) K (d+36) := by
    apply Build.one (d:=d+24) t
    rw [Line.rename_and,renRel,renRel]
    exact fun h => ((done a).and (done b) h).enlarge le_rfl (by omega)
  exact v (fit (by rw [bothDepth]; omega))

theorem take (sm : depth F ≤ 140) (a : Pf Γ (both F x i) d) (s : depth p ≤ 200)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ {t : Fin m}, Pf Δ (rel F (f x) (f i) t) 24 →
        Pf Δ (rel F (f i) (f x) t) 24 → Pf Δ (rename f p) e) :
    Pf Γ p (max d e+48) := by
  let v := andF (rel F x.succ i.succ 0) (rel F i.succ x.succ 0)
  have b : Pf (v :: Γ.map (rename Fin.succ)) v 0 := get List.mem_cons_self
  have t := bothDepth F x i
  change depth (ex v) = _ at t
  rw [depth_ex] at t
  have r : price v ≤ K := fit (by omega)
  exact a.exE (use (bind Γ v) (b.left r) (b.right r))
    (room (by change depth (both F x i) ≤ 4000; rw [bothDepth]; omega)) (room (s.trans (by decide)))

theorem addSize : depth symbols.add ≤ 140 := by rw [sumDepth]; decide
theorem mulSize : depth symbols.mul ≤ 140 := by rw [productDepth]; decide

theorem initialReady (E : Env Γ) (nx : Pf Γ (number x) 512) (e : Pf Γ (empty i) 24) :
    Pf Γ (ifReady x i) 4160 := by
  let p := starts x
  have h : Pf (p :: Γ) (starts x) 0 := get List.mem_cons_self
  have t := (h.allE i).enlarge (max_le le_rfl (show price (starts x) ≤ K by
    rw [price,startsDepth];decide)) le_rfl
  rw [rename,zeroMap] at t
  have q : Pf (p :: Γ) (zero i x) 25 := ap t (extra p e)
  have f : price (zero i x) ≤ K := by rw [price,zeroDepth];decide
  have l := emit (x:=x) (i:=i) (t:=x) (d:=4098) addSize
    (extra p (sumZero E (pad nx (by decide)) e)) (pad (q.left f) (by decide))
  have r := emit (x:=x) (i:=i) (t:=i) (d:=826) mulSize
    (extra p (productSeed E nx e)) (pad (q.right f) (by decide))
  have a := l.andI r (by change price (agree x i) ≤ K;rw [price,agreeDepth];decide)
  apply a.impI.enlarge _ le_rfl
  change max K (price (ifReady x i)) ≤ K
  rw [price,ifReady,depth,startsDepth,agreeDepth];decide

private theorem addNext (A : Data Γ) (C : Compare Γ) (I : AddInd Γ)
    (s : Pf Γ (successor i j) 24) (old : Pf Γ (both symbols.add x i) 124) :
    Pf Γ (both symbols.add x j) 26228 := by
  refine take (p:=both symbols.add x j) (e:=26180) addSize old
    (by rw [bothDepth,sumDepth]; decide) ?_
  intro m Δ f k t l r
  rw [bothMap]
  have nt := plusNumber (x:=f x) (y:=f i) (z:=t) l
  refine Values.pickSucc (p:=both symbols.add (f x) (f j)) (e:=26132) (A.map k)
    (pad nt (by decide)) (by rw [bothDepth,sumDepth]; decide) ?_
  intro u Θ g y v nv sv
  rw [bothMap]
  have b := Force.comp k y
  have w := succMap b s
  have l' : Pf Θ (plus (g (f x)) (g (f i)) (g t)) 24 := relMap y l
  have r' : Pf Θ (plus (g (f i)) (g (f x)) (g t)) 24 := relMap y r
  have a := advanceSum (A.map b) (pad l' (by decide)) w sv
  have c := Unpair.LeftProof.leftAddSmall (i:=g (f x)) (A.map b)
    (closedMap b C) (closedMap b I) w sv (pad r' (by decide))
  exact emit (x:=g (f x)) (i:=g (f j)) (t:=v) (d:=26096) addSize (pad a (by decide)) c

theorem mulNumber (p : Pf Γ (prodF x i z) 24) : Pf Γ (number z) 512 := by
  have h : Pf Γ (MulAdvance.product x i z) 24 := p
  have t := h.right (show price (MulAdvance.product x i z) ≤ K by rw [price,MulAdvance.productDepth];decide)
  have u := t.right (by simp only [price,depth_and,AddAdvance.numDepth,MulAdvance.runDepth];decide)
  exact pad (u.left (by rw [price,depth_and,AddAdvance.numDepth,MulAdvance.runDepth];decide)) (by decide)

private theorem mulNext (A : Data Γ) (L : Unpair.Left Γ) (nx : Pf Γ (number x) 512)
    (s : Pf Γ (successor i j) 24) (old : Pf Γ (both symbols.mul x i) 124) :
    Pf Γ (both symbols.mul x j) (2^218+145) := by
  refine pad (take (p:=both symbols.mul x j) (e:=2^218+97) mulSize old
    (by rw [bothDepth,productDepth];decide) ?_) (by decide)
  intro m Δ f k t l r
  rw [bothMap]
  have nt := mulNumber (x:=f x) (i:=f i) (z:=t) l
  have a := (A.map k).sum nt (num k nx)
  refine pad (Values.pick (p:=both symbols.mul (f x) (f j)) (e:=2^218+49)
    Values.addSize a (by rw [bothDepth,productDepth];decide) ?_) (by decide)
  intro u Θ g y v nv h
  rw [bothMap]
  have b := Force.comp k y
  have w := succMap b s
  have l' : Pf Θ (prodF (g (f x)) (g (f i)) (g t)) 24 := relMap y l
  have r' : Pf Θ (prodF (g (f i)) (g (f x)) (g t)) 24 := relMap y r
  have h' : Pf Θ (plus (g t) (g (f x)) v) 24 := h
  have u := Unpair.LeftProof.move (A.map b) (pad l' (by decide)) w h'
  have z := (L.map b).atRow (pad w (by decide)) (pad r' (by decide)) (pad h' (by decide))
  exact emit (x:=g (f x)) (i:=g (f j)) (t:=v) (d:=2^218+13) mulSize (pad u (by decide)) z

theorem stepReady (A : Data Γ) (C : Compare Γ) (L : Unpair.Left Γ) (I : AddInd Γ)
    (nx : Pf Γ (number x) 512) (h : Pf Γ (ifReady x i) 99) (s : Pf Γ (successor i j) 24) :
    Pf Γ (ifReady x j) (2^218+171) := by
  let p := starts x
  have k := Force.addContext Γ p
  have t : Pf (p :: Γ) p 0 := get List.mem_cons_self
  have z := ap (extra p h) t
  have r : price (agree x i) ≤ K := by rw [price,agreeDepth];decide
  have a := addNext (A.map k) (closedMap k C) (closedMap k I) (extra p s) (z.left r)
  have b := mulNext (A.map k) (L.map k) (extra p nx) (extra p s) (z.right r)
  have v := a.andI b (by change price (agree x j) ≤ K;rw [price,agreeDepth];decide)
  apply v.impI.enlarge _ (by decide)
  change max K (price (ifReady x j)) ≤ K
  rw [price,ifReady,depth,startsDepth,agreeDepth];decide

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Commutative
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDecoderCommutativeStep

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDecoderCommutative
section


/-! # Addition and multiplication commute on internal numbers

Use the zero projection of one instance of the induction to discharge
the hypothesis of the common-output projection in another. Uniqueness
of the arithmetic graph then identifies the requested output. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Commutative
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_plus
  Line.rename_prod Line.rename_pair Line.rename_comp
  from Hub.ClassCost
open AddSeed
open Values (Data carry closedMap bind room fit num succMap)
open AddAdvance (successorTest sameSucc congrFull)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q : HF.Formula n}
    {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    {x y z w a b i j t u v r s c : Fin n}
open private Unpair.plusDepth Unpair.prodDepth from Hub.CodeAddSeedMul
open Unpair (before plusMap plusNumber left right splitAt)

open Unpair (prodMap sumZero advanceSum)
open Unpair.LeftProof (Compare AddInd)
open Values (rel renRel relMap)

theorem run (A : Data Γ) (C : Compare Γ) (L : Unpair.Left Γ) (D : AddInd Γ)
    (I : Ind Γ) (nx : Pf Γ (number x) 512) (ny : Pf Γ (number y) 512) :
    Pf Γ (point x y) (2^218+915) := by
  have a : Values.Cases Γ (point 1 0) x (2^218+219) := by
    refine ⟨by rw [pointDepth];decide,?_,?_⟩
    · intro m Δ f k i e
      rw [testAt]
      have E := (A.map k).basis.env
      have n := num k nx
      exact combine (d:=2^218+171) (pad (stageZero E e) (by decide))
        (pad (initialZero E n e) (by decide)) (pad (initialReady E n e) (by decide))
    intro m Δ f k i j s h
    rw [testAt] at h ⊢
    have b := A.map k
    have n := num k nx
    exact combine (d:=2^218+171) (pad (stageNext b.basis.env (takeStage h) s) (by decide))
      (pad (stepZero b n (takeZero h) s) (by decide))
      (stepReady b (closedMap k C) (L.map k) (closedMap k D) n (takeReady h) s)
  rw [← testAt]
  exact a.induct A.seed I ny

theorem beginAt (A : Data Γ) (C : Compare Γ) (L : Unpair.Left Γ) (D : AddInd Γ)
    (I : Ind Γ) (nx : Pf Γ (number x) 512) : Pf Γ (starts x) (2^218+970) := by
  let p := empty (0 : Fin (n+1))
  have k := bind Γ p
  have a := A.map k
  have h : Pf (p :: Γ.map (rename Fin.succ)) p 0 := get List.mem_cons_self
  have z := run a (closedMap k C) (L.map k) (closedMap k D) (closedMap k I)
    (pad (a.basis.env.zero h) (by decide)) (num k nx)
  have v := ap (takeZero z) h
  apply v.impI.allI.enlarge _ (by decide)
  simp only [p,price,depth,AddAdvance.emptyDepth,zeroDepth]
  exact of_decide_eq_true rfl

theorem common (A : Data Γ) (C : Compare Γ) (L : Unpair.Left Γ) (D : AddInd Γ)
    (I : Ind Γ) (nx : Pf Γ (number x) 512) (ny : Pf Γ (number y) 512) :
    Pf Γ (agree x y) (2^218+971) :=
  ap (takeReady (run A C L D I nx ny)) (beginAt A C L D I nx)

theorem decompose (A : Data Γ) (C : Compare Γ) (L : Unpair.Left Γ) (D : AddInd Γ)
    (I : Ind Γ) (nx : Pf Γ (number x) 512) : Pf Γ (casesF x) (2^220) := by
  have a := run A C L D I nx nx
  have b := a.left (by change price (point x x) ≤ K;rw [price,pointDepth];decide)
  exact pad (b.right (fit ((stageSize ..).trans (by decide)))) (by decide)

theorem addSmall (A : Data Γ) (C : Compare Γ) (L : Unpair.Left Γ) (D : AddInd Γ)
    (I : Ind Γ) (nx : Pf Γ (number x) 512) (ny : Pf Γ (number y) 512)
    (p : Pf Γ (plus x y z) 48) : Pf Γ (plus y x z) (2^219) := by
  have v := common A C L D I nx ny
  have h := v.left (by change price (agree x y) ≤ K;rw [price,agreeDepth];decide)
  refine pad (take (p:=plus y x z) (e:=26000) addSize h (by rw [Unpair.plusDepth];decide) ?_) (by decide)
  intro m Δ f k t l r
  rw [Line.rename_plus]
  have g : Pf Δ (plus (f x) (f y) t) 24 := l
  have w : Pf Δ (plus (f y) (f x) t) 24 := r
  have e := Unpair.LeftProof.sameAdd (A.map k) (closedMap k C) (pad g (by decide)) (plusMap k p)
  exact Unpair.LeftProof.moveOutput (A.map k).basis.env (pad e (by decide)) (pad w (by decide))

theorem mul (A : Data Γ) (C : Compare Γ) (L : Unpair.Left Γ) (D : AddInd Γ)
    (I : Ind Γ) (nx : Pf Γ (number x) 512) (ny : Pf Γ (number y) 512)
    (p : Pf Γ (prodF x y z) 48) : Pf Γ (prodF y x z) (2^220) := by
  have v := common A C L D I nx ny
  have h := v.right (by change price (agree x y) ≤ K;rw [price,agreeDepth];decide)
  refine pad (take (p:=prodF y x z) (e:=26000) mulSize h (by rw [Unpair.prodDepth];decide) ?_) (by decide)
  intro m Δ f k t l r
  rw [Line.rename_prod]
  have g : Pf Δ (prodF (f x) (f y) t) 24 := l
  have w : Pf Δ (prodF (f y) (f x) t) 24 := r
  have e := Unpair.LeftProof.sameMul (A.map k) (closedMap k C) (pad g (by decide)) (prodMap k p)
  exact Unpair.LeftProof.moveProduct (A.map k).basis.env (pad e (by decide)) (pad w (by decide))

theorem add (A : Data Γ) (C : Compare Γ) (L : Unpair.Left Γ) (D : AddInd Γ)
    (I : Ind Γ) (nx : Pf Γ (number x) 512) (ny : Pf Γ (number y) 512)
    (p : Pf Γ (plus x y z) 48) : Pf Γ (plus y x z) (2^220) :=
  pad (addSmall A C L D I nx ny p) (by decide)

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Commutative
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDecoderCommutative

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDecoderCommutativeBound
section


/-! # Sum bounds and positive product bounds

The positive factor is a successor m of u. First take t = u q,
then v = t + q. The left multiplication step proves v = m q.
The right argument bound on the sum transfers to the product by
uniqueness of the last graph. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Commutative
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_plus
  Line.rename_prod Line.rename_pair Line.rename_comp
  from Hub.ClassCost
open AddSeed
open Values (Data carry closedMap bind room fit num succMap)
open AddAdvance (successorTest sameSucc congrFull)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q : HF.Formula n}
    {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    {x y z w a b i j t u v r s c : Fin n}
open private Unpair.plusDepth Unpair.prodDepth from Hub.CodeAddSeedMul
open Unpair (before plusMap plusNumber left right splitAt)

open Unpair (prodMap sumZero advanceSum)
open Unpair.LeftProof (Compare AddInd)
open Values (rel renRel relMap)

theorem transfer (E : Env Γ) (h : Pf Γ (before x t) d)
    (eq : Pf Γ (.eq t y) e) : Pf Γ (before x y) (max d e+100) := by
  let p := HF.Formula.mem x t
  let q := HF.Formula.eq x t
  have l : Pf (p :: Γ) p 0 := get List.mem_cons_self
  have r : Pf (q :: Γ) q 0 := get List.mem_cons_self
  have u := ap (extra p (E.mem (E.refl x) eq)) l
  have v := (E.push q).trans r (extra q eq)
  have a := left (q:=.eq x y) u (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  have b := right (p:=.mem x y) v (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact pad (splitAt h a b (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl)) (by omega)

theorem firstSum (A : Data Γ) (C : Compare Γ) (J : Difference.Ind Γ)
    (p : Pf Γ (plus x y z) 48) : Pf Γ (before x z) 22150 := by
  have n := Difference.guards p
  have g := Difference.induct A J n.1 n.2
  have r := g.left (fit ((Difference.pointSize ..).trans (by decide)))
  refine Difference.takeSum (p:=before x z) (e:=22102) r (of_decide_eq_true rfl) ?_
  intro m Δ f k t u h
  have eq := Unpair.LeftProof.sameAdd (A.map k) (closedMap k C) (pad u (by decide)) (plusMap k p)
  exact transfer (A.map k).basis.env h eq

theorem secondSum (A : Data Γ) (C : Compare Γ) (L : Unpair.Left Γ) (D : AddInd Γ)
    (I : Ind Γ) (J : Difference.Ind Γ) (p : Pf Γ (plus x y z) 48) :
    Pf Γ (before y z) (2^219+22150) := by
  let q := plus y x z
  have k := Force.addContext Γ q
  have n := Difference.guards p
  have g := addSmall A C L D I n.1 n.2 p
  have l := firstSum (x:=y) (y:=x) (z:=z) (A.map k) (closedMap k C) (closedMap k J)
    (get List.mem_cons_self)
  exact l.inlineProof g

private theorem atProduct (A : Data Γ) (C : Compare Γ) (L : Unpair.Left Γ) (D : AddInd Γ)
    (I : Ind Γ) (J : Difference.Ind Γ)
    (su : Pf Γ (successor u b) 48) (p : Pf Γ (prodF b x y) 48)
    (r : Pf Γ (prodF u x t) 24) (a : Pf Γ (plus t x z) 24) :
    Pf Γ (before x y) (2^219+22250) := by
  have h := secondSum A C L D I J (pad a (by decide))
  have m := L.atRow (pad su (by decide)) (pad r (by decide)) (pad a (by decide))
  let q := prodF b x z
  have k := Force.addContext Γ q
  have v := Unpair.LeftProof.sameMul (u:=z) (A.map k) (closedMap k C)
    (get List.mem_cons_self) (extra q p)
  have w := v.inlineProof m
  exact pad (transfer A.basis.env h w) (by decide)

theorem bound (A : Data Γ) (C : Compare Γ) (L : Unpair.Left Γ) (D : AddInd Γ)
    (I : Ind Γ) (J : Difference.Ind Γ) (nq : Pf Γ (number x) 512) (nu : Pf Γ (number u) 512)
    (su : Pf Γ (successor u b) 48) (p : Pf Γ (prodF b x z) 48) :
    Pf Γ (before x z) (2^220) := by
  have a := A.mulAt nu nq
  refine pad (Values.pick (p:=before x z) (e:=2^219+22298) Values.mulSize a
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f k t nt h
  have r : Pf Δ (prodF (f u) (f x) t) 24 := h
  have g := (A.map k).sum (pad nt (by decide)) (num k nq)
  refine pad (Values.pick (p:=rename f (before x z)) (e:=2^219+22250) Values.addSize g
    (of_decide_eq_true rfl) ?_) (by decide)
  intro l Θ g' j v nv s
  have c := Force.comp k j
  have w := prodMap j r
  have t : Pf Θ (plus (g' t) (g' (f x)) v) 24 := s
  exact atProduct (A.map c) (closedMap c C) (L.map c) (closedMap c D)
    (closedMap c I) (closedMap c J) (succMap c su) (prodMap c p) w t

private theorem squareAtZero (A : Data Γ) (C : Compare Γ) (nx : Pf Γ (number x) 512)
    (m : Pf Γ (prodF x x y) 48) (e : Pf Γ (empty x) 24) : Pf Γ (before x y) 18150 := by
  have h := productSeed A.basis.env nx e
  let q := prodF x x x
  have k := Force.addContext Γ q
  have t := Unpair.LeftProof.sameMul (u:=x) (A.map k) (closedMap k C)
    (get List.mem_cons_self) (extra q m)
  exact right (p:=.mem x y) (t.inlineProof h) (of_decide_eq_true rfl) (of_decide_eq_true rfl)

theorem square (A : Data Γ) (C : Compare Γ) (L : Unpair.Left Γ) (D : AddInd Γ)
    (I : Ind Γ) (J : Difference.Ind Γ) (nx : Pf Γ (number x) 512)
    (m : Pf Γ (prodF x x y) 48) : Pf Γ (before x y) (2^221) := by
  have h := decompose A C L D I nx
  let p := empty x
  let q := pred x
  have k := Force.addContext Γ p
  have l := squareAtZero (A.map k) (closedMap k C) (extra p nx) (extra p m)
    (get List.mem_cons_self)
  let a := andF (number 0) (successor 0 x.succ)
  have f := Force.comp (Force.addContext Γ q) (bind _ a)
  have t : Pf (a :: (q :: Γ).map (rename Fin.succ)) a 0 := get List.mem_cons_self
  have b := bound (A.map f) (closedMap f C) (L.map f) (closedMap f D) (closedMap f I)
    (closedMap f J) (num f nx) (u:=0) (pad (t.left (of_decide_eq_true rfl)) (by decide))
    (pad (t.right (of_decide_eq_true rfl)) (by decide)) (prodMap f m)
  have e : Pf (q :: Γ) q 0 := get List.mem_cons_self
  have r := e.exE (p:=a) (q:=before x y) b (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact pad (splitAt h l r (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl)) (by decide)

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Commutative
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDecoderCommutativeBound

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDecoderCommutativeRow
section


/-! # One additional Separation instance for the row bounds -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Commutative
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_plus
  Line.rename_prod Line.rename_pair Line.rename_comp
  from Hub.ClassCost
open AddSeed
open Values (Data carry closedMap bind room fit num succMap)
open AddAdvance (successorTest sameSucc congrFull)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q : HF.Formula n}
    {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    {x y z w a b i j t u v r s c : Fin n}
open private Unpair.plusDepth Unpair.prodDepth from Hub.CodeAddSeedMul
open Unpair (before plusMap plusNumber left right splitAt)

open Unpair (prodMap sumZero advanceSum)
open Unpair.LeftProof (Compare AddInd)
open Values (rel renRel relMap)

open Row.Input
open Search.Reflection Search.Reflection.Operation
open private Force.trRename from Hub.CodeSiteTagRank
variable {Ξ : List (HF.Formula 5)} {Ω : List (HF.Formula 1)}

structure Facts (Γ : List (HF.Formula n)) : Prop where
  data : Data Γ
  compare : Compare Γ
  left : Unpair.Left Γ
  addInd : AddInd Γ
  ind : Ind Γ
  difference : Difference.Ind Γ

theorem Facts.map (F : Facts Γ) (k : Force.extend f Γ Δ) : Facts Δ :=
  ⟨F.data.map k,closedMap k F.compare,F.left.map k,closedMap k F.addInd,closedMap k F.ind,
    closedMap k F.difference⟩

def rowTheory (n : Nat) := Order.closed n separation :: Difference.rowTheory n

theorem rowDepth (n : Nat) : ∀ p ∈ rowTheory n, depth p ≤ 2^246 := by
  intro p h
  rcases List.mem_cons.mp h with rfl | u
  · rw [Order.closed,depth_rename]
    decide +kernel
  exact Difference.rowDepth n p u

theorem rowFacts (i : ∀ p ∈ rowTheory 5, p ∈ Ξ) : Facts (augmented Ξ) := by
  have j : ∀ p ∈ Difference.rowTheory 5, p ∈ Ξ := fun p h => i p (.tail _ h)
  have a := Difference.rowFacts j
  have u : ∀ p ∈ exchangeTheory 5, p ∈ Ξ := fun p h => j p (.tail _ h)
  have r : Unpair.LeftProof.Ind (augmented Ξ) :=
    .tail _ (u _ (.tail _ (.tail _ List.mem_cons_self)))
  exact ⟨a.data,a.compare,Unpair.LeftProof.derive a.data (exchange u) r a.compare,
    .tail _ (u _ (.tail _ List.mem_cons_self)),.tail _ (i _ List.mem_cons_self),a.ind⟩

theorem fromRow (i : ∀ p ∈ rowTheory 5, p ∈ Ξ) (r : Remaining Ξ) : Row.Shared Ξ :=
  Difference.fromRow (fun p h => i p (.tail _ h)) r

theorem forcedRow (h : Forward.Fixed (site Ω) Force.progressSite)
    (s : ExchangeSeparated Ω)
    (d : Force.Pf (contextAt Ω) (Force.tr Force.progressSite 0 Fin.elim0 Difference.separation) (2^253))
    (c : Force.Pf (contextAt Ω) (Force.tr Force.progressSite 0 Fin.elim0 separation) (2^253)) :
    ∀ u ∈ rowTheory 5, Force.Pf (contextAt Ω)
      (Force.tr Force.progressSite 0 Force.progressSlots u) (2^253) := by
  intro u i
  rcases List.mem_cons.mp i with rfl | i
  · rw [Order.closed,Force.trRename,show Force.progressSlots ∘ Fin.elim0 = Fin.elim0 from
      funext fun j => j.elim0]
    exact c
  exact Difference.forcedRow h s d u i

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Commutative
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDecoderCommutativeRow

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowFlagBound
section



/-! # Reusing the quotient of a marked address

The reach test stores a product m*q=a with m a successor.
The bounded search writes the factors in the opposite order
and restricts q to a segment ending above the successor of a.
Use the old quotient for both tests. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open AddSeed
open SetArithmetic (rename)
open private Input.liftClosed from Hub.CodeRowInputBook

def arithmeticLaws := Commutative.separation :: Difference.separation :: exchangeLaws

/-- The eight-slot argument needs the seed from the book as well as
all the closed laws. Their renamings do not depend on a numerical slot. -/
theorem data : Commutative.Facts (premises arithmeticLaws) := by
  have v := Commutative.rowFacts (Ξ:=Commutative.rowTheory 5) (fun _ i => i)
  apply v.map (f:=fun _ => 0)
  intro u i
  change u ∈ (NumberSetup.seed :: arithmeticLaws).map (Order.closed 5) at i
  obtain ⟨q,k,rfl⟩ := List.mem_map.mp i
  rw [Input.liftClosed]
  apply List.mem_append_right
  change _ ∈ (NumberSetup.seed :: arithmeticLaws).map (Order.closed 8)
  exact List.mem_map_of_mem k

variable {n : Nat} {Γ : List (HF.Formula n)} {m q a u b L : Fin n}

theorem quotient (F : Commutative.Facts Γ) (nu : Pf Γ (number u) 512)
    (nm : Pf Γ (number m) 512) (nq : Pf Γ (number q) 512)
    (nb : Pf Γ (number b) 512) (nl : Pf Γ (number L) 512)
    (sm : Pf Γ (successor u m) 48) (sa : Pf Γ (successor a b) 48)
    (bl : Pf Γ (.mem b L) 48) (p : Pf Γ (prodF m q a) 48) :
    Pf Γ (prodF q m a) (2^220) ∧ Pf Γ (.mem q L) (2^221) := by
  have k := Commutative.bound F.data F.compare F.left F.addInd F.ind F.difference nq nu sm p
  have e := ap (AddAdvance.successorTest (pad sa (by decide)) q).2 k
  have i := Force.addContext Γ (HF.Formula.mem q b)
  have d := Difference.trans (x:=q) (F.data.map i) (Values.closedMap i F.difference)
    (extra _ nb) (extra _ nl) (get List.mem_cons_self) (extra _ bl)
  exact ⟨Commutative.mul F.data F.compare F.left F.addInd F.ind nm nq p,
    pad (d.inlineProof e) (by decide)⟩

end Q5Bounds.Frontend.SetProof.Row.Rejection
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowFlagBound

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowReportLt
section



/-! # The exact arithmetic comparison in the rejection test

The compiler translates x < y into a numerical difference i and an
equality with x + S(i). Open and close the graph witnesses explicitly.
-/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open MatrixEval (P Arg shift)
open MatrixEval.RejectPath
open MatrixEval.Limited (assign top)
open Item1IntrinsicQuantified (N)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number Line.rename_num
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {x y i j u v a b c k l z p q r s t w o L Z X D M h : Fin n}

open DecoderArithmetic
open AddSeed (Pf get ap extra pad K)
open Values (carry room fit)
open Source.Forcing.Arithmetic.Test (numeralF)
open private Line.rename_plus from Hub.ClassCost
open private Unpair.plusDepth from Hub.CodeAddSeedMul

def suc (x y : Fin n) := ex (andF (.eq 0 x.succ) (successor 0 y.succ))

def addS (x i z : Fin n) :=
  ex (ex (andF (.eq 1 x.succ.succ) (andF (suc i.succ.succ 0) (plus 1 0 z.succ.succ))))

def cmp (x : Fin n) (R : HF.Formula (n+2)) :=
  ex (andF (number 0) (ex (andF (addS x.succ.succ 1 0) R)))

def ltAt (x y : Fin n) := cmp x (.eq 0 y.succ.succ)

theorem sucMap (f : Fin n → Fin m) (x y : Fin n) :
    rename f (suc x y) = suc (f x) (f y) := rfl

theorem addSMap (f : Fin n → Fin m) (x i z : Fin n) :
    rename f (addS x i z) = addS (f x) (f i) (f z) := by
  rw [addS,Line.rename_ex,Line.rename_ex,Line.rename_and,Line.rename_and,sucMap,Line.rename_plus]
  rfl

theorem ltAtMap (f : Fin n → Fin m) (x y : Fin n) :
    rename f (ltAt x y) = ltAt (f x) (f y) := by
  rw [ltAt,cmp,Line.rename_ex,Line.rename_and,Line.rename_number,Line.rename_ex,
    Line.rename_and,addSMap]
  rfl

theorem ltSize (x y : Fin n) : depth (ltAt x y) ≤ 200 := by
  simp only [ltAt,cmp,addS,depth_ex,depth_and,Unpair.plusDepth]
  exact of_decide_eq_true rfl

theorem sucMake (E : AddSeed.Env Γ) (s : Pf Γ (successor x y) 24) :
    Pf Γ (suc x y) 60 := by
  apply Deriv.exI x _ (of_decide_eq_true rfl)
  exact (E.refl x).andI s (of_decide_eq_true rfl)

theorem addMake (E : AddSeed.Env Γ) (s : Pf Γ (successor i t) 24)
    (a : Pf Γ (plus x t y) 24) : Pf Γ (addS x i y) 132 := by
  have b : Build Γ (addS x i y) AddSeed.K 132 := by
    apply Build.two (d:=108) x t
    rw [Line.rename_and,Line.rename_and,sucMap,Line.rename_plus]
    exact (done (E.refl x)).and ((done (sucMake E s)).and (done a))
  apply b
  apply fit
  simp only [addS,depth_ex,depth_and,Unpair.plusDepth]
  exact of_decide_eq_true rfl

theorem ltFrom (A : Commutative.Facts Γ) (nx : Pf Γ (number x) 512)
    (ny : Pf Γ (number y) 512) (h : Pf Γ (.mem x y) 48) :
    Pf Γ (ltAt x y) (2^220) := by
  have g := Difference.forward A.data A.difference nx ny h
  refine pad (Difference.takeGap (p:=ltAt x y) (e:=204) g (ltSize ..) ?_) (by decide)
  intro m Δ f j i t ni s a
  rw [ltAtMap]
  have E := (A.map j).data.basis.env
  have b : Build Δ (ltAt (f x) (f y)) AddSeed.K 204 := by
    apply Build.one (d:=192) i
    rw [Line.rename_and,Line.rename_number,Line.rename_ex,Line.rename_and,addSMap]
    refine Build.and (e:=168) (done ni) ?_
    apply Build.one (d:=156) (f y)
    rw [Line.rename_and,addSMap]
    exact (done (addMake E s a)).and (done (E.refl (f y)))
  exact b (fit ((ltSize ..).trans (by decide)))

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowReportLt

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingHierarchyOwner
section


/-! # An outer owner for all literal subsets

Keep the reusable restriction field from the original declaration. Its
class argument can be supplied after the power set owner has been issued.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Hierarchy.Power
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx up lower)
open Graph (C litRank)
open ForcedFinish.Link (quantified both)
open Local.RankStep (S B D T)
open private fwd iffIntro raiseRef from Hub.CodeCoordBase
variable {F : Ctx} {Γ : Assumptions F} {d k : Nat}
  {x y z a b u t : Idx F}

abbrev included (t a : Idx F) : Form F :=
  ((lit .here (up t)).imp (lit .here (up a))).forallFreeTop Kind.raw

abbrev point (a b t : Idx F) :=
  (lit t b).iff ((lower t b).conj (included t a))

abbrev service (b : Idx F) :=
  ScopedFinite.restriction (nm b) (ScopedFinite.subsetDescriptor F)

abbrev packet (a b : Idx F) : Form F :=
  (lower a b).conj (((point (up a) (up b) .here).forallFreeTop Kind.raw).conj (service b))

abbrev owner : Form B := packet (up .here) .here
abbrev test : Form (.raw :: S) := included .here (up .here)
abbrev law : Form D := classLaw test
abbrev classified := law :: liftHyps .cls Local.RankStep.base
abbrev arg : Idx T := .there (.there .here)
abbrev pub : Form T :=
  (lower arg .here).conj ((Local.RankStep.ownerLaw.forallFreeTop Kind.raw).conj
    ((service .here).conj (RawCollect.one (.there .here) .here |>.conj .truth)))
abbrev opened := pub :: liftHyps .raw classified

private theorem obtainPacket :
    Deduction classified (pub.existsFreeTop Kind.raw) 5961 136 := by
  have ht : GraphKit.Outer.test ∈ GraphKit.standard requests := List.mem_append_right _ (.head _)
  have h := ((Source.Forcing.Realize.Critical.test ht).lift .raw).lift .cls
  have t := (((h.allEBound Local.RankStep.a).allEBound Local.RankStep.X).allEBound
    Local.RankStep.X).weaken law
  apply t.enlarge <;> decide +kernel

private theorem compareAt :
    Deduction (liftHyps .raw opened) (point (up arg) (up .here) .here) 100 20 := by
  have d : Deduction classified law 0 0 := .hyp .here
  have s : Deduction opened ((Local.RankStep.elemX.iff (included .here (up arg))).forallFreeTop
      Kind.raw) 0 2 := (d.lift .raw).weaken pub
  have a : Deduction opened pub 0 0 := .hyp .here
  have x := Local.Owner.opened s
  have y := Local.Owner.opened a.right.left
  let m := lit (.here : Idx (.raw :: T)) (up .here)
  let o := (lower (.here : Idx (.raw :: T)) (up .here)).conj (included .here (up arg))
  have r : Deduction (m :: liftHyps .raw opened) m 0 0 := .hyp .here
  have q : Deduction (o :: liftHyps .raw opened) o 0 0 := .hyp .here
  have f := ((fwd y).weaken m).mp r
  have fw := (f.left.andI (((fwd x).weaken m).mp f.right)).intro
  have bw := ((y.backward.weaken o).mp
    (q.left.andI ((x.backward.weaken o).mp q.right))).intro
  apply (iffIntro fw bw).enlarge <;> decide +kernel

private theorem converted : Deduction opened (packet arg .here) 5961 133 := by
  have p : Deduction opened pub 0 0 := .hyp .here
  apply (p.left.andI (compareAt.allI.andI p.right.right.left)).enlarge <;> decide +kernel

theorem obtainOwner :
    Deduction Local.RankStep.base (owner.existsFreeTop Kind.raw) 5961 144 := by
  apply Local.Owner.byClass (D:=test)
  · exact Local.Owner.replaceBody obtainPacket converted (by decide +kernel) (by decide +kernel)
  all_goals decide +kernel

abbrev source := Quot.Input.add context
abbrev scope := owner :: liftHyps .raw source
abbrev ZF : Ctx := .raw :: B
abbrev Z : Idx ZF := .here
abbrev A : Idx ZF := .there (.there .here)
abbrev H : Idx ZF := .there .here
abbrev candidate := Quot.Input.add scope
abbrev subset (z a : Idx F) : Form F :=
  ((guard top).imp ((mem .here (up z)).imp (mem .here (up a)))).forallFreeTop Kind.raw
abbrev negative := subset Z A :: candidate

theorem pointAt (h : Ref Γ (packet a b)) (v : Idx F) : Deduction Γ (point a b v) 100 3 := by
  have i : Deduction Γ ((point (up a) (up b) .here).forallFreeTop Kind.raw) 80 2 := by
    apply (Deduction.hyp h).right.left.enlarge _ le_rfl
    have c : formulaRank (service b) ≤ 12 := ScopedFinite.restrictionRank _ _
    have r : formulaRank ((point (up a) (up b) .here).forallFreeTop Kind.raw) ≤ 20 :=
      of_decide_eq_true rfl
    have l : formulaRank (lower a b) = 0 := rfl
    simp only [formulaRank,l]
    omega
  have j := i.allE (nm v)
  rw [Compose.atRaw,point,Compose.rIff,Compose.rConj,included,rename_forall,Compose.rImp] at j
  exact j.enlarge (of_decide_eq_true rfl) le_rfl

theorem contained (h : Ref Γ (packet a b)) (v : Deduction Γ (lit t b) 100 1) :
    Deduction Γ (included t a) 100 6 := by
  apply ((fwd (pointAt h t)).mp v).right.enlarge <;> exact of_decide_eq_true rfl

end Q5Bounds.Frontend.SetProof.Hierarchy.Power
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingHierarchyOwner
