import Hub.ClassCost
import Batteries.Tactic.OpenPrivate
import Hub.CodeRowLogicMultipleConflict
import Hub.CodeRowLogicReflCode
import Hub.CodeRowReportRequest
import Hub.CodeRowLogicReflMatrix
import Hub.CodeRowGateRejectKey
import Hub.CodeDecoderMonotoneRows

-- BEGIN Q5Bounds.Q5.Lower.Frontend.TermVector
section



noncomputable section
namespace Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.Terms.Vector
open LaverWA0 VonNeumannArithmetic
open private Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.binaryAt
  from Hub.ClassCost
open Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test (binaryAt)
variable {n : Nat}

def whyF (g s i t : Fin n) : HF.Formula n :=
  ex (ex (andF (number 1) (andF (number 0)
    (andF (binaryAt 1 s.succ.succ 1 0)
      (orF (andF (empty i.succ.succ) (.eq 1 t.succ.succ))
        (ex (andF (number 0) (andF (successor 0 i.succ.succ.succ)
          (entry g.succ.succ.succ 1 0)))))))))

def getF (s i t : Fin n) : HF.Formula n :=
  ex (andF (entry 0 s.succ i.succ)
    (.all (.imp (number 0) (.all (.imp (number 0) (.imp (entry 2 1 0)
      (whyF 2 1 0 t.succ.succ.succ)))))))

end Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.Terms.Vector
end
end
-- END Q5Bounds.Q5.Lower.Frontend.TermVector

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstAlign
section



/-! # Free substitutions over arbitrary internal vectors

A vector is valid when it can supply a new assignment at each live stack.
Each slot obligation holds on every future stack agreeing on the free
variables. This extra quantifier keeps the same row valid under binders.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Subst
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Source.Forcing.Arithmetic.Test.Terms.Vector (getF whyF)
open SetArithmetic (rename)
open Strong (Pf get carry pad fit room ap)
open GraphKit (depth depth_and depth_ex)
open Rejection.Probe.Logic.Special.Alignment (same sameMap sameSize free freeMap freeSize
  bound boundMap boundSize payload payloadMap)
open private Line.rename_num Line.rename_pair Line.rename_number Line.rename_and Line.rename_ex
  Line.rename_or from Hub.ClassCost
open private Source.Forcing.Arithmetic.Test.binaryAt
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {U T D N v i a w t s x y z g : Fin n} {formula : Bool}

def stable (U T a : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 U.succ) (.all (.imp (.mem 0 U.succ.succ)
    (.imp (free T.succ.succ 1 0) (same T.succ.succ 1 0 a.succ.succ a.succ.succ)))))

def supply (U T s t i w : Fin n) : HF.Formula n :=
  .all (.imp (number 0) (.imp (tagged 1 0 i.succ) (.all (.imp (.mem 0 U.succ.succ)
    (.imp (free T.succ.succ t.succ.succ 0)
      (same T.succ.succ s.succ.succ 0 1 w.succ.succ))))))

def settled (U T N v s t : Fin n) : HF.Formula n :=
  .all (.imp (number 0) (.imp (.mem 0 N.succ) (.all (.imp (number 0) (.imp (getF v.succ.succ 1 0)
    (supply U.succ.succ T.succ.succ s.succ.succ t.succ.succ 1 0))))))

def assign (U T N v t : Fin n) :=
  ex (andF (settled U.succ T.succ N.succ v.succ 0 t.succ) (.mem 0 U.succ))

def valid (U T N v : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 U.succ) (assign U.succ T.succ N.succ v.succ 0))

def aligned (U T N v z s t : Fin n) :=
  andF (settled U T N v s t) (andF (.mem s U) (andF (.mem t U) (bound T s t z)))

def compare (formula : Bool) (U T D N v z x y : Fin n) :=
  HF.Formula.all (.all (.imp
    (aligned U.succ.succ T.succ.succ N.succ.succ v.succ.succ z.succ.succ 1 0)
    (payload formula U.succ.succ T.succ.succ D.succ.succ 1 0 x.succ.succ y.succ.succ)))

theorem whyMap (f : Fin n → Fin m) :
    rename f (whyF g v i w) = whyF (f g) (f v) (f i) (f w) := by
  simp only [whyF,Source.Forcing.Arithmetic.Test.binaryAt,tagged,Line.rename_num,
    Line.rename_pair,Line.rename_number,Line.rename_ex,Line.rename_and,Line.rename_or,
    rename,Order.renameEntry]
  rfl

theorem getMap (f : Fin n → Fin m) :
    rename f (getF v i w) = getF (f v) (f i) (f w) := by
  simp only [getF,Line.rename_ex,Line.rename_and,Order.renameEntry,rename,
    Line.rename_number,whyMap]
  rfl

theorem stableMap (f : Fin n → Fin m) :
    rename f (stable U T a) = stable (f U) (f T) (f a) := by
  simp only [stable,rename,freeMap,sameMap]
  rfl

theorem supplyMap (f : Fin n → Fin m) :
    rename f (supply U T s t i w) = supply (f U) (f T) (f s) (f t) (f i) (f w) := by
  simp only [supply,rename,Line.rename_number,tagged,Line.rename_ex,Line.rename_and,Line.rename_num,
    Line.rename_pair,freeMap,sameMap]
  rfl

theorem settledMap (f : Fin n → Fin m) :
    rename f (settled U T N v s t) = settled (f U) (f T) (f N) (f v) (f s) (f t) := by
  simp only [settled,rename,Line.rename_number,getMap,supplyMap]
  rfl

theorem assignMap (f : Fin n → Fin m) :
    rename f (assign U T N v t) = assign (f U) (f T) (f N) (f v) (f t) := by
  rw [assign,Line.rename_ex,Line.rename_and,settledMap,rename]
  rfl

theorem validMap (f : Fin n → Fin m) :
    rename f (valid U T N v) = valid (f U) (f T) (f N) (f v) := by
  rw [valid,rename,rename,rename,assignMap]
  rfl

theorem alignedMap (f : Fin n → Fin m) :
    rename f (aligned U T N v z s t) = aligned (f U) (f T) (f N) (f v) (f z) (f s) (f t) := by
  simp only [aligned,Line.rename_and,settledMap,rename,boundMap]

theorem compareMap (f : Fin n → Fin m) :
    rename f (compare formula U T D N v z x y) =
      compare formula (f U) (f T) (f D) (f N) (f v) (f z) (f x) (f y) := by
  simp only [compare,rename,alignedMap,payloadMap]
  rfl

theorem taggedSize {j : Nat} (h : j ≤ 1) (a i : Fin n) : depth (tagged j a i) ≤ 147 := by
  rw [tagged,depth_ex,depth_and,MP.Tag.size]
  have := Rejection.Probe.literalSizeAll (0 : Fin (n+1)) j
  omega

theorem whySize (g v i w : Fin n) : depth (whyF g v i w) ≤ 167 := by
  have tag := taggedSize (j:=1) (by decide) v.succ.succ.succ 0
  have zi (k : Fin (n+2)) : depth (empty k) = 2 := rfl
  have su (a b : Fin (n+3)) : depth (successor a b) = 7 := rfl
  simp only [whyF,Source.Forcing.Arithmetic.Test.binaryAt,depth_ex,depth_and,
    DecoderLookup.orDepth,DecoderLookup.numberDepth,DecoderLookup.entryDepth,
    MP.Tag.size,depth,zi,su]
  omega

theorem getSize (v i w : Fin n) : depth (getF v i w) ≤ 178 := by
  have := whySize (2 : Fin (n+3)) 1 0 w.succ.succ.succ
  simp only [getF,depth_ex,depth_and,depth,DecoderLookup.entryDepth,DecoderLookup.numberDepth]
  omega

theorem stableSize (U T a : Fin n) : depth (stable U T a) ≤ 165 := by
  have := freeSize T.succ.succ 1 0
  simp only [stable,depth,sameSize]
  omega

theorem supplySize (U T s t i w : Fin n) : depth (supply U T s t i w) ≤ 166 := by
  have := freeSize T.succ.succ t.succ.succ 0
  have := taggedSize (j:=1) (by decide) 0 i.succ
  simp only [supply,depth,sameSize,DecoderLookup.numberDepth]
  omega

theorem settledSize (U T N v s t : Fin n) : depth (settled U T N v s t) ≤ 184 := by
  have := getSize v.succ.succ 1 0
  have := supplySize U.succ.succ T.succ.succ s.succ.succ t.succ.succ 1 0
  simp only [settled,depth,DecoderLookup.numberDepth]
  omega

theorem assignSize (U T N v t : Fin n) : depth (assign U T N v t) ≤ 189 := by
  have := settledSize U.succ T.succ N.succ v.succ 0 t.succ
  rw [assign,depth_ex,depth_and,depth]
  omega

theorem validSize (U T N v : Fin n) : depth (valid U T N v) ≤ 191 := by
  have := assignSize U.succ T.succ N.succ v.succ 0
  rw [valid,depth,depth,depth]
  omega

theorem alignedSize (U T N v z s t : Fin n) : depth (aligned U T N v z s t) ≤ 186 := by
  have := settledSize U T N v s t
  have := boundSize T s t z
  simp only [aligned,depth_and,depth]
  omega

theorem compareSize (formula : Bool) (U T D N v z x y : Fin n) :
    depth (compare formula U T D N v z x y) ≤ 196 := by
  have := alignedSize U.succ.succ T.succ.succ N.succ.succ v.succ.succ z.succ.succ 1 0
  unfold compare
  rw [depth,depth,depth]
  cases formula <;> simp only [payload,Bool.false_eq_true,↓reduceIte,Propositional.law,depth_and,
    depth,MP.satDepth,sameSize] <;> omega

end Q5Bounds.Frontend.SetProof.Row.Unary.Subst
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstAlign

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstCode
section



/-! # All five free-substitution families in one separation instance

The fourth parameter is the Cantor pair of the premise arity and the
substitution vector. The term and formula fields use the entire pair.
The three other families describe vector lookup, stability of the
term under free-variable agreement, and validity of the vector.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Subst.Finite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Source.Forcing
open Source.Forcing.Arithmetic.Test (pairF tagged)
open Source.Forcing.Arithmetic.Test.Terms.Vector (getF)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex)
open Row.Rejection.Probe.Logic.Special.Alignment (index indexMap indexSizeUpTo)
open private Line.rename_and Line.rename_pair from Hub.ClassCost
variable {n m j : Nat} {i U T D N v z x y p : Fin n}

def field (j : Nat) (U T D N v z x y : Fin n) :=
  match j with
  | 0 => Subst.compare false U T D N v z x y
  | 1 => Subst.compare true U T D N v z x y
  | 2 => getF z x y
  | 3 => stable U T x
  | _ => valid U T z x

def atIndex (j : Nat) (i U T D N v : Fin n) : HF.Formula n :=
  .all (.all (.all (.imp (index j i.succ.succ.succ 2 1 0)
    (field j U.succ.succ.succ T.succ.succ.succ D.succ.succ.succ N.succ.succ.succ
      v.succ.succ.succ 2 1 0))))

def fields (i U T D N v : Fin n) :=
  andF (atIndex 1 i U T D N v)
    (andF (atIndex 0 i U T D N v)
      (andF (atIndex 4 i U T D N v)
        (andF (atIndex 2 i U T D N v) (atIndex 3 i U T D N v))))

def member (i U T D p : Fin n) : HF.Formula n :=
  .all (.all (.imp (pairF 1 0 p.succ.succ)
    (fields i.succ.succ U.succ.succ T.succ.succ D.succ.succ 1 0)))

def code : HF.Formula 5 := member 0 1 2 3 4

theorem fieldMap (f : Fin n → Fin m) :
    rename f (field j U T D N v z x y) =
      field j (f U) (f T) (f D) (f N) (f v) (f z) (f x) (f y) := by
  match j with
  | 0 => exact compareMap (formula:=false) f
  | 1 => exact compareMap (formula:=true) f
  | 2 => exact getMap f
  | 3 => exact stableMap f
  | _+4 => exact validMap f

theorem atIndexMap (f : Fin n → Fin m) :
    rename f (atIndex j i U T D N v) =
      atIndex j (f i) (f U) (f T) (f D) (f N) (f v) := by
  simp only [atIndex,rename,indexMap,fieldMap]
  rfl

theorem fieldsMap (f : Fin n → Fin m) :
    rename f (fields i U T D N v) = fields (f i) (f U) (f T) (f D) (f N) (f v) := by
  simp only [fields,Line.rename_and,atIndexMap]

theorem memberMap (f : Fin n → Fin m) :
    rename f (member i U T D p) = member (f i) (f U) (f T) (f D) (f p) := by
  simp only [member,rename,Line.rename_pair,fieldsMap]
  rfl

theorem testCode (i U T D p : Fin n) :
    Strong.test code (Decoder.four U T D p) i = member i U T D p := by
  rw [Strong.test,code,memberMap]
  rfl

def height : Nat → Nat
  | 0 | 1 => 196
  | 2 => 178
  | 3 => 165
  | _ => 191

theorem fieldSize (j : Nat) (U T D N v z x y : Fin n) :
    depth (field j U T D N v z x y) ≤ height j := by
  match j with
  | 0 => exact compareSize false U T D N v z x y
  | 1 => exact compareSize true U T D N v z x y
  | 2 => exact getSize z x y
  | 3 => exact stableSize U T x
  | _+4 => exact validSize U T z x

theorem atIndexSize (hj : j ≤ 4) (i U T D N v : Fin n) :
    depth (atIndex j i U T D N v) ≤ max 180 (height j) + 4 := by
  have := indexSizeUpTo hj i.succ.succ.succ 2 1 0
  have := fieldSize j U.succ.succ.succ T.succ.succ.succ D.succ.succ.succ
    N.succ.succ.succ v.succ.succ.succ 2 1 0
  simp only [atIndex,depth]
  omega

theorem fieldsSize (i U T D N v : Fin n) : depth (fields i U T D N v) ≤ 205 := by
  have t (j : Nat) (h : j ≤ 4) := atIndexSize h i U T D N v
  have a := t 0 (by decide)
  have b := t 1 (by decide)
  have c := t 2 (by decide)
  have d := t 3 (by decide)
  have e := t 4 (by decide)
  simp only [fields,depth_and,height] at a b c d e ⊢
  omega

theorem memberSize (i U T D p : Fin n) : depth (member i U T D p) ≤ 208 := by
  have := fieldsSize i.succ.succ U.succ.succ T.succ.succ D.succ.succ 1 0
  simp only [member,depth,MP.Tag.size]
  omega

theorem codeSize : depth code ≤ 210 := (memberSize ..).trans (by decide)

end Q5Bounds.Frontend.SetProof.Row.Unary.Subst.Finite
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstCode

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicStable
section





/-! # The two positions needing invariance under stack extension

The antecedent in tag 22 and the consequent of the consequent in
tag 24 both lie outside all quantifiers. Keep their actual paths in
the parsed formula. Syntactic sharing alone gives no permission to
move the evaluation of a subformula to another assignment.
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

def Position (Γ : List (HF.Formula n)) (k : Nat) (a x : Fin n) : Prop :=
  if k = 2 then ∃ b, Imp Γ a x b else ∃ b c d, Imp Γ a b c ∧ Imp Γ c d x

def step (k : Nat) (prior next : HF.Formula n) :=
  if k = 2 then prior.imp next else next.imp prior

def Stable (ps : List (HF.Formula 5)) (k : Nat) : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 17 → Fin n},
    Force.extend f seeded Γ → Paid Γ ps →
    Tester MatrixEval.RejectPath.Inst.bad Γ f → Pf Γ (numeralF (f 5) (20+k)) 0 →
    ∀ x, Position Γ k (f 10) x →
    ∀ h τ, Pf Γ (.mem h (f (site 2))) 0 → Pf Γ (ordered h (f 9) τ) 0 →
    Pf Γ (.mem τ (f (site 2))) 0 →
    Pf Γ (step k (sat (f (site 2)) (f (site 3)) x (f 9))
      (sat (f (site 2)) (f (site 3)) x τ)) (2^234)

private theorem shiftImp (i : Force.extend g Γ Δ) (h : Imp Γ a x y) :
    Imp Δ (g a) (g x) (g y) := by
  obtain ⟨t,r,nx,ny,tag,outer,inner⟩ := h
  exact ⟨g t,g r,MP.numMap i nx,MP.numMap i ny,MP.Tag.mapLit i tag,
    MP.Tag.mapPair i outer,MP.Tag.mapPair i inner⟩

theorem Position.map (h : Position Γ k a x) (i : Force.extend g Γ Δ) :
    Position Δ k (g a) (g x) := by
  unfold Position at *
  split <;> rename_i eq
  · rw [if_pos eq] at h
    obtain ⟨b,q⟩ := h
    exact ⟨g b,shiftImp i q⟩
  · rw [if_neg eq] at h
    obtain ⟨b,c,d,p,q⟩ := h
    exact ⟨g b,g c,g d,shiftImp i p,shiftImp i q⟩

def each (k : Nat) (U D σ x : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 U.succ)
    (.all (.imp (ordered 1 σ.succ.succ 0)
      (step k (sat U.succ.succ D.succ.succ x.succ.succ σ.succ.succ)
        (sat U.succ.succ D.succ.succ x.succ.succ 0)))))

theorem Stable.every (s : Stable ps k) (e : Force.extend f seeded Γ)
    (paid : Paid Γ ps) (test : Tester MatrixEval.RejectPath.Inst.bad Γ f)
    (tag : Pf Γ (numeralF (f 5) (20+k)) 0)
    (h : Position Γ k (f 10) x) :
    Pf Γ (each k (f (site 2)) (f (site 3)) (f 9) x) (2^234+8500) := by
  let U := f (site 2)
  let p := HF.Formula.mem 0 U.succ
  let q := ordered 1 (f 9).succ.succ 0
  let r := HF.Formula.mem 0 U.succ.succ
  let Δ := p :: Γ.map (rename Fin.succ)
  let Θ := q :: Δ.map (rename Fin.succ)
  have i := Force.comp (Strong.bind Γ p) (Strong.bind Δ q)
  have head : Pf Δ p 0 := get List.mem_cons_self
  have added : Pf Θ r 8448 := liveStack (h:=1) (x:=(f 9).succ.succ) (τ:=0)
    (decoderGround.map (Force.comp e i)) (carry (Force.comp e i) liveAssignment)
    (Strong.raise q head) (get List.mem_cons_self)
  have j := Force.comp i (Force.addContext Θ r)
  have tag' := MP.Tag.mapLit j tag
  have out := s (Force.comp e j) (paid.map j) (test.map j) tag' _ (h.map j) 1 0
    (extra r (Strong.raise q head)) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have result := out.inlineProof added
  apply result.impI.allI.impI.allI.enlarge
  · by_cases b : k = 2 <;>
      simp only [price,p,q,Strong.K,Function.comp_apply,id_eq,step,b,↓reduceIte,depth,satDepth,
        DecoderLookup.orderedDepth] <;> omega
  · decide

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Vac
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicStable

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicVacDelete
section



/-! # Projecting failure at a vacuous implication's child to the root

Remove the zero-depth comparison of each strict ancestor with itself.
There are at most two such ancestors. A non-binary rule cannot produce
either deleted comparison. An implication rule generating one of them
would need the next comparison on the path as a premise.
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

open Special.Alignment (row rowMap rowSize changeRow)
open MP.Tag (cancel mapPair mapLit conflict)
open MP.Tag.Shell (injective)
open Strong (ap)
variable {T e p i j l r a' b' i' j' t' r' w h v : Fin n}

def clash (z a b e p : Fin n) : HF.Formula n :=
  .imp (.eq z e) (.imp (.eq a p) (.imp (.eq b p) .bot))

def deleted (z a b e p c : Fin n) : HF.Formula n :=
  andF (clash z a b e p) (clash z a b e c)

theorem deletedMap (g : Fin n → Fin m) :
    rename g (deleted z a b e p c) = deleted (g z) (g a) (g b) (g e) (g p) (g c) := rfl

theorem deletedSize (z a b e p c : Fin n) : depth (deleted z a b e p c) ≤ 12 :=
  of_decide_eq_true rfl

theorem deleted.missing (E : Order.EqEnv Γ) (h : Pf Γ (deleted e p p e p c) d) :
    Pf Γ .bot (d+100) := by
  have a := Order.AtRank.refl (k:=Strong.K) (by decide) E e
  have b := Order.AtRank.refl (k:=Strong.K) (by decide) E p
  exact pad (ap (ap (ap (h.left (of_decide_eq_true rfl)) a) b) b) (by omega)



def Absent (Γ : List (HF.Formula n)) (U T D e c x : Fin n) :=
  x = c ∨ Pf Γ ((row false true U T D e e x x).imp .bot) 0

def Block (Γ : List (HF.Formula n)) (U T D e c p : Fin n) :=
  ∃ x y, Imp Γ p x y ∧ (Absent Γ U T D e c x ∨ Absent Γ U T D e c y)

structure Deleted (Γ : List (HF.Formula n)) (e p c U T D : Fin n) : Prop where
  root : Block Γ U T D e c p
  other : Block Γ U T D e c c

theorem Position.deletions (h : Position Γ k p x)
    (no : Pf Γ ((row false true U T D e e x x).imp .bot) 0) :
    ∃ c, Deleted Γ e p c U T D := by
  unfold Position at h
  split at h
  · obtain ⟨y,q⟩ := h
    have j : Block Γ U T D e p p := ⟨x,y,q,.inl (.inr no)⟩
    exact ⟨p,j,j⟩
  · obtain ⟨b,c,w,l,r⟩ := h
    exact ⟨c,⟨b,c,l,.inr (.inl rfl)⟩,⟨w,x,r,.inr (.inr no)⟩⟩

theorem Absent.map (h : Absent Γ U T D e c x) (ext : Force.extend g Γ Δ) :
    Absent Δ (g U) (g T) (g D) (g e) (g c) (g x) := by
  rcases h with rfl|no
  · exact .inl rfl
  · right
    have a := carry ext no
    rw [rename,rowMap,rename] at a
    exact a

theorem Block.map (h : Block Γ U T D e c p) (ext : Force.extend g Γ Δ) :
    Block Δ (g U) (g T) (g D) (g e) (g c) (g p) := by
  obtain ⟨x,y,i,t⟩ := h
  exact ⟨g x,g y,shiftImp ext i,t.imp (·.map ext) (·.map ext)⟩

theorem Deleted.map (h : Deleted Γ e p c U T D) (ext : Force.extend g Γ Δ) :
    Deleted Δ (g e) (g p) (g c) (g U) (g T) (g D) :=
  ⟨h.root.map ext, h.other.map ext⟩

theorem Absent.reject (h : Absent Γ U T D e c x) (C : MP.Context Γ U)
    (ze : Pf Γ (.eq z e) 0) (ax : Pf Γ (.eq a x) (2^225))
    (bx : Pf Γ (.eq b x) (2^225)) (rd : Pf Γ (row false true U T D e z a b) d)
    (ok : Pf Γ (deleted z a b e p c) d) :
    Pf Γ .bot (max d (2^225)+4000) := by
  rcases h with rfl|no
  · exact pad (ap (ap (ap (ok.right (of_decide_eq_true rfl)) ze) ax) bx) (by omega)
  · exact pad (ap no (changeRow C rd (pad ze (by decide)) ax bx)) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Vac
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicVacDelete

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicVacTest
section


/-! # The second separation in a vacuity countertable -/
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

open Special.Alignment (row rowMap rowSize changeRow)
open MP.Tag (cancel mapPair mapLit conflict)
open MP.Tag.Shell (injective)
open Strong (ap)
variable {T e p i j l r a' b' i' j' t' r' w h v : Fin n}

open Special.Alignment (index indexMap indexSize)
open Source.Forcing.Decoder (four)

def accept (i e p c : Fin n) : HF.Formula n :=
  .all (.all (.all (.imp (index 1 i.succ.succ.succ 2 1 0)
    (deleted 2 1 0 e.succ.succ.succ p.succ.succ.succ c.succ.succ.succ))))

def acceptCode : HF.Formula 5 := accept 0 1 2 3

theorem acceptMap (g : Fin n → Fin m) :
    rename g (accept i e p c) = accept (g i) (g e) (g p) (g c) := by
  simp only [accept,rename,indexMap,deletedMap]
  rfl

theorem acceptSize (i e p c : Fin n) : depth (accept i e p c) ≤ 184 := by
  have h := indexSize (j:=1) (by decide) i.succ.succ.succ 2 1 0
  have u := deletedSize 2 1 0 e.succ.succ.succ p.succ.succ.succ c.succ.succ.succ
  simp only [accept,depth]
  omega

theorem acceptCodeSize : depth acceptCode ≤ 184 := acceptSize ..

theorem testAccept (i e p c : Fin n) :
    Strong.test acceptCode (four e p c e) i = accept i e p c := by
  rw [Strong.test,acceptCode,acceptMap]
  rfl

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Vac
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicVacTest

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowShiftMatch
section


/-! # A common comparison table for generalisation and strengthening -/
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

def headSlot (head : Bool) (T s t z : Fin n) : HF.Formula n :=
  if head then oldHead T s t z else .imp .bot .bot

def matchingAt (head : Bool) (U T N z s t : Fin n) :=
  andF (.mem s U) (andF (.mem t U) (andF (oldFree T s t N)
    (andF (oldBound T s t z) (headSlot head T s t z))))

def matchingTwo (head : Bool) (U T N z : Fin n) :=
  matchingAt head U.succ.succ T.succ.succ N.succ.succ z.succ.succ 1 0

def matching (head formula : Bool) (U T D N z a b : Fin n) :=
  row formula U T D a b (matchingTwo head U T N z)

theorem matchingTrue : matching true formula U T D N z a b = compare formula U T D N z a b := rfl

theorem matchingSize (head : Bool) (U T N z s t : Fin n) :
    depth (matchingAt head U T N z s t) ≤ 850 := by
  cases head
  · have q := matchSize U T N z s t
    simp only [matchAt,matchingAt,headSlot,Bool.false_eq_true,↓reduceIte,depth_and,depth] at q ⊢
    omega
  exact matchSize ..

theorem headSlotMap (f : Fin n → Fin m) :
    rename f (headSlot head T s t z) = headSlot head (f T) (f s) (f t) (f z) := by
  cases head
  · rfl
  exact headMap f

theorem matchingAtMap (f : Fin n → Fin m) :
    rename f (matchingAt head U T N z s t) =
      matchingAt head (f U) (f T) (f N) (f z) (f s) (f t) := by
  simp only [matchingAt,Line.rename_and,rename,freeMap,boundMap,headSlotMap]

theorem matchingMap (f : Fin n → Fin m) :
    rename f (matching head formula U T D N z a b) =
      matching head formula (f U) (f T) (f D) (f N) (f z) (f a) (f b) := by
  rw [matching,row,rename,rename,rename,matchingTwo,matchingAtMap,answerMap]
  rfl

theorem matchingUse (h : Pf Γ (matching head formula U T D N z a b) d)
    (u : Pf Γ (matchingAt head U T N z s t) e) :
    Pf Γ (answer formula U T D a b s t) (max d e+10) := by
  apply rowUse (s:=s) (t:=t) h ((matchingSize ..).trans (by decide))
  rw [matchingTwo,matchingAtMap]
  exact u

theorem matchingIntro (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ s t,
    Pf Δ (matchingAt head (f U) (f T) (f N) (f z) s t) 0 →
    Pf Δ (answer formula (f U) (f T) (f D) (f a) (f b) s t) d) :
    Pf Γ (matching head formula U T D N z a b) (d+10) := by
  let R := matchingTwo head U T N z
  let H := Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ H := fun _ h => List.mem_map_of_mem h
  have j := Force.comp i (Strong.bind H R)
  have p := body j 1 0 (get List.mem_cons_self)
  have size := rowSize formula U T D a b (R:=R) ((matchingSize ..).trans (by decide))
  have q := p.impI.allI.allI
  apply q.enlarge _ le_rfl
  simp only [price,max_le_iff]
  simp only [row,depth] at size
  simp only [depth,R,matchingTwo,Function.comp_apply] at size ⊢
  unfold Strong.K
  omega

theorem matchingParts (h : Pf Γ (matchingAt head U T N z s t) 0) :
    Pf Γ (.mem s U) 24 ∧ Pf Γ (.mem t U) 48 ∧ Pf Γ (oldFree T s t N) 72 ∧
    Pf Γ (oldBound T s t z) 96 ∧ Pf Γ (headSlot head T s t z) 96 := by
  have q := matchingSize head U T N z s t
  simp only [matchingAt,depth_and] at q
  unfold matchingAt at h
  have i := h.right (fit (by rw [depth_and,depth_and,depth_and,depth_and]; omega))
  have j := i.right (fit (by rw [depth_and,depth_and,depth_and]; omega))
  have k := j.right (fit (by rw [depth_and,depth_and]; omega))
  exact ⟨h.left (fit (by rw [depth_and,depth_and,depth_and,depth_and]; omega)),
    i.left (fit (by rw [depth_and,depth_and,depth_and]; omega)),
    j.left (fit (by rw [depth_and,depth_and]; omega)),
    k.left (fit (by rw [depth_and]; omega)),k.right (fit (by rw [depth_and]; omega))⟩

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowShiftMatch

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryScan
section



/-! # Semantic rows of the unary scanner

The scanner always reads codes in syntax order. Strengthening instead
uses the right code as the left argument to the semantic comparison.
Both reads of a term use the same two stacks. For the reverse direction
exchange their positions in the relation as well as the codes.
-/
noncomputable section

namespace Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
open Q5Bounds.Q5.Lower
open CodeInduction
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename)
open Strong (Pf)
open GraphKit (depth)

variable {n m d : Nat} {Γ : List (HF.Formula n)} {T N z x y U D : Fin n}
    {head formula : Bool}

/-- In tag 29 the source of the syntactic transformation is the child.
In tag 30 it is the parent. Always put the child on the left of the
semantic comparison, where the source stack has the extra free port. -/
def scanned (head formula : Bool) (U T D N z x y : Fin n) :=
  if head then matching true formula U T D N z x y
  else matching false formula U T D N z y x

theorem scannedMap (f : Fin n → Fin m) :
    rename f (scanned head formula U T D N z x y) =
      scanned head formula (f U) (f T) (f D) (f N) (f z) (f x) (f y) := by
  cases head
  · exact matchingMap f (head:=false)
  exact matchingMap f (head:=true)

theorem scannedSize (head formula : Bool) (U T D N z x y : Fin n) :
    depth (scanned head formula U T D N z x y) ≤ 1503 := by
  cases head
  · exact rowSize formula U T D y x (R:=matchingTwo false U T N z)
      ((matchingSize ..).trans (by decide))
  exact rowSize formula U T D x y (R:=matchingTwo true U T N z)
    ((matchingSize ..).trans (by decide))

open Rejection.Probe.Logic.Special.Alignment (tagSmall)
open Propositional (law)
open GraphKit (depth_and)

def reverseMatch (head : Bool) (U T D N z a b : Fin n) :=
  row false U T D b a (matchingAt head U.succ.succ T.succ.succ N.succ.succ z.succ.succ 0 1)

def scannedBoth (head : Bool) (U T D N z a b : Fin n) :=
  andF (scanned head false U T D N z a b)
    (if head then reverseMatch true U T D N z a b else reverseMatch false U T D N z b a)

def scannedRow (head form : Bool) (U T D N z a b : Fin n) :=
  if form then scanned head true U T D N z a b else scannedBoth head U T D N z a b

theorem reverseMatchMap (f : Fin n → Fin m) :
    rename f (reverseMatch head U T D N z x y) =
      reverseMatch head (f U) (f T) (f D) (f N) (f z) (f x) (f y) := by
  rw [reverseMatch,row,rename,rename,rename,matchingAtMap,answerMap]
  rfl

open private Line.rename_and from Hub.ClassCost

theorem scannedBothMap (f : Fin n → Fin m) :
    rename f (scannedBoth head U T D N z x y) =
      scannedBoth head (f U) (f T) (f D) (f N) (f z) (f x) (f y) := by
  cases head <;>
    simp only [scannedBoth,Line.rename_and,scannedMap,Bool.false_eq_true,↓reduceIte,reverseMatchMap]

theorem scannedRowMap (f : Fin n → Fin m) :
    rename f (scannedRow head formula U T D N z x y) =
      scannedRow head formula (f U) (f T) (f D) (f N) (f z) (f x) (f y) := by
  cases formula
  · exact scannedBothMap f
  exact scannedMap f

private theorem portSmall (k j : Nat) (hk : k ≤ 1) (hj : j ≤ 1) (T s t i z : Fin n) :
    depth (port k j T s t i z) ≤ 154 := by
  have := tagSmall k hk 1 i.succ.succ
  have := tagSmall j hj 0 z.succ.succ
  simp only [port,depth,equalSize]
  omega

private theorem slotsSmall (head : Bool) (U T N z s t : Fin n) :
    depth (matchingAt head U T N z s t) ≤ 190 := by
  have a := portSmall 0 0 (by decide) (by decide) T.succ s.succ t.succ 0 0
  have b := portSmall 1 0 (by decide) (by decide) T.succ s.succ t.succ 0 z.succ
  have c := portSmall 1 1 (by decide) (by decide)
    T.succ.succ s.succ.succ t.succ.succ 0 1
  have zi {m : Nat} (x : Fin m) : depth (empty x) = 2 := rfl
  have si {m : Nat} (x y : Fin m) : depth (successor x y) = 7 := rfl
  cases head <;>
    simp only [matchingAt,headSlot,Bool.false_eq_true,↓reduceIte,oldFree,oldHead,oldBound,
      depth_and,depth,DecoderLookup.numberDepth,zi,si] <;> omega

private theorem tight (head formula : Bool) (U T D N z x y : Fin n) :
    depth (scanned head formula U T D N z x y) ≤ 197 := by
  have sz := slotsSmall head U.succ.succ T.succ.succ N.succ.succ z.succ.succ 1 0
  cases head <;> cases formula <;>
    simp only [scanned,Bool.false_eq_true,↓reduceIte,matching,matchingTwo,row,answer,
      law,depth_and,depth,equalSize,MP.satDepth] <;> omega

theorem reverseMatchSize (head : Bool) (U T D N z x y : Fin n) :
    depth (reverseMatch head U T D N z x y) ≤ 197 := by
  have sz := slotsSmall head U.succ.succ T.succ.succ N.succ.succ z.succ.succ 0 1
  simp only [reverseMatch,row,answer,Bool.false_eq_true,↓reduceIte,depth,equalSize]
  omega

theorem scannedBothSize (head : Bool) (U T D N z x y : Fin n) :
    depth (scannedBoth head U T D N z x y) ≤ 201 := by
  have u := tight head false U T D N z x y
  cases head
  · have := reverseMatchSize false U T D N z y x
    simp only [scannedBoth,Bool.false_eq_true,↓reduceIte,depth_and]
    omega
  have := reverseMatchSize true U T D N z x y
  simp only [scannedBoth,↓reduceIte,depth_and]
  omega

theorem scannedRowSize (head formula : Bool) (U T D N z x y : Fin n) :
    depth (scannedRow head formula U T D N z x y) ≤ 201 := by
  cases formula
  · exact scannedBothSize ..
  exact (tight head true U T D N z x y).trans (by decide)

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryScan

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryCode
section


/-! # One separation predicate for each direction of arity change

Use the same four-place numerical address as the substitution scanner.
The only nontrivial requirements concern term and formula rows. The
three auxiliary kinds are unrestricted for these two rules.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Alignment.Finite
open Q5Bounds.Q5.Lower
open CodeInduction
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open Source.Forcing
open SetArithmetic (rename)
open GraphKit (depth depth_and)
open Rejection.Probe.Logic.Special.Alignment (index indexMap indexSize)
open private Line.rename_and from Hub.ClassCost

variable {n m : Nat} {i U T D N : Fin n} {head form : Bool}

def atIndex (head form : Bool) (i U T D N : Fin n) : HF.Formula n :=
  .all (.all (.all (.imp (index (if form then 1 else 0) i.succ.succ.succ 2 1 0)
    (scannedRow head form U.succ.succ.succ T.succ.succ.succ D.succ.succ.succ
      N.succ.succ.succ 2 1 0))))

def member (head : Bool) (i U T D N : Fin n) :=
  andF (atIndex head false i U T D N) (atIndex head true i U T D N)

def code (head : Bool) : HF.Formula 5 := member head 0 1 2 3 4

theorem atIndexMap (g : Fin n → Fin m) :
    rename g (atIndex head form i U T D N) =
      atIndex head form (g i) (g U) (g T) (g D) (g N) := by
  simp only [atIndex,rename,indexMap,scannedRowMap]
  rfl

theorem memberMap (g : Fin n → Fin m) :
    rename g (member head i U T D N) = member head (g i) (g U) (g T) (g D) (g N) := by
  simp only [member,Line.rename_and,atIndexMap]

theorem testCode (head : Bool) (i U T D N : Fin n) :
    Strong.test (code head) (Decoder.four U T D N) i = member head i U T D N := by
  rw [Strong.test,code,memberMap]
  rfl

theorem atIndexSize (head form : Bool) (i U T D N : Fin n) :
    depth (atIndex head form i U T D N) ≤ 205 := by
  have q := indexSize (j:=if form then 1 else 0) (by split <;> decide) i.succ.succ.succ 2 1 0
  have p := scannedRowSize head form U.succ.succ.succ T.succ.succ.succ D.succ.succ.succ
    N.succ.succ.succ 2 1 0
  simp only [atIndex,depth]
  omega

theorem memberSize (head : Bool) (i U T D N : Fin n) :
    depth (member head i U T D N) ≤ 210 := by
  have a := atIndexSize head false i U T D N
  have b := atIndexSize head true i U T D N
  rw [member,depth_and]
  omega

theorem codeSize (head : Bool) : depth (code head) ≤ 210 := memberSize ..

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment.Finite
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryCode

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowShiftEarly
section



/-! # The graph of free variables after generalisation -/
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
open Source.Forcing Source.Forcing.Arithmetic.Test
open private Line.rename_number Line.rename_and Line.rename_comp Line.rename_ex Line.rename_or
  Line.rename_pair Line.rename_num from Hub.ClassCost

variable {n m d : Nat} {Γ : List (HF.Formula n)} {i T N a z x U L h τ : Fin n}
def shiftValue (T τ h i x : Fin n) : HF.Formula n :=
  orF (andF (empty i) (.eq x h)) (ex (andF (number 0) (andF (successor 0 i.succ)
    (ex (andF (tagged 1 0 1) (tripleF T.succ.succ 0 τ.succ.succ x.succ.succ))))))

def shiftGraph (T τ h N a : Fin n) : HF.Formula n :=
  .all (.imp (number 0) (.all (.imp (tagged 1 0 1)
    (.all (iffF (entry a.succ.succ.succ 1 0)
      (andF (.mem 2 N.succ.succ.succ)
        (shiftValue T.succ.succ.succ τ.succ.succ.succ h.succ.succ.succ 2 0)))))))

def marked (a : Fin n) := ex (andF (empty 0) (.mem 0 a.succ))

theorem markedDepth (a : Fin n) : depth (marked a) ≤ 8 := of_decide_eq_true rfl

def assignFields (U T τ h N a : Fin n) :=
  andF (.mem a U) (andF (marked a) (shiftGraph T τ h N a))
def assignAt (U T τ h N : Fin n) :=
  ex (assignFields U.succ T.succ τ.succ h.succ N.succ 0)
def assignTest := assignAt (n:=5) 1 2 3 4 0

theorem tagOneSize (a i : Fin n) : depth (tagged 1 a i) ≤ 150 := by
  have h : depth (numeralF (0 : Fin (n+1)) 1) ≤ 100 := by
    rw [numeralF,numeralF]
    exact of_decide_eq_true rfl
  rw [tagged,depth_ex,depth_and,MP.Tag.size]
  omega

private theorem tripleSize (a b c d : Fin n) : depth (tripleF a b c d) = 30 := rfl

theorem shiftTight (T τ h i x : Fin n) : depth (shiftValue T τ h i x) ≤ 165 := by
  have t := tagOneSize (0 : Fin (n+2)) 1
  have si : depth (successor 0 i.succ) = 7 := rfl
  have ei : depth (empty i) = 2 := rfl
  simp only [shiftValue,DecoderLookup.orDepth,depth_and,depth_ex,depth,si,ei,DecoderLookup.numberDepth,
    tripleSize]
  omega

theorem shiftGraphTight (T τ h N a : Fin n) : depth (shiftGraph T τ h N a) ≤ 180 := by
  have t := tagOneSize (0 : Fin (n+2)) 1
  have d := shiftTight T.succ.succ.succ τ.succ.succ.succ h.succ.succ.succ 2 0
  simp only [shiftGraph,DecoderLookup.iffDepth,depth_and,depth,entryDepth,DecoderLookup.numberDepth]
  omega

theorem assignFieldsSize (U T τ h N a : Fin n) : depth (assignFields U T τ h N a) ≤ 195 := by
  have d := shiftGraphTight T τ h N a
  have r := markedDepth a
  simp only [assignFields,depth_and,depth]
  omega

theorem assignSize (U T τ h N : Fin n) : depth (assignAt U T τ h N) ≤ 210 := by
  have d := assignFieldsSize U.succ T.succ τ.succ h.succ N.succ 0
  rw [assignAt,depth_ex]
  omega

theorem assignTestDepth : depth assignTest ≤ 210 := assignSize _ _ _ _ _

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowShiftEarly

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicFunding
section









/-! # Paying for term induction in the same decoder row

The site books the eleven common lookup tests first. The scanner uses
them as a suffix so that adding a new test preserves every previous
derivation by weakening.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection
open Q5Bounds.Q5.Lower
open LaverWA0
open Search.Reflection.Operation.Forward.Joint
open Children (D)

open Probe.Logic.Special.Alignment (code codeSize)

def additional : List (HF.Formula 5) :=
  [Term.test, Unary.Alignment.assignTest, Probe.Logic.Finite.multipleTest,
   Probe.Logic.Finite.productTest, code false, code true, Probe.Logic.Vac.acceptCode,
   Unary.Alignment.Finite.code true, Unary.Alignment.Finite.code false,
   Unary.Subst.Finite.code]

def registrations := additional ++ [DecoderLookup.mpTest]

theorem smallRegistrations : ∀ p ∈ registrations, GraphKit.depth p ≤ 210 := by
  intro p hp
  rcases List.mem_append.mp hp with h | h
  · rcases List.mem_cons.mp h with rfl | i
    · exact Term.testSize.le.trans (by decide)
    rcases List.mem_cons.mp i with rfl|i
    · exact Unary.Alignment.assignTestDepth
    rcases List.mem_cons.mp i with rfl|i
    · exact Probe.Logic.Finite.multipleDepthSmall
    rcases List.mem_cons.mp i with rfl|i
    · exact Probe.Logic.Finite.productDepth
    rcases List.mem_cons.mp i with rfl|i
    · exact (codeSize false).trans (by decide)
    rcases List.mem_cons.mp i with rfl|i
    · exact (codeSize true).trans (by decide)
    rcases List.mem_cons.mp i with rfl|i
    · exact Probe.Logic.Vac.acceptCodeSize.trans (by decide)
    rcases List.mem_cons.mp i with rfl|i
    · exact Unary.Alignment.Finite.codeSize true
    rcases List.mem_cons.mp i with rfl|i
    · exact Unary.Alignment.Finite.codeSize false
    obtain rfl := List.mem_singleton.mp i
    exact Unary.Subst.Finite.codeSize
  exact DecoderLookup.mpSmall p h

abbrev registered := adjoinF :: Lookup.rows (DecoderLookup.tests ++ registrations)

theorem reorder : ∀ p ∈ Probe.Logic.laws additional, p ∈ registered := by
  unfold Probe.Logic.laws registered registrations lookupLaws Lookup.rows
  rw [List.map_append,List.map_append,List.map_append]
  intro p hp
  rcases List.mem_cons.mp hp with rfl|hp
  · exact List.mem_cons_self
  refine List.mem_cons.mpr (.inr ?_)
  simp only [List.mem_append] at hp ⊢
  rcases hp with i | ((i | i) | i)
  · exact .inl (.inr (.inl i))
  · exact .inl (.inl i)
  · exact .inl (.inr (.inr i))
  · exact .inr i

theorem retainLookup : ∀ p ∈ lookupLaws, p ∈ registered :=
  fun p h => reorder p (.tail _ (List.mem_append_right _ h))

theorem keepTable : ∀ p ∈ tableOf lookupLaws, p ∈ tableOf registered := by
  apply Mono.whereIncl
  intro a ha
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  exact List.mem_map_of_mem (retainLookup x hx)

theorem funding : Probe.Logic.Paid (tableOf registered) additional := by
  refine ⟨Probe.Logic.closedAt List.mem_cons_self,?_⟩
  intro p hp
  exact Probe.Logic.closedAt (reorder _ (.tail _
    (List.mem_append_left _ (List.mem_map_of_mem (f:=RawSeparate.sepF) hp))))

theorem withLaws {A B : List (HF.Formula 0)} {p q : HF.Formula 17} {d : Nat}
    (i : ∀ u ∈ A, u ∈ B) (h : D (p :: tableOf A) q d) : D (p :: tableOf B) q d := by
  apply h.weaken
  intro u hu
  rcases List.mem_cons.mp hu with rfl|hu
  · exact List.mem_cons_self
  refine .tail _ (Mono.whereIncl (A:=rowOf A) (B:=rowOf B) ?_ u hu)
  intro a ha
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  exact List.mem_map_of_mem (i x hx)

end Q5Bounds.Frontend.SetProof.Row.Rejection
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicFunding
