import Hub.CodeRowLogicMissingIndex
import Hub.CodeRowUnaryLookupTag
import Hub.CodeRowUnaryLookupBase
import Hub.CodeRowGateRejectKey
import Hub.CodeAddSeedBase
import Hub.CodeRowLogicReflCode
import Hub.CodeRowLogicSpecial
import Hub.CodeRowDecoderWitness

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowShiftValue
section


/-! # Existence of a value at every reassigned index -/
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

open Row.Rejection.Term (total totality law outputLive termCases)
open private shiftAtNext shiftAtZero supplyValue from Hub.CodeRowLogicMissingIndex
open DecoderArithmetic.Commutative (pred decompose casesF)

private theorem byTerm {j : Fin n} (A : Base Γ) (G : Ground Γ U)
    (paid : Order.closed n law ∈ Γ) (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (live : Pf Γ (.mem τ U) 8192) (nj : Pf Γ (number j) 0)
    (s : Pf Γ (successor j i) 0) (na : Pf Γ (number a) 0)
    (tag : Pf Γ (tagged 1 a j) 0) :
    Pf Γ (output U T τ h i) (2^232 + 10000) := by
  have y := totality A G paid terms live (pad na (by decide))
  let B := tripleF T.succ a.succ τ.succ 0
  let Δ := B :: Γ.map (rename Fin.succ)
  have e := Strong.bind Γ B
  have w := carry e terms
  rw [Line.rename_comp,SetArithmetic.two_map] at w
  have v : Pf Δ B 0 := get List.mem_cons_self
  have l := outputLive w (carry e live) (MP.numMap e (pad na (by decide))) v
  have r := supplyValue (h:=h.succ) 0 l
    (shiftAtNext (i:=i.succ) (a:=a.succ) (T:=T.succ) (τ:=τ.succ) (MP.numMap e nj) (carry e s) (MP.Tag.mapTag e tag) v)
  refine pad (y.exE (p:=B) (q:=output U T τ h i) (e:=9000) ?_
    (room ((Rejection.Term.totalSize ..).le.trans (by decide)))
    (room ((outputSize ..).trans (by decide)))) (by decide)
  rw [outputMap]
  exact r

private theorem atPositive (A : Base Γ) (G : Ground Γ U)
    (paid : Order.closed n law ∈ Γ) (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (live : Pf Γ (.mem τ U) 8192) (p : Pf Γ (pred i) (2^221)) :
    Pf Γ (output U T τ h i) (2^233) := by
  refine pad (takeBoth (d:=2^232 + 20000) p (of_decide_eq_true rfl)
    ((outputSize ..).trans (by decide)) ?_) (by decide)
  intro Δ e nj s
  rw [outputMap]
  refine withTagOne (A.map e) (pad nj (by decide)) ((outputSize ..).trans (by decide)) ?_
  intro m Θ f g a na tag
  have j := Force.comp e g
  have k := carry j terms
  rw [Line.rename_comp,SetArithmetic.two_map] at k
  rw [outputMap]
  exact byTerm (A.map j) (G.map j) (DecoderArithmetic.Values.closedMap j paid)
    k (carry j live) (MP.numMap g nj) (carry g s) na tag

private theorem values (A : Base Γ) (G : Ground Γ U)
    (paid : Order.closed n law ∈ Γ) (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (live : Pf Γ (.mem τ U) 8192) (head : Pf Γ (.mem h U) 8192) (ni : Pf Γ (number i) 512) :
    Pf Γ (output U T τ h i) (2^233+32) := by
  let E := empty i
  let N := E.imp .bot
  have F := (A.map (Force.addContext Γ (number i))).facts
  have r := decompose (x:=i) F.data F.compare F.left F.addInd F.ind
    (AddSeed.get List.mem_cons_self)
  have w := (r.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof ni
  refine pad (termCases (p:=E) (of_decide_eq_true rfl) (outputSize ..)
    (shiftAtZero (A.map (Force.addContext Γ E)) (extra E head) (get List.mem_cons_self))
    (e:=2^233) ?_) (by decide)
  have p : Pf (N :: Γ) (pred i) (2^221) :=
    pad (ap (extra N w) (get (d:=0) List.mem_cons_self)) (by decide)
  have e := Force.addContext Γ N
  exact atPositive (A.map e) (G.map e) (.tail _ paid) (extra N terms) (extra N live) p

theorem withShift (A : Base Γ) (G : Ground Γ U)
    (paid : Order.closed n law ∈ Γ) (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (live : Pf Γ (.mem τ U) 8192) (head : Pf Γ (.mem h U) 8192) (ni : Pf Γ (number i) 512)
    (sm : depth Q ≤ 2000)
    (go : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ x, Pf Δ (.mem x (f U)) 0 →
      Pf Δ (shiftValue (f T) (f τ) (f h) (f i) x) 0 → Pf Δ (rename f Q) d) :
    Pf Γ Q (d+2^234) := by
  have y := values A G paid terms live head ni
  refine pad (takeBoth (d:=d) y ((outputSize ..).trans (by decide)) sm ?_) (by omega)
  intro Δ e u v
  exact go e 0 u v

theorem useShift (A : Base Γ) (G : Ground Γ U)
    (paid : Order.closed n law ∈ Γ) (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (live : Pf Γ (.mem τ U) 8192) (head : Pf Γ (.mem h U) 8192) (ni : Pf Γ (number i) 512)
    (sm : depth Q ≤ 1000)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ a v, Pf Δ (number a) 0 → Pf Δ (tagged 1 a (f i)) 0 →
      Pf Δ (.mem v (f U)) 0 → Pf Δ (shiftValue (f T) (f τ) (f h) (f i) v) 0 →
      Pf Δ (rename f Q) d) : Pf Γ Q (d+2^236) := by
  refine pad (withTagOne (d:=d+2^234) A ni (sm.trans (by decide)) ?_) (by omega)
  intro m Δ f e a na tag
  have k := carry e terms
  rw [Line.rename_comp,SetArithmetic.two_map] at k
  refine withShift (A.map e) (G.map e) (DecoderArithmetic.Values.closedMap e paid)
    k (carry e live) (carry e head) (MP.numMap e ni) (by rw [depth_rename]; omega) ?_
  intro l Θ g b x u v
  rw [Line.rename_comp]
  exact body (Force.comp e b) (g a) x (MP.numMap b na) (MP.Tag.mapTag b tag) u v

theorem chooseShift (A : Base Γ) (G : Ground Γ U)
    (paid : Order.closed n law ∈ Γ) (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (live : Pf Γ (.mem τ U) 8192) (head : Pf Γ (.mem h U) 8192) (ni : Pf Γ (number i) 512) :
    Pf Γ (ex (andF (number 0) (andF (tagged 1 0 i.succ)
      (ex (andF (.mem 0 U.succ.succ) (shiftValue T.succ.succ τ.succ.succ
        h.succ.succ i.succ.succ 0)))))) (2^235) := by
  let q := ex (andF (number 0) (andF (tagged 1 0 i.succ)
    (output U.succ T.succ τ.succ h.succ i.succ)))
  have sm : depth q ≤ 2000 := by
    have a := outputSize U.succ T.succ τ.succ h.succ i.succ
    have b := tagOneSize 0 i.succ
    simp only [q,depth_ex,depth_and,DecoderLookup.numberDepth]
    omega
  refine pad (withTagOne (d:=2^234) A ni sm ?_) (by decide)
  intro m Δ f g a na tag
  have k := carry g terms
  rw [Line.rename_comp,SetArithmetic.two_map] at k
  have r := values (A.map g) (G.map g) (DecoderArithmetic.Values.closedMap g paid)
    k (carry g live) (carry g head) (MP.numMap g ni)
  have b : Build Δ (rename f q) Strong.K (2^233+92) := by
    unfold q
    rw [Line.rename_ex]
    apply Build.one (d:=2^233+80) a
    simp only [Line.rename_and,Line.rename_number,tagged,Line.rename_ex,Line.rename_num,
      Line.rename_pair,outputMap]
    exact (done na).and ((done tag).and (done r))
  exact pad (b (fit (by rw [depth_rename]; omega))) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowShiftValue

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowShiftTransport
section


/-! # A shifted row respects both of its variable output slots -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open GraphKit (depth)
open Strong (Pf pad ap)
variable {n : Nat} {Γ : List (HF.Formula n)} {i T N v x h τ : Fin n}

theorem transport (E : Order.EqEnv Γ)
    (l : Pf Γ (.eq i N) 24) (r : Pf Γ (.eq x v) 24)
    (a : Pf Γ (shiftValue T τ h N v) 0) : Pf Γ (shiftValue T τ h i x) 10000 := by
  let f : Fin 5 → Fin n := Fin.cases T (Fin.cases τ (three h N v))
  let g : Fin 5 → Fin n := Fin.cases T (Fin.cases τ (three h i x))
  have refl (z : Fin n) : Pf Γ (.eq z z) 29 :=
    pad (Order.AtRank.refl (by decide) E z) (by decide)
  have m : Order.AtRank.Agree Strong.K Γ f g 29 := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_
      (Fin.cases ?_ fun j => j.elim0))))
    · exact ⟨refl T,refl T⟩
    · exact ⟨refl τ,refl τ⟩
    · exact ⟨refl h,refl h⟩
    · exact ⟨Order.AtRank.symm (by decide) E l,pad l (by decide)⟩
    · exact ⟨Order.AtRank.symm (by decide) E r,pad r (by decide)⟩
  let q := shiftValue (0 : Fin 5) 1 2 3 4
  have sz : depth q ≤ 165 := shiftTight ..
  have z := Order.AtRank.congr E q (by unfold Strong.K; omega) _ _ m (by decide)
  unfold q at z
  rw [shiftValueMap,shiftValueMap] at z
  exact pad (ap z a) (by unfold q at sz; omega)

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowShiftTransport

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignOutput
section




/-! # Internal evaluation at a marked assignment

The transferred value can be picked independently of the term lookup.
Uniqueness then identifies that witness with the value returned by the
actual instruction, even when the term has several lookup certificates.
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

theorem Shifted.output (F : Shifted Γ U T t h s N)
    (paid : Order.closed n Rejection.Term.law ∈ Γ)
    (head : Pf Γ (.mem h U) 0) (ni : Pf Γ (number i) 512)
    (tag : Pf Γ (tagged 1 a i) 0) (lt : Pf Γ (.mem i N) 2048)
    (v : Pf Γ (tripleF T a s y) 0) : Pf Γ (shiftValue T t h i y) (2^237) := by
  refine pad (withShift (Q:=shiftValue T t h i y) (d:=2^236+10000)
    F.base F.ground paid F.terms F.live (pad head (by decide)) ni
    ((shiftTight ..).trans (by decide)) ?_) (by decide)
  intro m Δ f j x l w
  have e := (F.map j).read (MP.numMap j ni) (MP.Tag.mapTag j tag) (carry j lt) w
    (pad l (by decide)) (carry j v)
  rw [shiftValueMap]
  let R := HF.Formula.eq (f y) x
  have E := (F.base.eq.map j).push R
  have z := transport (x:=f y) E (pad (Order.AtRank.refl (by decide) E (f i)) (by decide))
    (get List.mem_cons_self) (extra R w)
  exact z.inlineProof e

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignOutput

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignRead
section



/-! # Reading the successor-indexed free variables from a marked assignment -/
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

namespace Shifted

private theorem higher (lt : Pf Γ (.mem i L) 0) (p : Pf Γ (successor L N) 0) :
    Pf Γ (.mem i N) 2048 := by
  have h := AddAdvance.successorTest (Γ:=successor L N :: Γ)
    (a:=L) (b:=N) (AddSeed.get List.mem_cons_self) i
  have u := (h.2.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof p
  have x := Fits.left (HF.Formula.eq i L) (done lt)
  exact pad (ap u (x (of_decide_eq_true rfl))) (by decide)

theorem headBelow (A : Base Γ) (nL : Pf Γ (number L) 512)
    (p : Pf Γ (successor L N) 0) (z : Pf Γ (empty i) 0) :
    Pf Γ (.mem i N) 2048 := by
  let C := number L
  let S := successor L N
  let Z := empty i
  have w := Force.comp (Force.addContext Γ C) (Force.comp
    (Force.addContext (C::Γ) S) (Force.addContext (S::C::Γ) Z))
  have B := A.map w
  have u := DecoderArithmetic.Unpair.emptyBelow B.facts.data
    (MP.Witness.Reach.Grow.comparisons B)
    (a:=i) (x:=L) (b:=N) (AddSeed.get List.mem_cons_self)
    (AddSeed.get (.tail _ (.tail _ List.mem_cons_self))) (AddSeed.get (.tail _ List.mem_cons_self))
  have k := u.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
  exact pad (((k.inlineProof (extra S (extra C z))).inlineProof (extra C p)).inlineProof nL)
    (by decide)

private theorem nextNumber (A : Base Γ) (jNum : Pf Γ (number j) 0)
    (p : Pf Γ (successor j i) 0) : Pf Γ (number i) 600 := by
  let q := number j
  let r := successor j i
  have v := AddAdvance.isSuccNumber ((A.facts.data.basis.env.push q).push r)
    (x:=j) (a:=i) (AddSeed.get (.tail _ List.mem_cons_self)) (AddSeed.get List.mem_cons_self)
  exact ((v.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof
    (extra q p)).inlineProof jNum

theorem readFree (F : Shifted Γ U T t h s N)
    (paid : Order.closed n Rejection.Term.law ∈ Γ) (head : Pf Γ (.mem h U) 0)
    (p : Pf Γ (successor L N) 0) (nj : Pf Γ (number j) 0)
    (step : Pf Γ (successor j i) 0) (lt : Pf Γ (.mem i L) 0)
    (a' : Pf Γ (tagged 1 a i) 0) (b' : Pf Γ (tagged 1 b j) 0)
    (v : Pf Γ (tripleF T a s y) 0) :
    Pf Γ (tripleF T b t y) (2^237+600000) := by
  let Q := number i
  let r := shiftValue T t h i y
  have J := F.map (Force.addContext Γ Q)
  have g := J.output (.tail _ paid) (extra Q head) (i:=i) (get List.mem_cons_self)
    (extra Q a') (extra Q (higher lt p)) (extra Q v)
  have u := atNext (F.base.map (Force.addContext Γ r)) (extra r step) (extra r b')
    (T:=T) (t:=t) (h:=h) (x:=y) (get List.mem_cons_self)
  exact pad (u.inlineProof (g.inlineProof (nextNumber F.base nj step))) (by decide)

theorem free (F : Shifted Γ U T t h s N)
    (paid : Order.closed n Rejection.Term.law ∈ Γ)
    (head : Pf Γ (.mem h U) 0) (p : Pf Γ (successor L N) 0) :
    Pf Γ (oldFree T s t L) (2^237+600032) := by
  refine freeIntro (d:=2^237+600018) ?_
  intro m Δ f j i k nk st lt
  refine portIntro (d:=2^237+600000) (by decide) (by decide) ?_
  intro l Θ g r a b y ta tb v
  have w := Force.comp j r
  exact (F.map w).readFree (DecoderArithmetic.Values.closedMap w paid) (carry w head)
    (carry w p) (MP.numMap r nk) (carry r st) (carry r lt) ta tb v

end Shifted
end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignRead

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowShiftLive
section





/-! # Adjoining to a live finite graph -/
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
  {g p v U b x y a w : Fin n}

open Superhuge (subset both)
open HistoryAgreement.Graph (Ground)
open private Line.powersF Line.commonF Line.downF 
  from Hub.ClassCost
open private Strong.narrow from Hub.CodeJointLocalRow

def powerLaw (p b : Fin n) := HF.Formula.all (both (.mem 0 b.succ) (subset 0 p.succ))

private theorem parts (G : Ground Γ U) :
    Pf Γ (rename (fun _ => U) Line.downF) 144 ∧
    Pf Γ (rename (fun _ => U) Line.powersF) 168 ∧
    Pf Γ (rename (fun _ => U) Line.commonF) 192 := by
  have r := G.site.region
  have hs : depth (rename (fun _ => U) Line.regionF) ≤ 800 :=
    (depth_rename ..).le.trans Line.region_depth
  rw [Line.regionF,Line.rename_and,Line.rename_and,Line.rename_and] at r hs
  obtain ⟨h,a⟩ := Strong.narrow _ r hs
  obtain ⟨k,c⟩ := Strong.narrow _ h a
  exact ⟨r.left (fit (by omega)),h.left (fit (by omega)),k.left (fit (by omega))⟩

theorem lower (G : Ground Γ U) (l : Pf Γ (.mem b U) 24)
    (q : Pf Γ (.mem p b) d) : Pf Γ (.mem p U) (max 149 d + 1) := by
  have j : Pf Γ (.imp (.mem b U) (.imp (.mem p b) (.mem p U))) 148 :=
    (((parts G).1.allE b).allE p).enlarge (of_decide_eq_true rfl) le_rfl
  exact ap (ap j l) q

theorem withPower (G : Ground Γ U) (l : Pf Γ (.mem p U) 8192) (small : depth P ≤ 1000)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ b, Pf Δ (.mem b (f U)) 24 →
      Pf Δ (powerLaw (f p) b) 24 → Pf Δ (rename f P) d) :
    Pf Γ P (max 8193 d + 48) := by
  let A := andF (.mem 0 U.succ) (powerLaw p.succ 0)
  have g : Pf Γ (.imp (.mem p U) (ex A)) 170 :=
    ((parts G).2.1.allE p).enlarge (of_decide_eq_true rfl) le_rfl
  have r : Pf (A :: Γ.map (rename Fin.succ)) A 0 := get List.mem_cons_self
  have s : price A ≤ Strong.K := of_decide_eq_true rfl
  exact (ap g l).exE (q:=P) (body (Strong.bind Γ A) 0 (r.left s) (r.right s))
    (of_decide_eq_true rfl) (room (small.trans (by decide)))

theorem withCommon (G : Ground Γ U) (l : Pf Γ (.mem p U) 8192) (r : Pf Γ (.mem g U) 8192)
    (small : depth P ≤ 1000)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ b, Pf Δ (.mem b (f U)) 24 →
      Pf Δ (subset (f p) b) 48 → Pf Δ (subset (f g) b) 48 → Pf Δ (rename f P) d) :
    Pf Γ P (max 8194 d + 48) := by
  let B := andF (subset p.succ 0) (subset g.succ 0)
  let A := andF (.mem 0 U.succ) B
  have t := ((parts G).2.2.allE p)
  have k : Pf Γ (.imp (.mem p U) (.imp (.mem g U) (ex A))) 196 :=
    (t.allE g).enlarge (of_decide_eq_true rfl) le_rfl
  have m : Pf (A :: Γ.map (rename Fin.succ)) A 0 := get List.mem_cons_self
  have s : price A ≤ Strong.K := of_decide_eq_true rfl
  have u : price B ≤ Strong.K := of_decide_eq_true rfl
  exact (ap (ap k l) r).exE (q:=P)
    (body (Strong.bind Γ A) 0 (m.left s) ((m.right s).left u) ((m.right s).right u))
    (of_decide_eq_true rfl) (room (small.trans (by decide)))

theorem contains (q : Pf Γ (powerLaw p b) 24) (x : Fin n) :
    Pf Γ (both (.mem x b) (subset x p)) 26 :=
  (q.allE x).enlarge (of_decide_eq_true rfl) le_rfl

theorem subsetLive (G : Ground Γ U) (l : Pf Γ (.mem b U) 24)
    (q : Pf Γ (subset p b) 2048) : Pf Γ (.mem p U) 9000 := by
  refine pad (withPower (P:=.mem p U) (d:=2100) G (pad l (by decide))
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f j v live h
  have w : Pf Δ (subset (f p) (f b)) 2048 := Strong.carry j q
  exact pad (lower (G.map j) live (ap ((contains h (f p)).right (of_decide_eq_true rfl)) w))
    (by decide)

private theorem subsetSelf (p : Fin n) : Pf Γ (subset p p) 16 := by
  have t : Pf (.mem 0 p.succ :: Γ.map (rename Fin.succ)) (.mem 0 p.succ) 0 :=
    get List.mem_cons_self
  exact t.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)

theorem subMove (i : Pf Γ (subset a b) 48) (k : Pf Γ (.mem x a) d) :
    Pf Γ (.mem x b) (max 50 d + 1) :=
  ap ((i.allE x).enlarge (of_decide_eq_true rfl) le_rfl) k

private theorem subAdjoin (E : Order.EqEnv Γ) (m : Pf Γ (insertAt g p v) 0)
    (s : Pf Γ (subset g b) 48) (l : Pf Γ (.mem p b) 100) :
    Pf Γ (subset v b) 2048 := by
  let A := HF.Formula.mem 0 v.succ
  let H := A :: Γ.map (rename Fin.succ)
  have e : Force.extend Fin.succ Γ H := Strong.bind Γ A
  have k : Pf H (insertAt g.succ p.succ v.succ) 0 := Strong.carry e m
  let D := orF (.mem 0 g.succ) (.eq 0 p.succ)
  have i : Pf H D 27 := ap ((member k 0).left (of_decide_eq_true rfl))
    (get (d:=0) List.mem_cons_self)
  have u : Pf H (.mem 0 b.succ) 1800 := by
    refine pad ((Rejection.Trail.Native.casesAt (P:=.mem 0 g.succ) (R:=.eq 0 p.succ)
      (Q:=.mem 0 b.succ) (d:=1200) (get (Γ:=D :: H) List.mem_cons_self)
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_ ?_).inlineProof i) (by decide)
    · let j := Force.comp (Force.comp e (Force.addContext H D))
        (Force.addContext (D :: H) (.mem 0 g.succ))
      exact pad (subMove (a:=g.succ) (b:=b.succ) (Strong.carry j s)
        (get (p:=.mem 0 g.succ) (d:=0) List.mem_cons_self)) (by decide)
    · let j := Force.comp (Force.comp e (Force.addContext H D))
        (Force.addContext (D :: H) (.eq 0 p.succ))
      have q : Pf (.eq 0 p.succ :: D :: H) (.eq 0 p.succ) 0 := get List.mem_cons_self
      have N := E.map j
      have y := Order.AtRank.mem (by decide) N (Order.AtRank.symm (by decide) N q)
        (Order.AtRank.refl (by decide) N b.succ)
      exact pad (ap y (Strong.carry j l)) (by decide)
  exact u.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)

theorem adjoinLive (G : Ground Γ U) (lg : Pf Γ (.mem g U) 8192)
    (lp : Pf Γ (.mem p U) 8192) (k : Pf Γ (insertAt g p v) 0) :
    Pf Γ (.mem v U) 10000 := by
  refine pad (withPower G lp (P:=.mem v U) (d:=9300) (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f j w live h
  have t := ap ((contains h (f p)).right (of_decide_eq_true rfl)) (subsetSelf _)
  refine pad (withCommon (G.map j) (Strong.carry j lg) (pad live (by decide))
    (P:=.mem (f v) (f U)) (d:=9000) (of_decide_eq_true rfl) ?_) (by decide)
  intro r Θ u z b lb sg sw
  have e := Force.comp j z
  have k' : Pf Θ (insertAt (u (f g)) (u (f p)) (u (f v))) 0 := Strong.carry e k
  exact subsetLive (G.map e) lb (subAdjoin (G.site.eq.map e) k' sg
    (pad (subMove sw (Strong.carry z t)) (by decide)))

end Q5Bounds.Frontend.SetProof.Row.Unary.Lookup
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowShiftLive

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowShiftStart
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
open Rejection.Term (tripleMap)
open private Line.rename_number Line.rename_and Line.rename_comp Line.rename_ex Line.rename_or
  Line.rename_pair Line.rename_num from Hub.ClassCost

variable {n m d : Nat} {Γ : List (HF.Formula n)} {i T N a z x U L h τ : Fin n}

open Rejection.Trail (Fits done)
open Strong (carry extra bind)
variable {s t g p v b y j : Fin n} {P : HF.Formula n}

theorem graphIntro
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ i a x, Pf Δ (number i) 512 → Pf Δ (tagged 1 a i) 0 →
      Pf Δ (iffF (entry (f s) a x) (andF (.mem i (f N))
        (shiftValue (f T) (f τ) (f h) i x))) d) :
    Pf Γ (shiftGraph T τ h N s) (d+16) := by
  let P := number (0 : Fin (n+1))
  let Q := tagged 1 (0 : Fin (n+2)) 1
  let Δ := Q :: (P :: Γ.map (rename Fin.succ)).map (rename Fin.succ)
  have e : Force.extend Fin.succ Δ (Δ.map (rename Fin.succ)) :=
    fun _ h => List.mem_map_of_mem h
  have j := Force.comp (bind Γ P) (Force.comp (bind (P :: Γ.map (rename Fin.succ)) Q) e)
  have u : Pf (Δ.map (rename Fin.succ)) (number 2) 512 := by
    have w : Pf (P :: Γ.map (rename Fin.succ)) P 512 := get List.mem_cons_self
    have r := carry (Force.comp (bind _ Q) e) w
    rw [show P = number 0 from rfl,Line.rename_number] at r
    exact r
  have q : Pf (Δ.map (rename Fin.succ)) (tagged 1 1 2) 0 :=
    MP.Tag.mapTag e (k:=1) (c:=0) (x:=1) (get List.mem_cons_self)
  exact (done (body j 2 1 0 u q)).all.imp.all.imp.all ((shiftGraphDepth ..).trans (by decide))

theorem assignIntro (l : Pf Γ (.mem a U) 10000)
    (r : Pf Γ (marked a) 512) (g : Pf Γ (shiftGraph T τ h N a) d) :
    Pf Γ (assignAt U T τ h N) (max 10000 (max 512 d + 24) + 36) := by
  apply Fits.some a _ ((assignSize ..).trans (by decide))
  rw [fieldsMap]
  exact (done l).and ((done r).and (done g))

theorem splitAssignment {e : Nat} (q : Pf Γ (assignAt U T τ h N) e) (size : depth P ≤ 1000)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ a, Pf Δ (.mem a (f U)) 0 → Pf Δ (marked a) 0 →
        Pf Δ (shiftGraph (f T) (f τ) (f h) (f N) a) 0 → Pf Δ (rename f P) d) :
    Pf Γ P (max e d+300) := by
  let A := assignFields U.succ T.succ τ.succ h.succ N.succ 0
  let G := shiftGraph T.succ τ.succ h.succ N.succ 0
  let M := marked (0 : Fin (n+1))
  let H := HF.Formula.mem 0 U.succ
  let Δ := A :: Γ.map (rename Fin.succ)
  have r : Pf Δ A 0 := get List.mem_cons_self
  have t : price A ≤ Strong.K := fit ((assignFieldsSize ..).trans (by decide))
  have s : price (andF M G) ≤ Strong.K := fit (by
    have := markedDepth (0 : Fin (n+1))
    have := shiftGraphDepth T.succ τ.succ h.succ N.succ 0
    rw [depth_and]; unfold M G; omega)
  have w := r.right t
  have i := Force.comp (bind Γ A) (Force.comp (Force.addContext Δ H)
    (Force.comp (Force.addContext (H :: Δ) M) (Force.addContext (M :: H :: Δ) G)))
  have k := go i 0 (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have c := (r.left t).cut ((extra H (w.left s)).cut ((extra M (extra H (w.right s))).cut k))
  refine pad (q.exE (q:=P) (e:=d+220) ?_ (room ((assignSize ..).trans (by decide)))
    (room (size.trans (by decide)))) (by omega)
  apply c.enlarge
  · have := markedDepth (0 : Fin (n+1))
    have := shiftGraphDepth T.succ τ.succ h.succ N.succ 0
    simp only [price,Strong.K,depth_rename,depth] 
    omega
  · omega

open Search.Reflection.Operation.Forward.Joint (adjoinF insertAt)
open Rejection.Trail.Native (casesAt)
open HistoryAgreement.Graph (Ground)
open private AddSeed.scope AddSeed.scopeEnv AddSeed.scopeMem AddSeed.witnesses
  AddSeed.openOrdered AddSeed.partsOf from Hub.CodeAddSeedBase

private theorem hasMemberSeed (E : AddSeed.Env Γ) (o : AddSeed.Pf Γ (ordered a x p) 24) :
    AddSeed.Pf Γ (ex (.mem 0 p.succ)) 188 := by
  let Δ := AddSeed.scope Γ a x p
  have A : AddSeed.Parts Δ a.succ.succ x.succ.succ p.succ.succ 1 0 :=
    AddSeed.partsOf List.mem_cons_self
  have r : AddSeed.Pf Δ (.mem 0 p.succ.succ) 80 :=
    (AddSeed.scopeEnv E a x p).rightMem A.outer
  have u : AddSeed.Pf Δ (ex (.mem 0 p.succ.succ.succ)) 92 :=
    Deriv.exI 0 r (of_decide_eq_true rfl)
  exact AddSeed.openOrdered (p:=ex (.mem 0 p.succ)) o u (of_decide_eq_true rfl) (by decide)

private theorem hasMember (E : AddSeed.Env Γ) (o : Pf Γ (ordered a x p) 24) :
    Pf Γ (ex (.mem 0 p.succ)) 212 := by
  have q := hasMemberSeed (E.push (ordered a x p)) (a:=a) (x:=x) (p:=p)
      (AddSeed.get List.mem_cons_self)
  exact pad ((q.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof o) (by decide)

private theorem vacant (E : AddSeed.Env Γ) (k : Pf Γ (insertAt z z g) 0)
    (e : Pf Γ (empty z) 24) (o : Pf Γ (ordered a x p) 24)
    (m : Pf Γ (.mem p g) 24) : Pf Γ .bot 500 := by
  let D := orF (.mem p z) (.eq p z)
  have i : Pf Γ D 27 := ap ((Lookup.member k p).left (of_decide_eq_true rfl)) m
  refine pad ((casesAt (P:=.mem p z) (R:=.eq p z) (Q:=.bot) (d:=420)
      (get (Γ:=D :: Γ) List.mem_cons_self) (of_decide_eq_true rfl)
      (of_decide_eq_true rfl) ?_ ?_).inlineProof i) (by decide)
  · have u : Pf Γ (.imp (.mem p z) .bot) 26 := (e.allE p).enlarge (of_decide_eq_true rfl) le_rfl
    exact pad (ap (extra _ (extra D u)) (get (d:=0) List.mem_cons_self)) (by decide)
  · let Δ := HF.Formula.eq p z :: D :: Γ
    let A := HF.Formula.mem (0 : Fin (n+1)) p.succ
    let Θ := A :: Δ.map (rename Fin.succ)
    have j : Force.extend Fin.succ Γ Θ := Force.comp (Force.addContext Γ D)
      (Force.comp (Force.addContext (D :: Γ) (.eq p z)) (bind Δ A))
    have l : Pf Θ (.eq p.succ z.succ) 0 :=
      carry (bind Δ A) (get (p:=.eq p z) List.mem_cons_self)
    have y := E.toEqEnv.map j
    have c := Order.AtRank.mem (by decide) y (Order.AtRank.refl (by decide) y 0) l
    have b : Pf Θ (empty z.succ) 24 := carry j e
    have u : Pf Θ (.imp (.mem 0 z.succ) .bot) 26 :=
      (b.allE 0).enlarge (of_decide_eq_true rfl) le_rfl
    have bad : Pf Θ .bot 300 := pad (ap u (ap c (get (d:=0) List.mem_cons_self))) (by decide)
    exact pad ((extra (.eq p z) (extra D (hasMember E o))).exE
      (q:=.bot) bad (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide)

private theorem vacPoint (G : Ground Γ U) (k : Pf Γ (insertAt z z g) 0)
    (e : Pf Γ (empty z) 24) (T τ h i a x : Fin n) :
    Pf Γ (iffF (entry g a x) (andF (.mem i z) (shiftValue T τ h i x))) 1000 := by
  let L := entry g a x
  let R := andF (.mem i z) (shiftValue T τ h i x)
  have d : depth R ≤ 400 := by
    have := shiftTight T τ h i x
    unfold R; rw [depth_and,depth]; omega
  have u : Pf (L :: Γ) .bot 548 := by
    refine Lookup.openEntry (d:=500) (P:=.bot) (g:=g) (s:=a) (a:=x)
      (get (d:=0) List.mem_cons_self) (of_decide_eq_true rfl) ?_
    intro m Δ f j p o q
    have r := Force.comp (Force.addContext Γ L) j
    exact vacant (G.map r).env (z:=f z) (g:=f g) (carry r k) (carry r e) o q
  have v : Pf (R :: Γ) .bot 27 := by
    have t : Pf Γ (.imp (.mem i z) .bot) 26 := (e.allE i).enlarge (of_decide_eq_true rfl) le_rfl
    have h : Pf (R :: Γ) R 0 := get List.mem_cons_self
    exact ap (extra R t) (h.left (fit (d.trans (by decide))))
  have rl := (extra (R.imp .bot) u).impI.classical
  have rr := (extra (L.imp .bot) v).impI.classical
  have p : Pf (L :: Γ) R 900 := by
    apply rl.enlarge _ (by decide)
    simp only [price,Strong.K,depth]; omega
  have q : Pf (R :: Γ) L 900 := by
    apply rr.enlarge _ (by decide)
    simp only [price,Strong.K,depth,L,entryDepth]; decide
  have w : depth (iffF L R) ≤ 800 := by rw [DecoderLookup.iffDepth]; unfold L; rw [entryDepth]; omega
  exact pad ((done p).imp.and (done q).imp (w.trans (by decide))) (by decide)

private theorem markedStart (E : Order.EqEnv Γ) (e : Pf Γ (empty z) 24)
    (k : Pf Γ (insertAt z z a) 0) : Pf Γ (marked a) 512 := by
  have q : Pf Γ (orF (.mem z z) (.eq z z)) 4 :=
    Fits.right _ (done (Order.AtRank.refl (by decide) E z)) (of_decide_eq_true rfl)
  have m := ap ((Lookup.member k z).right (of_decide_eq_true rfl)) q
  refine pad (Fits.some (a:=andF (empty 0) (.mem 0 a.succ)) (d:=51) z ?_
    ((markedDepth a).trans (by decide))) (by decide)
  exact (done e).and (done m)

theorem numLive (G : Ground Γ U) (nz : Pf Γ (number z) 512) :
    Pf Γ (.mem z U) 8192 := by
  have r := G.closed
  have d : depth (rename (fun _ => U) Line.closedF) ≤ 950 := by
    rw [depth_rename]
    decide +kernel
  rw [Line.closedF,Line.rename_and,Line.rename_and] at r d
  have f := r.right (fit (by omega))
  rw [depth_and] at d
  have l : Pf Γ (.all (.imp (number 0) (.mem 0 U.succ))) 144 :=
    f.left (fit (by omega))
  have u : Pf Γ ((number z).imp (.mem z U)) 146 :=
    (l.allE z).enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (ap u nz) (by decide)

theorem beginAssignment (G : Ground Γ U) (paid : Order.closed n adjoinF ∈ Γ)
    (e : Pf Γ (empty z) 24) (nz : Pf Γ (number z) 512) (T τ h : Fin n) :
    Pf Γ (assignAt U T τ h z) 11000 := by
  refine pad (Lookup.openAdjoin (d:=10400) paid z z
    ((assignSize U T τ h z).trans (by decide)) ?_) (by decide)
  intro m Δ f j a k
  have t : Pf Δ (empty (f z)) 24 := carry j e
  have u := carry j (numLive G nz)
  have l := Lookup.adjoinLive (G.map j) u u k
  have p := markedStart (G.site.eq.map j) t k
  rw [assignMap]
  refine pad (assignIntro (d:=1016) l p (graphIntro (d:=1000) ?_)) (by decide)
  intro r Θ w v i b x _ _
  have t' : Pf Θ (empty (w (f z))) 24 := carry v t
  exact vacPoint ((G.map j).map v) (g:=w a) (carry v k) t' _ _ _ i b x

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowShiftStart

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupRow
section


/-! # An exact row specification for the graph after an adjunction -/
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
open private HistoryAgreement.Graph.equalPair
  from Hub.CodeRowLogicSpecialDiv

private theorem split (E : AddSeed.Env Γ) (k : Pf Γ (insertAt g p v) 0)
    (o : Pf Γ (ordered s a p) 0) (b h : Fin n) (z : Pf Γ (entry v b h) 0) :
    Pf Γ (orF (entry g b h) (andF (.eq b s) (.eq h a))) 3000 := by
  refine pad (openEntry (d:=2700) (P:=orF (entry g b h) (andF (.eq b s) (.eq h a)))
    z (by lookupSize) ?_) (by decide)
  intro m Δ f e l q mem
  have gate := member (v:=f v) (g:=f g) (p:=f p) (carry e k) l
  let D := orF (.mem l (f g)) (.eq l (f p))
  have test : Pf Δ D 27 := ap (gate.left (of_decide_eq_true rfl)) mem
  let R := orF (entry (f g) (f b) (f h)) (andF (.eq (f b) (f s)) (.eq (f h) (f a)))
  rw [Line.rename_or,Order.renameEntry,Line.rename_and,rename,rename]
  refine pad ((casesAt (P:=.mem l (f g)) (R:=.eq l (f p)) (Q:=R)
    (d:=2500) (get (Γ:=D :: Δ) List.mem_cons_self) (of_decide_eq_true rfl)
      (of_decide_eq_true rfl) ?_ ?_).inlineProof test) (by decide)
  · let B := HF.Formula.mem l (f g)
    have t := entryI (g:=f g) (extra B (extra D q)) (get (d:=0) List.mem_cons_self)
    exact pad (Fits.left _ (done t) (of_decide_eq_true rfl)) (by decide)
  · let B := HF.Formula.eq l (f p)
    let Θ := B :: D :: Δ
    have env := ((envMap E e).push D).push B
    have u : Pf Θ (ordered (f b) (f h) (f p)) 850 :=
      Rejection.Term.shiftInner env (get List.mem_cons_self) (extra B (extra D q))
    let F := ordered (f b) (f h) (f p)
    have a' := carry e o
    rw [Order.renameOrdered] at a'
    have c := HistoryAgreement.Graph.equalPair (b:=f b) (y:=f h) (env.push F) (get List.mem_cons_self)
      (pad (extra F (extra B (extra D a'))) (by decide))
    exact pad (Fits.right _ (done (c.inlineProof u)) (of_decide_eq_true rfl)) (by decide)

private theorem byEquality (E : AddSeed.Env Γ) (k : Pf Γ (insertAt g p v) 0)
    (o : Pf Γ (ordered s a p) 0)
    (u : Pf Γ (andF (.eq b s) (.eq h a)) 0) : Pf Γ (entry v b h) 512 := by
  have l := u.left (of_decide_eq_true rfl)
  have r := u.right (of_decide_eq_true rfl)
  have q := E.toEqEnv
  have e := pad (Order.AtRank.refl (k:=Strong.K) (by decide) q v) (by decide : 2 ≤ 29)
  have m : Order.AtRank.Agree Strong.K Γ (three v s a) (three v b h) 29 := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))
    · exact ⟨e,e⟩
    · exact ⟨Order.AtRank.symm (by decide) q l,pad l (by decide)⟩
    · exact ⟨Order.AtRank.symm (by decide) q r,pad r (by decide)⟩
  have t := Order.AtRank.congr q (entry 0 1 2) (by rw [entryDepth];decide) _ _ m (by decide)
  rw [Order.renameEntry,Order.renameEntry,entryDepth] at t
  exact pad (ap t (newest q k o)) (by decide)

theorem row (E : AddSeed.Env Γ) (k : Pf Γ (insertAt g p v) 0)
    (o : Pf Γ (ordered s a p) 0) (b h : Fin n) :
    Pf Γ (DecoderLookup.iffF (entry v b h) (orF (entry g b h) (andF (.eq b s) (.eq h a)))) 9000 := by
  let P := entry v b h
  let R := andF (.eq b s) (.eq h a)
  let Q := orF (entry g b h) R
  have sizeP : depth P = 24 := entryDepth ..
  have sizeQ : depth Q ≤ 30 := by unfold Q R; lookupSize
  have i : Pf Γ (P.imp Q) 3002 :=
    (split (E.push P) (extra P k) (extra P o) b h (get List.mem_cons_self)).impI.enlarge
      (max_le le_rfl (fit (by change depth (P.imp Q) ≤ _; rw [depth];omega))) le_rfl
  have rev : Pf (Q :: Γ) P 536 := by
    refine casesAt (Q:=P) (d:=512) (P:=entry g b h) (R:=R) (get List.mem_cons_self)
      (sizeQ.trans (by decide)) (room (sizeP.le.trans (by decide))) ?_ ?_
    · exact pad (retain (a:=h) (s:=b) (extra (entry g b h) (extra Q k)) (get List.mem_cons_self)) (by decide)
    · exact byEquality ((E.push Q).push R) (extra R (extra Q k))
        (extra R (extra Q o)) (get List.mem_cons_self)
  have j : Pf Γ (Q.imp P) 538 := rev.impI.enlarge (max_le le_rfl (fit (by rw [depth];omega))) le_rfl
  have ci : price (andF (P.imp Q) (Q.imp P)) ≤ Strong.K :=
    fit (by simp only [depth_and,depth]; omega)
  exact pad (i.andI j ci) (by decide)
end Q5Bounds.Frontend.SetProof.Row.Unary.Lookup
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupRow

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowShiftStep
section







/-! # Extending the marked assignment by one entry -/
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

variable {n m d : Nat} {Γ : List (HF.Formula n)} {i T N a z x U L h τ : Fin n}

open Rejection.Trail (Fits done)
open Rejection.Trail.Native (casesAt)
open Strong (carry extra bind)
open Search.Reflection.Operation.Forward.Joint (adjoinF insertAt)
open HistoryAgreement.Graph (Ground)
open MP.Witness.Reach (Base)
variable {s t g p v b y j c : Fin n} {P : HF.Formula n}

private theorem distrib {A B C D L R : HF.Formula n}
    (a : Pf Γ (iffF L (orF A B)) 9000)
    (b : Pf Γ (iffF R (orF C D)) 26)
    (old : Pf Γ (iffF A (andF C P)) 600)
    (new : Pf Γ (iffF B (andF D P)) (2^234+30000))
    (sl : depth L ≤ 30) (sr : depth R ≤ 30)
    (sa : depth A ≤ 30) (sb : depth B ≤ 30)
    (sc : depth C ≤ 30) (sd : depth D ≤ 30)
    (sp : depth P ≤ 200) :
    Pf Γ (iffF L (andF R P)) (2^234+40000) := by
  let M := andF R P
  have d₁ : depth (orF A B) ≤ 100 := by rw [DecoderLookup.orDepth]; omega
  have d₂ : depth (orF C D) ≤ 100 := by rw [DecoderLookup.orDepth]; omega
  have d₃ : depth (andF C P) ≤ 300 := by rw [depth_and]; omega
  have d₄ : depth (andF D P) ≤ 300 := by rw [depth_and]; omega
  have d₅ : depth M ≤ 300 := by unfold M; rw [depth_and]; omega
  have d₆ : depth (iffF L M) ≤ 400 := by rw [DecoderLookup.iffDepth]; omega
  have l := fit (show depth (iffF L (orF A B)) ≤ 4000 by rw [DecoderLookup.iffDepth]; omega)
  have r := fit (show depth (iffF R (orF C D)) ≤ 4000 by rw [DecoderLookup.iffDepth]; omega)
  have o := fit (show depth (iffF A (andF C P)) ≤ 4000 by rw [DecoderLookup.iffDepth]; omega)
  have u := fit (show depth (iffF B (andF D P)) ≤ 4000 by rw [DecoderLookup.iffDepth]; omega)
  let S := orF A B
  let T := orF C D
  have toR : Pf (S :: Γ) M (2^234+32024) := by
    refine casesAt (P:=A) (R:=B) (d:=2^234+32000) (get List.mem_cons_self) (by omega)
      (room (by omega)) ?_ ?_
    · have both := ap (extra A (extra S (old.left o))) (get (d:=0) List.mem_cons_self)
      have t := Fits.left D (done (both.left (fit (by omega)))) (d₂.trans (by decide))
      have k := ap (extra A (extra S (b.right r))) t
      exact pad (k.andI (both.right (fit (by omega))) (fit (d₅.trans (by decide)))) (by decide)
    · have both := ap (extra B (extra S (new.left u))) (get (d:=0) List.mem_cons_self)
      have t := Fits.right C (done (both.left (fit (by omega)))) (d₂.trans (by decide))
      have k := ap (extra B (extra S (b.right r))) t
      exact pad (k.andI (both.right (fit (by omega))) (fit (d₅.trans (by decide)))) (by decide)
  have toL : Pf (T :: M :: Γ) S (2^234+32024) := by
    have w : Pf (T :: M :: Γ) M 0 := get (.tail _ List.mem_cons_self)
    have p := w.right (fit (d₅.trans (by decide)))
    refine casesAt (P:=C) (R:=D) (d:=2^234+32000) (get List.mem_cons_self) (by omega)
      (room (d₁.trans (by decide))) ?_ ?_
    · have q : Pf (C :: T :: M :: Γ) C 0 := get List.mem_cons_self
      have k := ap (extra C (extra T (extra M (old.right o)))) (q.andI (extra C p) (fit (by omega)))
      exact pad (Fits.left B (done k) (d₁.trans (by decide))) (by decide)
    · have q : Pf (D :: T :: M :: Γ) D 0 := get List.mem_cons_self
      have k := ap (extra D (extra T (extra M (new.right u)))) (q.andI (extra D p) (fit (by omega)))
      exact pad (Fits.right A (done k) (d₁.trans (by decide))) (by decide)
  have h : Pf (L :: Γ) M (2^234+33000) := by
    have l' := ap (extra L (a.left l)) (get (d:=0) List.mem_cons_self)
    have w := (done toR).imp (show depth (S.imp M) ≤ 2^245 from
      (show depth (S.imp M) ≤ 400 by rw [depth]; unfold S; omega).trans (by decide))
    exact pad (ap (extra L w) l') (by decide)
  have k : Pf (M :: Γ) L (2^234+33000) := by
    have w : Pf (M :: Γ) M 0 := get List.mem_cons_self
    have q := ap (extra M (b.left r)) (w.left (fit (d₅.trans (by decide))))
    exact pad (ap (extra M (a.right l)) (toL.inlineProof q)) (by decide)
  exact pad ((done h).imp.and (done k).imp (d₆.trans (by decide))) (by decide)

private theorem latest (A : Base Γ) (G : Ground Γ U)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (live : Pf Γ (.mem τ U) 8192)
    (tag : Pf Γ (tagged 1 a N) 0)
    (val : Pf Γ (shiftValue T τ h N v) 0)
    (call : Pf Γ (tagged 1 c i) 0) (x : Fin n) :
    Pf Γ (iffF (andF (.eq c a) (.eq x v))
      (andF (.eq i N) (shiftValue T τ h i x))) (2^234+30000) := by
  let B := andF (HF.Formula.eq c a) (.eq x v)
  let D := andF (HF.Formula.eq i N) (shiftValue T τ h i x)
  have sb : depth B ≤ 20 := of_decide_eq_true rfl
  have sd : depth D ≤ 200 := by
    have := shiftTight T τ h i x
    unfold D; rw [depth_and,depth]; omega
  have fw : Pf (B :: Γ) D (2^234+20000) := by
    have w : Pf (B :: Γ) B 0 := get List.mem_cons_self
    have j := Force.addContext Γ B
    have eq := Lookup.sameTag (A.map j) (G.map j) (extra B call) (extra B tag)
      (w.left (of_decide_eq_true rfl))
    let H := HF.Formula.eq i N
    have t := transport (G.site.eq.map (Force.comp j (Force.addContext (B :: Γ) H)))
      (i:=i) (N:=N) (get List.mem_cons_self)
      (extra H (w.right (of_decide_eq_true rfl))) (extra H (extra B val))
    exact pad (eq.andI (t.inlineProof eq) (fit (sd.trans (by decide)))) (by decide)
  have bw : Pf (D :: Γ) B (2^234+20000) := by
    have w : Pf (D :: Γ) D 0 := get List.mem_cons_self
    have l := w.left (fit (sd.trans (by decide)))
    have r := w.right (fit (sd.trans (by decide)))
    have j := Force.addContext Γ D
    have p := freeCodeSame (A.map j) (extra D call) (extra D tag) (pad l (by decide))
    have k := G.site.eq.map j
    have t := transport k l (pad (Order.AtRank.refl (by decide) k v) (by decide)) (extra D val)
    let V := shiftValue T τ h i v
    let X := shiftValue T τ h i x
    have z := Force.comp j (Force.comp (Force.addContext (D :: Γ) X)
      (Force.addContext (X :: D :: Γ) V))
    have y := shiftUnique (A.map z) (G.map z) (extra V (extra X (extra D terms)))
      (extra V (extra X (extra D live))) (t:=τ) (i:=i) (x:=x) (y:=v) (h:=h)
      (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
    exact pad (p.andI ((y.inlineProof (extra X t)).inlineProof r) (of_decide_eq_true rfl))
      (by decide)
  have s : depth (iffF B D) ≤ 300 := by rw [DecoderLookup.iffDepth]; omega
  exact pad ((done fw).imp.and (done bw).imp (s.trans (by decide))) (by decide)

theorem advancePoint (A : Base Γ) (G : Ground Γ U)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (live : Pf Γ (.mem τ U) 8192)
    (old : Pf Γ (shiftGraph T τ h N g) 0)
    (next : Pf Γ (successor N j) 24)
    (tag : Pf Γ (tagged 1 a N) 0)
    (val : Pf Γ (shiftValue T τ h N v) 0)
    (order : Pf Γ (ordered a v p) 0)
    (added : Pf Γ (insertAt g p s) 0)
    (ni : Pf Γ (number i) 512) (call : Pf Γ (tagged 1 c i) 0) (x : Fin n) :
    Pf Γ (iffF (entry s c x) (andF (.mem i j) (shiftValue T τ h i x))) (2^234+40000) := by
  have r : Pf Γ (iffF (.mem i j) (orF (.mem i N) (.eq i N))) 26 :=
    (next.allE i).enlarge (of_decide_eq_true rfl) le_rfl
  exact distrib (Lookup.row G.env added order c x) r (ShiftGraph.atValue old ni call x)
    (latest A G terms live tag val call x)
    ((entryDepth ..).le.trans (by decide)) (of_decide_eq_true rfl)
    ((entryDepth ..).le.trans (by decide)) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    ((shiftTight ..).trans (by decide))

theorem advanceGraph (A : Base Γ) (G : Ground Γ U)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (live : Pf Γ (.mem τ U) 8192)
    (old : Pf Γ (shiftGraph T τ h N g) 0)
    (next : Pf Γ (successor N j) 24)
    (tag : Pf Γ (tagged 1 a N) 0)
    (val : Pf Γ (shiftValue T τ h N v) 0)
    (order : Pf Γ (ordered a v p) 0)
    (added : Pf Γ (insertAt g p s) 0) :
    Pf Γ (shiftGraph T τ h j s) (2^234+40000+16) := by
  refine graphIntro (d:=2^234+40000) ?_
  intro m Δ f e i c x ni called
  have t := carry e terms
  rw [Line.rename_comp,SetArithmetic.two_map] at t
  have o := carry e old
  rw [shiftGraphMap] at o
  have q := carry e val
  rw [shiftValueMap] at q
  have l := carry e order
  rw [Order.renameOrdered] at l
  exact advancePoint (A.map e) (G.map e) t (carry e live) o (j:=f j) (carry e next)
    (MP.Tag.mapTag e tag) q l (s:=f s) (carry e added) ni called x

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowShiftStep

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowShiftBuild
section



/-! # Producing a complete reassignment by numerical induction -/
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

variable {n m d : Nat} {Γ : List (HF.Formula n)} {i T N a z x U L h τ : Fin n}

open Rejection.Trail (Fits done)
open Rejection.Trail.Native (casesAt)
open Strong (carry extra bind)
open Search.Reflection.Operation.Forward.Joint (adjoinF insertAt)
open HistoryAgreement.Graph (Ground)
open MP.Witness.Reach (Base)
variable {s t g p v b y j c : Fin n} {P : HF.Formula n}

private theorem markRetained (old : Pf Γ (marked g) 0) (ins : Pf Γ (insertAt g p s) 0) :
    Pf Γ (marked s) 512 := by
  refine pad (takeBoth (Q:=marked s) (d:=300) old ((markedDepth ..).trans (by decide))
    ((markedDepth ..).trans (by decide)) ?_) (by decide)
  intro Δ e empty' inside
  have k : Pf Δ (insertAt g.succ p.succ s.succ) 0 := carry e ins
  have l : Pf Δ (orF (.mem 0 g.succ) (.eq 0 p.succ)) 13 :=
    Fits.left _ (done inside) (of_decide_eq_true rfl)
  have t := ap ((Lookup.member k 0).right (of_decide_eq_true rfl)) l
  rw [markedMap]
  refine pad (Fits.some (a:=andF (empty 0) (.mem 0 s.succ.succ)) (d:=51) 0 ?_
    ((markedDepth s.succ).trans (by decide))) (by decide)
  exact (done empty').and (done t)

private theorem withEntry (G : Ground Γ U) (add : Order.closed n adjoinF ∈ Γ)
    (na : Pf Γ (number a) 0) (small : Pf Γ (.mem v U) 0) (g : Fin n)
    (sm : depth P ≤ 1000)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
       Force.extend f Γ Δ → ∀ p s, Pf Δ (.mem p (f U)) 0 →
       Pf Δ (ordered (f a) (f v) p) 0 → Pf Δ (insertAt (f g) p s) 0 →
       Pf Δ (rename f P) d) : Pf Γ P (d+1000) := by
  have k := HistoryAgreement.Graph.close G.closed (pad na (by decide)) (pad small (by decide))
  refine pad (takeBoth (d:=max 4 d + 48) (Q:=P) k
    (by simp only [depth_ex,depth_and,depth,orderedDepth]; decide) (by omega) ?_) (by omega)
  intro Δ e l o
  refine Lookup.openAdjoin (d:=d) (DecoderArithmetic.Values.closedMap e add)
    g.succ 0 (by rw [depth_rename]; omega) ?_
  intro m Θ f r s ins
  have ord := carry r o
  rw [Order.renameOrdered] at ord
  rw [Line.rename_comp]
  exact go (Force.comp e r) (f 0) s (carry r l) ord ins

private theorem appendEntry (A : Base Γ) (G : Ground Γ U)
    (add : Order.closed n adjoinF ∈ Γ)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (live : Pf Γ (.mem τ U) 8192) (next : Pf Γ (successor N j) 24)
    (lg : Pf Γ (.mem g U) 0) (mark : Pf Γ (marked g) 0)
    (old : Pf Γ (shiftGraph T τ h N g) 0)
    (na : Pf Γ (number a) 0) (tag : Pf Γ (tagged 1 a N) 0)
    (lv : Pf Γ (.mem v U) 0) (val : Pf Γ (shiftValue T τ h N v) 0) :
    Pf Γ (assignAt U T τ h j) (2^234+60000) := by
  refine pad (withEntry (d:=2^234+50000) G add na lv g
    ((assignSize U T τ h j).trans (by decide)) ?_) (by decide)
  intro m Δ f e p s lp ord ins
  have l := Lookup.adjoinLive (G.map e) (pad (carry e lg) (by decide)) (pad lp (by decide)) ins
  have r : Pf Δ (marked (f g)) 0 := carry e mark
  have t := carry e terms
  rw [Line.rename_comp,SetArithmetic.two_map] at t
  have o := carry e old
  rw [shiftGraphMap] at o
  have q := carry e val
  rw [shiftValueMap] at q
  have u := advanceGraph (A.map e) (G.map e) t (carry e live) o (j:=f j) (carry e next)
    (MP.Tag.mapTag e tag) q ord ins
  rw [assignMap]
  exact pad (assignIntro l (markRetained r ins) u) (by decide)

private theorem extendAssignment (A : Base Γ) (G : Ground Γ U)
    (paid : Order.closed n Rejection.Term.law ∈ Γ)
    (add : Order.closed n adjoinF ∈ Γ)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (live : Pf Γ (.mem τ U) 8192) (head : Pf Γ (.mem h U) 8192)
    (next : Pf Γ (successor N j) 24) (nN : Pf Γ (number N) 512)
    (ih : Pf Γ (assignAt U T τ h N) 51) :
    Pf Γ (assignAt U T τ h j) (2^237) := by
  refine pad (splitAssignment (d:=2^234+60000+2^236) ih
    ((assignSize U T τ h j).trans (by decide)) ?_) (by decide)
  intro m Δ f e g lg mark old
  rw [assignMap]
  have t := carry e terms
  rw [Line.rename_comp,SetArithmetic.two_map] at t
  refine useShift (d:=2^234+60000) (A.map e) (G.map e) (DecoderArithmetic.Values.closedMap e paid)
    t (carry e live) (carry e head) (MP.numMap e nN) ((assignSize ..).trans (by decide)) ?_
  intro r Θ b l a v na tag lv val
  have w := Force.comp e l
  have s := carry w terms
  rw [Line.rename_comp,SetArithmetic.two_map] at s
  have k := carry l old
  rw [shiftGraphMap] at k
  rw [assignMap]
  exact appendEntry (A.map w) (G.map w) (DecoderArithmetic.Values.closedMap w add)
    s (carry w live) (j:=b (f j)) (carry w next) (carry l lg)
    (carry l mark) k na tag lv val

theorem buildAssignment (A : Base Γ) (G : Ground Γ U)
    (paid : Order.closed n Rejection.Term.law ∈ Γ)
    (sep : Order.closed n (RawSeparate.sepF assignTest) ∈ Γ)
    (add : Order.closed n adjoinF ∈ Γ)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (live : Pf Γ (.mem τ U) 8192) (head : Pf Γ (.mem h U) 8192)
    (ni : Pf Γ (number i) 512) : Pf Γ (assignAt U T τ h i) (2^238) := by
  refine pad (assignByInduction (d:=2^237) G sep ni ?_ ?_) (by decide)
  · intro m Δ f e z o nz
    exact pad (beginAssignment (G.map e) (DecoderArithmetic.Values.closedMap e add) o nz
      (f T) (f τ) (f h)) (by decide)
  intro m Δ f e z j next nz _ ih
  have s := carry e terms
  rw [Line.rename_comp,SetArithmetic.two_map] at s
  exact extendAssignment (A.map e) (G.map e)
    (DecoderArithmetic.Values.closedMap e paid) (DecoderArithmetic.Values.closedMap e add)
    s (carry e live) (carry e head) next nz ih

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowShiftBuild

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignNext
section



/-! # Choosing a marked assignment long enough for all active free variables -/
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
open DecoderArithmetic.Values (closedMap)

theorem withNextShift (A : Base Γ) (G : Ground Γ U)
    (paid : Order.closed n Rejection.Term.law ∈ Γ)
    (sep : Order.closed n (RawSeparate.sepF assignTest) ∈ Γ)
    (add : Order.closed n adjoinF ∈ Γ)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (live : Pf Γ (.mem t U) 8192) (head : Pf Γ (.mem h U) 0)
    (ni : Pf Γ (number L) 512) (sz : depth P ≤ 1000)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ s N, Pf Δ (successor (f L) N) 0 →
      Shifted Δ (f U) (f T) (f t) (f h) s N → Pf Δ (rename f P) d) :
    Pf Γ P (max (2^238) d + 3000) := by
  have v := DecoderArithmetic.Values.successorAt (x:=L)
    (A.map (Force.addContext Γ (number L))).facts.data (AddSeed.get List.mem_cons_self)
  have z := (v.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof ni
  refine pad (takeBoth (Q:=P) (d:=max (2^238) (348+d) + 300) z
    (of_decide_eq_true rfl) (sz.trans (by decide)) ?_) (by omega)
  intro Δ j nN sn
  have book := carry j terms
  rw [Line.rename_comp,SetArithmetic.two_map] at book
  have y := buildAssignment (A.map j) (G.map j) (closedMap j paid)
    (closedMap j sep) (closedMap j add) book (carry j live)
    (pad (carry j head) (by decide)) (pad nN (by decide))
  refine splitAssignment (d:=348+d) (P:=rename Fin.succ P) y (by rwa [depth_rename]) ?_
  intro m Θ g e s us mark graph
  let R := (Lookup.pair s).imp .bot
  have k := Force.comp j e
  have q := Force.comp e (Force.addContext Θ R)
  have l := Force.comp j q
  have tt := carry l terms
  rw [Line.rename_comp,SetArithmetic.two_map] at tt
  have F : Shifted (R::Θ) (g U.succ) (g T.succ) (g t.succ) (g h.succ) s (g 0) :=
    ⟨A.map l,G.map l,closedMap l add,tt,carry l live,extra R us,
      extra R graph,get List.mem_cons_self⟩
  have b := body l s (g 0) (carry q sn) F
  rw [Line.rename_comp]
  exact b.inlineProof (markedNotPair (A.map k).facts.data.basis.env mark)

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignNext

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignHead
section



/-! # The free variable at index zero becomes the head of the bound stack -/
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
namespace Shifted

private theorem boundNumber (h : Pf Γ (tagged 0 c i) 0) : Pf Γ (number c) 2200 := by
  refine pad (MP.Tag.openTag (p:=number c) (e:=2100) (by decide) h
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ g j t _ q
  have k := MP.Witness.Reach.Grow.outputGuard (Γ:=pairF t (g i) (g c) :: Δ)
    (x:=t) (y:=g i) (z:=g c) (AddSeed.get List.mem_cons_self)
  exact pad ((k.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof q) (by decide)

private theorem valueMap (E : Order.EqEnv Γ) (p : Pf Γ (tripleF T b t h) 0)
    (e : Pf Γ (.eq y h) 0) : Pf Γ (tripleF T b t y) 500 := by
  let f : Fin 4 → Fin n := Fin.cases T (three b t h)
  let g : Fin 4 → Fin n := Fin.cases T (three b t y)
  have refl (z : Fin n) : Pf Γ (.eq z z) 5 :=
    pad (Order.AtRank.refl (by decide) E z) (by decide)
  have q : Order.AtRank.Agree Strong.K Γ f g 5 := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)))
    · exact ⟨refl T,refl T⟩
    · exact ⟨refl b,refl b⟩
    · exact ⟨refl t,refl t⟩
    exact ⟨Order.AtRank.symm (by decide) E e,pad e (by decide)⟩
  have z := Order.AtRank.congr E (tripleF 0 1 2 3) (of_decide_eq_true rfl) _ _ q (by decide)
  exact pad (ap z p) (of_decide_eq_true rfl)

theorem readHead (F : Shifted Γ U T t h s N)
    (paid : Order.closed n Rejection.Term.law ∈ Γ) (head : Pf Γ (.mem h U) 0)
    (p : Pf Γ (successor L N) 0) (nL : Pf Γ (number L) 512)
    (stack : Pf Γ (ordered h x t) 0) (ez : Pf Γ (empty z) 0) (ei : Pf Γ (empty i) 0)
    (a' : Pf Γ (tagged 1 a i) 0) (b' : Pf Γ (tagged 0 b z) 0)
    (v : Pf Γ (tripleF T a s y) 0) :
    Pf Γ (tripleF T b t y) (2^237+2^234) := by
  let P := empty i
  have u := (F.base.facts.data.basis.env.push P).zero (x:=i) (AddSeed.get List.mem_cons_self)
  have ni := (u.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof ei
  have read := F.output paid head (pad ni (by decide)) a' (headBelow F.base nL p ei) v
  let R := shiftValue T t h i y
  have q := atZero (F.base.map (Force.addContext Γ R)) (pad (extra R ei) (by decide))
    (T:=T) (t:=t) (h:=h) (x:=y) (get List.mem_cons_self)
  have e := q.inlineProof read
  let C := number b
  have g := F.map (Force.addContext Γ C)
  have body := Lookup.top g.base g.ground g.paid g.terms g.live (extra C head)
    (extra C stack) (a:=b) (get List.mem_cons_self) (extra C b') (extra C ez)
  have out := body.inlineProof (boundNumber b')
  let B := tripleF T b t h
  let Q := HF.Formula.eq y h
  have r := valueMap ((F.base.eq.push B).push Q) (T:=T) (b:=b) (t:=t) (h:=h)
    (get (.tail _ List.mem_cons_self)) (y:=y) (get List.mem_cons_self)
  exact pad ((r.inlineProof (extra B e)).inlineProof out) (by decide)

theorem head (F : Shifted Γ U T t h s N)
    (paid : Order.closed n Rejection.Term.law ∈ Γ) (head : Pf Γ (.mem h U) 0)
    (p : Pf Γ (successor L N) 0) (nL : Pf Γ (number L) 512)
    (stack : Pf Γ (ordered h x t) 0) (ez : Pf Γ (empty z) 0) :
    Pf Γ (oldHead T s t z) (2^237+2^234+24) := by
  refine headIntro (d:=2^237+2^234+18) ?_
  intro m Δ f j i ni
  refine portIntro (d:=2^237+2^234) (by decide) (by decide) ?_
  intro l Θ g r a b y ta tb v
  have w := Force.comp j r
  have o := carry w stack
  rw [Order.renameOrdered] at o
  exact (F.map w).readHead (L:=g (f L)) (x:=g (f x)) (z:=g (f z)) (DecoderArithmetic.Values.closedMap w paid) (carry w head)
    (carry w p) (MP.numMap (f:=g ∘ f) w nL) o (carry w ez) (carry r ni) ta tb v

end Shifted
end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignHead

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignTransfer
section



/-! # Applying the comparison table to a shifted assignment -/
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
open DecoderArithmetic (Build done)
variable {V : Fin n}

def assigns (U T N z t : Fin n) :=
  ex (andF (.mem 0 U.succ) (andF (oldFree T.succ 0 t.succ N.succ)
    (oldHead T.succ 0 t.succ z.succ)))

theorem assignsSize (U T N z t : Fin n) : depth (assigns U T N z t) ≤ 860 := by
  have a := matchSize U.succ T.succ N.succ z.succ 0 t.succ
  simp only [matchAt,assigns,depth_and,depth,depth_ex] at a ⊢
  omega

theorem assignsMap (f : Fin n → Fin m) :
    rename f (assigns U T N z t) = assigns (f U) (f T) (f N) (f z) (f t) := by
  rw [assigns,Line.rename_ex,Line.rename_and,rename,Line.rename_and,freeMap,headMap]
  rfl

theorem emptyBand (h : Pf Γ (empty z) 0) (T s t : Fin n) :
    Pf Γ (oldBound T s t z) 24 := by
  let B := HF.Formula.mem 0 z.succ
  let E := (port 0 0 T.succ s.succ t.succ 0 0).imp .bot
  have eq : Pf (B :: Γ.map (rename Fin.succ)) (empty z.succ) 0 := Strong.raise B h
  have bad : Pf (B :: Γ.map (rename Fin.succ)) .bot 3 :=
    ((eq.allE 0).mp (Deriv.hyp (p:=B) List.mem_cons_self)).enlarge
      (of_decide_eq_true rfl) le_rfl
  have sz := portDepth (k:=0) (k':=0) (by decide) (by decide) T.succ s.succ t.succ 0 0
  apply (extra E bad).impI.classical.impI.allI.enlarge _ (by decide)
  simp only [E,B,price,Strong.K,depth]
  omega

theorem reassignSize (U D V a x t : Fin n) : depth (reassign U D V a x t) ≤ 500 := by
  simp only [reassign,depth_ex,depth_and,depth,satDepth]
  decide

theorem reassignMap (f : Fin n → Fin m) :
    rename f (reassign U D V a x t) = reassign (f U) (f D) (f V) (f a) (f x) (f t) := by
  rw [reassign,Line.rename_ex,Line.rename_and,rename,rename,satMap,satMap]
  rfl

theorem atDepthZero (E : Order.EqEnv Γ) (aliasEq : Pf Γ (.eq V U) 145)
    (ez : Pf Γ (empty z) 0) (live : Pf Γ (.mem t U) 8192)
    (u : Pf Γ (compare true U T D N z a x) d)
    (w : Pf Γ (assigns U T N z t) e) :
    Pf Γ (reassign U D V a x t) (max d e + 10000) := by
  let R := andF (HF.Formula.mem 0 U.succ) (andF (oldFree T.succ 0 t.succ N.succ)
    (oldHead T.succ 0 t.succ z.succ))
  let Δ := R :: Γ.map (rename Fin.succ)
  have tR := assignsSize U T N z t
  change depth (ex R) ≤ 860 at tR
  have r : Pf Δ R 0 := get List.mem_cons_self
  have sr : depth R ≤ 4000 := by rw [depth_ex] at tR; omega
  have l := r.left (fit sr)
  have q := r.right (fit sr)
  have s : depth (andF (oldFree T.succ 0 t.succ N.succ)
      (oldHead T.succ 0 t.succ z.succ)) ≤ 4000 := by
    unfold R at sr
    rw [depth_and] at sr
    omega
  have m := (done l).and ((done (Strong.raise R live)).and
    ((done (q.left (fit s))).and ((done (emptyBand (z:=z.succ)
      (Strong.raise R ez) T.succ 0 t.succ)).and (done (q.right (fit s))))))
  have a₀ : Pf Δ (matchAt U.succ T.succ N.succ z.succ 0 t.succ) 8240 :=
    m (fit ((matchSize ..).trans (by decide)))
  have v := Strong.raise R u
  rw [compareMap] at v
  have b := compareUse v a₀
  change Pf Δ (law (sat U.succ D.succ a.succ 0)
    (sat U.succ D.succ x.succ t.succ)) _ at b
  have g := b.left (fit (by simp only [depth_and,depth,satDepth]; decide))
  have k := E.map (bind Γ R)
  have l' := ap (Order.AtRank.mem (by decide) k (Order.AtRank.refl (by decide) k 0)
    (Order.AtRank.symm (by decide) k (Strong.raise R aliasEq))) l
  have sz := reassignSize U D V a x t
  have out : Pf Δ (rename Fin.succ (reassign U D V a x t)) (max d 8240+10+24+24+12) := by
    rw [reassignMap]
    apply Deriv.exI 0 _ (fit ((reassignSize ..).trans (by decide)))
    rw [Line.rename_and,rename,rename,satMap,satMap]
    apply pad (l'.andI g (fit (by simp only [depth_and,depth,satDepth]; decide)))
    omega
  exact pad (w.exE (q:=reassign U D V a x t) out (room (tR.trans (by decide)))
    (room (sz.trans (by decide)))) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignTransfer

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryWeaken
section



/-! # Applying a shifted free assignment to strengthening

The old formula uses one extra *free* variable. A stack extension
would provide a bound variable. Instead the old free assignment
must agree with the new one at the successor of each relevant index.
Here N is the arity of the old formula from the premise header.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Weaken
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth)
open Strong (Pf ap get extra pad carry fit)
open MP (sat satMap satDepth)
open MP.Witness (into fork)
open Recognize (site)
open Row.Rejection (decoderGround liveAssignment)
open HistoryAgreement.Graph (Ground)
open private renameId from Hub.CodeSetBlock

variable {n : Nat} {Γ : List (HF.Formula n)} {U D V b y x τ : Fin n}

theorem read (E : Order.EqEnv Γ) (idV : Pf Γ (.eq V U) 145)
    (a : Pf Γ (every U D V b) 0) (u : Pf Γ (.mem τ U) 24) :
    Pf Γ (sat U D b τ) 512 := by
  have h := Order.AtRank.mem (by decide) E
    (Order.AtRank.refl (by decide) E τ) (Order.AtRank.symm (by decide) E idV)
  have s : price (every U D V b) ≤ Strong.K := by
    apply fit
    simp only [every,depth,satDepth]
    decide
  have g := (a.allE τ).enlarge (max_le le_rfl s) le_rfl
  rw [rename,rename,satMap] at g
  exact pad (ap g (ap h u)) (by decide)

open Alignment (oldFree freeMap matchSize)
open GraphKit (depth_and depth_ex)
variable {N T : Fin n}

def shiftedFree (U T N x : Fin n) :=
  ex (andF (.mem 0 U.succ) (oldFree T.succ 0 x.succ N.succ))

theorem shiftedFreeSize (U T N x : Fin n) : depth (shiftedFree U T N x) ≤ 860 := by
  have m := matchSize U.succ T.succ N.succ N.succ 0 x.succ
  simp only [Alignment.matchAt,shiftedFree,depth_and,depth_ex,depth] at m ⊢
  omega

def Shift (Γ : List (HF.Formula n)) (U T D N b y x : Fin n) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ τ, Pf Δ (.mem (f x) (f U)) 8192 →
    Pf Δ (.mem τ (f U)) 24 → Pf Δ (oldFree (f T) τ (f x) (f N)) 24 →
    Pf Δ (sat (f U) (f D) (f b) τ) 512 →
    Pf Δ (sat (f U) (f D) (f y) (f x)) (2^241)

theorem fromShift (G : Ground Γ U) (idV : Pf Γ (.eq V U) 145)
    (live : Pf Γ (.mem x U) 8192) (a : Pf Γ (every U D V b) 0)
    (ass : Pf Γ (shiftedFree U T N x) (2^241))
    (s : Shift Γ U T D N b y x) : Pf Γ (sat U D y x) (2^242) := by
  let H := andF (.mem 0 U.succ) (oldFree T.succ 0 x.succ N.succ)
  have e := Strong.bind Γ H
  have old := carry e a
  rw [everyMap] at old
  have small : depth (ex H) ≤ 860 := shiftedFreeSize U T N x
  have h : Pf (H :: Γ.map (rename Fin.succ)) H 0 := get List.mem_cons_self
  have c : price H ≤ Strong.K := fit (by rw [depth_ex] at small;omega)
  have w := h.left c
  have r := read (G.site.eq.map e) (carry e idV) old w
  refine pad (ass.exE (e:=2^241) (q:=sat U D y x) ?_ (Strong.room (small.trans (by decide)))
    (Strong.room (by rw [satDepth];decide))) (by decide)
  rw [satMap]
  exact s e 0 (carry e live) w (h.right c) r

abbrev loc : Fin 17 → Fin 21 := shifted id
abbrev hypotheses := atAll loc 0 :: opened (initial 1) 4

def UnderTest : Prop :=
  ∀ Δ, Force.extend id hypotheses Δ →
    Rejection.Probe.Tester MatrixEval.RejectPath.Unary.bad Δ loc →
    Shift Δ (loc (site 2)) (loc (site 4)) (loc (site 3)) 1 0 (loc 10) (loc 9)

theorem toRow : Force.extend loc Rejection.seeded hypotheses := by
  have u : Force.extend id Rejection.seeded (initial 1) := by
    intro p hp
    rw [renameId]
    rcases List.mem_cons.mp hp with rfl|i
    · exact List.mem_cons_self
    exact .tail _ (.tail _ (Rejection.keepTable _ i))
  have e := Force.comp (Force.comp u (into (initial 1) 4))
    (into (fork (initial 1) 4) 1)
  have a := Force.comp e (Force.addContext (opened (initial 1) 4) (atAll loc 0))
  exact a

private theorem same : Pf Rejection.seeded (.eq 8 (site 2)) 145 := by
  have g := Recognize.into (Row.opened (Rejection.rowOf Rejection.lookupLaws)) 7 Recognize.fields
  exact extra _ (Recognize.carry g (Row.header (Rejection.rowOf Rejection.lookupLaws)).1)

theorem UnderTest.read (s : UnderTest)
    (ass : Pf hypotheses (shiftedFree (loc (site 2)) (loc (site 4)) 1 (loc 9)) (2^241)) :
    FromAll (opened (initial 1) 4) (shifted id) 0 := by
  have old : Pf hypotheses (every (loc (site 2)) (loc (site 3)) (loc 8) 0) 0 := by
    have h : Pf hypotheses (atAll loc 0) 0 := get List.mem_cons_self
    rw [atAll,Children.answer,MP.satAt] at h
    exact h
  unfold FromAll
  rw [conclusion,Children.answer,MP.satAt]
  refine pad (Rejection.Probe.TestLaw.withUnary (d:=2^242)
    (q:=sat (loc (site 2)) (loc (site 3)) (loc 10) (loc 9)) toRow
    (by rw [satDepth]; decide) ?_) (by decide)
  intro Δ e test
  have i := Force.comp toRow e
  have a := carry e ass
  have h := carry e old
  rw [renameId] at a h
  exact fromShift (decoderGround.map i) (carry i same) (carry i liveAssignment)
    h a (s Δ e test)

end Q5Bounds.Frontend.SetProof.Row.Unary.Weaken
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryWeaken

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignChecked
section




/-! # Applying the binder comparison after a choice of universe element

At the generalisation site the old free arity is in slot 3. Slot 2
contains the old formula code and slot 0 the body under the new binder.
Take depth zero in the comparison table, then install the assignment
selected for the actual stack extension.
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
open MP.Witness.Reach (Base)
open Recognize (site)
open Generalization (parsed packet)
open Row.Rejection (decoderGround liveAssignment lookupBase)
open private Generalization.toRow
  from Hub.CodeRowLogicSpecial


def Reindex (Γ : List (HF.Formula n)) (U T N x : Fin n) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → Base Δ → Ground Δ (f U) →
    Pf Δ (rename (two (f U) (f T)) Line.termsF) 8192 → Pf Δ (number (f N)) 512 →
    ∀ h t z, Pf Δ (.mem h (f U)) 0 → Pf Δ (.mem (f x) (f U)) 8192 →
    Pf Δ (.mem t (f U)) 8192 → Pf Δ (ordered h (f x) t) 0 → Pf Δ (empty z) 0 →
    Pf Δ (assigns (f U) (f T) (f N) z t) (2^239)

def AtZero (Γ : List (HF.Formula n)) (U T D N a b : Fin n) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ z, Pf Δ (number z) 0 → Pf Δ (empty z) 0 →
    Pf Δ (compare true (f U) (f T) (f D) (f N) z (f a) (f b)) (2^239)

theorem aligned {V : Fin n} (A : Base Γ) (G : Ground Γ U)
    (eq : Pf Γ (.eq V U) 145) (nx : Pf Γ (number N) 512)
    (live : Pf Γ (.mem x U) 8192) (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (new : Reindex Γ U T N x) (rows : AtZero Γ U T D N a b) :
    Aligned Γ U D V a b x := by
  intro m Δ f e h t head pair lt
  have z := (DecoderArithmetic.Values.zero (A.map e).facts.data).enlarge
    (show AddSeed.K ≤ Strong.K by decide) le_rfl
  let P := andF (number (0 : Fin (m+1))) (empty 0)
  let R := reassign (f U) (f D) (f V) (f a) (f b) t
  let Ξ := P :: Δ.map (rename Fin.succ)
  have s : Pf Ξ P 0 := get List.mem_cons_self
  have k := Force.comp e (bind Δ P)
  let H := empty (0 : Fin (m+1))
  let C := number (0 : Fin (m+1))
  have j := Force.comp k (Force.comp (Force.addContext Ξ C) (Force.addContext (C :: Ξ) H))
  have l := Force.comp (bind Δ P) (Force.comp (Force.addContext Ξ C) (Force.addContext (C :: Ξ) H))
  have ez : Pf (H::C::Ξ) H 0 := get List.mem_cons_self
  have hcomp := rows j 0 (get (.tail _ List.mem_cons_self)) ez
  have u := carry j terms
  rw [Line.rename_comp,SetArithmetic.two_map] at u
  have w := new j (A.map j) (G.map j) u (carry j nx) h.succ t.succ 0 (carry l head)
    (carry j live) (carry l lt) (carry l pair) ez
  have r := atDepthZero (G.map j).site.eq (carry j eq) ez (carry l lt) hcomp w
  have v : Pf Ξ (rename Fin.succ R) (2^239+10048) := by
    rw [show R = reassign (f U) (f D) (f V) (f a) (f b) t from rfl,reassignMap]
    exact (r.inlineProof (extra C (s.right (of_decide_eq_true rfl)))).inlineProof
      (s.left (of_decide_eq_true rfl))
  exact pad (z.exE (p:=P) (q:=R) v (of_decide_eq_true rfl)
    (room ((reassignSize ..).trans (by decide)))) (by decide)

variable {ρ : Fin 23 → Fin n}
theorem fromParsed (e : Force.extend ρ parsed Γ)
    (new : Reindex Γ (ρ (packet (site 2))) (ρ (packet (site 4))) (ρ 3) (ρ (packet 9)))
    (rows : AtZero Γ (ρ (packet (site 2))) (ρ (packet (site 4))) (ρ (packet (site 3)))
      (ρ 3) (ρ 2) (ρ 0)) :
    Aligned Γ (ρ (packet (site 2))) (ρ (packet (site 3))) (ρ (packet 8)) (ρ 2) (ρ 0)
      (ρ (packet 9)) := by
  let i := MP.Witness.into Generalization.hypotheses (Generalization.loc 10)
  have u : Force.extend (ρ ∘ packet) Rejection.seeded Γ :=
    Force.comp (Force.comp Generalization.toRow i) e
  have w := (MP.Witness.parts (MP.Witness.fork (initial 2) 4) 1).1
  have k := Force.addContext (opened (initial 2) 4) (atAll Generalization.loc 0)
  have size := carry (Force.comp k (Force.comp i e)) w
  intro m Δ f ext
  exact aligned (lookupBase.map u) (decoderGround.map u) (carry u Weaken.same)
    (pad size (by decide)) (carry u liveAssignment) (Rejection.Probe.Logic.Refl.terms u) new rows ext

theorem checked
    (new : Reindex parsed (packet (site 2)) (packet (site 4)) 3 (packet 9))
    (rows : AtZero parsed (packet (site 2)) (packet (site 4)) (packet (site 3)) 3 2 0) :
    Generalization.Checked :=
  fromParsed (Force.sameContext parsed) new rows

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignChecked

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignAssignment
section




/-! # Reindexing a generalization at the actual supplied head -/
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
open DecoderArithmetic.Values (closedMap)

theorem reindex (paid : Order.closed n Rejection.Term.law ∈ Γ)
    (sep : Order.closed n (RawSeparate.sepF assignTest) ∈ Γ)
    (add : Order.closed n adjoinF ∈ Γ) : Reindex Γ U T N x := by
  intro m Δ f j A G terms nN h t z head _ live stack ez
  let Q := assigns (f U) (f T) (f N) z t
  have a := closedMap j paid
  refine pad (withNextShift (P:=Q) (d:=2^238) A G a (closedMap j sep) (closedMap j add)
      terms live head nN ((assignsSize ..).trans (by decide)) ?_) (by decide)
  intro l Θ g k s L p F
  have b := closedMap k a
  have u := F.free b (carry k head) p
  have o := carry k stack
  rw [Order.renameOrdered] at o
  have w := F.head b (carry k head) p (MP.numMap k nN) o (carry k ez)
  unfold Q
  rw [assignsMap]
  refine pad (d:=max 0 (max (2^237+600032) (2^237+2^234+24)+24)+24+12) ?_ (by decide)
  apply Fits.some s _ ((assignsSize ..).trans (by decide))
  rw [Line.rename_and,rename,Line.rename_and,freeMap,headMap]
  exact (done F.assigned).and ((done u).and (done w))

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignAssignment

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowShiftWeaken
section




/-! # Building the free assignment at a strengthening row

Slot zero can hold any live object. Use the current stack itself so
that no new object must be found. The marked graph on N+1 slots then
identifies the old positive slots with the new free variables.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Weaken
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_ex depth_and)
open Strong (Pf pad get carry extra fit)
open HistoryAgreement.Graph (Ground)
open MP.Witness.Reach (Base)
open MP.Witness (into fork parts)
open Recognize (site)
open Alignment (oldFree freeMap assignTest withNextShift)
open Row.Rejection (registered tableOf funding additional decoderGround lookupBase liveAssignment)
open Rejection.Trail (Fits done)
open private Line.rename_and Line.rename_ex from Hub.ClassCost
open private renameId from Hub.CodeSetBlock

variable {n m : Nat} {Γ : List (HF.Formula n)} {U T N x : Fin n}

theorem shiftedFreeMap (f : Fin n → Fin m) :
    rename f (shiftedFree U T N x) = shiftedFree (f U) (f T) (f N) (f x) := by
  rw [shiftedFree,Line.rename_ex,Line.rename_and,rename,freeMap]
  rfl

private theorem generate (A : Base Γ) (G : Ground Γ U)
    (fees : Rejection.Probe.Logic.Paid Γ additional)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (live : Pf Γ (.mem x U) 0) (ni : Pf Γ (number N) 512) :
    Pf Γ (shiftedFree U T N x) (2^240) := by
  have paid := fees.tests Rejection.Term.test List.mem_cons_self
  have sep := fees.tests assignTest (.tail _ List.mem_cons_self)
  refine pad (withNextShift (d:=2^237+600068) A G paid sep fees.adjoin terms
    (pad live (by decide)) live ni ((shiftedFreeSize ..).trans (by decide)) ?_) (by decide)
  intro m Δ f e s i p F
  have g := F.free (DecoderArithmetic.Values.closedMap e paid) (carry e live) p
  rw [shiftedFreeMap]
  apply Fits.some s _ ((shiftedFreeSize ..).trans (by decide))
  rw [Line.rename_and,rename,freeMap]
  exact (done F.assigned).and (done g)

theorem make (A : Base Γ) (G : Ground Γ U)
    (fees : Rejection.Probe.Logic.Paid Γ additional)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (live : Pf Γ (.mem x U) 8192) (ni : Pf Γ (number N) 512) :
    Pf Γ (shiftedFree U T N x) (2^241) := by
  let H := HF.Formula.mem x U
  have i := Force.addContext Γ H
  have r := generate (A.map i) (G.map i) (fees.map i)
    (extra H terms) (x:=x) (get List.mem_cons_self) (extra H ni)
  exact pad (r.inlineProof live) (by decide)

theorem fees : Rejection.Probe.Logic.Paid hypotheses additional := by
  have j : Force.extend id (tableOf registered) (initial 1) := by
    intro p hp
    rw [renameId]
    exact .tail _ (.tail _ hp)
  have e := Force.comp (Force.comp j (into (initial 1) 4))
    (into (fork (initial 1) 4) 1)
  exact funding.map (Force.comp e (Force.addContext (opened (initial 1) 4) (atAll loc 0)))

theorem assignment : Pf hypotheses (shiftedFree (loc (site 2)) (loc (site 4)) 1 (loc 9))
    (2^241) := by
  have z := (parts (fork (initial 1) 4) 1).1
  exact make (lookupBase.map toRow) (decoderGround.map toRow) fees
    (Rejection.Probe.Logic.Refl.terms toRow) (carry toRow liveAssignment)
    (pad (extra (atAll loc 0) z) (by decide))

end Q5Bounds.Frontend.SetProof.Row.Unary.Weaken
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowShiftWeaken

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryInputs
section



/-! # Installing the row tests with the actual decoder laws

The choice of a head is made after the scanner is installed. The marked
graph is obtained in that extension, on the same satisfaction and term
tables that occur in the parsed proof.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary
open Q5Bounds.Q5.Lower
open LaverWA0
open MP.Witness (fork into)
open Recognize (site)
open Row.Rejection (funding additional tableOf registered)
open Rejection.Probe (Tester)
open Rejection.Probe.Logic (Paid)
open private renameId from Hub.CodeSetBlock

theorem start (i : Fin 17) : Force.extend id (tableOf registered) (initial i) := by
  intro p hp
  rw [renameId]
  exact .tail _ (.tail _ hp)

theorem seed (i : Fin 17) : Force.extend id Rejection.seeded (initial i) := by
  intro p hp
  rw [renameId]
  rcases List.mem_cons.mp hp with rfl|h
  · exact List.mem_cons_self
  exact .tail _ (.tail _ (Rejection.keepTable p h))

namespace Generalization
open private toRow from Hub.CodeRowLogicSpecial

theorem fees : Paid parsed additional := by
  have e := Force.comp (Force.comp (start 2) (into (initial 2) 4))
    (into (fork (initial 2) 4) 1)
  have i := Force.comp e (Force.addContext (opened (initial 2) 4) (atAll loc 0))
  exact funding.map (Force.comp i (into hypotheses (loc 10)))

def Rows : Prop :=
  ∀ Δ, Force.extend id parsed Δ → Force.extend packet Rejection.seeded Δ → Paid Δ additional →
    Tester MatrixEval.RejectPath.Unary.bad Δ packet →
    Alignment.AtZero Δ (packet (site 2)) (packet (site 4)) (packet (site 3)) 3 2 0

theorem Rows.checked (p : Rows) : UnderTest := by
  intro Δ e test
  have i : Force.extend packet Rejection.seeded parsed := Force.comp toRow (into hypotheses (loc 10))
  have v := Force.comp i e
  have b := fees.map e
  intro m Θ g ex
  exact Alignment.fromParsed e (Alignment.reindex
    (b.tests _ List.mem_cons_self) (b.tests _ (.tail _ List.mem_cons_self)) b.adjoin)
    (p Δ e v b test) ex

end Generalization
end Q5Bounds.Frontend.SetProof.Row.Unary
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryInputs
