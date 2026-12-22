import Hub.CodePermutationIndex
import Hub.CodeRowTheory
import Hub.CodeFamilyCheckFirst
import Hub.CodePermutationStep
import Hub.CodeComposeCut
import Hub.CodeSetOrderPairs
import Hub.ForcingCrossStep
import Hub.CodeJointProjectedRank
import Hub.CodeUnionQuotient

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointReverseRows
section



/-! # The six witnesses for a reversed condition row -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (iffF)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {G T M x y z v w u a b p q : Fin n} {t : Target}
    {P Q R : HF.Formula n}
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)

open Q5Bounds.Choice.SetForcing.Term (rowF)

open private renameId from Hub.CodeSetBlock
open Order.Compose (Hit Goal done)
namespace Reverse
variable {τ i j : Fin n}

private abbrev matchesRow (G T x y : Fin n) :=
  ex (ex (ex (ex (ex (ex (rowMatch (up6 G) (up6 T) (up6 x) (up6 y) 5 4 3 2 1 0))))))

private theorem matchesDepth (G T x y : Fin n) : depth (matchesRow G T x y) = 66 := by
  simp only [matchesRow,depth_ex,rowMatchDepth]

private theorem repack (h : Pf Γ (rowMatch G T v w τ i y a j b) d) :
    Pf Γ (matchesRow G T v w) (d+72) := by
  let l := Prepared.shiftSlots n 6
  let r := rowMatch (l G) (l T) (l v) (l w) 5 4 3 2 1 0
  let σ : Fin (n+6) → Fin n := Fin.cases b (Fin.cases j (Fin.cases a
    (Fin.cases y (Fin.cases i (Fin.cases τ id)))))
  have u : Pf Γ (rename σ r) d := h
  have priceOk : price (Prepared.telescope n 6 r) ≤ K := by
    simp only [price,K,Prepared.telescopeDepth,r,rowMatchDepth]; decide
  have z := Prepared.closeBlock (r:=n) (m:=6) (f:=σ) (u:=r) u priceOk
  rw [show σ ∘ l = id from funext (fun i => rfl),renameId] at z
  exact z

private theorem turnEntry (E : EqEnv Γ) (L : Pf Γ (layer 4 G v) 1024)
    (r : Pf Γ (rowF v τ i y a) 24) (k : Pf Γ (entry G a b) 72) :
    Pf Γ (entry G b a) 2100 := by
  refine pad (openRow (Q:=entry G b a) r (by rw [entryDepth]; decide) (e:=2000) ?_) (by decide)
  intro m Δ f j p q x
  have h := carry j L
  rw [renLayer] at h
  have u := (descendParts (a:=2) (d:=0) (by decide) (E.map j) h (pad x.root (by decide))).2
  have z := (descendParts (a:=0) (d:=300) (by decide) (E.map j) u (pad x.right (by decide))).2
  exact pad (reverseUse (G:=f G) (x:=f a) (y:=f b) z (carry j k)) (by decide)

private theorem switchRow (s : Swaps Γ T) (L : Pf Γ (layer 4 G v) 1024)
    (r : Pf Γ (rowMatch G T v w τ i y a j b) 0) : Pf Γ (matchesRow G T w v) (2^200+144) := by
  have u := Hit.mk r ((rowMatchDepth ..).le.trans (by decide))
  have e := turnEntry s.eq L u.left.pf (b:=b) u.right.right.right.pf
  have k := s.reverse (τ:=τ) (i:=i) (j:=j) (pad u.right.right.left.pf (by decide))
  apply repack (τ:=τ) (i:=j) (j:=i) (y:=y) (a:=b) (b:=a) (d:=2^200+72)
  exact (done u.right.left.pf).leftRight ((done u.left.pf).leftRight
    ((done k).leftRight (done e))) ((rowMatchDepth ..).le.trans (by decide))

theorem conditionCase (s : Swaps Γ T) : Member Γ .condition G T := by
  intro m Δ f i x y L r
  let P := matchesRow (f G) (f T) x y
  let Q := matchesRow (f G) (f T) y x
  refine pad (reverseBranch (P:=P) (Q:=Q) (x:=x) (y:=y) (s.eq.map i)
    (isRow 0) (by rw [isRowDepth]; decide)
    ((depMember .condition (f G) (f T) x y).trans (by decide))
    ((depMember .condition (f G) (f T) y x).trans (by decide))
    r (e:=2^200+432) ?_) (by decide)
  have v := plusHyp Δ P
  have k : Pf (P :: Δ) P 0 := get List.mem_cons_self
  refine pad (openSix (Q:=Q) k (e:=2^200+144) (by rw [rowMatchDepth]; decide)
    (by unfold Q; rw [matchesDepth]; decide) ?_) (by decide)
  intro Θ j a
  have u := carry j (extra P L)
  rw [renLayer] at u
  exact switchRow (s.map (comp i (comp v j))) u (w:=up6 y)
    (τ:=5) (i:=4) (y:=3) (a:=2) (j:=1) (b:=0) a

end Reverse
end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointReverseRows

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeTotalRowSwap
section



/-! # Moving an index at a fixed level

For ((τ,i),(y,a)) in Vν, open the two rank drops of the outer pair
to get a common level Vγ for its two components. Treat their lower
bounds independently. In the left component τ and i are together in
Vρ. A chosen j either equals i or belongs to τ, so equality or
transitivity places j in Vρ. In the right component the recursive
entry for a at Vσ supplies its replacement in Vσ, since σ ∈ γ ∈ ν.
Pairing twice along the original rank bounds rebuilds the new row in
Vν. This requires neither a valid condition nor a limit assumption on
ν. If the input has no syntactic row description, use the input itself.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (inLevelF dep_in)
open Order.Compose (Hit Goal done)
open Q5Bounds.Frontend.SetProof.Order (extra)
open Decide
open Q5Bounds.Choice.SetForcing.Term (rowF)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost

namespace Total
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {F S M b ν γ δ ρ σ τ i j a u v w x y p q : Fin n}
    {Q : HF.Formula n}

private theorem keepLevel (k : Order.Compose.Rank.Layer Γ ρ) (l : Pf Γ (inLevelF i ρ) 24) :
    Pf (.eq i j :: Γ) (inLevelF j ρ) 6004 := by
  let A := HF.Formula.eq i j
  have E := k.ground.equality.push A
  have e : Pf (A :: Γ) A 0 := get List.mem_cons_self
  exact cite (E.symm e) (of_decide_eq_true rfl) ((dep_in ..).trans (by decide))
    (CheckRank.move E (extra A l))

theorem swapRank (s : Swaps Γ S) (k : Order.Compose.Rank.Layer Γ ρ)
    (t : Pf Γ (inLevelF τ ρ) 24) (l : Pf Γ (inLevelF i ρ) 24)
    (h : Pf Γ (swap S τ i j) 0) : Pf Γ (inLevelF j ρ) (2^200+20) := by
  let B := HF.Formula.mem j τ
  have r : Pf (B :: Γ) B 0 := get List.mem_cons_self
  have u := s.bound (τ:=τ) (i:=i) (j:=j) (pad h (by decide))
  have v := NameChild.down (k.ground.push B) (extra B k.ordinal) (extra B t) r
  exact Graph.casesOr (Hit.mk u (of_decide_eq_true rfl)) ((dep_in ..).trans (by decide))
    (keepLevel k l) v

/-- Select the new index and retain its rank for rebuilding the left pair. -/
theorem byIndex (s : Swaps Γ S) (k : Order.Compose.Rank.Layer Γ ρ)
    (t : Pf Γ (inLevelF τ ρ) 24) (l : Pf Γ (inLevelF i ρ) 24) (sz : depth Q ≤ 1000)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ j, Pf Δ (swap (f S) (f τ) (f i) j) 0 → Pf Δ (inLevelF j (f ρ)) 24 →
        Pf Δ (rename f Q) d) : Pf Γ Q (max d (2^200)+80) := by
  refine pad (openAt (Q:=Q) (e:=max d (2^200)+25) (s.total τ i)
    ((Switch.swapSmall ..).trans (by decide)) (sz.trans (by decide)) ?_) (by omega)
  intro Θ g h
  have z := swapRank (s.map g) (k.map g) (Order.Compose.Rank.carryIn g t) (Order.Compose.Rank.carryIn g l) (j:=0) h
  refine pad (cite (e:=d) z ((dep_in ..).trans (by decide))
    (by rw [depth_rename]; exact sz) ?_) (by omega)
  exact body (comp g (plusHyp Θ (inLevelF 0 ρ.succ))) 0 (extra _ h) (get List.mem_cons_self)

end Total
end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeTotalRowSwap

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeTotalPair
section




/-! # Rank witnesses below a Kuratowski pair

The outer set contains the doubleton of the two components. Opening two
successive bounds on members exhibits a common level for both components,
with two strict ordinal steps to spare for rebuilding the pair. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (iffF)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {G T M x y z v w u a b p q : Fin n} {t : Target}
    {P Q R : HF.Formula n}
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)

namespace Total
open GraphKit.Orders (inLevelF dep_in)
open Q5Bounds.Theory (ordinalFormula)
open Order.Compose (Ground Hit lowerOfIn lowerBound lowerDepth bounded boundedDepth
  ordinalDown renIn renOrd)
variable {l r ν γ δ : Fin n}

/-- A bound valid for all members of a single set. -/
theorem byLower {a : Nat} (k : Ground Γ) (o : Pf Γ (ordinalFormula ν) d)
    (h : Pf Γ (inLevelF v ν) e) (s : depth Q ≤ 4000)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ δ, Pf Δ (.mem δ (f ν)) 24 → Pf Δ (bounded (f v) δ) 24 → Pf Δ (rename f Q) a) :
    Pf Γ Q (max (max d e) (max a (2^100))+200) := by
  have z := lowerOfIn (k.uniformAt o) h
  have b := Hit.mk z ((lowerDepth ..).trans (by decide))
  have t := b.opened.size
  refine pad (openAt (Q:=Q) (e:=a) z (t.trans (by decide)) (s.trans (by decide)) ?_) (by omega)
  intro Θ i _
  exact body i 0 b.opened.left.pf b.opened.right.pf

theorem atBound (b : Pf Γ (bounded x γ) 24) (h : Pf Γ (.mem y x) 80) :
    Pf Γ (inLevelF y γ) 81 := by
  have a := (Hit.mk b ((boundedDepth ..).trans (by decide))).atSlot y
  rw [rename,renIn] at a
  exact (a.ap h).pf

private theorem citeIn (h : Pf Γ (inLevelF x γ) 81) (s : depth Q ≤ 4000)
    (body : Pf (inLevelF x γ :: Γ) Q d) : Pf Γ Q (max 81 d+3) := by
  have t := dep_in x γ
  apply (h.cut body).enlarge _ (by omega)
  simp only [price,depth,K]; omega

/-- The two components occur at the same level strictly below an
intermediate ordinal. The client may use both facts at height 24. -/
theorem byPairRank (k : Ground Γ) (o : Pf Γ (ordinalFormula ν) 160)
    (h : Pf Γ (inLevelF v ν) 24) (q : Pf Γ (ordered l r v) 48) (s : depth Q ≤ 4000)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ γ δ, Pf Δ (.mem γ δ) 24 → Pf Δ (.mem δ (f ν)) 24 →
        Pf Δ (inLevelF (f l) γ) 24 → Pf Δ (inLevelF (f r) γ) 24 → Pf Δ (rename f Q) d) :
    Pf Γ Q (max d (2^100)+1200) := by
  refine pad (byParts (Q:=Q) (e:=max d (2^100)+950) q s ?_) (by omega)
  intro m Δ f i a b parts
  have ox := carry i o
  rw [renOrd] at ox
  have hx := Order.Compose.Rank.carryIn i h
  have E := (k.map i).equality
  have w := E.rightMem parts.outer
  have left := E.leftMem parts.both
  have right := E.rightMem parts.both
  refine pad (byLower (Q:=rename f Q) (a:=max d (2^100)+650) (k.map i) ox hx
    (by rw [depth_rename]; exact s) ?_) (by omega)
  intro p Θ g j δ dn vb
  have og := carry j ox
  rw [renOrd] at og
  have od := ordinalDown og dn
  have bh := atBound vb (y:=g b) (carry j w)
  rw [Line.rename_comp]
  refine pad (byLower (Q:=rename (g ∘ f) Q) (a:=max d (2^100)+300) (k.map (comp i j)) od bh
    (by rw [depth_rename]; exact s) ?_) (by omega)
  intro p' Λ σ t γ gd bb
  rw [Line.rename_comp]
  have z := comp (comp i j) t
  have ll := atBound bb (y:=σ (g (f l))) (carry (comp j t) left)
  have rr := atBound bb (y:=σ (g (f r))) (carry (comp j t) right)
  let A := inLevelF (σ (g (f l))) γ
  let B := inLevelF (σ (g (f r))) γ
  have u := comp (plusHyp Λ A) (plusHyp (A :: Λ) B)
  refine pad (citeIn (d:=max 81 d+3) ll (by rw [depth_rename]; exact s)
    (citeIn (d:=d) (extra A rr) (by rw [depth_rename]; exact s) ?_)) (by omega)
  have zu := comp z u
  exact body zu γ (σ δ) (extra B (extra A gd)) (extra B (extra A (carry t dn)))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)

end Total

end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeTotalPair

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeTotalPairFrame
section




/-! # Opening and rebuilding a pair in the same level

The level at the enclosing regular ordinal supplies all smaller levels.
The two order comparisons with that ordinal are cut into the context,
keeping them available even for a further application to an inner pair. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (iffF)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {G T M x y z v w u a b p q : Fin n} {t : Target}
    {P Q R : HF.Formula n}
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)

namespace Total
open GraphKit.Orders (inLevelF dep_in)
open Order.Compose (trans ordOfReg Hit)
open Decide.CheckRank (Frame)
variable {l r ν γ δ : Fin n}

theorem citeFact (h : Pf Γ P d) (p : depth P ≤ 1000) (s : depth Q ≤ 4000)
    (body : Pf (P :: Γ) Q e) : Pf Γ Q (max d e+3) := by
  apply (h.cut body).enlarge _ (by omega)
  simp only [price,depth,K]; omega

/-- Transitivity supplies usable indices for all smaller levels. -/
theorem byLowerPair (a : Frame Γ b M) (nb : Pf Γ (.mem ν b) 24)
    (h : Pf Γ (inLevelF v ν) 24) (q : Pf Γ (ordered l r v) 48) (s : depth Q ≤ 4000)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ γ δ, Pf Δ (.mem γ δ) 24 → Pf Δ (.mem δ (f ν)) 24 →
        Pf Δ (.mem γ (f b)) 24 → Pf Δ (.mem δ (f b)) 24 →
        Order.Compose.Rank.Layer Δ γ → Order.Compose.Rank.Layer Δ δ →
        Pf Δ (inLevelF (f l) γ) 24 → Pf Δ (inLevelF (f r) γ) 24 →
        Pf Δ (rename f Q) d) :
    Pf Γ Q (max d (2^100)+1500) := by
  refine pad (byPairRank (Q:=Q) (d:=max d 108+6) a.ground (a.below nb).ordinal h q s ?_)
    (by omega)
  intro m Δ f i γ δ gd dn left right
  have top := a.map i
  have ord := ordOfReg top.reg
  have db := trans ord (t:=f ν) (carry i nb) dn
  have gb := trans ord db gd
  let A := HF.Formula.mem γ (f b)
  let B := HF.Formula.mem δ (f b)
  have u := comp (plusHyp Δ A) (plusHyp (A :: Δ) B)
  have guardG : Pf (B :: A :: Δ) A 24 := get (.tail _ List.mem_cons_self)
  have guardD : Pf (B :: A :: Δ) B 24 := get List.mem_cons_self
  have t := top.map u
  refine pad (citeFact (e:=max 78 d+3) gb (of_decide_eq_true rfl) (by rw [depth_rename]; exact s)
    (citeFact (e:=d) (extra A db) (of_decide_eq_true rfl) (by rw [depth_rename]; exact s) ?_))
    (by omega)
  have iu := comp i u
  exact body iu γ δ (extra B (extra A gd)) (extra B (extra A dn)) guardG guardD
    (t.below guardG) (t.below guardD) (extra B (extra A left)) (extra B (extra A right))

/-- Reuse the same two intermediate levels for a new ordered pair. -/
theorem byNewPair (pairs : Order.pairLaw n ∈ Γ)
    (lo : Order.Compose.Rank.Layer Γ γ) (mid : Order.Compose.Rank.Layer Γ δ) (hi : Order.Compose.Rank.Layer Γ ν)
    (gd : Pf Γ (.mem γ δ) 24) (dn : Pf Γ (.mem δ ν) 24)
    (left : Pf Γ (inLevelF l γ) 24) (right : Pf Γ (inLevelF r γ) 24)
    (s : depth Q ≤ 4000)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ v, Pf Δ (ordered (f l) (f r) v) 24 → Pf Δ (inLevelF v (f ν)) 24 →
        Pf Δ (rename f Q) d) :
    Pf Γ Q (max d (2^100)+1600) := by
  refine pad (openAt (Q:=Q) (e:=max d (2^100)+1450) (Order.makePairs pairs l r)
    (of_decide_eq_true rfl) (s.trans (by decide)) ?_) (by omega)
  intro Δ i p
  have z : Hit Δ (ordered l.succ r.succ 0) 48 := ⟨pad p (by decide),of_decide_eq_true rfl⟩
  have inside := Order.Compose.Rank.pairRank (lo.map i) (mid.map i) (hi.map i) (carry i gd) (carry i dn) z
    (Order.Compose.Rank.carryIn i left) (Order.Compose.Rank.carryIn i right)
  let A := inLevelF 0 ν.succ
  have iu := comp i (plusHyp Δ A)
  refine pad (citeFact (e:=d) inside ((dep_in ..).trans (by decide))
    (by rw [depth_rename]; exact s) ?_) (by omega)
  exact body iu 0 (extra A (pad p (by decide))) (get List.mem_cons_self)

end Total

end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeTotalPairFrame

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeTotalNameBase
section





/-! # Common witness rules for image existence at a prescribed level -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Total

open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry comp)
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (inLevelF dep_in)
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)
open Order.Compose (Goal done Hit renIn)
open Decide
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {G T M H F x y z v w u a b p q r s : Fin n} {t : Target}
    {P Q : HF.Formula n} {ν α β γ δ ρ : Fin n}

/-- Open a single value of the induction hypothesis with its level bound. -/
theorem byValue (h : Pf Γ (value G β x) (2^190)) (s : depth Q ≤ 430)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ y, Pf Δ (inLevelF y (f β)) 24 → Pf Δ (entry (f G) (f x) y) 24 →
        Pf Δ (rename f Q) d) : Pf Γ Q (max (2^190) d+48) := by
  refine Witness.use (e:=d) h ?_ (s.trans (by decide)) ?_
  · have b := valueSize G β x
    rw [value,depth_ex] at b
    omega
  intro m Δ f i y a
  exact go i y a.rank a.entryAt

/-- Introduce the image at precisely the level of the source. -/
theorem imageIntro (h : Pf Γ (inLevelF w ν) d) (r : Pf Γ (member t G T v w) e) :
    Pf Γ (image t G T ν v) (max d e+36) := by
  have a : Goal Γ (image t G T ν v) (max d e+36) := by
    refine Goal.witness w (d:=max d e+24) ?_
    rw [Line.rename_and,renIn,renMember]
    exact (done h).leftRight (done r)
  exact a ((imageSize ..).trans (by decide))

theorem byShape (A : HF.Formula n) (sa : depth A ≤ 200) (s : depth Q ≤ 430)
    (yes : Pf (A :: Γ) Q d) (no : Pf (Force.N A :: Γ) Q e) :
    Pf Γ Q (max 2 (max d e)+20) := by
  have w : depth (orF A (Force.N A)) ≤ 430 := by
    simp only [Switch.orDepth,depth]; omega
  have h : Pf Γ (orF A (Force.N A)) 2 :=
    (get (d:=0) (Γ:=Force.N A :: Γ) List.mem_cons_self).impI.enlarge
      (max_le le_rfl (Order.fits w)) le_rfl
  exact Graph.casesOr (A:=A) (B:=Force.N A) (Hit.mk h w) s yes no

theorem retainShape (E : EqEnv Γ) (x : Fin n) (h : Pf Γ (Force.N P) 0)
    (s : depth (orF Q (unchanged P x x)) ≤ 430) :
    Pf Γ (orF Q (unchanged P x x)) 28 := by
  have k : depth (unchanged P x x) ≤ 430 := by rw [Switch.orDepth] at s; omega
  have l : Pf Γ (unchanged P x x) 26 := (E.refl x).andI h (Order.fits k)
  exact Switch.right l s

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Total
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeTotalNameBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeTotalRowBuild
section





/-! # Rebuilding the two parts of a condition row

The left half uses the transposition at τ. The right half uses a
recursive value for a at a level strictly below γ. No comparison
between the two inner bounds is needed.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (inLevelF dep_in)
open Order.Compose (Hit Goal done)
open Q5Bounds.Frontend.SetProof.Order (extra)
open Decide
open Q5Bounds.Choice.SetForcing.Term (rowF)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost

namespace Total
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {F S M b ν γ δ ρ σ τ i j a u v w x y p q : Fin n}
    {Q : HF.Formula n}

theorem byLeftRow (k : CheckRank.Frame Γ b M) (gb : Pf Γ (.mem γ b) 24)
    (pairs : Order.pairLaw n ∈ Γ) (s : Swaps Γ S)
    (l : Pf Γ (inLevelF p γ) 24) (r : Pf Γ (ordered τ i p) 48) (sz : depth Q ≤ 430)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ j x, Pf Δ (swap (f S) (f τ) (f i) j) 0 → Pf Δ (ordered (f τ) j x) 24 →
        Pf Δ (inLevelF x (f γ)) 24 → Pf Δ (rename f Q) d) :
    Pf Γ Q (max d (2^200)+3200) := by
  refine pad (byLowerPair (Q:=Q) (d:=max d (2^200)+1680) k gb l r
    (sz.trans (by decide)) ?_) (by omega)
  intro m Δ f c ρ δ rd dg _ _ lo mid ht hi
  refine pad (byIndex (Q:=rename f Q) (d:=max d (2^100)+1600) (s.map c) lo ht hi
    (by rw [depth_rename]; exact sz.trans (by decide)) ?_) (by omega)
  intro m' Θ g z j h hj
  rw [Line.rename_comp]
  have cz := comp c z
  refine byNewPair (Q:=rename (g ∘ f) Q) (d:=d) (Graph.carryPair cz pairs)
    (lo.map z) (mid.map z) ((k.below gb).map cz) (carry z rd) (carry z dg)
    (Order.Compose.Rank.carryIn z ht) hj (by rw [depth_rename]; exact sz.trans (by decide)) ?_
  intro m'' Λ u t x hx xt
  rw [Line.rename_comp]
  exact body (comp cz t) (u j) x (carry t h) hx xt

theorem byRightRow (k : CheckRank.Frame Γ b M) (gb : Pf Γ (.mem γ b) 24)
    (pairs : Order.pairLaw n ∈ Γ) (recF : Below Γ F ν)
    (hiν : Order.Compose.Rank.Layer Γ ν) (gn : Pf Γ (.mem γ ν) 190)
    (l : Pf Γ (inLevelF p γ) 24) (r : Pf Γ (ordered y a p) 48) (sz : depth Q ≤ 430)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ u x, Pf Δ (entry (f F) (f a) u) 24 → Pf Δ (ordered (f y) u x) 24 →
        Pf Δ (inLevelF x (f γ)) 24 → Pf Δ (rename f Q) d) :
    Pf Γ Q (max d (2^190)+3200) := by
  refine pad (byLowerPair (Q:=Q) (d:=max d (2^190)+1680) k gb l r
    (sz.trans (by decide)) ?_) (by omega)
  intro m Δ f c σ δ sd dg _ _ lo mid ht hi
  have sg := Order.Compose.trans (((k.below gb).map c).ordinal) dg sd
  have sn := Order.Compose.trans (hiν.map c).ordinal (t:=f γ) (carry c gn) sg
  have z := recF c σ (f a) (pad sn (by decide)) (pad hi (by decide))
  refine pad (byValue (Q:=rename f Q) (d:=max d (2^100)+1600) z
    (by rw [depth_rename]; exact sz) ?_) (by omega)
  intro m' Θ g i u hu h
  rw [Line.rename_comp]
  have ci := comp c i
  refine byNewPair (Q:=rename (g ∘ f) Q) (d:=d) (Graph.carryPair ci pairs)
    (lo.map i) (mid.map i) ((k.below gb).map ci) (carry i sd) (carry i dg)
    (Order.Compose.Rank.carryIn i ht) hu (by rw [depth_rename]; exact sz.trans (by decide)) ?_
  intro m'' Λ j t x hx xt
  rw [Line.rename_comp]
  exact body (comp ci t) (j u) x (carry t h) hx xt



theorem assembleRow (l : Pf Γ (ordered τ j p) 24) (r : Pf Γ (ordered y u q) 24)
    (z : Pf Γ (ordered p q w) 24) : Pf Γ (rowF w τ j y u) 96 := by
  have h : Goal Γ (rowF w τ j y u) 96 := by
    unfold rowF
    refine Goal.witness p (d:=84) ?_
    rw [Line.rename_ex]
    refine Goal.witness q (d:=72) ?_
    exact (done l).leftRight ((done r).leftRight (done z))
  exact h ((rowDepth ..).le.trans (by decide))

theorem newRowMember (src : Pf Γ (rowF v τ i y a) 0)
    (h : Pf Γ (swap S τ i j) 0) (e : Pf Γ (entry F a u) 24)
    (l : Pf Γ (ordered τ j p) 24) (r : Pf Γ (ordered y u q) 24)
    (z : Pf Γ (ordered p q w) 24) : Pf Γ (member .condition F S v w) 232 := by
  have target := assembleRow l r z
  have m : Goal Γ (rowMatch F S v w τ i y a j u) 144 :=
    (done src).leftRight ((done target).leftRight ((done h).leftRight (done e)))
  have out := Reverse.repack (τ:=τ) (i:=i) (y:=y) (a:=a) (j:=j) (b:=u)
    (m ((rowMatchDepth ..).le.trans (by decide)))
  exact Switch.left (A:=Reverse.matchesRow F S v w) (B:=unchanged (isRow v) v w) out
    ((depMember .condition F S v w).trans (by decide))

theorem fixedNonrow (E : Order.EqEnv Γ) (h : Pf Γ (Force.N (isRow v)) 0) :
    Pf Γ (member .condition F S v v) 28 :=
  retainShape (Q:=Reverse.matchesRow F S v v) E v h ((depMember .condition F S v v).trans (by decide))

end Total
end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeTotalRowBuild

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeTotalRow
section


/-! # Totality of the member relation for syntactic condition rows -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (inLevelF dep_in)
open Order.Compose (Hit Goal done)
open Q5Bounds.Frontend.SetProof.Order (extra)
open Decide
open Q5Bounds.Choice.SetForcing.Term (rowF)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost

namespace Total
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {F S M b ν γ δ ρ σ τ i j a u v w x y p q : Fin n}
    {Q : HF.Formula n}

private theorem replaceParts (k : CheckRank.Frame Γ b M)
    (pairs : Order.pairLaw n ∈ Γ) (s : Swaps Γ S) (recF : Below Γ F ν)
    (gb : Pf Γ (.mem γ b) 24)
    (lo : Order.Compose.Rank.Layer Γ γ) (mid : Order.Compose.Rank.Layer Γ δ)
    (hi : Order.Compose.Rank.Layer Γ ν) (gd : Pf Γ (.mem γ δ) 24)
    (dn : Pf Γ (.mem δ ν) 24) (pl : Pf Γ (inLevelF p γ) 24)
    (qr : Pf Γ (inLevelF q γ) 24) (parts : Row Γ v τ i y a p q)
    (src : Pf Γ (rowF v τ i y a) 0) : Pf Γ (image .condition F S ν v) (2^200+3200) := by
  refine byLeftRow (Q:=image .condition F S ν v) (d:=2^190+3200) k gb pairs s pl parts.left
    ((imageSize ..).trans (by decide)) ?_
  intro m Δ f c j l sw left hl
  rw [renImage]
  have gn := Order.Compose.trans hi.ordinal dn gd
  refine byRightRow (Q:=image .condition (f F) (f S) (f ν) (f v)) (d:=2^100+1600) (k.map c)
    (γ:=f γ) (carry c gb) (Graph.carryPair c pairs) (Below.map recF c) (hi.map c)
    (carry c gn) (Order.Compose.Rank.carryIn c qr) (parts.map c).right
    ((imageSize ..).trans (by decide)) ?_
  intro m' Θ g z u r e right hr
  rw [renImage]
  have cz := comp c z
  have hl' := Order.Compose.Rank.carryIn z hl
  refine byNewPair (Q:=image .condition (g (f F)) (g (f S)) (g (f ν)) (g (f v))) (d:=268)
    (Graph.carryPair cz pairs) (lo.map cz) (mid.map cz) (hi.map cz) (carry cz gd)
    (carry cz dn) hl' hr ((imageSize ..).trans (by decide)) ?_
  intro m'' Λ h t w out hw
  rw [renImage]
  have zt := comp z t
  have all := comp c zt
  exact imageIntro hw (newRowMember (τ:=h (g (f τ))) (i:=h (g (f i))) (y:=h (g (f y)))
    (a:=h (g (f a))) (j:=h (g j)) (u:=h u) (p:=h (g l)) (q:=h r)
    (carry all src) (carry zt sw) (carry t e) (carry zt left) (carry t right) out)

private theorem positiveRow (k : CheckRank.Frame Γ b M) (nb : Pf Γ (.mem ν b) 24)
    (pairs : Order.pairLaw n ∈ Γ) (s : Swaps Γ S) (recF : Below Γ F ν)
    (l : Pf Γ (inLevelF v ν) 24) (src : Pf Γ (rowF v τ i y a) 0) :
    Pf Γ (image .condition F S ν v) (2^200+4796) := by
  refine openRow (Q:=image .condition F S ν v) (e:=2^200+4700)
    src ((imageSize ..).trans (by decide)) ?_
  intro m Δ f c p q parts
  rw [renImage]
  refine byLowerPair (Q:=image .condition (f F) (f S) (f ν) (f v)) (d:=2^200+3200)
    (k.map c) (ν:=f ν) (carry c nb) (Order.Compose.Rank.carryIn c l) parts.root
    ((imageSize ..).trans (by decide)) ?_
  intro m' Θ g z γ δ gd dn gb _ lo mid pl qr
  rw [renImage]
  have cz := comp c z
  exact replaceParts (k.map cz) (Graph.carryPair cz pairs) (s.map cz) (Below.map recF cz)
    gb lo mid ((k.below nb).map cz) gd dn pl qr (parts.map z) (carry cz src)

/-- Every member has a condition match in its original level. -/
theorem condition (a : CheckRank.Frame Γ b M) (nb : Pf Γ (.mem ν b) 24)
    (p : Order.pairLaw n ∈ Γ) (s : Swaps Γ S) (recF : Below Γ F ν)
    (l : Pf Γ (inLevelF v ν) 24) : Pf Γ (image .condition F S ν v) (2^230) := by
  refine pad (byShape (Q:=image .condition F S ν v) (isRow v)
    (by rw [isRowDepth]; decide) ((imageSize ..).trans (by decide))
    (d:=2^200+4988) (e:=64) ?_ ?_) (by decide)
  · have h : Pf (isRow v :: Γ) (isRow v) 0 := get List.mem_cons_self
    refine openFour (Q:=image .condition F S ν v) (e:=2^200+4796)
      h (by rw [rowDepth]; decide) ((imageSize ..).trans (by decide)) ?_
    intro Δ z src
    have i := comp (plusHyp Γ (isRow v)) z
    rw [renImage]
    exact positiveRow (a.map i) (ν:=up4 ν) (carry i nb) (Graph.carryPair i p)
      (s.map i) (Below.map recF i) (Order.Compose.Rank.carryIn i l)
      (τ:=3) (i:=2) (y:=1) (a:=0) src
  · exact imageIntro (extra _ l) (fixedNonrow (s.eq.push _) (get List.mem_cons_self))

end Total
end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeTotalRow

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeTotalNameIntro
section



/-! # Introducing the two label and name image alternatives -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Total

open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry comp)
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (inLevelF dep_in)
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)
open Order.Compose (Goal done Hit renIn)
open Decide
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {G T M H F x y z v w u a b p q r s : Fin n} {t : Target}
    {P Q : HF.Formula n} {ν α β γ δ ρ : Fin n}

open private success depSuccess isPair from Hub.CodePermutationStep

def labelImage (F γ r : Fin n) :=
  ex (andF (inLevelF 0 γ.succ) (label F.succ r.succ 0))

theorem labelImageSize (F γ r : Fin n) : depth (labelImage F γ r) ≤ 70 := by
  have h := dep_in (0 : Fin (n+1)) γ.succ
  simp only [labelImage,depth_ex,depth_and,labelDepth]
  omega

theorem renLabel (f : Fin n → Fin m) : rename f (label F r s) = label (f F) (f r) (f s) :=
  rfl

theorem renLabelImage (f : Fin n → Fin m) :
    rename f (labelImage F γ r) = labelImage (f F) (f γ) (f r) := by
  unfold labelImage
  rw [Line.rename_ex,Line.rename_and,renIn,renLabel]
  rfl

theorem labelIntro (l : Pf Γ (inLevelF s γ) 24) (h : Pf Γ (label F r s) d) :
    Pf Γ (labelImage F γ r) (max 24 d+36) := by
  have a : Goal Γ (labelImage F γ r) (max 24 d+36) := by
    refine Goal.witness s (d:=max 24 d+24) ?_
    rw [Line.rename_and,renIn,renLabel]
    exact (done l).leftRight (done h)
  exact a ((labelImageSize ..).trans (by decide))

theorem singletonLabel (u₀ : Pf Γ (doubleton p p r) 0)
    (v₀ : Pf Γ (doubleton q q s) 24) (k : Pf Γ (entry F p q) 24) :
    Pf Γ (label F r s) 112 := by
  have h : Goal Γ (taggedAt F r s) 96 := by
    unfold taggedAt
    refine Goal.witness p (d:=84) ?_
    rw [Line.rename_ex]
    refine Goal.witness q (d:=72) ?_
    exact (done u₀).leftRight ((done v₀).leftRight (done k))
  exact Switch.left (A:=taggedAt F r s) (B:=unchanged (ex (doubleton 0 0 r.succ)) r s)
    (h ((tagAtDepth ..).le.trans (by decide))) ((labelDepth F r s).le.trans (by decide))

theorem nameMatchIntro (o : Pf Γ (ordered u r v) 0) (j : Pf Γ (ordered a s w) 24)
    (k : Pf Γ (entry H u a) 24) (l : Pf Γ (label F r s) 24) :
    Pf Γ (member .name H F v w) 160 := by
  have h : Goal Γ (success H F v w) 144 := by
    unfold success
    refine Goal.witness u (d:=132) ?_
    rw [Line.rename_ex]
    refine Goal.witness r (d:=120) ?_
    rw [Line.rename_ex,Line.rename_ex]
    refine Goal.witness a (d:=108) ?_
    rw [Line.rename_ex,Line.rename_ex,Line.rename_ex]
    refine Goal.witness s (d:=96) ?_
    exact (done o).leftRight ((done j).leftRight ((done k).leftRight (done l)))
  exact Switch.left (A:=success H F v w) (B:=unchanged (isPair v) v w)
    (h ((depSuccess ..).le.trans (by decide))) ((depMember .name H F v w).trans (by decide))

theorem fixedLabel (E : EqEnv Γ) (h : Pf Γ (Force.N (ex (doubleton 0 0 r.succ))) 0) :
    Pf Γ (label F r r) 28 :=
  retainShape (Q:=taggedAt F r r) E r h ((labelDepth F r r).le.trans (by decide))

theorem fixedNonpair (E : EqEnv Γ) (h : Pf Γ (Force.N (isPair v)) 0) :
    Pf Γ (member .name H F v v) 28 :=
  retainShape (Q:=success H F v v) E v h ((depMember .name H F v v).trans (by decide))

theorem byLabel (h : Pf Γ (labelImage F γ r) e) (s : depth Q ≤ 430)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ y, Pf Δ (inLevelF y (f γ)) 24 → Pf Δ (label (f F) (f r) y) 24 →
        Pf Δ (rename f Q) d) : Pf Γ Q (max e d+48) := by
  have z : Hit Γ (labelImage F γ r) e := ⟨h,(labelImageSize ..).trans (by decide)⟩
  refine openAt (e:=d) h (z.opened.size.trans (by decide)) (s.trans (by decide)) ?_
  intro Θ i _
  exact go i 0 z.opened.left.pf z.opened.right.pf

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Total
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeTotalNameIntro

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeTotalPairSingle
section


/-! # Changing a singleton label without changing the level

When a label contains a single condition, its image uses the level
where that condition actually occurs. Both the old and new conditions
therefore fit the same lower bound for members of the label. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (iffF)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {G T M x y z v w u a b p q : Fin n} {t : Target}
    {P Q R : HF.Formula n}
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)

namespace Total
open GraphKit.Orders (inLevelF dep_in)
open Order.Compose (trans ordOfReg Hit)
open Decide.CheckRank (Frame)
open private Order.make from Hub.CodeSetOrderPairs
variable {l ν γ : Fin n}

theorem byLowerSingleton (a : Frame Γ b M) (nb : Pf Γ (.mem ν b) 24)
    (h : Pf Γ (inLevelF v ν) 24) (q : Pf Γ (doubleton l l v) 48) (s : depth Q ≤ 4000)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ γ, Pf Δ (.mem γ (f ν)) 24 → Pf Δ (.mem γ (f b)) 24 →
        Order.Compose.Rank.Layer Δ γ → Pf Δ (inLevelF (f l) γ) 24 → Pf Δ (rename f Q) d) :
    Pf Γ Q (max d (2^100)+1500) := by
  refine pad (byLower (Q:=Q) (a:=max d 81+6) a.ground (a.below nb).ordinal h s ?_) (by omega)
  intro m Δ f i γ gn z
  have top := a.map i
  have gb := trans (ordOfReg top.reg) (t:=f ν) (carry i nb) gn
  have one := atBound z (y:=f l) (carry i (a.ground.equality.leftMem q))
  let A := HF.Formula.mem γ (f b)
  let B := inLevelF (f l) γ
  have u := comp (plusHyp Δ A) (plusHyp (A :: Δ) B)
  have guardG : Pf (B :: A :: Δ) A 24 := get (.tail _ List.mem_cons_self)
  have t := top.map u
  refine pad (citeFact (e:=max 81 d+3) gb (of_decide_eq_true rfl) (by rw [depth_rename]; exact s)
    (citeFact (e:=d) (extra A one) ((dep_in ..).trans (by decide))
      (by rw [depth_rename]; exact s) ?_)) (by omega)
  have iu := comp i u
  exact body iu γ (extra B (extra A gn)) guardG (t.below guardG) (get List.mem_cons_self)

theorem byNewSingleton (pairs : Order.pairLaw n ∈ Γ)
    (lo : Order.Compose.Rank.Layer Γ γ) (hi : Order.Compose.Rank.Layer Γ ν)
    (gn : Pf Γ (.mem γ ν) 24) (left : Pf Γ (inLevelF l γ) 24)
    (s : depth Q ≤ 4000)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ v, Pf Δ (doubleton (f l) (f l) v) 24 → Pf Δ (inLevelF v (f ν)) 24 →
        Pf Δ (rename f Q) d) :
    Pf Γ Q (max d (2^100)+1600) := by
  refine pad (openAt (Q:=Q) (e:=max d (2^100)+1450) (Order.make pairs l l)
    (of_decide_eq_true rfl) (s.trans (by decide)) ?_) (by omega)
  intro Δ i p
  have inside := Order.Compose.Rank.doubleRank (lo.map i) (hi.map i) (carry i gn) (pad p (by decide))
    (Order.Compose.Rank.carryIn i left) (Order.Compose.Rank.carryIn i left)
  let A := inLevelF 0 ν.succ
  have iu := comp i (plusHyp Δ A)
  refine pad (citeFact (e:=d) inside ((dep_in ..).trans (by decide))
    (by rw [depth_rename]; exact s) ?_) (by omega)
  exact body iu 0 (extra A (pad p (by decide))) (get List.mem_cons_self)

end Total

end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeTotalPairSingle

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeTotalNameLabel
section



/-! # The image of a raw label stays in its given level -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Total

open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry comp)
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (inLevelF dep_in)
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)
open Order.Compose (Goal done Hit renIn)
open Decide
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {G T M H F x y z v w u a b p q r s : Fin n} {t : Target}
    {P Q : HF.Formula n} {ν α β γ δ ρ : Fin n}

open Order.Compose (trans)
open Order.Compose.Rank (Layer carryIn)

/-- Rebuild a singleton in level γ over an image in the same lower
level ρ as its original point. The recursive graph is needed only at ρ. -/
private theorem moveSingleton (a : CheckRank.Frame Γ b M) (gb : Pf Γ (.mem γ b) 24)
    (hi : Layer Γ ν) (gn : Pf Γ (.mem γ ν) 512) (pairs : Order.pairLaw n ∈ Γ)
    (recF : Below Γ F ν) (l : Pf Γ (inLevelF r γ) 24) (o : Pf Γ (doubleton p p r) 0) :
    Pf Γ (labelImage F γ r) (2^190+1548) := by
  refine byLowerSingleton (d:=2^190+48) (l:=p) a gb l (pad o (by decide))
    ((labelImageSize ..).trans (by decide)) ?_
  intro m Δ f i ρ rg _ lo hp
  rw [renLabelImage]
  have rn := trans (hi.map i).ordinal (t:=f γ) (carry i gn) rg
  have h := recF i ρ (f p) (pad rn (by decide)) (pad hp (by decide))
  refine byValue (d:=2^100+1600) h ((labelImageSize ..).trans (by decide)) ?_
  intro j Θ g k q hq e
  rw [renLabelImage]
  have ik := comp i k
  refine byNewSingleton (d:=148) (Graph.carryPair ik pairs) (lo.map k)
    ((a.below gb).map ik) (carry k rg) hq ((labelImageSize ..).trans (by decide)) ?_
  intro n' Ξ σ u s tag level
  rw [renLabelImage]
  exact labelIntro level (singletonLabel (p:=σ (g (f p))) (q:=σ q) (r:=σ (g (f r)))
    (F:=σ (g (f F))) (carry (comp ik u) o) tag (carry u e))

/-- The fallback alternative leaves a nonsingleton label unchanged. -/
theorem atLabel (a : CheckRank.Frame Γ b M) (gb : Pf Γ (.mem γ b) 24)
    (hi : Layer Γ ν) (gn : Pf Γ (.mem γ ν) 512) (pairs : Order.pairLaw n ∈ Γ)
    (recF : Below Γ F ν) (l : Pf Γ (inLevelF r γ) 24) :
    Pf Γ (labelImage F γ r) (2^190+1616) := by
  let A := ex (doubleton 0 0 r.succ)
  refine byShape (d:=2^190+1596) (e:=64) A (of_decide_eq_true rfl)
    ((labelImageSize ..).trans (by decide)) ?_ ?_
  · have h : Pf (A :: Γ) A 0 := get List.mem_cons_self
    refine openAt (e:=2^190+1548) h (of_decide_eq_true rfl)
      ((labelImageSize ..).trans (by decide)) ?_
    intro Δ i o
    rw [renLabelImage]
    have j := comp (plusHyp Γ A) i
    exact moveSingleton (p:=0) (r:=r.succ) (γ:=γ.succ) (a.map j) (carry j gb)
      (hi.map j) (carry j gn) (Graph.carryPair j pairs) (recF.map j) (carryIn j l) o
  · exact labelIntro (extra _ l) (fixedLabel (F:=F) (r:=r) (a.ground.equality.push _)
      (get List.mem_cons_self))

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Total
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeTotalNameLabel

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeTotalName
section


/-! # Rank preserving witnesses for the name action -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Total

open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry comp)
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (inLevelF dep_in)
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)
open Order.Compose (Goal done Hit renIn)
open Decide
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {G T M H F x y z v w u a b p q r s : Fin n} {t : Target}
    {P Q : HF.Formula n} {ν α β γ δ ρ : Fin n}

open Order.Compose (trans)
open Order.Compose.Rank (Layer carryIn)
open private isPair from Hub.CodePermutationStep

/-- The two components come from independent graphs. Preserve the two
intermediate ordinals from the original pair when constructing the new one. -/
private theorem assembleName (pairs : Order.pairLaw n ∈ Γ)
    (lo : Layer Γ γ) (mid : Layer Γ δ) (hi : Layer Γ ν)
    (gd : Pf Γ (.mem γ δ) 24) (dn : Pf Γ (.mem δ ν) 24)
    (o : Pf Γ (ordered u r v) 0) (left : Pf Γ (value H γ u) (2^190))
    (right : Pf Γ (labelImage F γ r) (2^190+1616)) :
    Pf Γ (image .name H F ν v) (2^190+1712) := by
  refine byValue (d:=2^190+1664) left ((imageSize ..).trans (by decide)) ?_
  intro m Δ f i x lx ux
  rw [renImage]
  have h := carry i right
  rw [renLabelImage] at h
  refine byLabel (d:=2^100+1600) h ((imageSize ..).trans (by decide)) ?_
  intro j Θ g k y ly ry
  rw [renImage]
  have ik := comp i k
  have lx' := carryIn k lx
  refine byNewPair (d:=196) (Graph.carryPair ik pairs) (lo.map ik) (mid.map ik)
    (hi.map ik) (carry ik gd) (carry ik dn) lx' ly
    ((imageSize ..).trans (by decide)) ?_
  intro n' Ξ σ t w tag level
  rw [renImage]
  have i' := comp ik t
  have k' := comp k t
  have e := carry k' ux
  rw [Graph.entryEq] at e
  have l := carry t ry
  rw [renLabel] at l
  exact imageIntro level (nameMatchIntro (u:=σ (g (f u))) (r:=σ (g (f r)))
    (v:=σ (g (f v))) (a:=σ (g x)) (s:=σ y) (w:=w) (carry i' o) tag e l)

/-- The recursive name argument uses γ itself. A singleton label uses
an ordinal strictly below γ. Both are strictly below the given ν. -/
private theorem pairImage (a : CheckRank.Frame Γ b M) (nb : Pf Γ (.mem ν b) 24)
    (pairs : Order.pairLaw n ∈ Γ) (recH : Below Γ H ν) (recF : Below Γ F ν)
    (l : Pf Γ (inLevelF v ν) 24) (o : Pf Γ (ordered u r v) 0) :
    Pf Γ (image .name H F ν v) (2^190+3212) := by
  refine byLowerPair (d:=2^190+1712) (l:=u) (r:=r) a nb l (pad o (by decide))
    ((imageSize ..).trans (by decide)) ?_
  intro m Δ f i γ δ gd dn gb _ lo mid lu lr
  rw [renImage]
  have hi := (a.below nb).map i
  have gn := trans hi.ordinal dn gd
  have left := recH i γ (f u) (pad gn (by decide)) (pad lu (by decide))
  have right := atLabel (a.map i) gb hi (pad gn (by decide)) (Graph.carryPair i pairs)
    (recF.map i) lr
  exact assembleName (Graph.carryPair i pairs) lo mid hi gd dn
    (u:=f u) (r:=f r) (v:=f v) (carry i o) left right

theorem nameCost (a : CheckRank.Frame Γ b M) (nb : Pf Γ (.mem ν b) 24)
    (pairs : Order.pairLaw n ∈ Γ) (recH : Below Γ H ν) (recF : Below Γ F ν)
    (l : Pf Γ (inLevelF v ν) 24) : Pf Γ (image .name H F ν v) (2^190+3328) := by
  refine byShape (d:=2^190+3308) (e:=64) (isPair v) (of_decide_eq_true rfl)
    ((imageSize ..).trans (by decide)) ?_ ?_
  · have h : Pf (isPair v :: Γ) (isPair v) 0 := get List.mem_cons_self
    refine openPair (e:=2^190+3212) h (of_decide_eq_true rfl)
      ((imageSize ..).trans (by decide)) ?_
    intro Θ i o
    rw [renImage]
    have j := comp (plusHyp Γ (isPair v)) i
    have ll := carryIn j l
    exact pairImage (u:=1) (r:=0) (v:=v.succ.succ) (a.map j) (carry j nb)
      (Graph.carryPair j pairs) (recH.map j) (recF.map j) ll o
  · exact imageIntro (extra _ l) (fixedNonpair (H:=H) (F:=F) (v:=v)
      (a.ground.equality.push _) (get List.mem_cons_self))

/-- Totality for an individual member of an arbitrary set. The two
recursive graph hypotheses are used only at earlier levels. -/
theorem name (a : CheckRank.Frame Γ b M) (nb : Pf Γ (.mem ν b) 24)
    (pairs : Order.pairLaw n ∈ Γ) (recH : Below Γ H ν) (recF : Below Γ F ν)
    (l : Pf Γ (inLevelF v ν) 24) : Pf Γ (image .name H F ν v) (2^230) :=
  pad (nameCost a nb pairs recH recF l) (by decide)

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Total
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeTotalName

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeTotalBoth
section




/-! # Preserving the high level for both actions -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (iffF)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {G T M x y z v w u a b p q : Fin n} {t : Target}
    {P Q R : HF.Formula n}
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)

namespace Total
open GraphKit.Orders (inLevelF dep_in)
open Order.Compose (Goal done Hit renIn)
open Order.Compose.Rank (Layer)
open Decide
variable {ν α β : Fin n}
variable {H F S : Fin n}

def rule (t : Target) : GroundRules.Rule :=
  GroundRules.Rule.separate (imagePredicate t) (by decide) (imageDepth t)

def rules := [inductRule, rule .condition, rule .name]

def conclusion (F H b : Fin n) := andF (atLevel F b) (atLevel H b)

theorem conclusionSmall (F H b : Fin n) : depth (conclusion F H b) ≤ 80 := by
  have := atSize F b
  have := atSize H b
  rw [conclusion,depth_and]
  omega

theorem carryConclusion (i : Force.extend f Γ Δ) (h : Pf Γ (conclusion F H b) d) :
    Pf Δ (conclusion (f F) (f H) (f b)) d := by
  have u := carry i h
  rw [conclusion,Line.rename_and,renAt,renAt] at u
  exact u

private theorem applyName (a : CheckRank.Frame Γ b M) (p : Pf Γ (Reverse.pairClosure M) 0)
    (pair : Order.pairLaw n ∈ Γ) (h : Pf Γ (graph .name H M F) 0)
    (paid : GroundRules.Ready Γ rules) (prev : Pf Γ (previous F b b) 0) :
    Pf Γ (atLevel H b) (2^234+69) := by
  have k : Inputs Γ .name b M H F := by
    refine ⟨a,h,p,pair,paid (rule .name) (.tail _ (.tail _ (.head _))),?_⟩
    intro m Δ f i ν nb r v l
    have g := carry i prev
    rw [renPrev] at g
    have u := a.map i
    exact name u nb (Graph.carryPair i pair) r (usePrev g u.layer u nb nb) l
  exact k.top (paid inductRule (.head _))

/-- Cut the whole first induction into the second. Singleton labels
can request an image at any smaller level, even on a malformed name. -/
private theorem combine (a : CheckRank.Frame Γ b M) (p : Pf Γ (Reverse.pairClosure M) 0)
    (pair : Order.pairLaw n ∈ Γ) (sw : Swaps Γ S)
    (c : Pf Γ (graph .condition F M S) 0) (h : Pf Γ (graph .name H M F) 0)
    (paid : GroundRules.Ready Γ rules) : Pf Γ (conclusion F H b) (2^234+99) := by
  have k : Inputs Γ .condition b M F S := by
    refine ⟨a,c,p,pair,paid (rule .condition) (.tail _ (.head _)),?_⟩
    intro m Δ f i ν nb r v l
    exact condition (a.map i) nb (Graph.carryPair i pair) (sw.map i) r l
  let X := allLevels F b
  let P := previous F b b
  have i := Force.addContext Γ X
  have j := Force.addContext (X :: Γ) P
  have z := comp i j
  have prior : Pf (P :: X :: Γ) (previous F b b) 0 := get List.mem_cons_self
  have first := (k.map z).atStage (Stage.top (a.map z)) prior
  have second := applyName (a.map z) (extra P (extra X p)) (.tail _ (.tail _ pair))
    (extra P (extra X h)) (paid.map z) prior
  have dep := conclusionSmall F H b
  have r : Pf (P :: X :: Γ) (conclusion F H b) (2^234+93) :=
    (done first).leftRight (done second) (dep.trans (by decide))
  have prev := topPrior (get (Γ:=X :: Γ) (u:=allLevels F b) List.mem_cons_self)
  have u := cite prev ((prevSize ..).trans (by decide)) (dep.trans (by decide)) r
  exact cite (k.induction (paid inductRule (.head _))) ((allSize ..).trans (by decide))
    (dep.trans (by decide)) u

theorem both (a : CheckRank.Frame Γ b M) (pair : Order.pairLaw n ∈ Γ)
    (e : Pf Γ (ex (empty 0)) 512) (sw : Swaps Γ S)
    (c : Pf Γ (graph .condition F M S) 0) (h : Pf Γ (graph .name H M F) 0)
    (paid : GroundRules.Ready Γ rules) : Pf Γ (conclusion F H b) (2^234+102) := by
  let P := Reverse.pairClosure M
  have i := Force.addContext Γ P
  have d := combine (a.map i) (get List.mem_cons_self) (.tail _ pair) (sw.map i)
    (extra P c) (extra P h) (paid.map i)
  exact cite (Reverse.pairClosureOf a pair e) (of_decide_eq_true rfl)
    ((conclusionSmall ..).trans (by decide)) d

end Total
end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeTotalBoth

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryKit
section


/-! # Local readings of the two graphs at the upper level

The graph on conditions and the graph on names both act on the
whole level. In particular an entry need not be a clean name.
All costs here concern uses after the graph laws have been proved.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open GraphKit (depth)
open SetArithmetic (rename)
variable {n m r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p q x y a b J B M g G F H : Fin n}
    {σ τ : Fin r → Fin n}

/-- The three properties needed from a graph of an involution. -/
structure Perm (Γ : List (HF.Formula n)) (M J : Fin n) : Prop where
  ends : ∀ {x y}, Pf Γ (entry J x y) 512 →
    Pf Γ (.mem x M) (2^230) ∧ Pf Γ (.mem y M) (2^230)
  back : ∀ {x y}, Pf Γ (entry J x y) 512 → Pf Γ (entry J y x) (2^230)
  total : ∀ {x}, Pf Γ (.mem x M) 512 → Pf Γ (ex (entry J.succ x.succ 0)) (2^230)

structure Local (Γ : List (HF.Formula n)) (w : Site n) (M F H : Fin n) : Prop where
  conditions : Perm Γ M F
  names : Perm Γ M H
  low : ∀ {p}, Pf Γ (Force.valid w p) 512 → Pf Γ (.mem p M) (2^230)
  live : ∀ {x}, Pf Γ (Force.named w x) 512 → Pf Γ (.mem x M) (2^230)
  valid : ∀ {p q}, Pf Γ (entry F p q) 512 → Pf Γ (Force.valid w p) 512 →
    Pf Γ (Force.valid w q) (2^230)
  named : ∀ {x y}, Pf Γ (entry H x y) 512 → Pf Γ (Force.named w x) 512 →
    Pf Γ (Force.named w y) (2^230)
  edge : ∀ {p q t u}, Pf Γ (entry F p q) 512 → Pf Γ (entry F t u) 512 →
    Pf Γ (Force.valid w p) 512 → Pf Γ (Force.valid w q) 512 →
    Pf Γ (Force.edge w p t) 512 → Pf Γ (Force.edge w q u) (2^230)
  active : ∀ {p q x a y b}, Pf Γ (entry F p q) 512 → Pf Γ (entry H x a) 512 →
    Pf Γ (entry H y b) 512 → Pf Γ (Force.valid w p) 512 → Pf Γ (Force.valid w q) 512 →
    Pf Γ (Atoms.EqLogic.active w p x y) 512 → Pf Γ (Atoms.EqLogic.active w q a b) (2^230)

def Laws (Γ : List (HF.Formula n)) (w : Site n) (M F H : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    Local Δ (w.map f) (f M) (f F) (f H)

theorem Laws.here (h : Laws Γ w M F H) : Local Γ w M F H := h (sameContext Γ)

theorem Laws.map (h : Laws Γ w M F H) (i : Force.extend f Γ Δ) :
    Laws Δ (w.map f) (f M) (f F) (f H) := fun j => h (comp i j)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryKit

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryPure
section




/-! # A single pure set sentence for two actions at one refinement

F acts on conditions and H on arbitrary entries of the upper level.
The fixedness assertion covers the entire smaller level, so none
of the five parameters in the translation occurs in this sentence. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open GraphKit (depth_rename depth_ex)
open GraphKit (depth)
open SetArithmetic (rename)
variable {n m r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p q x y a b t u J B M g G F H : Fin n}
    {σ τ : Fin r → Fin n}
variable {d e : Nat} {X P : HF.Formula n}
open Order.Compose (Hit)
variable {L D z : Fin n}

def pairsOn (M J : Fin n) : HF.Formula n :=
  andF (.all ((HF.Formula.mem 0 M.succ).imp (ex (entry J.succ.succ 1 0))))
    (.all (.all ((entry J.succ.succ 1 0).imp
      (andF (.mem 1 M.succ.succ) (andF (.mem 0 M.succ.succ) (entry J.succ.succ 0 1))))))

def preserves (M J D : Fin n) : HF.Formula n :=
  andF (.all ((HF.Formula.mem 0 D.succ).imp (.mem 0 M.succ)))
    (.all (.all ((entry J.succ.succ 1 0).imp
      ((HF.Formula.mem 1 D.succ.succ).imp (.mem 0 D.succ.succ)))))

def fixes (H L : Fin n) : HF.Formula n :=
  .all ((HF.Formula.mem 0 L.succ).imp (entry H.succ 0 0))

def preservesOrder (w : Site n) (F : Fin n) : HF.Formula n :=
  let F' := Prepared.shiftSlots n 4 F
  let W := (w.map (Prepared.shiftSlots n 4))
  .all (.all (.all (.all ((entry F' 3 2).imp
      ((entry F' 1 0).imp
      ((Force.valid W 3).imp
      ((Force.valid W 2).imp
      ((edge W 3 1).imp
      (edge W 2 0)))))))))

def preservesActive (w : Site n) (F H : Fin n) : HF.Formula n :=
  let F' := Prepared.shiftSlots n 6 F
  let H' := Prepared.shiftSlots n 6 H
  let W := (w.map (Prepared.shiftSlots n 6))
  .all (.all (.all (.all (.all (.all ((entry F' 5 4).imp
      ((entry H' 3 2).imp
      ((entry H' 1 0).imp
      ((Force.valid W 5).imp
      ((Force.valid W 4).imp
      ((Atoms.EqLogic.active W 5 3 1).imp
      (Atoms.EqLogic.active W 4 2 0))))))))))))

def rules (w : Site n) (M F H : Fin n) : HF.Formula n :=
  andF (pairsOn M F) (andF (pairsOn M H)
    (andF (preserves M F w.carrier) (andF (preserves M H w.names)
      (andF (preservesOrder w F) (preservesActive w F H)))))

def jointFacts (w : Site n) (M L p t F H q z : Fin n) : HF.Formula n :=
  andF (entry F p q) (andF (Force.valid w q) (andF (Force.valid w z)
    (andF (edge w z q) (andF (edge w z t)
      (andF (fixes H L) (rules w M F H))))))

def witnesses (w : Site n) (M L p t : Fin n) : HF.Formula n :=
  let v := Prepared.shiftSlots n 4
  Prepared.telescope n 4 (jointFacts (w.map v) (v M) (v L) (v p) (v t) 3 2 1 0)

private theorem ent (J x y : Fin n) : depth (entry J x y) = 24 := rfl

theorem factsSize (w : Site n) (M L p t F H q z : Fin n) :
    depth (jointFacts w M L p t F H q z) ≤ 430 := by
  let W := w.map (Prepared.shiftSlots n 6)
  have h := Atoms.EqLogic.activeDepth W 5 3 1
  have k := Atoms.EqLogic.activeDepth W 4 2 0
  unfold W at h k
  simp only [jointFacts,rules,pairsOn,preserves,preservesOrder,preservesActive,fixes,
    edge,Force.valid,GraphKit.depth_and,depth_ex,ent,depth]
  omega

theorem witnessesPrice (w : Site n) (M L p t : Fin n) :
    price (witnesses w M L p t) + 64 ≤ K := by
  let v := Prepared.shiftSlots n 4
  have h := factsSize (w.map v) (v M) (v L) (v p) (v t) 3 2 1 0
  unfold v at h
  simp only [witnesses,price,Prepared.telescopeDepth,K]
  omega

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryPure

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryUse
section


/-! # Projecting both graph laws from the same four witnesses -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open GraphKit (depth_rename depth_ex)
open GraphKit (depth)
open SetArithmetic (rename)
variable {n m r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p q x y a b t u J B M g G F H : Fin n}
    {σ τ : Fin r → Fin n}
variable {d e : Nat} {X P : HF.Formula n}
open Order.Compose (Hit)
variable {L D z : Fin n}

open private renameId from Hub.CodeSetBlock

/-- Keep a single substitution through all the universal eliminations. -/
private theorem stepAt {k : Nat} {u : HF.Formula (k+1)} {v : Fin k → Fin n}
    (a : Hit Γ (rename v (.all u)) d) (x : Fin n) :
    Hit Γ (rename (Fin.cases x v) u) (d+2) := by
  have t := a.size
  rw [depth_rename] at t
  refine ⟨a.pf.specialise x ?_,?_⟩
  · unfold price K
    omega
  · rw [depth_rename]
    rw [depth] at t
    omega

private theorem twoAt {u : HF.Formula (n+2)}
    (h : Hit Γ (.all (.all u)) d) (p q : Fin n) :
    Hit Γ (rename (Fin.cases q (Fin.cases p id)) u) (d+4) := by
  have a : Hit Γ (rename id (.all (.all u))) d := by rwa [renameId]
  exact stepAt (stepAt a p) q

private theorem fourAt {u : HF.Formula (n+4)}
    (h : Hit Γ (.all (.all (.all (.all u)))) d) (p q t z : Fin n) :
    Hit Γ (rename (Fin.cases z (Fin.cases t (Fin.cases q (Fin.cases p id)))) u) (d+8) := by
  have a : Hit Γ (rename id (.all (.all (.all (.all u))))) d := by rwa [renameId]
  exact stepAt (stepAt (stepAt (stepAt a p) q) t) z

private theorem sixAt {u : HF.Formula (n+6)}
    (h : Hit Γ (.all (.all (.all (.all (.all (.all u)))))) d) (p q x a y b : Fin n) :
    Hit Γ (rename (Fin.cases b (Fin.cases y (Fin.cases a (Fin.cases x
      (Fin.cases q (Fin.cases p id)))))) u) (d+12) := by
  exact stepAt (stepAt (fourAt h p q x a) y) b

theorem bounds (h : Hit Γ (pairsOn M J) d) (l : d ≤ 320)
    (a : Pf Γ (entry J x y) 512) : Swap Γ M J x y := by
  have u : Hit Γ (andF (.mem x M) (andF (.mem y M) (entry J y x)))
      (max (d+24+4) 512+1) := (twoAt h.right x y).ap a
  exact ⟨pad u.left.pf (by omega), pad u.right.left.pf (by omega),
    pad a (by decide), pad u.right.right.pf (by omega)⟩

theorem permOn (h : Hit Γ (pairsOn M J) d) (l : d ≤ 320) : Perm Γ M J where
  ends := fun a => ⟨pad (bounds h l a).left (by decide),pad (bounds h l a).right (by decide)⟩
  back := fun a => pad (bounds h l a).back (by decide)
  total := by
    intro x a
    exact pad ((h.left.atSlot x).ap a).pf (by omega)

theorem fixAt (h : Hit Γ (fixes J L) d) (l : d ≤ 320)
    (a : Pf Γ (.mem x L) 0) : Pf Γ (entry J x x) 512 :=
  pad ((h.atSlot x).ap a).pf (by omega)

theorem useRules (h : Hit Γ (rules w M F H) 144) : Local Γ w M F H := by
  have c := h.right.right.left
  have n := h.right.right.right.left
  refine ⟨permOn h.left (by decide), permOn h.right.left (by decide), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p a
    exact pad ((c.left.atSlot p).ap a).pf (by decide)
  · intro x a
    exact pad ((n.left.atSlot x).ap a).pf (by decide)
  · intro p q a b
    exact pad (((twoAt c.right p q).ap a).ap b).pf (by decide)
  · intro x y a b
    exact pad (((twoAt n.right x y).ap a).ap b).pf (by decide)
  · intro p q t u a b v hq k
    have u' := h.right.right.right.right.left
    have r := fourAt u' p q t u
    exact pad (((((r.ap a).ap b).ap v).ap hq).ap k).pf (by decide)
  · intro p q x a y b i j k v hq c'
    have u := h.right.right.right.right.right
    have r := sixAt u p q x a y b
    exact pad ((((((r.ap i).ap j).ap k).ap v).ap hq).ap c').pf (by decide)

theorem allRules (h : Hit Γ (rules w M F H) 144) : Laws Γ w M F H := by
  intro m Δ f i
  exact useRules (h.map i)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryUse

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryRead
section


/-! # Reading a graph at a previously bounded argument

The lookup exposes one new slot x. Its entry from y is a hypothesis.
The two endpoint bounds and the reverse entry follow from this very
hypothesis and are discharged locally. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open GraphKit (depth_rename depth_ex)
open GraphKit (depth)
open SetArithmetic (rename)
variable {n m r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p q x y a b t u J B M g G F H : Fin n}
    {σ τ : Fin r → Fin n}
variable {d e : Nat} {X P : HF.Formula n}

theorem retain (a : Pf Γ P e) (small : depth P ≤ 40000) (bound : depth X ≤ 40000)
    (l : e ≤ d) (go : ∀ {Δ}, Force.extend id Γ Δ → Pf Δ P 512 → Pf Δ X d) :
    Pf Γ X (d+3) := by
  have k := go (addContext Γ P) (get List.mem_cons_self)
  apply (a.cut k).enlarge _ (by omega)
  simp only [K,price,depth]; omega

private theorem openPair (a : Perm Γ M J) (h : Pf Γ (entry J y x) 512)
    (s : depth X ≤ 40000) (l : 2^230 ≤ d)
    (go : ∀ {Δ}, Force.extend id Γ Δ → Swap Δ M J x y → Pf Δ X d) :
    Pf Γ X (d+9) := by
  have ends := a.ends h
  apply retain (d:=d+6) ends.2 (of_decide_eq_true rfl) s (by omega)
  intro Δ i left
  apply retain (d:=d+3) (carry i ends.1) (of_decide_eq_true rfl) s (by omega)
  intro Θ j right
  have e := comp i j
  apply retain (d:=d) (carry e (a.back h)) (of_decide_eq_true rfl) s l
  intro Λ k fwd
  have t := comp e k
  exact go t ⟨pad (carry (comp j k) left) (by decide),pad (carry k right) (by decide),
    pad fwd (by decide),pad (carry t h) (by decide)⟩

theorem readGraph
    (h : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → Perm Δ (f M) (f J))
    (u : Pf Γ (.mem y M) (2^230)) (s : depth X ≤ 40000) (l : 2^230+3 ≤ d)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ x, Swap Δ (f M) (f J) x (f y) → Pf Δ (entry (f J) (f y) x) 512 →
        Pf Δ (rename f X) d) : Pf Γ X (d+57) := by
  have cover : Pf Γ (ex (entry J.succ y.succ 0)) (2^230+3) := by
    apply retain (d:=2^230) u (of_decide_eq_true rfl) (of_decide_eq_true rfl) le_rfl
    intro Δ i a
    exact (h i).total a
  let P := entry J.succ y.succ 0
  have i := Order.added P Γ
  have a : Pf (P :: Γ.map (rename Fin.succ)) P 512 := get List.mem_cons_self
  have b : Pf (P :: Γ.map (rename Fin.succ)) (rename Fin.succ X) (d+9) := by
    apply openPair (h i) a (by rw [depth_rename]; exact s) (by omega)
    intro Δ j k
    exact go (comp i j) 0 k (carry j a)
  exact pad (cover.exE b (of_decide_eq_true rfl)
    (by unfold price K; omega)) (by omega)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryRead

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryVisit
section


/-! # Lifting a name or a refinement at the present assignment -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open GraphKit (depth_rename depth_ex)
open GraphKit (depth)
open SetArithmetic (rename)
variable {n m r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p q x y a b t u J B M g G F H : Fin n}
    {σ τ : Fin r → Fin n}
variable {d e : Nat} {X P : HF.Formula n}

theorem visitName (h : Laws Γ w M F H) (vy : Pf Γ (named w y) 512)
    (s : depth X ≤ 40000) (l : 32*T ≤ d)
    (go : ∀ {k} {Θ : List (HF.Formula k)} {g : Fin n → Fin k}, Force.extend g Γ Θ →
      ∀ x, Pf Θ (named (w.map g) x) 512 →
      Swap Θ (g M) (g H) x (g y) → Pf Θ (rename g X) d) : Pf Γ X (d+2^218) := by
  refine pad (readGraph (d:=d+3) (J:=H) (fun i => (h i).names) ((Laws.here h).live vy)
    s (by unfold T at l; omega) ?_) (by omega)
  intro m Δ f i x k j
  have t := (h i).named j (Foundation.carryName i vy)
  apply retain (d:=d) t (of_decide_eq_true rfl) (by rw [depth_rename]; exact s)
    (by unfold T at l; omega)
  intro Θ z v
  have useAt := comp i z
  exact go useAt x v (k.map z)

theorem visitBelow (h : Laws Γ w M F H) (op : Swap Γ M F p q)
    (vt : Pf Γ (Force.valid w t) 512) (tq : Pf Γ (edge w t q) 512)
    (s : depth X ≤ 40000) (l : 32*T ≤ d)
    (go : ∀ {k} {Θ : List (HF.Formula k)} {g : Fin n → Fin k}, Force.extend g Γ Θ →
      ∀ u, Pf Θ (Force.valid (w.map g) u) 512 →
      Pf Θ (edge (w.map g) u (g p)) 512 →
      Swap Θ (g M) (g F) u (g t) → Pf Θ (rename g X) d) : Pf Γ X (d+2^218) := by
  refine pad (readGraph (d:=d+9) (J:=F) (fun i => (h i).conditions)
    ((Laws.here h).low vt) s (by unfold T at l; omega) ?_) (by omega)
  intro m Δ f i u k j
  have sm : depth (rename f X) ≤ 40000 := by rw [depth_rename]; exact s
  have v := (h i).valid j (carryValid i vt)
  have b := (op.map i).back
  apply retain (d:=d+6) b (of_decide_eq_true rfl) sm (by unfold T at l; omega)
  intro Θ z back
  apply retain (d:=d+3) (carryValid z v) (of_decide_eq_true rfl) sm (by unfold T at l; omega)
  intro Λ a vu
  have e := comp z a
  have lift := comp i e
  have ed := (h lift).edge (carry e j) (carry a back) (carryValid lift vt) vu (carryEdge lift tq)
  apply retain (d:=d) ed (of_decide_eq_true rfl) sm (by unfold T at l; omega)
  intro Ξ z' up
  have useAt := comp lift z'
  have su := carryValid z' vu
  have paired := k.map (comp e z')
  exact go useAt u su up paired

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryVisit

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryOperate
section


/-! # Recovering the local action from the graph laws

Cut the three forward entries before transporting an active child.
The same graph laws lift lower conditions and names by a separate
existential lookup for each operand. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open GraphKit (depth_rename depth_ex)
open GraphKit (depth)
open SetArithmetic (rename)
variable {n m r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p q x y a b t u J B M g G F H : Fin n}
    {σ τ : Fin r → Fin n}
variable {d e : Nat} {X P : HF.Formula n}

theorem transportChild (h : Laws Γ w M F H)
    (cp : Swap Γ M F p q) (cx : Swap Γ M H x a) (cy : Swap Γ M H y b)
    (vp : Pf Γ (Force.valid w p) 512) (vq : Pf Γ (Force.valid w q) 512) :
    Pf Γ ((Atoms.EqLogic.active w p x y).imp (Atoms.EqLogic.active w q a b)) (32*T) := by
  have l := Atoms.EqLogic.activeDepth w p x y
  have r := Atoms.EqLogic.activeDepth w q a b
  let A := Atoms.EqLogic.active w p x y
  let Z := Atoms.EqLogic.active w q a b
  have s : depth Z ≤ 40000 := r.trans (by decide)
  have i := addContext Γ A
  have h' : Pf (A :: Γ) A 512 := get List.mem_cons_self
  have u : Pf (A :: Γ) Z (2^230+9) := by
    apply retain (d:=2^230+6) (cp.map i).forward (of_decide_eq_true rfl) s (by decide)
    intro Δ j p'
    have e := comp i j
    apply retain (d:=2^230+3) (cx.map e).forward (of_decide_eq_true rfl) s (by decide)
    intro Θ k x'
    apply retain (d:=2^230) (cy.map (comp e k)).forward (of_decide_eq_true rfl) s (by decide)
    intro Λ g y'
    have z := comp k g
    have u := comp j z
    have v := comp i u
    exact (h v).active (carry z p') (carry g x') y' (carryValid v vp) (carryValid v vq)
      (Atoms.EqLogic.carryActive u h')
  apply u.impI.enlarge _ (by decide)
  simp only [K,price,A,Z,depth]; omega

theorem operate (h : Laws Γ w M F H) (lift : Side Γ w M F H) :
    Action Γ w M F H where
  side := lift
  child := by
    intro m Δ f i p q x a y b cp cx cy vp vq
    exact transportChild (Laws.map h i) cp cx cy vp vq
  below := by
    intro m d Δ f i p q t cp _ _ vt tq X s l go
    exact visitBelow (Laws.map h i) cp vt tq s l go
  name := by
    intro m d Δ f i y vy X s l go
    exact visitName (Laws.map h i) vy s l go

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryOperate

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryOpen
section




/-! # Discharging the four witnesses after the common refinement test -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open GraphKit (depth_rename depth_ex)
open GraphKit (depth)
open SetArithmetic (rename)
variable {n m r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p q x y a b t u J B M g G F H : Fin n}
    {σ τ : Fin r → Fin n}
variable {d e : Nat} {X P : HF.Formula n}
open Order.Compose (Hit)
variable {L D z : Fin n}

theorem temporaryBounds (σ : Fin r → Fin n)
    (inside : ∀ i, Pf Γ (.mem (σ i) L) (2^120))
    (body : ∀ {Ξ : List (HF.Formula n)}, Force.extend id Γ Ξ →
      (∀ i, Pf Ξ (.mem (σ i) L) 0) → Pf Ξ .bot d) :
    Pf Γ .bot (2^120+d) := by
  let B := List.ofFn (fun i => HF.Formula.mem (σ i) L)
  have i : Force.extend id Γ (B ++ Γ) :=
    Atoms.EqLogic.keep (fun _ r => List.mem_append.mpr (.inr r))
  have e := body i (fun j => get (List.mem_append.mpr (.inl (List.mem_ofFn.mpr ⟨j,rfl⟩))))
  apply e.supplyAll le_rfl
  intro u hu
  rcases List.mem_append.mp hu with h | h
  · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h
    exact inside j
  exact get h

def Produce (Γ : List (HF.Formula n)) (w : Site n) (M L p q : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ t, Pf Δ (Force.valid (w.map f) t) 512 → Pf Δ (edge (w.map f) t (f q)) 512 →
    Pf Δ (witnesses (w.map f) (f M) (f L) (f p) t) (36*T)

theorem withWitnesses (a : Pf Γ (witnesses w M L p t) (36*T))
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ F H q z, Hit Δ (jointFacts (w.map f) (f M) (f L) (f p) (f t) F H q z) 0 →
        Pf Δ .bot (36*T+20000)) : Pf Γ .bot (36*T+20200) := by
  let v := Prepared.shiftSlots n 4
  let P := jointFacts (w.map v) (v M) (v L) (v p) (v t) 3 2 1 0
  have i : Force.extend v Γ (P :: Γ.map (rename v)) :=
    fun _ h => .tail _ (List.mem_map_of_mem h)
  have h := body i 3 2 1 0 ⟨get List.mem_cons_self,factsSize ..⟩
  exact pad (Prepared.openBlock (n:=n) (m:=4) (u:=P) (v:=.bot)
    a h (witnessesPrice ..) (of_decide_eq_true rfl)) (by decide)

theorem produceWith
    (action : ∀ {k} {Θ : List (HF.Formula k)} {f : Fin n → Fin k}, Force.extend f Γ Θ →
      ∀ F H, Laws Θ (w.map f) (f M) F H → Action Θ (w.map f) (f M) F H)
    (s : Produce Γ w M L p q) (old : ∀ i, Pf Γ (.mem (σ i) L) (2^120)) :
    Compatible Γ w M p q σ := by
  intro m Δ f i t vt tq go
  apply pad (d:=2^120+(36*T+20200)) _ (by decide)
  apply temporaryBounds (L:=f L) (f ∘ σ) (fun j => carry i (old j))
  intro Ξ j small
  apply withWitnesses (s (comp i j) t (carryValid j vt) (carryEdge j tq))
  intro k Θ g h F H p' z a
  have pair := a.right.right.right.right.right.right
  have e := comp j h
  have z' := a.right.right
  refine go e F H p' z (action (comp i e) F H (allRules pair))
    (bounds pair.left (by decide) (pad a.left.pf (by decide))) ?_
    (pad a.right.left.pf (by decide)) (pad z'.left.pf (by decide))
    (pad z'.right.left.pf (by decide)) (pad z'.right.right.left.pf (by decide))
  intro l
  exact bounds pair.right.left (by decide)
    (fixAt a.right.right.right.right.right.left (by decide) (carry h (small l)))

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryOpen

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryLiftBase
section


/-! # Three challenges and a response in one certificate side

The three universal slots carry a refinement, a child and a further
refinement. After the two existential slots the child is at 3, and
the final condition and matching child are at 1 and 0. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF belowF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf Site get ap pad carry comp addContext carryValid T K)
open Decide
open Atoms.EqLogic (carryActive)
open Atoms.Equation (side openOne)
open Order.Compose (Goal Hit done)
open GraphKit (depth)
open SetArithmetic (rename)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p q x y a b B M g G F H : Fin n}
    {l l' r r' u u' v v' s s' J : Fin n}

namespace Lift

abbrev U := 2^230

abbrev lower (w : Site n) (l p : Fin n) := belowF l p w.carrier w.order

def reply (w : Site n) (g r u y : Fin n) :=
  ex (andF (lower (w.map Fin.succ) 0 r.succ)
    (ex (andF (Atoms.EqLogic.active ((w.map Fin.succ).map Fin.succ) 1 0 y.succ.succ)
      (tripleF g.succ.succ 1 u.succ.succ 0))))

theorem renReply (f : Fin n → Fin m) :
    rename f (reply w g r u y) = reply (w.map f) (f g) (f r) (f u) (f y) := rfl

theorem replySize (w : Site n) (g r u y : Fin n) :
    depth (reply w g r u y) ≤ 100 := of_decide_eq_true rfl

theorem firstValid (i : Pf Γ (lower w l p) d) :
    Pf Γ (Force.valid w l) (d+24) := i.left (of_decide_eq_true rfl)

structure Data (Γ : List (HF.Formula n)) (w : Site n) (B M F H g G : Fin n) : Prop where
  setup : Setup Γ w B M
  laws : Laws Γ w M F H
  img : Pf Γ (describe M g F H G) 0

theorem Data.map (t : Data Γ w B M F H g G) (i : Force.extend f Γ Δ) :
    Data Δ (w.map f) (f B) (f M) (f F) (f H) (f g) (f G) :=
  ⟨t.setup.map i,Laws.map t.laws i,carried t.img i⟩

end Lift
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryLiftBase
