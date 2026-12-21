import Hub.CodeSearchAdjoinPatch
import Hub.CodeFamilyCheckFirst
import Hub.CodeFamilyCleanValue
import Hub.CodeRowMPReachModulusOpen
import Hub.ForcingCrossStep
import Hub.ForcingJointCut
import Hub.CodeChainActive
import Hub.CodeSetExtractInput
import Q5Bounds.Choice.AtomicConstruction
import Q5Bounds.Choice.TermRows
import Hub.GraphRank
import Hub.ForcingGraphFirstFrame

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankListing
section




/-! # The name for the small universe

Select the empty-condition tags in Vκ whose first coordinates are live
names at b. In particular every live name in Vκ contributes its tag.
The result is itself a live name at b, by the hereditary row check.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done level)
open Force (Pf K T Site named get ap pad carry comp)
open Decide
open Decide.CheckSeparation (describe takeTest useFilter carryDescription)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {W κ L b M U x y c p : Fin n} {q : HF.Formula n}

open private Family.readTag from Hub.CodeFamilyCleanValue
open private Family.tagSubset from Hub.CodeFamilyCleanValue
open CheckSeparation (tagged taggedDepth)

abbrev Law (w : Site n) (L U : Fin n) := describe .tags L w.names w.names U

private theorem observed (E : Order.EqEnv Γ) (a : Pf Γ (Law w L U) 0)
    (o : Pf Γ (VonNeumannArithmetic.ordered y c p) 24) (mem : Pf Γ (.mem p U) 24) :
    Pf Γ (Family.entryClauses w.carrier w.names y c) 768 := by
  let P := andF (HF.Formula.mem 0 w.names.succ) (Graph.tag 0 p.succ)
  have i := Order.added P Γ
  have h : Pf Γ (tagged w.names p) 51 := takeTest a mem
  have q := Hit.mk h ((taggedDepth ..).le.trans (by decide))
  have t := carry i o
  rw [Graph.orderedEq] at t
  have z := Family.readTag (E.map i) w.carrier.succ (pad q.opened.left.pf (by decide))
    q.opened.right.pf t
  exact q.elim (e:=720) (done z) (of_decide_eq_true rfl)

theorem rows (E : Order.EqEnv Γ) (a : Pf Γ (Law w L U) 0) : Live.Rows Γ w U := by
  intro m Δ f i y c h
  let P := andF (VonNeumannArithmetic.ordered y.succ c.succ 0) (.mem 0 (f U).succ)
  have j := Order.added P Δ
  have q := Hit.mk h ((Graph.entDepth ..).trans (by decide))
  have z := observed (w:=(w.map f).map Fin.succ) (L:=(f L).succ) (U:=(f U).succ)
    (y:=y.succ) (c:=c.succ) (p:=0) (E.map (comp i j))
    (carryDescription (f:=Fin.succ ∘ f) (comp i j) a) q.opened.left.pf q.opened.right.pf
  exact pad (q.elim (p:=Family.entryClauses (f w.carrier) (f w.names) y c) (e:=768)
    (done z) (of_decide_eq_true rfl)) (by decide)

theorem eligible (a : FamilySite.Data Γ w W κ L b M) (k : Family.Laws Γ)
    (t : Pf Γ (Law w L U) 0) : Pf Γ (named w U) (2^142) :=
  Live.ofRows a k.pair k.unions (rows k.nums.eq t)
    (pad (CheckRank.subsetIn a.low a.high a.rise (Family.tagSubset t)) (by decide))

theorem contributes (a : FamilySite.Data Γ w W κ L b M)
    (t : Pf Γ (Law w L U) 0) (l : Pf Γ (.mem y L) 24) (s : Pf Γ (named w y) 85) :
    Pf Γ (Graph.contributes y U) (2^120+223) :=
  Family.allTags a.low t l s

theorem choose (a : FamilySite.Data Γ w W κ L b M) (k : Family.Laws Γ)
    (law : CheckSeparation.Inputs Ω) (closed : Atoms.Equation.Closed Γ Ω)
    (size : price q + 64 ≤ K)
    (next : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ U, Pf Δ (Law (w.map f) (f L) U) 0 →
      Pf Δ (named (w.map f) U) 0 → Pf Δ (rename f q) d) :
    Pf Γ q (max 10 (2^142+d) + 48) := by
  refine useFilter (e:=2^142+d) (law.tagsAt closed L w.names) size ?_
  intro Δ i t
  let N := named (w.map Fin.succ) 0
  have j := Force.addContext Δ N
  have y := eligible (U:=0) (a.map i) (k.map i) t
  exact (next (comp i j) 0 (Order.extra _ t) (get List.mem_cons_self)).inlineProof y

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankListing

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachAddressUnique
section


/-! The nested pair graphs in the address determine a unique output,
including when independently opened through the upper bound test. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach.Pure
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open AddSeed (Pf ap get extra pad)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open SetArithmetic (rename two three)
open Values (carry room fit)
open GraphKit (depth depth_and depth_ex depth_rename)
open private Line.rename_pair Line.rename_num Line.rename_number
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {x y i j u v a b c k l z p q r s t w o : Fin n}

theorem litUnique (A : Base Γ) (g : Pf Γ (Grow.litPair z) 48)
    (h : Pf Γ (Grow.litPair w) 48) : Pf Γ (.eq z w) 500000 := by
  have s := litSize z
  rw [litEq] at g s
  refine pad (openTwo (T:=.eq z w) (e:=410000) g s (of_decide_eq_true rfl) ?_) (by decide)
  intro Δ i a b c
  have v := carry i h
  rw [litMap] at v
  have t := litSize (Prepared.shiftSlots n 2 w)
  rw [litEq] at v t
  refine pad (openTwo (T:=.eq z.succ.succ w.succ.succ) (e:=400200) v t
    (of_decide_eq_true rfl) ?_) (by decide)
  intro Θ j u v r
  have B := A.map (Force.comp i j)
  have a' := carry j a
  have b' := carry j b
  have c' := carry j c
  rw [Line.rename_num] at a' b'
  rw [Line.rename_pair] at c'
  have e := zeroUnique B (pad a' (by decide)) (pad u (by decide))
  have e' := zeroUnique B b' v
  exact pairFunctional (z:=z.succ.succ.succ.succ) (w:=w.succ.succ.succ.succ) B e e' c' r

theorem midUnique (A : Base Γ) (g : Pf Γ (Grow.mid x z) 48)
    (h : Pf Γ (Grow.mid x w) 48) : Pf Γ (.eq z w) 1000000 := by
  have s := midSize x z
  rw [Grow.midEq] at g s
  refine pad (openTwo (T:=.eq z w) (e:=910000) g s (of_decide_eq_true rfl) ?_) (by decide)
  intro Δ i a b c
  have v := carry i h
  rw [midMap] at v
  have t := midSize (Prepared.shiftSlots n 2 x) (Prepared.shiftSlots n 2 w)
  rw [Grow.midEq] at v t
  refine pad (openTwo (T:=.eq z.succ.succ w.succ.succ) (e:=900000) v t
    (of_decide_eq_true rfl) ?_) (by decide)
  intro Θ j u v r
  have B := A.map (Force.comp i j)
  have E := B.facts.data.basis.env
  have a' : Pf Θ (.eq 3 x.succ.succ.succ.succ) 24 := carry j a
  have b' := carry j b
  have c' := carry j c
  rw [litMap] at b'
  rw [Line.rename_pair] at c'
  have e := E.trans a' (E.symm u)
  have e' := litUnique B b' v
  exact pairFunctional (z:=z.succ.succ.succ.succ) (w:=w.succ.succ.succ.succ)
    B (pad e (by decide)) e' c' r

theorem addrUnique (A : Base Γ) (g : Pf Γ (address x z) 48)
    (h : Pf Γ (address x w) 48) : Pf Γ (.eq z w) 2000000 := by
  have s := addrSize x z
  rw [addressEq] at g s
  refine pad (openTwo (T:=.eq z w) (e:=1410000) g s (of_decide_eq_true rfl) ?_) (by decide)
  intro Δ i a b c
  have v := carry i h
  rw [addressMap] at v
  have t := addrSize (Prepared.shiftSlots n 2 x) (Prepared.shiftSlots n 2 w)
  rw [addressEq] at v t
  refine pad (openTwo (T:=.eq z.succ.succ w.succ.succ) (e:=1400000) v t
    (of_decide_eq_true rfl) ?_) (by decide)
  intro Θ j u v r
  have B := A.map (Force.comp i j)
  have a' := carry j a
  have b' := carry j b
  have c' := carry j c
  rw [Line.rename_num] at a'
  rw [midMap] at b'
  rw [Line.rename_pair] at c'
  have e := zeroUnique B (pad a' (by decide)) (pad u (by decide))
  have e' := midUnique (x:=x.succ.succ.succ.succ) B b' v
  exact pairFunctional (z:=z.succ.succ.succ.succ) (w:=w.succ.succ.succ.succ)
    B (pad e (by decide)) e' c' r

theorem addrBound (A : Base Γ) (a₁ : Pf Γ (address a i) 0)
    (lt : Pf Γ (DecoderArithmetic.Path.bound a l) 0) : Pf Γ (.mem i l) (2^227) := by
  have s := Grow.small a l
  rw [Grow.boundEq] at lt s
  refine pad (openTwo (T:=.mem i l) (e:=2000100) lt s (of_decide_eq_true rfl) ?_) (by decide)
  intro Δ b v eq t
  have B := A.map b
  have E := B.facts.data.basis.env
  have g := carry b a₁
  rw [addressMap] at g
  have e := addrUnique (x:=a.succ.succ) (z:=1) (w:=i.succ.succ) B
    (pad v (by decide)) (pad g (by decide))
  exact pad (ap (E.mem e eq) t) (by decide)

end Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach.Pure
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachAddressUnique

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingCrossRecord
section


/-! # Both comparisons on the high history -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry comp T)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost
open GraphKit.Orders (stepF regularF coordinateF inLevelF cutF dep_step
  dep_coord dep_cut dep_raw dep_in dep_triple dep_con dep_fire relationF dep_relation
  edgeF carrierF dep_edge dep_set)
open Prepared.Bearing.HeadSite
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z u v w g s t r a b c i j : Fin n} {f : Fin n → Fin m}
variable {α : Fin 19 → Fin n} {Ω : List (HF.Formula 1)} {R S : Fin n}
open private shortCut from Hub.ForcingJointSetup

open private mapReverse from Hub.ForcingJointSetup
attribute [local irreducible] stepF relationF cutF regularF history

private theorem atLow (i : Force.extend α (head Ω) Γ)
    (reg : Pf Γ (regularF (α 9)) 24) (big : Pf Γ (regularF (α 11)) 24)
    (lt : Pf Γ (.mem (α 9) (α 11)) 0)
    (hist : Pf Γ (history g (α 11)) 0)
    (hi : Pf Γ (stepF g (α 11) x x) 0)
    (early : Pf Γ (stepF g (α 9) y y) 0)
    (cut : Hit Γ (cutF x (α 9) c) 24)
    (p : Pf Γ (relationF (α 11) x y) 0) :
    Pf Γ (relationF (α 9) c y) (2^225+58) := by
  let A := stepF g (α 11) x y
  let B := stepF g (α 9) c c
  let Ξ := B :: A :: Γ
  have j : Force.extend id Γ Ξ := comp (push Γ A) (push _ B)
  have k := (atSetup Ω).ground.map i
  have low := PinBuild.stepCut k (pad reg (by decide)) (pad big (by decide)) lt hi cut
  have top := atHistory i big (pad hist (by decide)) p
  have l := PinBuild.historyCut (pad big (by decide)) lt (pad hist (by decide))
  have r : Pf Ξ (stepF g (α 9) c y) (H+124) :=
    stepDown (x:=x) (y:=y) (a:=α 9) (b:=α 11) (c:=c) (g:=g) (k.map j) (mapReverse (a:=9) (reverseAtHead Ω) (comp i j))
      (extra B (extra A reg)) (extra B (extra A big)) (carry j lt)
      (extra B (extra A hi)) (get List.mem_cons_self) (extra B (extra A early))
      (cut.shiftCut j) (get (.tail _ List.mem_cons_self))
  have q := asRelation (extra B (extra A l)) (pad r (by decide))
  have z := shortCut (extra A low) (pad q (show 2^200+36 ≤ 2^225+52 by decide))
    (small (dep_step ..)) (small (dep_relation ..)) (by decide)
  exact shortCut top z (small (dep_step ..)) (small (dep_relation ..)) (by decide)

private theorem atHigh (i : Force.extend α (head Ω) Γ)
    (reg : Pf Γ (regularF (α 9)) 24) (big : Pf Γ (regularF (α 11)) 24)
    (lt : Pf Γ (.mem (α 9) (α 11)) 0)
    (hist : Pf Γ (history g (α 11)) 0)
    (hi : Pf Γ (stepF g (α 11) x x) 0)
    (early : Pf Γ (stepF g (α 9) y y) 0)
    (cut : Hit Γ (cutF x (α 9) c) 24)
    (p : Pf Γ (relationF (α 9) c y) 0) :
    Pf Γ (relationF (α 11) x y) (2^225+55) := by
  let A := stepF g (α 9) c y
  have j : Force.extend id Γ (A :: Γ) := push Γ A
  have l := PinBuild.historyCut (pad big (by decide)) lt (pad hist (by decide))
  have u := atHistory i reg l p
  have k := (atSetup Ω).ground.map (comp i j)
  have r : Pf (A :: Γ) (stepF g (α 11) x y) (H+124) :=
    stepUp (x:=x) (y:=y) (a:=α 9) (b:=α 11) (c:=c) (g:=g) k (mapReverse (a:=9) (reverseAtHead Ω) (comp i j))
      (extra A reg) (extra A big) (extra A lt) (extra A hist) (extra A hi)
      (extra A early) (cut.shiftCut j) (get List.mem_cons_self)
  have b₀ := asRelation (pad (extra A hist) (by decide)) (pad r (by decide))
  exact shortCut u (pad b₀ (show 2^200+36 ≤ 2^225+52 by decide))
    (small (dep_step ..)) (small (dep_relation ..)) le_rfl

def comparison (a b x c y : Fin n) :=
  andF (relationF b y y)
    ((cutF x a c).imp (iffF (relationF b x y) (relationF a c y)))

theorem comparisonDepth (a b x c y : Fin n) : depth (comparison a b x c y) ≤ 430 := by
  have e := dep_relation b y y
  have u := dep_relation b x y
  have l := dep_relation a c y
  have v := dep_cut x a c
  simp only [comparison,iffF,depth_and,depth]
  omega

theorem onHistory (i : Force.extend α (head Ω) Γ)
    (reg : Pf Γ (regularF (α 9)) 24) (big : Pf Γ (regularF (α 11)) 24)
    (lt : Pf Γ (.mem (α 9) (α 11)) 0)
    (hist : Pf Γ (history g (α 11)) 0)
    (hi : Pf Γ (stepF g (α 11) x x) 0)
    (early : Pf Γ (stepF g (α 9) y y) 0) (c : Fin n) :
    Pf Γ (comparison (α 9) (α 11) x c y) (2^225+110) := by
  let A := cutF x (α 9) c
  let B := relationF (α 11) x y
  let C := relationF (α 9) c y
  have k := (atSetup Ω).ground.map i
  have lim := crossBounds (a:=α 9) (b:=α 11) (x:=x) (y:=y) (c:=y) (g:=g) k (mapReverse (a:=9) (reverseAtHead Ω) i) reg hi early
  have diag := asRelation (pad hist (by decide))
    (lim.liftStep early (highLevel k big lt hi early))
  have jc : Force.extend α (head Ω) (A :: Γ) := fun _ h => .tail _ (i _ h)
  have cut : Hit (A :: Γ) (cutF x (α 9) c) 24 :=
    ⟨get List.mem_cons_self,small (dep_cut ..)⟩
  have l := atLow (x:=x) (y:=y) (c:=c) (g:=g) (comp jc (push _ B)) (extra B (extra A reg)) (extra B (extra A big))
    (extra B (extra A lt)) (extra B (extra A hist)) (extra B (extra A hi))
    (extra B (extra A early)) (cut.under B) (get List.mem_cons_self)
  have r := atHigh (x:=x) (y:=y) (c:=c) (g:=g) (comp jc (push _ C)) (extra C (extra A reg)) (extra C (extra A big))
    (extra C (extra A lt)) (extra C (extra A hist)) (extra C (extra A hi))
    (extra C (extra A early)) (cut.under C) (get List.mem_cons_self)
  apply pad (d:=max (2^200+36) (max (2^225+58+2) (2^225+55+2)+24+2)+24) _ (by decide)
  exact (done diag).leftRight (((done l).imp.leftRight (done r).imp).imp)
    (comparisonDepth ..)

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingCrossRecord

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingCrossEdge
section



/-! # Opening the high diagonal and moving the early one into its history -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry comp T)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost
open GraphKit.Orders (stepF regularF coordinateF inLevelF cutF dep_step
  dep_coord dep_cut dep_raw dep_in dep_triple dep_con dep_fire relationF dep_relation
  edgeF carrierF dep_edge dep_set)
open Prepared.Bearing.HeadSite
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z u v w g s t r a b c i j : Fin n} {f : Fin n → Fin m}
variable {α : Fin 19 → Fin n} {Ω : List (HF.Formula 1)} {R S : Fin n}
open private shortCut from Hub.ForcingJointSetup

private theorem recordComparison (i : Force.extend α (head Ω) Γ)
    (reg : Pf Γ (regularF (α 9)) 24) (big : Pf Γ (regularF (α 11)) 24)
    (lt : Pf Γ (.mem (α 9) (α 11)) 0)
    (h : Hit Γ (Order.record g (α 11) x x) 0)
    (e : Pf Γ (relationF (α 9) y y) 0) (c : Fin n) :
    Pf Γ (comparison (α 9) (α 11) x c y) (2^226) := by
  let A := history g (α 11)
  let B := stepF g (α 11) x x
  let C := stepF g (α 9) y y
  let Ξ := C :: B :: A :: Γ
  have j : Force.extend id Γ Ξ := comp (push Γ A) (comp (push _ B) (push _ C))
  have p : Pf Ξ A 0 := get (.tail _ (.tail _ List.mem_cons_self))
  have q : Pf Ξ B 0 := get (.tail _ List.mem_cons_self)
  have r : Pf Ξ C 0 := get List.mem_cons_self
  have t := atHistory (g:=g) i reg (PinBuild.historyCut (pad big (by decide)) lt h.left.pf) e
  have k := onHistory (x:=x) (y:=y) (g:=g) (comp i j)
    (extra C (extra B (extra A reg))) (extra C (extra B (extra A big)))
    (carry j lt) p q r c
  have z := comparisonDepth (α 9) (α 11) x c y
  have v := shortCut (extra B (extra A t)) k (small (dep_step ..)) z (by decide)
  have w := shortCut (extra A h.right.pf) v h.right.size z (by decide)
  exact pad (shortCut h.left.pf w h.left.size z (by decide)) (by decide)

private theorem openComparison (i : Force.extend α (head Ω) Γ)
    (reg : Pf Γ (regularF (α 9)) 24) (big : Pf Γ (regularF (α 11)) 24)
    (lt : Pf Γ (.mem (α 9) (α 11)) 0)
    (h : Pf Γ (relationF (α 11) x x) 155)
    (e : Pf Γ (relationF (α 9) y y) 0) (c : Fin n) :
    Pf Γ (comparison (α 9) (α 11) x c y) (2^226+48) := by
  let A := Order.witness (α 11) x x
  have j := added A Γ
  have t : Hit Γ (ex A) 155 := ⟨h,small (dep_relation ..)⟩
  have r := carry j reg
  have s := carry j big
  have l := carry j e
  rw [renReg] at r s
  rw [renameRelation] at l
  have w := recordComparison (x:=x.succ) (y:=y.succ) (g:=0)
    (comp i j) r s (carry j lt) t.opened l c.succ
  refine t.elim (p:=comparison (α 9) (α 11) x c y) (e:=2^226) ?_ (comparisonDepth ..)
  simp only [comparison,Line.rename_and,rename,renCut,renameRelation,iffF]
  exact done w

private theorem pointComparison (i : Force.extend α (head Ω) Γ)
    (reg : Pf Γ (regularF (α 9)) 24) (big : Pf Γ (regularF (α 11)) 24)
    (lt : Pf Γ (.mem (α 9) (α 11)) 0)
    (d₁ : Pf Γ (Order.describes carrierF (α 3) (α 9)) 0)
    (d₂ : Pf Γ (Order.describes carrierF (α 14) (α 11)) 0)
    (vx : Pf Γ (.mem x (α 14)) 0) (vy : Pf Γ (.mem y (α 3)) 0) (c : Fin n) :
    Pf Γ (comparison (α 9) (α 11) x c y) (2^226+51) := by
  let P := relationF (α 9) y y
  have h := openComparison (x:=x) (y:=y) (comp i (push Γ P)) (extra P reg)
    (extra P big) (extra P lt) (extra P (diagonalAt d₂ vx)) (get List.mem_cons_self) c
  exact shortCut (diagonalAt d₁ vy) h (small (dep_relation ..)) (comparisonDepth ..) (by decide)

open Prepared Prepared.Bearing

theorem atCarriers (i : Force.extend α (head Ω) Γ)
    (vx : Pf Γ (.mem x (α 14)) T) (vy : Pf Γ (.mem y (α 3)) T) (c : Fin n) :
    Hit Γ (comparison (α 9) (α 11) x c y) (T+48+(2^226+51)) := by
  let A := regularF (α 9)
  let B := regularF (α 11)
  let C := HF.Formula.mem (α 9) (α 11)
  let D := Order.describes carrierF (α 3) (α 9)
  let E := Order.describes carrierF (α 14) (α 11)
  let V := HF.Formula.mem x (α 14)
  let W := HF.Formula.mem y (α 3)
  let Ξ := W :: V :: E :: D :: C :: B :: A :: Γ
  have h : Force.extend id Γ Ξ :=
    Atoms.EqLogic.keep (fun _ k => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ k)))))))
  have a : Pf Γ A 896 := by
    have t := carry i (heights Ω).1
    rw [renReg] at t
    exact t
  have b : Pf Γ B 896 := by
    have t := carry i (heights Ω).2.1
    rw [renReg] at t
    exact t
  have l : Pf Γ D T := by
    have t := carry i (HeadSite.facts (setupTheory (insert Ω))).sourceE
    rw [Line.rename_comp,SetArithmetic.two_map] at t
    exact t
  have r : Pf Γ E (T+48) := by
    have t := carry i (Measure.Pinned.finalComponents (setupTheory (insert Ω))).1
    rw [Measure.Pinned.renBinary] at t
    exact t
  have p : Pf Ξ (comparison (α 9) (α 11) x c y) (2^226+51) :=
    pointComparison (x:=x) (y:=y) (comp i h)
      (get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))))
      (get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))
      (get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
      (get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))) (get (.tail _ (.tail _ List.mem_cons_self)))
      (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self) c
  refine ⟨p.supplyAll (e:=T+48) le_rfl ?_, comparisonDepth ..⟩
  intro u hu
  simp only [Ξ,List.mem_cons] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | h'
  · exact pad vy (by decide)
  · exact pad vx (by decide)
  · exact r
  · exact pad l (by decide)
  · exact pad (carry i (heights Ω).2.2) (by decide)
  · exact pad b (by decide)
  · exact pad a (by decide)
  · exact get h'

open private readEntry from Hub.ForcingJointSetup

private theorem upperDescription (i : Force.extend α (head Ω) Γ) :
    Pf Γ (Order.describes edgeF (α 15) (α 11)) (T+48) := by
  have t := carry i (Measure.Pinned.finalComponents (setupTheory (insert Ω))).2.1
  rw [Measure.Pinned.renBinary] at t
  exact t

private theorem readUpper (i : Force.extend α (head Ω) Γ)
    (v : Pf Γ (entry (α 15) x y) T) : Pf Γ (relationF (α 11) x y) (T+49) := by
  let P := Order.describes edgeF (α 15) (α 11)
  let Q := entry (α 15) x y
  have h := (earlySteps Ω).rules (orderInputs (insert Ω)).equality
  have j := ((inputAt i).push P).push Q
  have z := readEntry (s:=α 11) (R:=α 15) (d:=x) (c:=y) h j
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  apply ((upperDescription i).cut ((extra P v).cut z)).enlarge _ (by decide)
  have p : depth P ≤ 430 := (depth_rename ..).le.trans (dep_set _ dep_edge)
  have q : depth Q ≤ 40 := of_decide_eq_true rfl
  have k := dep_relation (α 11) x y
  simp only [P,Q,price,depth,K] at p q ⊢
  omega

private theorem validLower (i : Force.extend α (head Ω) Γ)
    (vy : Pf Γ (.mem y (α 3)) T) : Pf Γ (relationF (α 9) y y) (T+155) := by
  let P := Order.describes carrierF (α 3) (α 9)
  let Q := HF.Formula.mem y (α 3)
  have t := carry i (HeadSite.facts (setupTheory (insert Ω))).sourceE
  rw [Line.rename_comp,SetArithmetic.two_map] at t
  have p : Pf Γ P T := t
  have v : Pf (Q :: P :: Γ) (relationF (α 9) y y) 155 :=
    diagonalAt (C:=α 3) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  apply v.supplyAll (e:=T) le_rfl
  intro u hu
  rcases List.mem_cons.mp hu with rfl | h
  · exact vy
  rcases List.mem_cons.mp h with rfl | h
  · exact p
  · exact get h

private theorem writeEdge (i : Force.extend α (head Ω) Γ)
    (desc : Pf Γ (Order.describes edgeF R s) (T+48))
    (pq : Pf Γ (relationF s x y) (T+2^228))
    (qq : Pf Γ (relationF s y y) (T+2^228)) : Pf Γ (entry R x y) (2*T) := by
  let P := Order.describes edgeF R s
  have pair : Order.pairLaw n ∈ Γ := ((headClosed _).map i) _ (inputPairing _)
  have h := writeAt (p:=x) (q:=y) (D:=R) (s:=s) (get (Γ:=P :: Γ) List.mem_cons_self) (.tail _ pair)
    (extra P pq) (extra P qq)
  exact pad (shortCut desc h ((depth_rename ..).le.trans (dep_set _ dep_edge))
    (of_decide_eq_true rfl) (by decide)) (by decide)

/-- A supplied final condition provides a high history for the early target. -/
theorem crossValid (i : Force.extend α (head Ω) Γ)
    (vx : Pf Γ (.mem x (α 14)) T) (vy : Pf Γ (.mem y (α 3)) T) :
    Pf Γ (.mem y (α 14)) (2*T) := by
  let P := Order.describes carrierF (α 14) (α 11)
  have t := carry i (Measure.Pinned.finalComponents (setupTheory (insert Ω))).1
  rw [Measure.Pinned.renBinary] at t
  have desc : Pf Γ P (T+48) := t
  have law : Pf (P :: Γ) P 48 := get List.mem_cons_self
  have w := ap (PinBuild.readCarrier (B:=α 14) (s:=α 11) law y).2
    (extra P (atCarriers i vx vy x).left.pf)
  have size : depth P ≤ 430 :=
    (depth_rename ..).le.trans (dep_set _ ((dep_relation ..).trans (by decide)))
  exact pad (shortCut desc w size (of_decide_eq_true rfl) (by decide)) (by decide)

theorem crossDown (i : Force.extend α (head Ω) Γ)
    (desc : Pf Γ (Order.describes edgeF R (α 9)) (T+48))
    (vx : Pf Γ (.mem x (α 14)) T) (cut : Pf Γ (cutF x (α 9) c) 24)
    (vy : Pf Γ (.mem y (α 3)) T) (xy : Pf Γ (entry (α 15) x y) T) :
    Pf Γ (entry R c y) (2*T) := by
  have a := (atCarriers i vx vy c).right.ap cut
  have l := ap a.left.pf (readUpper (x:=x) (y:=y) i xy)
  exact writeEdge i desc (pad l (by decide)) (pad (validLower i vy) (by decide))

theorem crossUp (i : Force.extend α (head Ω) Γ)
    (desc : Pf Γ (Order.describes edgeF R (α 9)) (T+48))
    (vx : Pf Γ (.mem x (α 14)) T) (cut : Pf Γ (cutF x (α 9) c) 24)
    (vy : Pf Γ (.mem y (α 3)) T) (cy : Pf Γ (entry R c y) T) :
    Pf Γ (entry (α 15) x y) (2*T) := by
  have a := atCarriers i vx vy c
  have l := ap (a.right.ap cut).right.pf (readEarly i desc cy)
  exact writeEdge i (upperDescription i) (pad l (by decide)) (pad a.left.pf (by decide))

open private readFinal from Hub.ForcingJointSetup

private theorem throughMiddle (i : Force.extend α (head Ω) Γ)
    (u : Pf Γ (relationF (α 11) z x) (T+49))
    (v : Pf Γ (relationF (α 11) x x) (T+49))
    (w : Pf Γ (relationF (α 11) x c) (T+2^227)) :
    Pf Γ (relationF (α 11) z c) (T+2^227+9) := by
  let A := relationF (α 11) z x
  let B := relationF (α 11) x x
  let C := relationF (α 11) x c
  have b := carry i (heights Ω).2.1
  rw [renReg] at b
  have a := (earlySteps Ω).chain (x:=z) (y:=x) (z:=c)
    ((((inputAt i).push A).push B).push C)
    (extra C (extra B (extra A (pad b (by decide)))))
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  have sz := small (dep_relation (α 11) z c)
  have l := shortCut (extra B (extra A w))
    (pad a (show 2^225+186 ≤ T+2^227 by decide)) (small (dep_relation ..)) sz le_rfl
  have t := shortCut (extra A v) l (small (dep_relation ..)) sz (by decide)
  exact shortCut u t (small (dep_relation ..)) sz (by decide)

private theorem belowCut (i : Force.extend α (head Ω) Γ)
    (desc : Pf Γ (Order.describes edgeF R (α 9)) (T+48))
    (vx : Pf Γ (.mem x (α 14)) T) (cut : Pf Γ (cutF x (α 9) c) 24)
    (vz : Pf Γ (.mem z (α 14)) T) (cut' : Pf Γ (cutF z (α 9) u) 24)
    (zx : Pf Γ (entry (α 15) z x) T)
    (vc : Pf Γ (.mem c (α 3)) T) : Pf Γ (entry R u c) (2*T) := by
  have diag := validLower i vc
  have xc := ap ((atCarriers i vx vc c).right.ap cut).right.pf diag
  have zc := throughMiddle (z:=z) (x:=x) (c:=c) i (readUpper i zx) (readFinal i vx) (pad xc (by decide))
  have uc := ap ((atCarriers i vz vc u).right.ap cut').left.pf zc
  exact writeEdge i desc (pad uc (by decide)) (pad diag (by decide))

/-- Monotonicity holds for any two witnesses of the cut formula. -/
theorem monotoneCut (i : Force.extend α (head Ω) Γ)
    (desc : Pf Γ (Order.describes edgeF R (α 9)) (T+48))
    (vx : Pf Γ (.mem x (α 14)) T) (cut : Pf Γ (cutF x (α 9) c) 24)
    (vz : Pf Γ (.mem z (α 14)) T) (cut' : Pf Γ (cutF z (α 9) u) 24)
    (zx : Pf Γ (entry (α 15) z x) T) : Pf Γ (entry R u c) (2*T+32) := by
  let P := HF.Formula.mem c (α 3)
  have h := belowCut (x:=x) (z:=z) (c:=c) (u:=u) (R:=R) (comp i (push Γ P))
    (extra P desc) (extra P vx) (extra P cut) (extra P vz) (extra P cut') (extra P zx)
    (get List.mem_cons_self)
  exact pad (shortCut (validCutAt i vx cut) h (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) le_rfl) (by decide)

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingCrossEdge

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingCrossTag
section



/-! # Compare active rows across the cut. A singleton label belongs to the
early carrier by the clean family witnessing eligibility of the parent. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry comp T)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost
open GraphKit.Orders (stepF regularF coordinateF inLevelF cutF dep_step
  dep_coord dep_cut dep_raw dep_in dep_triple dep_con dep_fire relationF dep_relation
  edgeF carrierF dep_edge dep_set)
open Prepared.Bearing.HeadSite
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z u v w g s t r a b c i j : Fin n} {f : Fin n → Fin m}
variable {α : Fin 19 → Fin n} {Ω : List (HF.Formula 1)} {R S : Fin n}
open private shortCut from Hub.ForcingJointSetup

open Prepared Prepared.Bearing
open Measure.Pinned (sourceSite targetSite)
open Force (Site valid edge N)
open Q5Bounds.Choice.SetForcing.Certificate (belowF)
open GraphKit.NameTests (nameSet)
open private Decide.NameChild.atName Decide.NameChild.family Decide.NameChild.clean
  Decide.NameChild.carrier from Hub.CodeFamilyCleanValue
variable {A V : Site n} {p q : Fin n}

private theorem inCarrier (name : Pf Γ (rename (two S a) nameSet) (T+48))
    (car : Pf Γ (Pin.carrier w a) T) (nx : Pf Γ (.mem x S) T)
    (en : Pf Γ (entry x u z) 24) (tag : Pf Γ (doubleton y y z) 24) :
    Pf Γ (.mem y w) (T+160) := by
  let P := andF (Decide.NameChild.carrier 0 a.succ) (Decide.NameChild.family x.succ 0)
  let Q := andF (.mem x.succ.succ 0) (Decide.NameChild.clean 1 0)
  have i := added P Γ
  have j := added Q (P :: Γ.map (rename Fin.succ))
  have h := ((Decide.NameChild.atName name x).left.ap nx).right
  have t := h.opened.right.opened
  have k := (t.right.atSlot x.succ.succ).ap t.left.pf
  have e : Pf (Q :: (P :: Γ.map (rename Fin.succ)).map (rename Fin.succ))
      (entry x.succ.succ u.succ.succ z.succ.succ) 24 := carry (comp i j) en
  have m := ((k.atSlot u.succ.succ).atSlot z.succ.succ).ap e
  have v := (m.right.atSlot y.succ.succ).ap (carry (comp i j) tag)
  have h₁ : Pf (P :: Γ.map (rename Fin.succ)) (relationF a.succ y.succ y.succ) 203 := by
    have b := (PinBuild.readCarrier (B:=0) (s:=a.succ)
      (pad h.opened.left.pf (by decide)) y.succ).1
    have b' := carry j b
    rw [rename,renameRelation] at b'
    refine h.opened.right.elim (p:=relationF a.succ y.succ y.succ) (e:=155) ?_ (small (dep_relation ..))
    rw [renameRelation]
    exact done (ap b' v.pf)
  have h₂ : Pf Γ (relationF a y y) (T+147) := by
    refine h.elim (p:=relationF a y y) (e:=203) ?_ (small (dep_relation ..))
    rw [renameRelation]
    exact done h₁
  let L := Pin.carrier w a
  have l := (PinBuild.readCarrier (B:=w) (s:=a) (Γ:=L :: Γ) (get List.mem_cons_self) y).2
  have sz : depth L ≤ 430 := (depth_rename ..).le.trans
    (dep_set _ ((dep_relation ..).trans (by decide)))
  exact pad (shortCut car (ap l (extra L h₂)) sz (of_decide_eq_true rfl) (by decide)) (by decide)

private def condAt (A : Site n) (p z : Fin n) :=
  ex (andF (doubleton 0 0 z.succ)
    (andF (.mem 0 A.carrier.succ) (belowF p.succ 0 A.carrier.succ A.order.succ)))

private def markAt (A : Site n) (p z : Fin n) := orF (empty z) (condAt A p z)

def MovesTag (Γ : List (HF.Formula n)) (A V : Site n) (p q x u : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ y z, Pf Δ (entry (f x) (f u) z) 24 → Pf Δ (doubleton y y z) 24 →
    Pf Δ (valid (A.map f) y) 48 → Pf Δ (edge (A.map f) (f p) y) 72 →
    Pf Δ (valid (V.map f) y) (2*T) ∧ Pf Δ (edge (V.map f) (f q) y) (2*T+3)

private theorem changeTag (move : MovesTag Γ A V p q x u)
    (live : Pf Γ (valid V q) (2*T))
    (row : Pf Γ (entry x u z) 24) (source : Pf Γ (condAt A p z) 25) :
    Pf Γ (condAt V q z) (2*T+135) := by
  let P := andF (doubleton 0 0 z.succ)
    (andF (.mem 0 A.carrier.succ) (belowF p.succ 0 A.carrier.succ A.order.succ))
  let Λ := P :: Γ.map (rename Fin.succ)
  have h : Hit Γ (ex P) 25 := ⟨source,of_decide_eq_true rfl⟩
  have j := added P Γ
  have k := h.opened
  have a := move j 0 z.succ (carry j row) k.left.pf k.right.left.pf k.right.right.right.pf
  have b := (Force.carryValid j live).andI a.2 (of_decide_eq_true rfl)
  have e := k.left.pf.andI (a.1.andI b (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
  have w : Pf Λ (condAt (V.map Fin.succ) q.succ z.succ) (2*T+87) := by
    unfold condAt
    exact Deriv.exI 0 e (of_decide_eq_true rfl)
  exact h.elim (p:=condAt V q z) (done w) (of_decide_eq_true rfl)

private theorem carryTag (move : MovesTag Γ A V p q x u)
    (live : Pf Γ (valid V q) (2*T))
    (row : Pf Γ (entry x u z) 24) (source : Pf Γ (markAt A p z) 24) :
    Pf Γ (markAt V q z) (2*T+137) := by
  let P := N (empty z)
  have m : MovesTag (P :: Γ) A V p q x u := fun j => move (comp (push Γ P) j)
  have h : Pf (P :: Γ) (condAt A p z) 25 :=
    ap (extra P source) (get (d:=0) List.mem_cons_self)
  have w := changeTag m (extra P live) (extra P row) h
  exact w.impI.enlarge (of_decide_eq_true rfl) le_rfl

private theorem MovesTag.map (m : MovesTag Γ A V p q x u) (j : Force.extend f Γ Δ) :
    MovesTag Δ (A.map f) (V.map f) (f p) (f q) (f x) (f u) := by
  intro k Ξ g l y z row tag v e
  exact m (comp j l) y z row tag v e

private theorem passMark {X P Q : HF.Formula (n+1)}
    (h : Hit Γ (ex (andF X P)) T)
    (step : Pf (andF X P :: Γ.map (rename Fin.succ)) Q (2*T+137))
    (size : depth (ex (andF X Q)) ≤ 430) : Pf Γ (ex (andF X Q)) (2*T+221) := by
  have smallQ : depth (andF X Q) ≤ 430 := by rw [depth_ex] at size; omega
  have t := h.opened.left.pf.andI step (fits smallQ)
  have w := t.exFresh (fits size)
  exact pad (h.elim (p:=ex (andF X Q)) (done w) size) (by decide)

attribute [local irreducible] Force.tr Atoms.EqLogic.active

theorem moveActive (move : MovesTag Γ A V p q x u)
    (live : Pf Γ (valid V q) (2*T))
    (source : Pf Γ (Atoms.EqLogic.active A p u x) T) :
    Pf Γ (Atoms.EqLogic.active V q u x) (2*T+221) := by
  let P := andF (entry x.succ u.succ 0) (markAt (A.map Fin.succ) p.succ 0)
  have sz := small (Atoms.EqLogic.activeDepth A p u x)
  have sq := small (Atoms.EqLogic.activeDepth V q u x)
  unfold Atoms.EqLogic.active at source ⊢ sz sq
  have h : Hit Γ (ex P) T := ⟨source,sz⟩
  have j := added P Γ
  have a := carryTag (z:=0) (MovesTag.map move j) (Force.carryValid j live)
    h.opened.left.pf h.opened.right.pf
  exact passMark (Q:=markAt (V.map Fin.succ) q.succ 0) h a sq

/-- Recover early tag validity from the clean family for the parent. -/
theorem tagValid (i : Force.extend α (head Ω) Γ)
    (names : Pf Γ (rename (two S (α 9)) nameSet) (T+48))
    (nx : Pf Γ (.mem x S) T) (row : Pf Γ (entry x u z) 24)
    (tag : Pf Γ (doubleton y y z) 24) : Pf Γ (.mem y (α 3)) (T+160) := by
  have t := carry i (HeadSite.facts (setupTheory (insert Ω))).sourceE
  rw [Line.rename_comp,SetArithmetic.two_map] at t
  exact inCarrier names t nx row tag

theorem activityDown (i : Force.extend α (head Ω) Γ)
    (desc : Pf Γ (Order.describes edgeF R (α 9)) (T+48))
    (names : Pf Γ (rename (two S (α 9)) nameSet) (T+48))
    (vp : Pf Γ (.mem p (α 14)) T) (cut : Pf Γ (cutF p (α 9) c) 24)
    (nx : Pf Γ (.mem x S) T) (source : Pf Γ (Atoms.EqLogic.active (targetSite α) p u x) T) :
    Pf Γ (Atoms.EqLogic.active (sourceSite α R S) c u x) (2*T+221) := by
  refine moveActive (A:=targetSite α) (V:=sourceSite α R S) (p:=p) (q:=c) ?_ (validCutAt i vp cut) source
  intro m Δ f j y z row tag _ py
  have n := carry j names
  have a := carry j desc
  rw [Line.rename_comp,SetArithmetic.two_map] at n
  rw [Order.describes,Line.rename_comp,SetArithmetic.two_map] at a
  have h := tagValid (S:=f S) (x:=f x) (u:=f u) (y:=y) (z:=z)
    (comp i j) n (carry j nx) row tag
  refine ⟨pad h (by decide),?_⟩
  let P := HF.Formula.mem y (f (α 3))
  have v := (Hit.mk cut (small (dep_cut ..))).shiftCut j
  have k : Pf Δ (Order.describes edgeF (f R) (f (α 9))) (T+48) := a
  have t := crossDown (x:=f p) (y:=y) (c:=f c) (R:=f R) (comp (comp i j) (push _ P))
    (extra P k) (extra P (carry j vp)) (extra P v.pf)
    (get List.mem_cons_self) (pad (extra P py) (by decide))
  exact shortCut h t (of_decide_eq_true rfl) (of_decide_eq_true rfl) (by decide)

theorem activityUp (i : Force.extend α (head Ω) Γ)
    (desc : Pf Γ (Order.describes edgeF R (α 9)) (T+48))
    (vp : Pf Γ (.mem p (α 14)) T) (cut : Pf Γ (cutF p (α 9) c) 24)
    (source : Pf Γ (Atoms.EqLogic.active (sourceSite α R S) c u x) T) :
    Pf Γ (Atoms.EqLogic.active (targetSite α) p u x) (2*T+221) := by
  refine moveActive (A:=sourceSite α R S) (V:=targetSite α) (p:=c) (q:=p) ?_ (pad vp (by decide)) source
  intro m Δ f j y z _ _ vy cy
  have a := carry j desc
  rw [Order.describes,Line.rename_comp,SetArithmetic.two_map] at a
  have v := (Hit.mk cut (small (dep_cut ..))).shiftCut j
  have t := crossUp (x:=f p) (y:=y) (c:=f c) (R:=f R) (comp i j)
    a (carry j vp) v.pf (pad vy (by decide)) (pad cy (by decide))
  exact ⟨crossValid (x:=f p) (y:=y) (comp i j) (carry j vp) (pad vy (by decide)),pad t (by decide)⟩

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingCrossTag

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingCrossMemberBase
section




/-! # Conditions, cuts and the induction hypothesis for one member comparison -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry comp T)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost
open GraphKit.Orders (stepF regularF coordinateF inLevelF cutF dep_step
  dep_coord dep_cut dep_raw dep_in dep_triple dep_con dep_fire relationF dep_relation
  edgeF carrierF dep_edge dep_set)
open Prepared.Bearing.HeadSite
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z u v w g s t r a b c i j : Fin n} {f : Fin n → Fin m}
variable {α : Fin 19 → Fin n} {Ω : List (HF.Formula 1)} {R S : Fin n}
open private shortCut from Hub.ForcingJointSetup
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Atoms.Mem (found link moveFound)
open Force (N Site)
open Measure.Pinned (sourceSite targetSite)
open GraphKit.NameTests (nameSet)
attribute [local irreducible] Force.tr Atoms.EqLogic.active
variable {A : Site n} {p q : Fin n}

namespace Literal

structure Scope (Γ : List (HF.Formula n)) (Ω : List (HF.Formula 1))
    (α : Fin 19 → Fin n) (R S y : Fin n) : Prop where
  introHead : Force.extend α (head Ω) Γ
  col : Atoms.Equation.Instances Ω
  car : Pf Γ (Order.describes carrierF (α 3) (α 9)) 0
  desc : Pf Γ (Order.describes edgeF R (α 9)) 0
  names : Pf Γ (rename (two S (α 9)) nameSet) (T+48)
  ny : Pf Γ (.mem y S) T

theorem Scope.map (a : Scope Γ Ω α R S y) (j : Force.extend f Γ Δ) :
    Scope Δ Ω (f ∘ α) (f R) (f S) (f y) := by
  have r := carry j a.car
  have s := carry j a.desc
  have h := carry j a.names
  rw [Order.describes,Line.rename_comp,SetArithmetic.two_map] at r s
  rw [Line.rename_comp,SetArithmetic.two_map] at h
  exact ⟨comp a.introHead j,a.col,r,s,h,carry j a.ny⟩

structure Point (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n) (p c : Fin n) : Prop where
  live : Pf Γ (.mem p (α 14)) T
  cut : Pf Γ (cutF p (α 9) c) 24

theorem Point.map (h : Point Γ α p c) (j : Force.extend f Γ Δ) :
    Point Δ (f ∘ α) (f p) (f c) :=
  ⟨carry j h.live,((Hit.mk h.cut (small (dep_cut ..))).shiftCut j).pf⟩

/-- The equality comparison is needed only on the children occurring
in a membership hit, in the order in which the hit was found. -/
structure Children (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n) (R S x y : Fin n) : Prop where
  down : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ p c z, Point Δ (f ∘ α) p c →
    Pf Δ (Atoms.EqLogic.active (targetSite (f ∘ α)) p z (f y)) T →
    Pf Δ (eqAt (targetSite (f ∘ α)) p (f x) z) T →
    Pf Δ (eqAt (sourceSite (f ∘ α) (f R) (f S)) c (f x) z) (2*T+512)
  up : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ p c z, Point Δ (f ∘ α) p c →
    Pf Δ (Atoms.EqLogic.active (sourceSite (f ∘ α) (f R) (f S)) c z (f y)) T →
    Pf Δ (eqAt (sourceSite (f ∘ α) (f R) (f S)) c (f x) z) T →
    Pf Δ (eqAt (targetSite (f ∘ α)) p (f x) z) (2*T+512)

theorem Children.map (h : Children Γ α R S x y) (i : Force.extend f Γ Δ) :
    Children Δ (f ∘ α) (f R) (f S) (f x) (f y) := by
  constructor
  · intro k Ξ g j p c z t a e
    exact h.down (comp i j) p c z t a e
  · intro k Ξ g j p c z t a e
    exact h.up (comp i j) p c z t a e


open private readFinal from Hub.ForcingJointSetup

/-- Lower through a two-edge chain, keeping only early validity of its target. -/
theorem Scope.through (a : Scope Γ Ω α R S y) (k : Point Γ α q c)
    (vr : Pf Γ (.mem r (α 14)) T) (vd : Pf Γ (.mem u (α 3)) T)
    (qr : Pf Γ (entry (α 15) q r) T) (rd : Pf Γ (entry (α 15) r u) T) :
    Pf Γ (entry R c u) (2*T) := by
  have i := a.introHead
  have qu := throughMiddle (x:=r) (z:=q) (c:=u) i
    (readUpper i qr) (readFinal i vr) (pad (readUpper i rd) (by decide))
  have cu := ap ((atCarriers i k.live vd c).right.ap k.cut).left.pf qu
  exact writeEdge i (pad a.desc (by decide)) (pad cu (by decide)) (pad (validLower i vd) (by decide))

theorem Scope.withCut (a : Scope Γ Ω α R S y) (vp : Pf Γ (.mem p (α 14)) T)
    (k : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ c, Point Δ (f ∘ α) (f p) c → Pf Δ .bot d) :
    Pf Γ .bot (max (T+48+2^220) d+48) := by
  let P := cutF p.succ (α 9).succ 0
  have j := added P Γ
  have h := cutAt a.introHead vp
  have z := k j 0 ⟨carry j vp,get List.mem_cons_self⟩
  have sz : depth (ex P) ≤ 430 := by
    rw [depth_ex]
    exact (Nat.add_le_add_right (dep_cut ..) _).trans (by decide)
  exact h.exE (q:=.bot) z (room sz) (of_decide_eq_true rfl)

theorem Scope.withJoint (a : Scope Γ Ω α R S y) (l : Point Γ α p c)
    (uc : Pf Γ (entry R u c) T)
    (k : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ r, Pf Δ (.mem r (f (α 14))) T → Pf Δ (entry (f (α 15)) r (f p)) T →
        Pf Δ (entry (f (α 15)) r (f u)) T → Pf Δ .bot d) :
    Pf Γ .bot (max (2*T+210) d+48) := by
  let P := Measure.Pinned.together ((targetSite α).map Fin.succ) 0 p.succ u.succ
  have j := added P Γ
  have h : Hit Γ (ex P) (2*T+210) :=
    ⟨jointOfEdge a.introHead (pad a.desc (by decide)) l.live l.cut uc,of_decide_eq_true rfl⟩
  have z := k j 0 (pad h.opened.left.pf (by decide))
    (pad h.opened.right.left.pf (by decide)) (pad h.opened.right.right.pf (by decide))
  exact h.elim (p:=.bot) (done z) (of_decide_eq_true rfl)

theorem memberByRefutation (w : Site n) (q x y : Fin n)
    (k : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ d, Pf Δ (Force.valid (w.map f) d) T → Pf Δ (Force.edge (w.map f) d (f q)) T →
      Pf Δ (N (found (w.map f) d (f x) (f y))) 0 → Pf Δ .bot e) :
    Pf Γ (memAt w q x y) (e+16) := by
  let P := link (w.map Fin.succ) 0 q.succ
  let X := found (w.map Fin.succ) 0 x.succ y.succ
  let Δ := P :: Γ.map (rename Fin.succ)
  have j : Force.extend Fin.succ Γ (N X :: Δ) := fun _ h =>
    .tail _ (.tail _ (List.mem_map_of_mem h))
  have l : Hit (N X :: Δ) P 0 :=
    ⟨get (.tail _ List.mem_cons_self),small (Atoms.Mem.linkDepth ..)⟩
  have z := k j 0 (pad l.left.pf (by decide)) (pad l.right.pf (by decide))
    (get List.mem_cons_self)
  have b : Pf Δ X (e+10) := by
    have v : depth X ≤ 260 := Atoms.Mem.foundDepth ..
    apply z.impI.classical.enlarge _ le_rfl
    simp only [price,depth,K]
    omega
  exact Atoms.Mem.introMem b

theorem denyFound (no : Pf Γ (N (found A p x y)) 0)
    (live : Pf Γ (Force.valid A q) (2*T)) (l : Pf Γ (Force.edge A q p) (2*T))
    (a : Pf Γ (Atoms.EqLogic.active A q z y) (2*T+221))
    (eq : Pf Γ (eqAt A q x z) (2*T+512)) : Pf Γ .bot (2*T+585) :=
  ap no (Foundation.putFound live l (Foundation.putHit a eq))

end Literal
end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingCrossMemberBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingCrossMemberDown
section


/-! # A final membership test gives a witness below any early refinement -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry comp T)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost
open GraphKit.Orders (stepF regularF coordinateF inLevelF cutF dep_step
  dep_coord dep_cut dep_raw dep_in dep_triple dep_con dep_fire relationF dep_relation
  edgeF carrierF dep_edge dep_set)
open Prepared.Bearing.HeadSite
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z u v w g s t r a b c i j : Fin n} {f : Fin n → Fin m}
variable {α : Fin 19 → Fin n} {Ω : List (HF.Formula 1)} {R S : Fin n}
open private shortCut from Hub.ForcingJointSetup
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Atoms.Mem (found link moveFound)
open Force (N Site)
open Measure.Pinned (sourceSite targetSite)
open GraphKit.NameTests (nameSet)
attribute [local irreducible] Force.tr Atoms.EqLogic.active
variable {A : Site n} {p q : Fin n}

namespace Literal

private theorem fromSample (a : Scope Γ Ω α R S y) (ih : Children Γ α R S x y)
    (vd : Pf Γ (.mem u (α 3)) T)
    (vr : Pf Γ (.mem r (α 14)) T) (rd : Pf Γ (entry (α 15) r u) T)
    (vs : Pf Γ (.mem s (α 14)) T) (sr : Pf Γ (entry (α 15) s r) T)
    (act : Pf Γ (Atoms.EqLogic.active (targetSite α) s z y) T)
    (eq : Pf Γ (eqAt (targetSite α) s x z) T)
    (no : Pf Γ (N (found (sourceSite α R S) u x y)) 0) :
    Pf Γ .bot (2*T+633) := by
  refine pad (a.withCut (d:=2*T+585) vs ?_) (by decide)
  intro m Δ f j c pt
  have b := a.map j
  have h := b.through (r:=f r) (u:=f u) pt (carry j vr) (carry j vd)
    (carry j sr) (carry j rd)
  have v := validCutAt b.introHead pt.live pt.cut
  have e := ih.down j (f s) c (f z) pt (carryActive j act) (carryEq j eq)
  have ac := activityDown (x:=f y) (u:=f z) b.introHead (pad b.desc (by decide))
    b.names pt.live pt.cut b.ny (carryActive j act)
  have n₀ := carry j no
  rw [N,rename,moveFound,rename] at n₀
  exact denyFound (A:=sourceSite (f ∘ α) (f R) (f S)) (p:=f u) (x:=f x) (y:=f y) n₀ v h ac e

private theorem fromLift (a : Scope Γ Ω α R S y) (ih : Children Γ α R S x y)
    (vd : Pf Γ (.mem u (α 3)) T)
    (vr : Pf Γ (.mem r (α 14)) T) (rd : Pf Γ (entry (α 15) r u) T)
    (rp : Pf Γ (entry (α 15) r p) T)
    (source : Pf Γ (memAt (targetSite α) p x y) T)
    (no : Pf Γ (N (found (sourceSite α R S) u x y)) 0) :
    Pf Γ .bot (2*T+793) := by
  refine pad (Foundation.witness (q:=r) (k:=2*T+633) source vr rp ?_) (by decide)
  intro m Δ f j s z vs sr act eq
  have n₀ := carry j no
  rw [N,rename,moveFound,rename] at n₀
  exact fromSample (s:=s) (z:=z) (r:=f r) (u:=f u) (a.map j) (ih.map j)
    (carry j vd) (carry j vr) (carry j rd) (pad vs (by decide)) (pad sr (by decide))
    (pad act (by decide)) (pad eq (by decide)) n₀

theorem memberDown (a : Scope Γ Ω α R S y) (ih : Children Γ α R S x y)
    (pt : Point Γ α p c) (source : Pf Γ (memAt (targetSite α) p x y) T) :
    Pf Γ (memAt (sourceSite α R S) c x y) (2*T+857) := by
  refine memberByRefutation (e:=2*T+841) _ _ _ _ ?_
  intro m Δ f j d vd dc no
  have b := a.map j
  refine pad (b.withJoint (u:=d) (d:=2*T+793) (pt.map j) dc ?_) (by decide)
  intro l Ξ g k r vr rp rd
  have n₀ := carry k no
  rw [N,rename,moveFound,rename] at n₀
  exact fromLift (r:=r) (u:=g d) (p:=g (f p)) (b.map k) ((ih.map j).map k)
    (carry k vd) vr rd rp (Foundation.carryMem (comp j k) source) n₀

end Literal
end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingCrossMemberDown

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingCrossMember
section


/-! # Persist both parts of an early hit to the cut of a common refinement -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry comp T)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost
open GraphKit.Orders (stepF regularF coordinateF inLevelF cutF dep_step
  dep_coord dep_cut dep_raw dep_in dep_triple dep_con dep_fire relationF dep_relation
  edgeF carrierF dep_edge dep_set)
open Prepared.Bearing.HeadSite
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z u v w g s t r a b c i j : Fin n} {f : Fin n → Fin m}
variable {α : Fin 19 → Fin n} {Ω : List (HF.Formula 1)} {R S : Fin n}
open private shortCut from Hub.ForcingJointSetup
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Atoms.Mem (found link moveFound)
open Force (N Site)
open Measure.Pinned (sourceSite targetSite)
open GraphKit.NameTests (nameSet)
attribute [local irreducible] Force.tr Atoms.EqLogic.active
variable {A : Site n} {p q : Fin n}

namespace Literal

theorem expansion (a : Scope Γ Ω α R S y) (w : Site n) :
    Atoms.EqLogic.Expansion Γ w := by
  have data := graphInputs (collectionAtHead a.col)
  have sets : Atoms.Equation.Sets (setupTheory (insert Ω)) :=
    ⟨inputEquality _,inputPairing _,data.union,data.filter⟩
  intro m Δ f j
  exact sets.expansionAt data.instances ((headClosed _).map a.introHead) w j

private theorem preserve (a : Scope Γ Ω α R S y) (ih : Children Γ α R S x y)
    (vu : Pf Γ (.mem u (α 3)) 512)
    (ac : Pf Γ (Atoms.EqLogic.active (sourceSite α R S) u z y) 512)
    (eq : Pf Γ (eqAt (sourceSite α R S) u x z) 512)
    (pt : Point Γ α t b) (vb : Pf Γ (.mem b (α 3)) 0)
    (bu : Pf Γ (entry R b u) 0) (tr : Pf Γ (entry (α 15) t r) T)
    (no : Pf Γ (N (found (targetSite α) r x y)) 0) : Pf Γ .bot (2*T+585) := by
  have o := earlyPreorder a.introHead a.car a.desc S
  have l := Atoms.EqLogic.persist o (expansion a _) u b x z
  have h := ap (ap (ap (ap l vu) vb) bu) eq
  unfold Atoms.EqLogic.active at ac
  have act := Force.active_down (x:=z) (y:=y) (q:=u) (r:=b) o vu
    (pad vb (by decide)) (pad bu (by decide)) ac
  have act' : Pf Γ (Atoms.EqLogic.active (sourceSite α R S) b z y) T := by
    unfold Atoms.EqLogic.active
    exact pad act (by decide)
  have e := ih.up (Force.sameContext Γ) t b z pt act' (pad h (by decide))
  have m := activityUp a.introHead (pad a.desc (by decide)) pt.live pt.cut act'
  exact denyFound (A:=targetSite α) (p:=r) (q:=t) (x:=x) (y:=y) (z:=z)
    no (pad pt.live (by decide)) (pad tr (by decide)) m e

private theorem atCommon (a : Scope Γ Ω α R S y) (ih : Children Γ α R S x y)
    (vu : Pf Γ (.mem u (α 3)) 512)
    (ac : Pf Γ (Atoms.EqLogic.active (sourceSite α R S) u z y) 512)
    (eq : Pf Γ (eqAt (sourceSite α R S) u x z) 512)
    (pt : Point Γ α t b) (tu : Pf Γ (entry (α 15) t u) T)
    (tr : Pf Γ (entry (α 15) t r) T)
    (no : Pf Γ (N (found (targetSite α) r x y)) 0) : Pf Γ .bot (2*T+591) := by
  let A := HF.Formula.mem b (α 3)
  let B := entry R b u
  let Ξ := B :: A :: Γ
  have j : Force.extend id Γ Ξ := comp (push Γ A) (push _ B)
  have v := validCutAt a.introHead pt.live pt.cut
  have l := crossDown a.introHead (pad a.desc (by decide)) pt.live pt.cut (pad vu (by decide)) tu
  have h := preserve (u:=u) (z:=z) (r:=r) (a.map j) (ih.map j)
    (extra B (extra A vu)) (extra B (extra A ac)) (extra B (extra A eq)) (pt.map j)
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
    (extra B (extra A tr)) (extra B (extra A no))
  have w := shortCut (extra A l) h (of_decide_eq_true rfl) (of_decide_eq_true rfl) (by decide)
  exact shortCut v w (of_decide_eq_true rfl) (of_decide_eq_true rfl) (by decide)

private theorem liftSample (a : Scope Γ Ω α R S y) (ih : Children Γ α R S x y)
    (pt : Point Γ α r b) (vu : Pf Γ (.mem u (α 3)) 512)
    (ub : Pf Γ (entry R u b) 512)
    (ac : Pf Γ (Atoms.EqLogic.active (sourceSite α R S) u z y) 512)
    (eq : Pf Γ (eqAt (sourceSite α R S) u x z) 512)
    (no : Pf Γ (N (found (targetSite α) r x y)) 0) : Pf Γ .bot (2*T+687) := by
  refine pad (a.withJoint (d:=2*T+639) pt (pad ub (by decide)) ?_) (by decide)
  intro m Δ f j t vt tr tu
  refine pad ((a.map j).withCut (d:=2*T+591) vt ?_) (by decide)
  intro l Ξ g k c v
  have n₀ := carry (comp j k) no
  rw [N,rename,moveFound,rename] at n₀
  exact atCommon (u:=g (f u)) (z:=g (f z)) (r:=g (f r)) ((a.map j).map k)
    ((ih.map j).map k) (carry (comp j k) vu) (carryActive (comp j k) ac)
    (carryEq (comp j k) eq) v (carry k tu) (carry k tr) n₀

private theorem testEarly (a : Scope Γ Ω α R S y) (ih : Children Γ α R S x y)
    (pt : Point Γ α r b)
    (vb : Pf Γ (.mem b (α 3)) 0) (bc : Pf Γ (entry R b c) 0)
    (source : Pf Γ (memAt (sourceSite α R S) c x y) T)
    (no : Pf Γ (N (found (targetSite α) r x y)) 0) : Pf Γ .bot (2*T+847) := by
  refine pad (Foundation.witness (q:=b) (k:=2*T+687) source vb bc ?_) (by decide)
  intro m Δ f j u z vu ub act eq
  have n₀ := carry j no
  rw [N,rename,moveFound,rename] at n₀
  exact liftSample (u:=u) (z:=z) (a.map j) (ih.map j) (pt.map j) vu ub act eq n₀

private theorem testCut (a : Scope Γ Ω α R S y) (ih : Children Γ α R S x y)
    (p₀ : Point Γ α p c) (r₀ : Point Γ α r b)
    (rp : Pf Γ (entry (α 15) r p) T)
    (source : Pf Γ (memAt (sourceSite α R S) c x y) T)
    (no : Pf Γ (N (found (targetSite α) r x y)) 0) : Pf Γ .bot (2*T+853) := by
  let A := HF.Formula.mem b (α 3)
  let B := entry R b c
  let Ξ := B :: A :: Γ
  have j : Force.extend id Γ Ξ := comp (push Γ A) (push _ B)
  have v := validCutAt a.introHead r₀.live r₀.cut
  have l := monotoneCut a.introHead (pad a.desc (by decide)) p₀.live p₀.cut r₀.live r₀.cut rp
  have h := testEarly (c:=c) (a.map j) (ih.map j) (r₀.map j)
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
    (extra B (extra A source)) (extra B (extra A no))
  have w := shortCut (extra A l) h (of_decide_eq_true rfl) (of_decide_eq_true rfl) (by decide)
  exact shortCut v w (of_decide_eq_true rfl) (of_decide_eq_true rfl) (by decide)

theorem memberUp (a : Scope Γ Ω α R S y) (ih : Children Γ α R S x y)
    (pt : Point Γ α p c) (source : Pf Γ (memAt (sourceSite α R S) c x y) T) :
    Pf Γ (memAt (targetSite α) p x y) (2*T+917) := by
  refine memberByRefutation (e:=2*T+901) _ _ _ _ ?_
  intro m Δ f j r vr rp no
  refine pad ((a.map j).withCut (p:=r) (d:=2*T+853) vr ?_) (by decide)
  intro l Ξ g k b v
  have n₀ := carry k no
  rw [N,rename,moveFound,rename] at n₀
  exact testCut ((a.map j).map k) ((ih.map j).map k) ((pt.map j).map k) v (carry k rp)
    (Foundation.carryMem (comp j k) source) n₀

end Literal
end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingCrossMember

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingCrossClaim
section




/-! # Uniform comparison of equality with an early name suffices for both membership directions -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry comp T)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost
open GraphKit.Orders (stepF regularF coordinateF inLevelF cutF dep_step
  dep_coord dep_cut dep_raw dep_in dep_triple dep_con dep_fire relationF dep_relation
  edgeF carrierF dep_edge dep_set)
open Prepared.Bearing.HeadSite
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z u v w g s t r a b c i j : Fin n} {f : Fin n → Fin m}
variable {α : Fin 19 → Fin n} {Ω : List (HF.Formula 1)} {R S : Fin n}
open private shortCut from Hub.ForcingJointSetup
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Atoms.Mem (found link moveFound)
open Force (N Site)
open Measure.Pinned (sourceSite targetSite)
open GraphKit.NameTests (nameSet)
variable {A E : Site n} {p q : Fin n}

namespace Literal

open Foundation.Chain (eval box)
open Atoms.EqLogic (renEq)

def atCut (A E : Site n) (a x y p c : Fin n) :=
  (cutF p a c).imp ((HF.Formula.mem c E.carrier).imp
    (iffF (eqAt A p x y) (eqAt E c x y)))

def atPoint (A E : Site n) (a x y p : Fin n) :=
  (HF.Formula.mem p A.carrier).imp (.all (atCut (A.map Fin.succ) (E.map Fin.succ)
    a.succ x.succ y.succ p.succ 0))

def against (A E : Site n) (a x y : Fin n) :=
  (HF.Formula.mem y E.names).imp (.all (atPoint (A.map Fin.succ) (E.map Fin.succ)
    a.succ x.succ y.succ 0))

def claim (A E : Site n) (a x : Fin n) :=
  (HF.Formula.mem x E.names).imp (.all (against (A.map Fin.succ) (E.map Fin.succ)
    a.succ x.succ 0))

theorem renameClaim (f : Fin n → Fin m) :
    rename f (claim A E a x) = claim (A.map f) (E.map f) (f a) (f x) := by
  simp only [claim,against,atPoint,atCut,iffF,Line.rename_and,rename,renCut,renEq]
  rfl

def P : HF.Formula 7 := claim ⟨2,3,1⟩ ⟨4,5,1⟩ 6 0

def params (α : Fin 19 → Fin n) (R S : Fin n) : Fin 6 → Fin n :=
  Fin.cases S (Fin.cases (α 14) (Fin.cases (α 15)
    (Fin.cases (α 3) (Fin.cases R (fun _ => α 9)))))

theorem paramsMap (f : Fin n → Fin m) :
    f ∘ params α R S = params (f ∘ α) (f R) (f S) := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
    (Fin.cases rfl (fun _ => rfl))))) i

theorem evalP (α : Fin 19 → Fin n) (R S x : Fin n) :
    eval P (params α R S) x = claim (targetSite α) (sourceSite α R S) (α 9) x := by
  rw [eval,P,renameClaim]
  rfl

attribute [local irreducible] Force.tr

theorem claimDepth (A E : Site n) (a x : Fin n) : depth (claim A E a x) ≤ 100 := by
  have h := Atoms.EqLogic.eqDepth (((A.map Fin.succ).map Fin.succ).map Fin.succ)
    (Fin.succ 0) x.succ.succ.succ (Fin.succ 0).succ
  have l := Atoms.EqLogic.eqDepth (((E.map Fin.succ).map Fin.succ).map Fin.succ)
    0 x.succ.succ.succ (Fin.succ 0).succ
  have k := dep_cut (Fin.succ 0) a.succ.succ.succ 0
  simp only [claim,against,atPoint,atCut,iffF,depth_and,depth]
  omega

theorem smallP : depth P ≤ 100 := claimDepth _ _ _ _

theorem specializeP (i : Force.extend α (head Ω) Γ)
    (h : Pf Γ (eval P (params α R S) x) T)
    (nx : Pf Γ (.mem x S) (2*T)) (nz : Pf Γ (.mem z S) (2*T)) (pt : Point Γ α p c) :
    Hit Γ (iffF (eqAt (targetSite α) p x z) (eqAt (sourceSite α R S) c x z)) (2*T+11) := by
  rw [evalP] at h
  have l := ((Hit.mk h (small (claimDepth ..))).ap nx).atSlot z
  simp only [against,atPoint,atCut,iffF,Line.rename_and,rename,renCut,renEq] at l
  have u := (l.ap nz).atSlot p
  simp only [Line.rename_and,rename,renCut,renEq] at u
  have v := (u.ap pt.live).atSlot c
  simp only [Line.rename_and,rename,renCut,renEq] at v
  exact (v.ap pt.cut).ap (validCutAt i pt.live pt.cut)

end Literal
end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingCrossClaim

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingCrossClaimChild
section


/-! # Applying the predecessor assertion to a named child -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry comp T)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost
open GraphKit.Orders (stepF regularF coordinateF inLevelF cutF dep_step
  dep_coord dep_cut dep_raw dep_in dep_triple dep_con dep_fire relationF dep_relation
  edgeF carrierF dep_edge dep_set)
open Prepared.Bearing.HeadSite
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z u v w g s t r a b c i j : Fin n} {f : Fin n → Fin m}
variable {α : Fin 19 → Fin n} {Ω : List (HF.Formula 1)} {R S : Fin n}
open private shortCut from Hub.ForcingJointSetup
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Atoms.Mem (found link moveFound)
open Force (N Site)
open Measure.Pinned (sourceSite targetSite)
open GraphKit.NameTests (nameSet)
variable {A E : Site n} {p q : Fin n}

namespace Literal

open Foundation.Chain (eval box)
open Atoms.EqLogic (renEq active Side)
open Line.Ground (beforeF)
open Foundation.Chain (viaActive carryEval)
attribute [local irreducible] Force.tr

theorem Scope.activeName (s : Scope Γ Ω α R S y)
    (act : Pf Γ (Atoms.EqLogic.active A p z y) T) :
    Pf Γ (.mem z S) (2*T) := by
  let P := HF.Formula.mem y S
  let Q := Atoms.EqLogic.active A p z y
  let Ξ := Q :: P :: Γ
  have i : Force.extend id Γ Ξ := comp (push Γ P) (push _ Q)
  have h := carry s.introHead (heights Ω).1
  rw [renReg] at h
  have reg : Hit Γ (regularF (α 9)) 896 := ⟨h,small (regDepth ..)⟩
  rw [regularF,GraphKit.Orders.regular,Line.rename_and] at reg
  let w : Site n := ⟨A.carrier,A.order,S⟩
  have t := Decide.NameChild.ofActive (w:=w) (p:=p) (x:=y) (y:=z)
    ((atSetup Ω).ground.map (comp s.introHead i)) (extra Q (extra P reg.left.pf))
    (extra Q (extra P s.names)) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have u := shortCut (extra P act) t (small (Atoms.EqLogic.activeDepth ..))
    (of_decide_eq_true rfl) (by decide)
  exact pad (shortCut s.ny u (of_decide_eq_true rfl) (of_decide_eq_true rfl) (by decide)) (by decide)

abbrev priorAt (α : Fin 19 → Fin n) (R S x : Fin n) :=
  eval (beforeF (box (box P))) (params α R S) x

theorem priorMap (j : Force.extend f Γ Δ) (h : Pf Γ (priorAt α R S x) d) :
    Pf Δ (priorAt (f ∘ α) (f R) (f S) (f x)) d := by
  have u := carryEval j h
  rw [paramsMap] at u
  exact u

theorem evalMap (j : Force.extend f Γ Δ) (h : Pf Γ (eval P (params α R S) x) d) :
    Pf Δ (eval P (params (f ∘ α) (f R) (f S)) (f x)) d := by
  have u := carryEval j h
  rw [paramsMap] at u
  exact u

theorem predecessor (s : Scope Γ Ω α R S x) (ih : Pf Γ (priorAt α R S x) 0)
    (act : Pf Γ (Atoms.EqLogic.active A p z x) 0) : Pf Γ (eval P (params α R S) z) T :=
  pad (viaActive ((atSetup Ω).ground.map s.introHead).equality
    (smallP.trans (by decide)) ih act) (by decide)

theorem childrenOfP (s : Scope Γ Ω α R S y)
    (nx : Pf Γ (.mem x S) (2*T))
    (h : Pf Γ (eval P (params α R S) x) T) : Children Γ α R S x y := by
  constructor
  · intro m Δ f j p c z pt act eq
    have b := s.map j
    have k := specializeP (x:=f x) (z:=z) b.introHead (evalMap j h)
      (carry j nx) (b.activeName act) pt
    exact pad (ap k.left.pf eq) (by decide)
  · intro m Δ f j p c z pt act eq
    have b := s.map j
    have k := specializeP (x:=f x) (z:=z) b.introHead (evalMap j h)
      (carry j nx) (b.activeName act) pt
    exact pad (ap k.right.pf eq) (by decide)

theorem forwardChildren (u₀ : Scope Γ Ω α R S x) (v₀ : Scope Γ Ω α R S y)
    (ih : Pf Γ (priorAt α R S x) 0) (act : Pf Γ (Atoms.EqLogic.active A p u x) 0) :
    Children Γ α R S u y :=
  childrenOfP v₀ (u₀.activeName (pad act (by decide))) (predecessor u₀ ih act)

end Literal
end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingCrossClaimChild

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingCrossChildren
section


/-! # Using the child of the induction variable in either inclusion -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry comp T)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost
open GraphKit.Orders (stepF regularF coordinateF inLevelF cutF dep_step
  dep_coord dep_cut dep_raw dep_in dep_triple dep_con dep_fire relationF dep_relation
  edgeF carrierF dep_edge dep_set)
open Prepared.Bearing.HeadSite
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z u v w g s t r a b c i j : Fin n} {f : Fin n → Fin m}
variable {α : Fin 19 → Fin n} {Ω : List (HF.Formula 1)} {R S : Fin n}
open private shortCut from Hub.ForcingJointSetup
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Atoms.Mem (found link moveFound)
open Force (N Site)
open Measure.Pinned (sourceSite targetSite)
open GraphKit.NameTests (nameSet)
variable {A E : Site n} {p q : Fin n}

namespace Literal

open Foundation.Chain (eval box)
open Atoms.EqLogic (renEq active Side)
open Line.Ground (beforeF)
open Foundation.Chain (viaActive carryEval)
attribute [local irreducible] Force.tr

private theorem swapped (s : Scope Γ Ω α R S y)
    (live : Pf Γ (Force.valid A p) (2*T))
    (h : Pf Γ (eqAt A p x z) d) :
    Pf Γ (eqAt A p z x) (max (2*T) d+6) := by
  let V := Force.valid A p
  let Q := eqAt A p x z
  let Ξ := Q :: V :: Γ
  have j : Force.extend id Γ Ξ := comp (push Γ V) (push _ Q)
  have law : Atoms.EqLogic.Expansion Ξ A := expansion (s.map j) A
  have v : Pf Ξ V 512 := get (.tail _ List.mem_cons_self)
  have t := Atoms.EqLogic.split (x:=x) (y:=z) law v (get List.mem_cons_self)
  have r := Atoms.EqLogic.merge law v (pad t.2 (by decide)) (pad t.1 (by decide))
  have b := shortCut (extra V h) (pad r (show 2^241+30 ≤ max (2*T) d by unfold T; omega))
    (small (Atoms.EqLogic.eqDepth ..)) (small (Atoms.EqLogic.eqDepth ..)) (by omega)
  exact shortCut live b (of_decide_eq_true rfl) (small (Atoms.EqLogic.eqDepth ..)) (by omega)

private theorem reverseHit (s : Scope Γ Ω α R S x)
    (ih : Pf Γ (priorAt α R S x) 0) (pt : Point Γ α p c)
    (nu : Pf Γ (.mem u S) (2*T)) (act : Pf Γ (Atoms.EqLogic.active A q z x) T) :
    Hit Γ (iffF (eqAt (targetSite α) p z u) (eqAt (sourceSite α R S) c z u)) (2*T+14) := by
  let Q := Atoms.EqLogic.active A q z x
  have j := push Γ Q
  have h := predecessor (A:=A) (p:=q) (z:=z) (s.map j) (extra Q ih) (get List.mem_cons_self)
  have k := specializeP (x:=z) (z:=u) (comp s.introHead j) h
    (extra Q (s.activeName act)) (extra Q nu) (pt.map j)
  exact ⟨shortCut act k.pf (small (Atoms.EqLogic.activeDepth ..)) k.size (by decide),k.size⟩

theorem reverseChildren (s : Scope Γ Ω α R S x) (t : Scope Γ Ω α R S y)
    (ih : Pf Γ (priorAt α R S x) 0) (act : Pf Γ (Atoms.EqLogic.active A q u y) 0) :
    Children Γ α R S u x := by
  have nu := t.activeName (pad act (by decide))
  constructor
  · intro m Δ f j p c z pt a eq
    have b := s.map j
    have k := reverseHit (u:=f u) b (priorMap j ih) pt (carry j nu) a
    have vc := validCutAt b.introHead pt.live pt.cut
    have h := swapped (A:=targetSite (f ∘ α)) (p:=p) b (pad pt.live (by decide)) eq
    exact pad (swapped (A:=sourceSite (f ∘ α) (f R) (f S)) (p:=c) b vc (ap k.left.pf h)) (by decide)
  · intro m Δ f j p c z pt a eq
    have b := s.map j
    have k := reverseHit (u:=f u) b (priorMap j ih) pt (carry j nu) a
    have vc := validCutAt b.introHead pt.live pt.cut
    have h := swapped (A:=sourceSite (f ∘ α) (f R) (f S)) (p:=c) b vc eq
    exact pad (swapped (A:=targetSite (f ∘ α)) (p:=p) b (pad pt.live (by decide)) (ap k.right.pf h)) (by decide)

/-- The variable to which induction applies may be either argument of inclusion. -/
theorem childrenOfSide (s : Scope Γ Ω α R S x) (t : Scope Γ Ω α R S y)
    (ih : Pf Γ (priorAt α R S x) 0) (side : Atoms.EqLogic.Side x y a b)
    (act : Pf Γ (Atoms.EqLogic.active A q u a) 0) : Children Γ α R S u b := by
  rcases side with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact forwardChildren s t ih act
  · exact reverseChildren s t ih act

end Literal
end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingCrossChildren

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingCrossHigher
section


/-! # Carrying an early inclusion to the final site -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry comp T)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost
open GraphKit.Orders (stepF regularF coordinateF inLevelF cutF dep_step
  dep_coord dep_cut dep_raw dep_in dep_triple dep_con dep_fire relationF dep_relation
  edgeF carrierF dep_edge dep_set)
open Prepared.Bearing.HeadSite
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z u v w g s t r a b c i j : Fin n} {f : Fin n → Fin m}
variable {α : Fin 19 → Fin n} {Ω : List (HF.Formula 1)} {R S : Fin n}
open private shortCut from Hub.ForcingJointSetup
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Atoms.Mem (found link moveFound)
open Force (N Site)
open Measure.Pinned (sourceSite targetSite)
open GraphKit.NameTests (nameSet)
variable {A E : Site n} {p q : Fin n}

namespace Literal

open Foundation.Chain (eval box)
open Atoms.EqLogic (renEq active Side)
open Line.Ground (beforeF)
open Foundation.Chain (viaActive carryEval)
attribute [local irreducible] Force.tr

open Atoms.EqLogic (included liftLower liftChild lower selectChild carryIncl atLower atChild
  introLower introChild)
attribute [local irreducible] Atoms.EqLogic.active

theorem onSide (s : Scope Γ Ω α R S a) (t : Scope Γ Ω α R S b)
    (ih : Pf Γ (priorAt α R S x) 0) (side : Atoms.EqLogic.Side x y a b)
    (act : Pf Γ (Atoms.EqLogic.active A q u a) 0) : Children Γ α R S u b := by
  rcases side with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact forwardChildren s t ih act
  · exact reverseChildren t s ih act

/-- Cut in the three tests at an active child before using the small inclusion rules. -/
theorem withMember (inc : Pf Γ (included A p a b) Atoms.EqLogic.H)
    (v : Pf Γ (Force.valid A q) (2*T)) (e : Pf Γ (Force.edge A q p) (2*T+32))
    (act : Pf Γ (Atoms.EqLogic.active A q u a) (2*T+221))
    (hi : 2*T+221 ≤ d)
    (go : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      Pf Δ (memAt A q u b) T → Pf Δ .bot d) : Pf Γ .bot (d+9) := by
  let V := Force.valid A q
  let L := Force.edge A q p
  let X := Atoms.EqLogic.active A q u a
  let Ξ := X :: L :: V :: Γ
  have j : Force.extend id Γ Ξ := comp (comp (push Γ V) (push _ L)) (push _ X)
  have h := atLower (extra X (extra L (extra V inc)))
    (q:=q) (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
  have k := go j (pad (atChild (z:=u) h (get List.mem_cons_self)) (by decide))
  have l := shortCut (extra L (extra V act)) k (small (Atoms.EqLogic.activeDepth ..))
    (of_decide_eq_true rfl) hi
  have m := shortCut (extra V e) l (of_decide_eq_true rfl) (of_decide_eq_true rfl) (by omega)
  exact shortCut v m (of_decide_eq_true rfl) (of_decide_eq_true rfl) (by omega)

private theorem liftAt (s : Scope Γ Ω α R S a) (t : Scope Γ Ω α R S b)
    (ih : Children Γ α R S u b) (pt : Point Γ α p c)
    (inc : Pf Γ (included (sourceSite α R S) c a b) Atoms.EqLogic.H)
    (v : Pf Γ (.mem r (α 14)) T) (rp : Pf Γ (entry (α 15) r p) T)
    (act : Pf Γ (Atoms.EqLogic.active (targetSite α) r u a) T)
    (no : Pf Γ (N (memAt (targetSite α) r u b)) 0) : Pf Γ .bot (2*T+975) := by
  refine pad (s.withCut (p:=r) (d:=2*T+927) v ?_) (by decide)
  intro m Δ f j z zpt
  have g := s.map j
  have vz := validCutAt g.introHead zpt.live zpt.cut
  have cz := monotoneCut g.introHead (pad g.desc (by decide)) (pt.map j).live
    (pt.map j).cut zpt.live zpt.cut (carry j rp)
  have ac := activityDown (u:=f u) (x:=f a) g.introHead (pad g.desc (by decide)) g.names
    zpt.live zpt.cut g.ny (carryActive j act)
  refine withMember (A:=sourceSite (f ∘ α) (f R) (f S)) (q:=z) (u:=f u)
    (d:=2*T+918) (carryIncl j inc) vz cz ac (by decide) ?_
  intro Ξ k m₀
  have yes := memberUp ((t.map j).map k) ((ih.map j).map k) (zpt.map k) m₀
  have n₀ := carry (comp j k) no
  rw [N,rename,Atoms.EqLogic.renMem,rename] at n₀
  exact ap n₀ yes

theorem introduceIncl (A : Site n) (p a b : Fin n)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ r u, Pf Δ (Force.valid (A.map f) r) 0 → Pf Δ (Force.edge (A.map f) r (f p)) 0 →
      Pf Δ (Atoms.EqLogic.active (A.map f) r u (f a)) 0 →
      Pf Δ (memAt (A.map f) r u (f b)) d) : Pf Γ (included A p a b) (d+14) := by
  have i := comp (liftLower Γ A p) (liftChild _ (A.map Fin.succ) 0 a.succ)
  refine introLower (d:=d+6) (introChild (d:=d) ?_)
  exact go i 1 0 (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)

theorem inclUp (s : Scope Γ Ω α R S a) (t : Scope Γ Ω α R S b)
    (ih : Pf Γ (priorAt α R S x) 0) (side : Atoms.EqLogic.Side x y a b)
    (pt : Point Γ α p c) (inc : Pf Γ (included (sourceSite α R S) c a b) Atoms.EqLogic.H) :
    Pf Γ (included (targetSite α) p a b) (2*T+999) := by
  refine introduceIncl (d:=2*T+985) _ _ _ _ ?_
  intro m Δ f j r u v rp act
  have g := s.map j
  have l := t.map j
  have k := onSide g l (priorMap j ih) (side.map f) act
  let M := memAt (targetSite (f ∘ α)) r u (f b)
  have i := push Δ (N M)
  have bad := liftAt (r:=r) (u:=u) (g.map i) (l.map i) (k.map i) ((pt.map j).map i)
    (extra (N M) (carryIncl j inc)) (pad (extra (N M) v) (by decide))
    (pad (extra (N M) rp) (by decide)) (pad (extra (N M) act) (by decide)) (get List.mem_cons_self)
  have sm : depth M ≤ 86 := Atoms.Mem.memDepth ..
  apply bad.impI.classical.enlarge _ le_rfl
  simp only [price,depth,K]
  omega

end Literal
end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingCrossHigher

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingCrossLowerHit
section


/-! # Refuting a forced negative membership test at the cut of a common refinement -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry comp T)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost
open GraphKit.Orders (stepF regularF coordinateF inLevelF cutF dep_step
  dep_coord dep_cut dep_raw dep_in dep_triple dep_con dep_fire relationF dep_relation
  edgeF carrierF dep_edge dep_set)
open Prepared.Bearing.HeadSite
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z u v w g s t r a b c i j : Fin n} {f : Fin n → Fin m}
variable {α : Fin 19 → Fin n} {Ω : List (HF.Formula 1)} {R S : Fin n}
open private shortCut from Hub.ForcingJointSetup
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Atoms.Mem (found link moveFound)
open Force (N Site)
open Measure.Pinned (sourceSite targetSite)
open GraphKit.NameTests (nameSet)
variable {A E : Site n} {p q : Fin n}

namespace Literal

open Foundation.Chain (eval box)
open Atoms.EqLogic (renEq active Side)
open Line.Ground (beforeF)
open Foundation.Chain (viaActive carryEval)
attribute [local irreducible] Force.tr

open Atoms.EqLogic (included liftLower liftChild lower selectChild carryIncl atLower atChild
  introLower introChild)
attribute [local irreducible] Atoms.EqLogic.active

open Atoms.EqLogic (transAt carryTwo)
open Force (tr)

theorem atJoint (s : Scope Γ Ω α R S a) (t : Scope Γ Ω α R S b)
    (ih : Children Γ α R S u b) (pt : Point Γ α r z)
    (inc : Pf Γ (included (targetSite α) p a b) Atoms.EqLogic.H)
    (vd : Pf Γ (.mem w (α 3)) 0) (act : Pf Γ (Atoms.EqLogic.active (sourceSite α R S) w u a) 0)
    (ve : Pf Γ (.mem v (α 3)) 0) (ed : Pf Γ (entry R v w) 0)
    (rp : Pf Γ (entry (α 15) r p) T) (re : Pf Γ (entry (α 15) r v) T)
    (no : Pf Γ (tr (sourceSite α R S) v (two u b) (N (.mem 0 1))) 0) :
    Pf Γ .bot (2*T+877) := by
  let V := HF.Formula.mem z (α 3)
  let L := entry R z v
  let Ξ := L :: V :: Γ
  have j : Force.extend id Γ Ξ := comp (push Γ V) (push _ L)
  have g := s.map j
  have vz := validCutAt s.introHead pt.live pt.cut
  have ze := crossDown s.introHead (pad s.desc (by decide)) pt.live pt.cut
    (pad ve (by decide)) re
  have o := earlyPreorder g.introHead g.car g.desc S
  have zd := transAt (p:=w) (q:=v) (u:=z) o (pad (extra L (extra V vd)) (by decide))
    (pad (extra L (extra V ve)) (by decide)) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self) (pad (extra L (extra V ed)) (by decide))
  unfold Atoms.EqLogic.active at act
  have e := Force.active_down (q:=w) (r:=z) (x:=u) (y:=a) o
    (pad (extra L (extra V vd)) (by decide)) (get (.tail _ List.mem_cons_self)) zd
    (pad (extra L (extra V act)) (by decide))
  have e' : Pf Ξ (Atoms.EqLogic.active (sourceSite α R S) z u a) T := by
    unfold Atoms.EqLogic.active
    exact pad e (by decide)
  have h := activityUp (u:=u) (x:=a) g.introHead (pad g.desc (by decide))
    (pt.map j).live (pt.map j).cut e'
  have bad : Pf Ξ .bot (2*T+871) := by
    refine withMember (q:=r) (u:=u) (d:=2*T+862) (extra L (extra V inc))
      (pad (pt.map j).live (by decide)) (pad (extra L (extra V rp)) (by decide)) h (by decide) ?_
    intro Δ k m
    have m' := memberDown ((t.map j).map k) ((ih.map j).map k) ((pt.map j).map k) m
    have h₀ := Force.mp (q:=z) (a:=.mem 0 1) (b:=.bot) (e:=2*T+857) (by decide)
      (carryTwo (comp j k) no) (carry k (get (Γ:=Ξ) (.tail _ List.mem_cons_self)))
      (Force.carryEdge k (get (Γ:=Ξ) List.mem_cons_self)) m'
    rw [tr,Superhuge.GroundTransfer.Restricted.translate] at h₀
    exact h₀
  have b := shortCut (extra V ze) bad (of_decide_eq_true rfl) (of_decide_eq_true rfl) (by decide)
  exact shortCut vz b (of_decide_eq_true rfl) (of_decide_eq_true rfl) (by decide)

end Literal
end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingCrossLowerHit

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingChoiceTest
section




/-! # The first assigned child of a family member at a small head -/
noncomputable section
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Selector
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Q5.Lower GraphKit
open SetArithmetic (rename)
open Atomic (five)

def hitF {n} (C R σ h i t X : Fin n) : HF.Formula n :=
  andF (rename (five h t X C R) atomic.member)
    (ex (andF (.mem 0 C.succ) (andF (entry R.succ h.succ 0)
      (ex (andF (empty 0) (Term.hasF 1 σ.succ.succ i.succ.succ t.succ.succ 0))))))

def possibleF {n} (C R σ S p X i : Fin n) : HF.Formula n :=
  ex (ex (andF (.mem 1 C.succ.succ) (andF (entry R.succ.succ 1 p.succ.succ)
    (andF (.mem 0 S.succ.succ)
      (hitF C.succ.succ R.succ.succ σ.succ.succ 1 i.succ.succ 0 X.succ.succ)))))

/-- Inside the binders the slots are X, i, h, t, tag, pair, A, S, σ, C, R. -/
def selectorF : HF.Formula 6 :=
  ex <| ex <| ex <| andF (ordered 1 2 3) <| andF (doubleton 0 0 2) <|
  andF (.mem 0 7) <| andF (.mem 1 5) <| ex <| ex <|
  andF (.mem 1 8) <| andF (.mem 0 7) <|
  andF (rename (five 2 0 6 9 10) atomic.member) <|
  andF (hitF 9 10 8 2 1 3 0)
    (.all (.imp (.mem 0 2) (.imp (possibleF 10 11 9 8 3 1 0) .bot)))

theorem selectorDepth : depth selectorF ≤ 160 := by
  simp only [selectorF,possibleF,hitF,depth_and,depth_ex,depth_rename,depth]
  decide +kernel

end Q5Bounds.Frontend.Source.Forcing.Realize.Selector
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingChoiceTest

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingChoiceCost
section


/-! # The bounded Separation instances used for forced Choice -/
noncomputable section
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Selector
open LaverWA0
open Q5Bounds.Q5.Lower.GraphKit (depth depth_and depth_ex depth_rename)

/-- Possible indices have parameters X, p, S, σ, carrier and order. -/
def indexF : HF.Formula 7 := possibleF 5 6 4 3 2 1 0

theorem indexDepth : depth indexF ≤ 160 := by
  simp only [indexF,possibleF,hitF,depth_and,depth_ex,depth_rename,depth]
  decide +kernel

end Q5Bounds.Frontend.Source.Forcing.Realize.Selector
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingChoiceCost

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSetReplayShared
section


/-! # Paying for a list of supplied laws by maximum height

Introduce each expensive law as a raw assumption. Transport the set
proof using only the cheap supply and those assumptions, then discharge
each assumption by a separate cut. The rank check at every cut involves
the same final conclusion, even for a long list of laws.
-/
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open CodeInduction.Line (read)
open Source (Deduction)
open RawAccessibleNames (guard)
variable {n k r d h b : Nat} {F : Ctx} {Γ : Assumptions F}
    {Δ Φ : List (HF.Formula n)} {p : HF.Formula n} {ρ : Fin n → Raw F}

theorem Deriv.transportSplit (a : Deriv (Δ ++ Φ) p r d) (room : r ≤ k)
    (base : Supply Γ ρ Φ k b)
    (laws : ∀ u ∈ Δ, Deduction Γ (read u ρ) k h)
    (cost : ∀ u ∈ Δ, price u ≤ k) (goal : price p ≤ k) :
    Deduction Γ (read p ρ) k (max h (b+d) + 3*Δ.length) := by
  induction Δ generalizing Φ Γ b h with
  | nil =>
    exact (a.transport room base).enlarge le_rfl (by omega)
  | cons u Δ ih =>
    have body : Deriv (Δ ++ u :: Φ) p r d := by
      apply a.weaken
      intro v hv
      simp only [List.mem_append,List.mem_cons] at hv ⊢
      rcases hv with (h | h) | h
      · exact .inr (.inl h)
      · exact .inl h
      · exact .inr (.inr h)
    have small := (readPrice u ρ).trans (cost u List.mem_cons_self)
    have target := (readPrice p ρ).trans goal
    have sub := ih (h:=h+1) body (base.assume u)
      (fun v mv => (laws v (List.mem_cons_of_mem _ mv)).weaken _)
      (fun v mv => cost v (List.mem_cons_of_mem _ mv))
    apply ((laws u List.mem_cons_self).cut sub).enlarge
    · rw [formulaRank]; omega
    · rw [List.length_cons]; omega

theorem Deriv.transportShared (a : Deriv Δ p r d) (room : r ≤ k)
    (s : Supply Γ ρ Δ k h) (live : ∀ i, Deduction Γ (guard (ρ i)) k b)
    (cost : ∀ u ∈ Δ, price u ≤ k) (goal : price p ≤ k) :
    Deduction Γ (read p ρ) k (max h (b+d) + 3*Δ.length) := by
  have core : Supply Γ ρ [] k b := ⟨live,fun _ h => False.elim (List.not_mem_nil h)⟩
  have a' : Deriv (Δ ++ []) p r d := by rw [List.append_nil]; exact a
  exact a'.transportSplit room core s.facts cost goal

namespace GraphCollect.Assemble.Gap.Early.Index.DC
open CodeInduction
open GraphKit (ambient depth)
open Hierarchy.FirstHead (bad)
open Stored (D)

private theorem closeShared {Θ : List (HF.Formula 3)} {u : HF.Formula 3}
    (s : Supply tables positioned Θ Force.K h)
    (cost : ∀ v ∈ Θ, price v ≤ Force.K)
    (proof : Force.Pf Θ (u.imp .bot) d)
    (budget : max h (24+d) + 3*Θ.length ≤ ceiling)
    (size : depth u ≤ 623) :
    D tables (ambient (u.imp .bot) positioned) ceiling := by
  have q : price (u.imp .bot) ≤ Force.K := by
    rw [price,depth,depth]; unfold Force.K; omega
  have t := proof.transportShared le_rfl s liveAtTables cost q
  rw [Line.read_ambient] at t
  exact t.enlarge le_rfl budget

/-- A pure exclusion proof at the actual carrier, order and first rank.
All closed induction instances and the first-stage order law may be
supplied at the same high bound. -/
theorem noContainerOfShared {Θ : List (HF.Formula 3)}
    (s : Supply tables positioned Θ Force.K h)
    (cost : ∀ u ∈ Θ, price u ≤ Force.K)
    (proof : Force.Pf Θ ((bad 2).imp .bot) d)
    (budget : max h (24+d) + 3*Θ.length ≤ ceiling) :
    D tables (ambient ((bad 2).imp .bot) positioned) ceiling := by
  exact closeShared s cost proof budget (Hierarchy.FirstHead.badDepth (2 : Fin 3))

end GraphCollect.Assemble.Gap.Early.Index.DC
end Q5Bounds.Frontend.SetProof
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSetReplayShared
