import Hub.CodeSiteRankFrame
import Hub.CodeRowShiftValue
import Hub.CodeSiteTagRank
import Hub.CodePermutationCarrierRow
import Hub.ForcingMeasureMonotone
import Hub.CodeRecognizePacket
import Hub.CodeDecoderExchange
import Hub.CodeJointLowCut
import Hub.CodeJointProjectedRank

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteBuildRows
section



/-! # Closing the two kinds of diagram rows under their binders -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Construct
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K get extra carry fit room pad ap)
open DecoderLookup (record diagramTest recordDepth entryDepth orderedDepth numberDepth atomTest)
open HistoryAgreement.Graph (Ground)
open Row.Unary.Lookup (entryI openEntry member)
open Search.Reflection.Operation.Forward.Joint (insertAt)
open private Line.rename_or from Hub.ClassCost
open private Line.rename_and Line.rename_comp Line.rename_number Line.rename_ex
  from Hub.ClassCost
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {U D T r i j s t X v w : Fin n} {p : HF.Formula n}
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Fits done)
open DecoderLookup (iffF iffDepth)
open HistoryAgreement.Graph (mapIff)
open private Line.diagram_depth from Q5Bounds.Q5.Lower.Frontend.CodeLineDepth

private theorem designation (A : Base Γ) (G : Ground Γ U)
    (l : Pf Γ (Strong.law diagramTest X D (keys U T r)) 0)
    (head : Pf Γ (entry D U r) 237) (i s : Fin n) :
    Pf Γ (iffF (headerKey D i s) (andF (.eq i U) (.eq s r))) 4050 := by
  let H := headerKey D i s
  let J := andF (.eq i U) (.eq s r)
  have u : Pf (H :: Γ) H 0 := get List.mem_cons_self
  have e := Force.addContext Γ H
  have h := Force.addContext Γ J
  have k : price H ≤ K := fit ((headerSize ..).trans (by decide))
  have k' := Force.comp e (Force.addContext (H :: Γ) (entry D i s))
  have v := readDiagram (i:=i) (s:=s) (G.map k') (diagramMap k' l) (get List.mem_cons_self)
  have back := headerComplete (i:=i) (s:=s) (A.map h) (G.map h)
    (extra _ head) (get List.mem_cons_self)
  have fwd : Pf (H :: Γ) J 4024 :=
    (headerSound v (extra _ (u.right k))).inlineProof (u.left k)
  have m : depth (iffF H J) ≤ 2^245 := by
    rw [iffDepth]
    have q : depth H ≤ 100 := headerSize ..
    have p : depth J ≤ 100 := of_decide_eq_true rfl
    omega
  exact (done fwd).imp.and (done back).imp m

theorem header (A : Base Γ) (G : Ground Γ U)
    (l : Pf Γ (Strong.law diagramTest X D (keys U T r)) 0)
    (o : Pf Γ (ordered U r w) 0) (j : Pf Γ (insertAt U w X) 0) :
    Pf Γ (rename (three U D r) Line.headerF) 4058 := by
  let Δ := Γ.map (rename Fin.succ)
  let Θ := Δ.map (rename Fin.succ)
  have e : Force.extend Fin.succ Γ Δ := fun _ h => List.mem_map_of_mem h
  have h : Force.extend Fin.succ Δ Θ := fun _ q => List.mem_map_of_mem q
  have k := Force.comp e h
  have a := carry k (headerWrite G l o j)
  rw [Order.renameEntry] at a
  have y := designation (A.map k) (G.map k) (diagramMap k l) a 1 0
  have b : depth (rename (three U D r) Line.headerF) ≤ 2^245 := by
    rw [depth_rename]; decide +kernel
  suffices Fits Γ (rename (three U D r) Line.headerF) 4058 from this b
  change Fits Γ (rename (three U D r) (.all (.all (iffF
    (headerKey 3 1 0) (andF (.eq 1 2) (.eq 0 4)))))) _
  rw [rename,rename,mapIff,headerMap,Line.rename_and,rename,rename]
  exact (done y).all.all

private theorem atomic (A : Base Γ) (G : Ground Γ U)
    (l : Pf Γ (Strong.law diagramTest X D (keys U T r)) 0)
    (j : Pf Γ (insertAt U w X) 0) (ni : Pf Γ (number i) 0) (ms : Pf Γ (.mem s U) 0) :
    Pf Γ (iffF (entry D i s) (rename (three s i T) atomTest)) 4026 := by
  let H := entry D i s
  let J := rename (three s i T) atomTest
  have e := Force.addContext Γ H
  have h := Force.addContext Γ J
  have v := readDiagram (i:=i) (s:=s) (G.map e) (diagramMap e l) (get List.mem_cons_self)
  have fwd := atomSound (A.map e) (G.map e) v (extra _ ni)
  have back := atomWrite (i:=i) (s:=s) (w:=w) (G.map h) (diagramMap h l) (extra _ j)
    (extra _ ni) (extra _ ms) (get List.mem_cons_self)
  have m : depth (iffF H J) ≤ 2^245 := by
    simp only [H,J,iffDepth,entryDepth,depth_rename,DecoderLookup.atomDepth]
    decide
  exact (done fwd).imp.and (done back).imp m

private def atomsAt (U D T : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 U.succ) (.all (.imp (number 0)
    (iffF (entry D.succ.succ 0 1) (rename (three 1 0 T.succ.succ) atomTest)))))

private theorem atomsMap (f : Fin n → Fin m) :
    rename f (atomsAt U D T) = atomsAt (f U) (f D) (f T) := by
  rw [atomsAt,rename,rename,rename,rename,rename,Line.rename_number,mapIff,
    Order.renameEntry,Line.rename_comp,SetArithmetic.three_map]
  rfl

theorem diagram (A : Base Γ) (G : Ground Γ U)
    (l : Pf Γ (Strong.law diagramTest X D (keys U T r)) 0)
    (j : Pf Γ (insertAt U w X) 0) :
    Pf Γ (rename (three U D T) Line.diagramF) 4038 := by
  let Δ := HF.Formula.mem 0 U.succ :: Γ.map (rename Fin.succ)
  have e := Strong.bind Γ (.mem 0 U.succ)
  have h := Strong.bind Δ (number 0)
  have k := Force.comp e h
  have u : Pf Δ (.mem 0 U.succ) 0 := get List.mem_cons_self
  have y := atomic (i:=0) (s:=1) (w:=w.succ.succ)
    (A.map k) (G.map k) (diagramMap k l) (carry k j)
    (get List.mem_cons_self) (carry h u)
  have b : depth (rename (three U D T) Line.diagramF) ≤ 2^245 := by
    rw [depth_rename]
    exact Line.diagram_depth.trans (by decide)
  suffices Fits Γ (rename (three U D T) Line.diagramF) 4038 from this b
  change Fits Γ (rename (three U D T) (atomsAt 0 1 2)) _
  rw [atomsMap]
  have z : Fits Γ (atomsAt U D T) 4038 := (done y).imp.all.imp.all
  exact z

end Q5Bounds.Frontend.SetProof.Prepared.Construct
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteBuildRows

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteBuildDiagram
section


/-! # Choosing the designated atomic diagram

Separate on U with the single ordered pair (U,r) adjoined. Its
designation cannot interfere with an entry whose key is numerical.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Construct
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K get extra carry fit room pad ap)
open DecoderLookup (record diagramTest recordDepth entryDepth orderedDepth numberDepth atomTest)
open HistoryAgreement.Graph (Ground)
open Row.Unary.Lookup (entryI openEntry member)
open Search.Reflection.Operation.Forward.Joint (insertAt)
open private Line.rename_or from Hub.ClassCost
open private Line.rename_and Line.rename_comp Line.rename_number Line.rename_ex
  from Hub.ClassCost
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {U D T r i j s t X v w : Fin n} {p : HF.Formula n}
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Fits done)
open DecoderLookup (iffF iffDepth)
open HistoryAgreement.Graph (mapIff)
open private Line.diagram_depth from Q5Bounds.Q5.Lower.Frontend.CodeLineDepth
open Search.Reflection.Operation.Forward.Joint (adjoinF)

def entries (U T r D : Fin n) :=
  andF (rename (three U D r) Line.headerF) (rename (three U D T) Line.diagramF)

def existsDiagram (U T r : Fin n) := ex (entries U.succ T.succ r.succ 0)

theorem entriesMap (f : Fin n → Fin m) :
    rename f (entries U T r D) = entries (f U) (f T) (f r) (f D) := by
  simp only [entries,Line.rename_and,Line.rename_comp,SetArithmetic.three_map]

theorem existsDiagramMap (f : Fin n → Fin m) :
    rename f (existsDiagram U T r) = existsDiagram (f U) (f T) (f r) := by
  rw [existsDiagram,Line.rename_ex,entriesMap]
  rfl

theorem entriesSize (U T r D : Fin n) : depth (entries U T r D) ≤ 950 := by
  have a := Line.diagram_depth
  have b : depth Line.headerF ≤ 900 := by decide +kernel
  rw [entries,depth_and,depth_rename,depth_rename]
  omega

theorem existsDiagramSize (U T r : Fin n) : depth (existsDiagram U T r) ≤ 1000 := by
  have a := entriesSize U.succ T.succ r.succ 0
  rw [existsDiagram,depth_ex]
  omega

private theorem select (A : Base Γ) (G : Ground Γ U)
    (o : Pf Γ (ordered U r w) 0) (j : Pf Γ (insertAt U w X) 0) (T : Fin n) :
    Pf Γ (existsDiagram U T r) 5000 := by
  obtain ⟨_,e⟩ := G.site.testInputs
  have ch := Strong.separate (Strong.paid e (P:=diagramTest)
    (.tail _ (.tail _ (.tail _ List.mem_cons_self)))) diagramDepth X (keys U T r)
  let W := Strong.law diagramTest X.succ (0 : Fin (n+1)) (keys U.succ T.succ r.succ)
  have k := Strong.bind Γ W
  have a : Pf (W :: Γ.map (rename Fin.succ)) W 0 := get List.mem_cons_self
  have sb := Strong.subsetSize diagramDepth X (keys U T r)
  rw [Strong.subset,keysMap] at ch sb
  have ins : Pf (W :: Γ.map (rename Fin.succ)) (insertAt U.succ w.succ X.succ) 0 := carry k j
  have o' := carry k o
  rw [Order.renameOrdered] at o'
  have q := header (A.map k) (G.map k) a o' ins
  have b := diagram (A.map k) (G.map k) a ins
  have y : Pf (W :: Γ.map (rename Fin.succ)) (rename Fin.succ (existsDiagram U T r)) 4094 := by
    rw [existsDiagramMap]
    refine Deriv.exI (p:=entries U.succ.succ T.succ.succ r.succ.succ 0) 0 ?_
      (fit ((existsDiagramSize U.succ T.succ r.succ).trans (by decide)))
    rw [entriesMap]
    exact q.andI b (fit ((entriesSize U.succ T.succ r.succ 0).trans (by decide)))
  exact pad (ch.exE (q:=existsDiagram U T r) y (room (sb.trans (by decide)))
    (room ((existsDiagramSize ..).trans (by decide)))) (by decide)

theorem chooseDiagram (A : Base Γ) (G : Ground Γ U) (add : Order.closed n adjoinF ∈ Γ)
    (T r : Fin n) : Pf Γ (existsDiagram U T r) 15000 := by
  refine Row.Unary.Lookup.extendGraph (d:=5000) add G.env U U r
    (existsDiagramSize U T r) ?_
  intro m Δ f e w X o j
  rw [existsDiagramMap]
  exact select (A.map e) (G.map e) o j (f T)

end Q5Bounds.Frontend.SetProof.Prepared.Construct
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteBuildDiagram

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteBuild
section



/-! # Constructing the decoder book from the chosen rank

The term and diagram choices depend on the same rank, with the diagram
depending in turn on the term table. The chosen rank does not have to
contain either table. The header uses the parsed input's root slot.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Construct
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K get extra carry fit room pad ap)
open DecoderLookup (record diagramTest recordDepth entryDepth orderedDepth numberDepth atomTest)
open HistoryAgreement.Graph (Ground)
open Row.Unary.Lookup (entryI openEntry member)
open Search.Reflection.Operation.Forward.Joint (insertAt)
open private Line.rename_or from Hub.ClassCost
open private Line.rename_and Line.rename_comp Line.rename_number Line.rename_ex
  from Hub.ClassCost
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {U D T r i j s t X v w : Fin n} {p : HF.Formula n}
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Fits done)
open DecoderLookup (iffF iffDepth)
open HistoryAgreement.Graph (mapIff)
open private Line.diagram_depth from Q5Bounds.Q5.Lower.Frontend.CodeLineDepth
open HistoryAgreement (background)
open Search.Reflection.Operation.Forward
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open private renameId from Hub.CodeSetBlock
variable {G : HF.Formula 1} {Λ : List (HF.Formula 1)}

attribute [local irreducible] telescope tables

private theorem discharge {Q : HF.Formula 4} {W : HF.Formula (n+1)} {e : Nat}
    (θ : Fin 4 → Fin n) (a : Pf Γ (ex W) d)
    (b : Pf (W :: Γ.map (rename Fin.succ)) (rename (Fin.succ ∘ θ) Q) e)
    (low : depth (ex W) ≤ 1000) (high : price Q + 64 ≤ K) :
    Pf Γ (rename θ Q) (max d e + 48) := by
  refine a.exE (q:=rename θ Q) (e:=e) ?_ (room (low.trans (by decide))) ?_
  · rw [Line.rename_comp]; exact b
  · rw [price,depth_rename]; exact high

private theorem fromTerms (sm : depth G ≤ 2^245)
    (A : Base Γ) (B : Ground Γ U) (add : Order.closed n adjoinF ∈ Γ)
    (ok : Pf Γ (ready G U) 0)
    (a : Pf Γ (rename (two U T) Line.termsF) 0)
    (θ : Fin 4 → Fin n) :
    Pf Γ (rename θ (telescope 4 3 (tables G))) 15048 := by
  let W := entries U.succ T.succ (θ 0).succ 0
  let Θ := W :: Γ.map (rename Fin.succ)
  have e := Strong.bind Γ W
  have b : Pf Θ W 0 := get List.mem_cons_self
  have k : price W ≤ K := fit ((entriesSize U.succ T.succ (θ 0).succ 0).trans (by decide))
  have y := carry e ok
  rw [readyMap] at y
  have z := carry e a
  rw [Line.rename_comp,SetArithmetic.two_map] at z
  have m := chooseDiagram A B add T (θ 0)
  have head : Pf Θ (rename (three U.succ 0 (θ 0).succ) Line.headerF) 24 := b.left k
  have diag : Pf Θ (rename (three U.succ 0 T.succ) Line.diagramF) 24 := b.right k
  have run := assemble (U:=U.succ) (D:=0) (T:=T.succ) sm (Fin.succ ∘ θ) y z head diag
  exact discharge (W:=W) (Q:=telescope 4 3 (tables G)) θ m run
    (existsDiagramSize U T (θ 0)) (packageRoom sm)

theorem fromRegion (sm : depth G ≤ 2^245)
    (A : Base Γ) (B : Ground Γ U) (add : Order.closed n adjoinF ∈ Γ)
    (ok : Pf Γ (ready G U) 0) (θ : Fin 4 → Fin n) :
    Pf Γ (rename θ (telescope 4 3 (tables G))) (2^228+48) := by
  let W := rename (two U.succ 0) Line.termsF
  have e := Strong.bind Γ W
  have y := carry e ok
  rw [readyMap] at y
  have run := fromTerms (T:=0) sm (A.map e) (B.map e)
    (DecoderArithmetic.Values.closedMap e add) y (get List.mem_cons_self) (Fin.succ ∘ θ)
  exact discharge (W:=W) (Q:=telescope 4 3 (tables G)) θ (terms B) run
    (existsTermsSize U) (packageRoom sm)

/-- The build field of Prepared.Stages. The decoder table choices are
discharged internally. Only the rank itself has to be supplied. -/
theorem build (inc : ∀ u ∈ Joint.Lookup.decoderExtras, u ∈ Λ)
    (sm : depth G ≤ 2^245)
    (rank : Pf (numbers (background Λ)) (Order.closed 4 (region G)) (2^244)) :
    Pf (numbers (background Λ)) (telescope 4 3 (tables G)) stageCost := by
  let Γ₀ := numbers (background Λ)
  let W : HF.Formula 5 := ready G 0
  let Θ := W :: Γ₀.map (rename Fin.succ)
  have e := Force.comp (inNumbers (background Λ)) (Strong.bind Γ₀ W)
  have b : Pf Θ W 0 := get List.mem_cons_self
  have B := ground (U:=0) inc e (pad (b.left (readyPrice sm 0)) (by decide))
  have f := fromRegion sm (base inc e) B (adjunction inc e) b Fin.succ
  have bound : price (ex W)+64 ≤ K := by
    have h : depth W ≤ 2^245+1000 := readySize sm 0
    rw [price,depth_ex]
    unfold K
    omega
  rw [openRegion] at rank
  exact pad (rank.exE (p:=W) (q:=telescope 4 3 (tables G)) f bound (packageRoom sm))
    (by decide)

theorem ofInput (inc : ∀ u ∈ Joint.Lookup.decoderExtras, u ∈ Λ)
    (sm : depth G ≤ 2^245)
    (rank : closedAtInput (region G) ∈ Λ) :
    Pf (numbers (background Λ)) (telescope 4 3 (tables G)) stageCost := by
  apply build inc sm
  exact get (DecoderArithmetic.Values.closedMap (inNumbers (background Λ))
    (List.mem_append_right _ rank))

end Q5Bounds.Frontend.SetProof.Prepared.Construct
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteBuild

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteBuildPair
section



/-! # Doubletons belong to the region
For live x and y, take a common bound b for their elements. Both x and
y belong to the power set of b, so {x,y} belongs to the next power set.
Only the region assumptions are used here, before pair closure is known.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Construct.Bounds
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K get extra carry fit room pad ap)
open Row.Unary.Lookup (powerLaw contains)
open Row.Rejection.Trail.Native (casesAt)
open Superhuge (subset both)
open private Line.rename_and Line.rename_comp Line.rename_number Line.rename_ex
  from Hub.ClassCost
open private Line.downF Line.powersF Line.commonF Line.omegaF
  from Hub.ClassCost
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {U x y z a b c p w : Fin n} {P : HF.Formula n}

structure Region (Γ : List (HF.Formula n)) (U : Fin n) : Prop where
  proof : Pf Γ (rename (fun _ => U) Line.regionF) 0
  eq : Order.EqEnv Γ

theorem Region.map (A : Region Γ U) (e : Force.extend f Γ Δ) : Region Δ (f U) := by
  have h := carry e A.proof
  rw [Line.rename_comp] at h
  exact ⟨h,A.eq.map e⟩

open private Strong.narrow from Hub.CodeJointLocalRow

private theorem parts (A : Region Γ U) :
    Pf Γ (rename (fun _ => U) Line.downF) 24 ∧
    Pf Γ (rename (fun _ => U) Line.powersF) 48 ∧
    Pf Γ (rename (fun _ => U) Line.commonF) 72 := by
  have r := A.proof
  have hs : depth (rename (fun _ => U) Line.regionF) ≤ 800 :=
    (depth_rename ..).le.trans Line.region_depth
  rw [Line.regionF,Line.rename_and,Line.rename_and,Line.rename_and] at r hs
  obtain ⟨h,a⟩ := Strong.narrow _ r hs
  obtain ⟨k,c⟩ := Strong.narrow _ h a
  exact ⟨r.left (fit (by omega)),h.left (fit (by omega)),k.left (fit (by omega))⟩

theorem down (A : Region Γ U) (j : Pf Γ (.mem a U) 24)
    (k : Pf Γ (.mem x a) d) : Pf Γ (.mem x U) (max 29 d+1) := by
  have h : Pf Γ (.imp (.mem a U) (.imp (.mem x a) (.mem x U))) 28 :=
    (((parts A).1.allE a).allE x).enlarge (of_decide_eq_true rfl) le_rfl
  exact ap (ap h j) k

private theorem power (A : Region Γ U) (j : Pf Γ (.mem a U) 24)
    (bdy : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ c, Pf Δ (.mem c (f U)) 24 → Pf Δ (powerLaw (f a) c) 24 →
      Pf Δ (rename f (.mem p U)) d) : Pf Γ (.mem p U) (max 51 d+48) := by
  let B := andF (.mem 0 U.succ) (powerLaw a.succ 0)
  have h : Pf Γ (.imp (.mem a U) (ex B)) 50 :=
    ((parts A).2.1.allE a).enlarge (of_decide_eq_true rfl) le_rfl
  have t : Pf (B :: Γ.map (rename Fin.succ)) B 0 := get List.mem_cons_self
  exact (ap h j).exE (q:=.mem p U) (bdy (Strong.bind Γ B) 0 (t.left (of_decide_eq_true rfl))
    (t.right (of_decide_eq_true rfl))) (of_decide_eq_true rfl) (of_decide_eq_true rfl)

private theorem cover (A : Region Γ U) (j : Pf Γ (.mem x U) 2000) (k : Pf Γ (.mem y U) 2000)
    (bdy : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ c, Pf Δ (.mem c (f U)) 24 →
      Pf Δ (subset (f x) c) 48 → Pf Δ (subset (f y) c) 48 → Pf Δ (rename f (.mem p U)) d) :
    Pf Γ (.mem p U) (max 2002 d+48) := by
  let B := andF (subset x.succ 0) (subset y.succ 0)
  let C := andF (.mem 0 U.succ) B
  have h : Pf Γ (.imp (.mem x U) (.imp (.mem y U) (ex C))) 76 :=
    (((parts A).2.2.allE x).allE y).enlarge (of_decide_eq_true rfl) le_rfl
  have t : Pf (C :: Γ.map (rename Fin.succ)) C 0 := get List.mem_cons_self
  have u := t.right (of_decide_eq_true rfl)
  exact (ap (ap h j) k).exE (q:=.mem p U)
    (bdy (Strong.bind Γ C) 0 (t.left (of_decide_eq_true rfl))
      (u.left (of_decide_eq_true rfl)) (u.right (of_decide_eq_true rfl)))
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)

private theorem moveMem (E : Order.EqEnv Γ) (j : Pf Γ (.mem x a) 51)
    (eq : Pf Γ (.eq y x) 0) : Pf Γ (.mem y a) 52 :=
  ap (Order.AtRank.mem (by decide) E (Order.AtRank.symm (by decide) E eq)
    (Order.AtRank.refl (by decide) E a)) j

private theorem subsetOf (E : Order.EqEnv Γ)
    (b : Pf Γ (doubleton x y z) 0) (jx : Pf Γ (.mem x a) 51) (jy : Pf Γ (.mem y a) 51) :
    Pf Γ (subset z a) 112 := by
  let H := HF.Formula.mem 0 z.succ
  let Δ := H :: Γ.map (rename Fin.succ)
  have e := Strong.bind Γ H
  have v : Pf Δ (doubleton x.succ y.succ z.succ) 0 := carry e b
  let R := orF (.eq 0 x.succ) (.eq 0 y.succ)
  have l : Pf Δ R 27 :=
    ap (((v.allE 0).enlarge (show _ ≤ K from of_decide_eq_true rfl) le_rfl).left
      (of_decide_eq_true rfl)) (get (d:=0) List.mem_cons_self)
  have i := Force.comp e (Force.addContext Δ R)
  have t : Pf Δ (.mem 0 a.succ) 103 := by
    refine (casesAt (Q:=.mem 0 a.succ) (P:=.eq 0 x.succ) (R:=.eq 0 y.succ)
      (d:=52) (get (Γ:=R :: Δ) List.mem_cons_self) (of_decide_eq_true rfl)
      (of_decide_eq_true rfl) ?_ ?_).inlineProof l
    · exact moveMem (x:=x.succ) ((E.map i).push _) (extra _ (carry i jx)) (get List.mem_cons_self)
    · exact moveMem (x:=y.succ) ((E.map i).push _) (extra _ (carry i jy)) (get List.mem_cons_self)
  exact t.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)

theorem doubletonLive (A : Region Γ U) (b : Pf Γ (doubleton x y z) 0)
    (hx : Pf Γ (.mem x U) 2000) (hy : Pf Γ (.mem y U) 2000) :
    Pf Γ (.mem z U) 2050 := by
  refine cover A hx hy (d:=300) ?_
  intro m Δ f e c l a v
  refine power (p:=f z) (A.map e) l (d:=252) ?_
  intro k Θ g h p live law
  have mx := ap ((contains law (g (f x))).right (of_decide_eq_true rfl)) (carry h a)
  have my := ap ((contains law (g (f y))).right (of_decide_eq_true rfl)) (carry h v)
  have C := (A.map e).map h
  have small := subsetOf (x:=g (f x)) (y:=g (f y)) (z:=g (f z)) (a:=p)
    C.eq (carry (Force.comp e h) b) mx my
  refine power (p:=g (f z)) C live (d:=204) ?_
  intro s Ξ u i v l t
  have a := ap ((contains t (u (g (f z)))).right (of_decide_eq_true rfl)) (carry i small)
  exact pad (down (C.map i) l a) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Construct.Bounds
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteBuildPair

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteBuildClosed
section


/-! # Recovering the additional fields of the decoder's closed region
The omega witness contains every number. Three uses of the doubleton
lemma give the particular Kuratowski pair required by the term table.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Construct.Bounds
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K get extra carry fit room pad ap)
open Row.Unary.Lookup (powerLaw contains)
open Row.Rejection.Trail.Native (casesAt)
open Superhuge (subset both)
open private Line.rename_and Line.rename_comp Line.rename_number Line.rename_ex
  from Hub.ClassCost
open private Line.downF Line.powersF Line.commonF Line.omegaF
  from Hub.ClassCost
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {U x y z a b c p w : Fin n} {P : HF.Formula n}
open private Strong.omegaPart from Hub.CodeJointLocalRow
open private AddSeed.introduce AddSeed.step
  from Hub.CodeAddSeedBase
open HistoryAgreement.Graph (within pairClosure)

open DecoderLookup (orderedDepth numberDepth)

private theorem db (x y z : Fin n) : depth (doubleton x y z) = 7 := rfl

private theorem dbP (x y : Fin n) : price (ex (doubleton x.succ y.succ 0)) + 64 ≤ K :=
  room (by rw [depth_ex,db]; decide)

private theorem withinP (U x y : Fin n) : price (within U x y) + 64 ≤ K :=
  room (by rw [within,depth_ex,depth_and,orderedDepth,depth]; decide)

private theorem omegaSize (U : Fin n) :
    depth (Strong.omegaBody (0 : Fin (n+1)) U.succ) ≤ 120 := by
  have h : depth (rename (fun _ => U) Line.omegaF) ≤ 123 := by
    rw [depth_rename]; decide +kernel
  rw [Line.omegaF,Line.rename_ex,Line.rename_and,Line.rename_and,depth_ex] at h
  exact Nat.le_of_add_le_add_right h

private theorem liveNumber (A : Region Γ U) (j : Pf Γ (number x) 0) :
    Pf Γ (.mem x U) 128 := by
  let B := Strong.omegaBody (0 : Fin (n+1)) U.succ
  have w : Pf Γ (ex B) 72 := by
    have h := Strong.omegaPart A.proof
    rw [Line.omegaF,Line.rename_ex,Line.rename_and,Line.rename_and] at h
    exact h
  have y : Pf (B :: Γ.map (rename Fin.succ)) B 0 := get List.mem_cons_self
  let Δ := B :: Γ.map (rename Fin.succ)
  have s : depth B ≤ 120 := omegaSize U
  have sy : price B ≤ K := fit (s.trans (by decide))
  have m : Pf Δ (.mem 0 U.succ) 24 := y.left sy
  have r : Pf Δ (Strong.numbers 0) 48 := (y.right sy).right (fit (by
    rw [show B = andF (.mem 0 U.succ) (andF (AddAdvance.induct 0) (Strong.numbers 0)) from rfl,depth_and] at s
    omega))
  have h : Pf Δ (both (.mem x.succ 0) (number x.succ)) 50 :=
    (r.allE x.succ).enlarge (max_le le_rfl (fit (by simp only [depth,both,depth_and,numberDepth]; decide))) le_rfl
  have p : Pf Δ (.imp (number x.succ) (.mem x.succ 0)) 74 := h.right (fit (by simp only [depth_and,depth,numberDepth]; decide))
  have l : Pf Δ (number x.succ) 0 := Strong.raise B j
  have t := ap p l
  have z := down (x:=x.succ) (a:=0) (A.map (Strong.bind Γ B)) m t
  exact pad (w.exE (q:=.mem x U) z (room (by rw [depth_ex]; omega))
    (of_decide_eq_true rfl)) (by decide)

private theorem doubletonAgain (A : Region Γ U) (b : Pf Γ (doubleton x y z) 0)
    (hx : Pf Γ (.mem x U) 2050) (hy : Pf Γ (.mem y U) 2050) :
    Pf Γ (.mem z U) 6150 := by
  let X := HF.Formula.mem x U
  let Y := HF.Formula.mem y U
  have e := Force.comp (Force.addContext Γ X) (Force.addContext (X :: Γ) Y)
  have k := doubletonLive (x:=x) (y:=y) (z:=z) (A.map e)
    (extra _ (extra _ b)) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact (k.inlineProof (extra X hy)).inlineProof hx

private theorem pair (A : Region Γ U) (h : Order.pairLaw n ∈ Γ)
    (hx : Pf Γ (.mem x U) 0) (hy : Pf Γ (.mem y U) 0) :
    Pf Γ (within U x y) 6330 := by
  let a := doubleton x.succ x.succ 0
  let Δ := a :: Γ.map (rename Fin.succ)
  let b := doubleton x.succ.succ y.succ.succ 0
  let Ξ := b :: Δ.map (rename Fin.succ)
  let c : HF.Formula (n+3) := doubleton 2 1 0
  let Θ := c :: Ξ.map (rename Fin.succ)
  have h' : Order.pairLaw (n+1) ∈ Δ := AddSeed.step h
  have h'' : Order.pairLaw (n+2) ∈ Ξ := AddSeed.step h'
  have e := Force.comp (Force.comp (Strong.bind Γ a) (Strong.bind Δ b)) (Strong.bind Ξ c)
  let i := x.succ.succ.succ
  let j := y.succ.succ.succ
  have l : Pf Θ (.mem i U.succ.succ.succ) 2000 := pad (carry e hx) (by decide)
  have r : Pf Θ (.mem j U.succ.succ.succ) 2000 := pad (carry e hy) (by decide)
  have C : Region Θ U.succ.succ.succ := A.map e
  have z := doubletonLive (x:=i) (y:=i) (z:=2) C (get (.tail _ (.tail _ List.mem_cons_self))) l l
  have v := doubletonLive (x:=i) (y:=j) (z:=1) C (get (.tail _ List.mem_cons_self)) l r
  have live := doubletonAgain (x:=2) (y:=1) (z:=0) C (get List.mem_cons_self) z v
  have t : Pf Θ (ordered i j 0) 72 :=
    (AddSeed.introduce (Γ:=Θ) i j 2 1 0 (.tail _ (.tail _ List.mem_cons_self))
      (.tail _ List.mem_cons_self) List.mem_cons_self).enlarge (by decide) le_rfl
  have u := (live.andI t (fit (by rw [depth_and,orderedDepth,depth]; decide))).exFresh
    (fit (by rw [depth_ex,depth_and,orderedDepth,depth]; decide))
  have g : Pf Ξ (within U.succ.succ x.succ.succ y.succ.succ) 6234 :=
    ((AddSeed.make h'' 1 0).enlarge (show AddSeed.K ≤ K from by decide) le_rfl).exE (q:=within U.succ.succ x.succ.succ y.succ.succ) u
      (dbP _ _) (withinP _ _ _)
  have k : Pf Δ (within U.succ x.succ y.succ) 6282 :=
    ((AddSeed.make h' x.succ y.succ).enlarge (show AddSeed.K ≤ K from by decide) le_rfl).exE (q:=within U.succ x.succ y.succ) g
      (dbP _ _) (withinP _ _ _)
  exact ((AddSeed.make h x x).enlarge (show AddSeed.K ≤ K from by decide) le_rfl).exE (q:=within U x y) k
    (dbP _ _) (withinP _ _ _)

theorem closed (A : Region Γ U) (h : Order.pairLaw n ∈ Γ) :
    Pf Γ (rename (fun _ => U) Line.closedF) 6400 := by
  have n : Pf Γ (.all (.imp (number 0) (.mem 0 U.succ))) 134 := by
    have y := liveNumber (x:=0) (A.map (Strong.bind Γ (number 0))) (get List.mem_cons_self)
    exact (y.impI.allI (Δ:=Γ)).enlarge (by
      simp only [max_le_iff,le_refl,price,depth,numberDepth,K]; decide) le_rfl
  have p : Pf Γ (pairClosure U) 6342 := by
    let X := HF.Formula.mem 0 U.succ
    let Y := HF.Formula.mem 0 U.succ.succ
    let Δ := X :: Γ.map (rename Fin.succ)
    have e := Force.comp (Strong.bind Γ X) (Strong.bind Δ Y)
    have k := pair (x:=1) (y:=0) (A.map e) (AddSeed.step (AddSeed.step h))
      (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
    exact ((k.impI.allI (Δ:=Δ)).impI.allI (Δ:=Γ)).enlarge (by
      simp only [max_le_iff,le_refl,price,depth,within,depth_ex,depth_and,orderedDepth,K]
      exact of_decide_eq_true rfl) le_rfl
  have q : depth (rename (fun _ => U) Line.closedF) ≤ 950 := by
    rw [depth_rename]; decide +kernel
  rw [Line.closedF,Line.rename_and,Line.rename_and] at q ⊢
  have f := fit (q.trans (by decide))
  refine pad (A.proof.andI ?_ f) (by decide : max 0 6366 + 24 ≤ 6400)
  exact n.andI p (fit (by simp only [depth_and,depth,numberDepth,pairClosure,within,depth_ex,orderedDepth]; decide))

end Q5Bounds.Frontend.SetProof.Prepared.Construct.Bounds
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteBuildClosed

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteBuildRegion
section




/-! # A sufficient witness for the lookup plan

No table, number closure or pairing promise is attached to the
witness. They follow from the region and the paid decoder laws.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Construct
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K get extra carry fit room pad ap)
open DecoderLookup (record diagramTest recordDepth entryDepth orderedDepth numberDepth atomTest)
open HistoryAgreement.Graph (Ground)
open Row.Unary.Lookup (entryI openEntry member)
open Search.Reflection.Operation.Forward.Joint (insertAt)
open private Line.rename_or from Hub.ClassCost
open private Line.rename_and Line.rename_comp Line.rename_number Line.rename_ex
  from Hub.ClassCost
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {U D T r i j s t X v w : Fin n} {p : HF.Formula n}
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Fits done)
open DecoderLookup (iffF iffDepth)
open HistoryAgreement.Graph (mapIff)
open private Line.diagram_depth from Q5Bounds.Q5.Lower.Frontend.CodeLineDepth
open HistoryAgreement (background)
open Search.Reflection.Operation.Forward
variable {G : HF.Formula 1} {Λ : List (HF.Formula 1)}

private theorem prepare (A : Base Γ) (sm : depth G ≤ 2^245) (h : Pf Γ (good G U) 0) :
    Pf Γ (ready G U) 6448 := by
  have sz : price (good G U) ≤ K := by
    have b := Line.region_depth
    rw [price,good,depth_and,depth_rename,depth_rename]; unfold K; omega
  let H := rename (fun _ => U) Line.regionF
  have e := Force.addContext Γ H
  have a : Bounds.Region (H :: Γ) U := ⟨get List.mem_cons_self,(A.map e).eq⟩
  have t := Bounds.closed a (A.map e).facts.data.basis.env.pair
  exact (t.inlineProof (h.left sz)).andI (h.right sz) (readyPrice sm U)

theorem upgrade (A : Base Γ) (sm : depth G ≤ 2^245)
    (w : Pf Γ (Order.closed n (bare G)) 0) :
    Pf Γ (Order.closed n (region G)) 6508 := by
  rw [openBare] at w
  rw [openRegion]
  let W : HF.Formula (n+1) := good G 0
  have e := Strong.bind Γ W
  have p := prepare (G:=G) (U:=0) (A.map e) sm (get List.mem_cons_self)
  have s : price (ex (ready G (0 : Fin (n+1)))) + 64 ≤ K := by
    have d := readySize sm (0 : Fin (n+1))
    rw [price,depth_ex]; unfold K; omega
  have t : price (ex W)+64 ≤ K := by
    have d := Line.region_depth
    simp only [price,W,depth_ex,good,depth_and,depth_rename,K]
    omega
  exact w.exE (q:=ex (ready G 0)) (p.exFresh ((Nat.le_add_right _ 64).trans s)) t s

theorem ofBare (inc : ∀ u ∈ Joint.Lookup.decoderExtras, u ∈ Λ)
    (sm : depth G ≤ 2^245)
    (rank : closedAtInput (bare G) ∈ Λ) :
    Pf (numbers (background Λ)) (telescope 4 3 (tables G)) stageCost := by
  apply build inc sm
  have e := inNumbers (background Λ)
  have h : Order.closed 4 (bare G) ∈ numbers (background Λ) :=
    DecoderArithmetic.Values.closedMap e (List.mem_append_right _ rank)
  exact pad (upgrade (base inc e) sm (get h)) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Construct
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteBuildRegion

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteBuildWork
section



/-! # The lookup plan using one chosen rank
The parser and the rank share the decoder inputs. Additional facts
for theory tags and numerical comparison can be appended in Λ.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup
open Q5Bounds.Q5.Lower
open LaverWA0
open CodeInduction
open Force
open GraphKit (depth)
open Prepared.Bearing
variable {G : HF.Formula 1} {Ω Λ : List (HF.Formula 1)}

theorem tableStage (sm : depth G ≤ 2^245)
    (h : rankLaw G ∈ Λ) :
    Children.D (Prepared.numbers (laws Λ)) (Prepared.telescope 4 3 (Prepared.tables G))
      Prepared.stageCost :=
  Prepared.Construct.ofBare (Λ:=decoderExtras ++ Λ)
    (fun _ i => List.mem_append_left _ i) sm (List.mem_append_right _ h)

theorem Work.fromRank (sm : depth G ≤ 2^245) (rank : atRank Ω G)
    (sz : ∀ u ∈ Λ, depth u ≤ 2^246)
    (sup : ∀ u ∈ Λ, Pf (Prepared.localAt (target (site Ω)) HeadSite.R)
      (tr Prepared.location 0 Prepared.checkSlots u) floorHeight)
    (tag : Children.D (Prepared.history (laws (rankLaw G :: Λ)) G)
      (SetArithmetic.rename (SetArithmetic.two 0 1) Line.theoryF) Prepared.stageCost)
    (comparison : Children.D (Prepared.response :: Prepared.history (laws (rankLaw G :: Λ)) G)
      Prepared.positive Prepared.stageCost) :
    Work Ω (rankLaw G :: Λ) G := by
  refine ⟨sm,?_,?_,tableStage sm List.mem_cons_self,tag,comparison⟩
  · intro p i
    rcases List.mem_cons.mp i with rfl | i
    · exact rankLawSize sm
    exact sz _ i
  · intro p i
    rcases List.mem_cons.mp i with rfl | i
    · exact rankAtSite sm rank
    exact sup _ i

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteBuildWork

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRank
section




/-! # Discharge the rank witnesses in the lookup plan

All five kinds of deductions have the same ground interpretation.
The canonical name, its rank and its defining law are supplied by
withUniverse, irrespective of the witnesses used by the deductions.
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

open Prepared.Tag
open Prepared.Bearing.HeadSite (expanded atHead)
open Measure.Pinned (targetSite)
open Force (Bundle tr)
open private Line.Ground.depth_bound from Hub.ClassCost
variable {P : HF.Formula 1} {α : Fin 19 → Fin n}
attribute [local irreducible] Force.tr

/-- Allow 320T for the measure tests and T for the local cuts.
The final assembly still fits strictly below 384T. -/
abbrev cost := 321 * T

def Test (Ω : List (HF.Formula 1)) (P : HF.Formula 1) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n},
    Force.extend α (expanded (target (site Ω))) Γ →
    ∀ {U W M}, Universe Γ α U W M →
    Pf Γ (tr (targetSite α) (α 13) (fun _ => U) P) cost

structure Tests (Ω : List (HF.Formula 1)) : Prop where
  region : Test Ω Line.regionF
  collection : Test Ω collectionF
  pure : ∀ a ∈ core, Test Ω (closedAt (PureZFCore.sentence a))
  choice : Test Ω (closedAt WholenessProof.choiceFormula)
  measure : Test Ω Measure.inRank

private theorem combine (ps : List (HF.Formula 1))
    (sm : depth (ps.foldr andF collectionF) ≤ 1024) :
    Deriv (collectionF :: ps) (ps.foldr andF collectionF) (4*2^220) (24*ps.length) ∧
    ∀ a ∈ collectionF :: ps, depth a ≤ 2^220 := by
  induction ps with
  | nil =>
    refine ⟨(Deriv.hyp List.mem_cons_self).enlarge (Nat.zero_le _) (Nat.zero_le _),?_⟩
    intro a i
    obtain rfl := List.mem_singleton.mp i
    exact sm.trans (by decide)
  | cons a ps ih =>
    rw [List.foldr_cons] at sm ⊢
    have z := sm
    rw [depth_and] at z
    obtain ⟨t,u⟩ := ih (by omega)
    constructor
    · have p : Deriv (collectionF :: a :: ps) a (4*2^220) 0 :=
        (Deriv.hyp (.tail _ List.mem_cons_self)).enlarge (Nat.zero_le _) le_rfl
      rw [List.length_cons,Nat.mul_succ]
      have q := t.weaken (Θ:=collectionF :: a :: ps) <| by
        intro v i
        rcases List.mem_cons.mp i with rfl | j
        · exact List.mem_cons_self
        exact .tail _ (.tail _ j)
      have c : price (andF a (ps.foldr andF collectionF)) ≤ 4*2^220 := by
        rw [price]; omega
      have v := p.andI q c
      rw [Nat.zero_max] at v
      exact v
    · intro v i
      rcases List.mem_cons.mp i with rfl | j
      · exact u _ List.mem_cons_self
      rcases List.mem_cons.mp j with rfl | j
      · omega
      exact u v (.tail _ j)

private theorem assembleRank (r : Tests Ω)
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    (u : Universe Γ α U W M) :
    Pf Γ (rename α (atHead (rankLaw rankF))) (cost+4560) := by
  have go : Bundle.Ready Γ (targetSite α) (α 13) (fun _ => U)
      (collectionF :: fixedLaws) cost := by
    refine ⟨⟨fun p i => ?_⟩,Measure.Pinned.validAt e, fun _ => pad u.name (by decide)⟩
    rcases List.mem_cons.mp i with rfl | i
    · exact r.collection e u
    unfold fixedLaws at i
    rcases List.mem_cons.mp i with rfl | i
    · exact r.measure e u
    rcases List.mem_cons.mp i with rfl | i
    · exact r.choice e u
    obtain ⟨a,h,rfl⟩ := List.mem_map.mp i
    exact r.pure a h e u
  let Ξ := full (Joint.augment (baseList (site Ω)))
  have siteData := Measure.Pinned.siteAt e (setupSite (collectionInputs (Operation.base Ξ)))
  obtain ⟨der,sz⟩ := combine fixedLaws rankDepth
  have rank : Pf Γ (tr (targetSite α) (α 13) (fun _ => U) rankF) (cost+3840) :=
    go.force der le_rfl sz siteData.order (by decide)
  exact namedRank (Ω:=Ω) (G:=rankF) (rankDepth.trans (by decide)) e
    (pad u.name (by decide)) (pad (r.region e u) (by decide)) rank (by decide)

private theorem headSize {u : HF.Formula 1} (size : depth u ≤ 2^246) : price (atHead u) + 64 ≤ K := by
  have d : depth (atHead u) ≤ 86 + 4 * depth u := by
    rw [atHead,tr]
    exact Line.Ground.depth_bound ..
  unfold price K
  omega

theorem atRankOf (r : Tests Ω) : atRank Ω rankF := by
  have priceOk := headSize (rankLawSize (G:=rankF) (rankDepth.trans (by decide)))
  let Ξ := withCollection (Operation.base (full (Joint.augment (baseList (site Ω)))))
  exact pad (withUniverse (Ω:=Ξ) (d:=cost+4560) priceOk
    (fun e _ _ _ u => assembleRank r e u)) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRank

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankBoundary
section




/-! # Crossing the boundary of the listed universe

An actual active child of the listing lies in the ground level.
A name in that level yields an empty tag, and hence is forced into
the listing by any valid condition. The two facts apply at different
conditions and to names obtained in arbitrarily extended contexts.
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

open Atoms.EqLogic (activeDepth memAt)
open Greatest.Permutation.Diagonal (components down)
open Order.Compose (sub small ordOfReg)
open Measure.Pinned (targetSite)
open private Family.tagSubset from Hub.CodeFamilyCleanValue
open private Graph.activate from Hub.CodeFamilyCheckFirst
variable {α : Fin 19 → Fin n}

structure Inside (Γ : List (HF.Formula n)) (w : Site n) (L y : Fin n) (d : Nat) : Prop where
  low : Pf Γ (.mem y L) d
  live : Pf Γ (named w y) d

theorem Inside.map (a : Inside Γ w L y d) (e : Force.extend f Γ Δ) :
    Inside Δ (w.map f) (f L) (f y) d :=
  ⟨carry e a.low,carry e a.live⟩

private theorem included (a : CheckRank.Frame Γ κ L) (l : Pf Γ (.mem x L) d) :
    Pf Γ (sub x L) (max (max d 0) (2^100)+1606) := by
  have i := Order.added (.mem 0 x.succ) Γ
  have r := down (a.map i) (x:=x.succ) (y:=0) (carry i l) (get (d:=0) List.mem_cons_self)
  exact (done r).imp.all (of_decide_eq_true rfl)

private theorem opening {P : HF.Formula (n+1)} (_ : Hit Γ (ex P) d) :
    Force.extend Fin.succ Γ (P :: Γ.map (rename Fin.succ)) := Order.added P Γ

private theorem entryBound (a : CheckRank.Frame Γ κ L) (s : Pf Γ (sub x L) d)
    (h : Pf Γ (entry x y c) 24) : Pf Γ (.mem y L) (max d (2^100)+3600) := by
  have t := Hit.mk h (small (Graph.entDepth ..))
  have e := opening t
  have z : Hit _ (sub x.succ L.succ) d := ⟨carry e s,of_decide_eq_true rfl⟩
  have low : Pf _ (.mem 0 L.succ) (max (d+2) 24+1) :=
    ap (z.atSlot 0).pf t.opened.right.pf
  have b := (components (a.map e) low t.opened.left.pf).1
  exact pad (t.elim (p:=.mem y L) (done b) (of_decide_eq_true rfl)) (by omega)

private theorem live (a : FamilySite.Data Γ w W κ L b M)
    (i : Pf Γ (named w x) d) (j : Pf Γ (Atoms.EqLogic.active w p y x) 512) :
    Pf Γ (named w y) (d+(2^100+4200)) := by
  have k := Force.addContext Γ (named w x)
  have t := a.map k
  have e := NameChild.ofActive (w:=w) (x:=x) (p:=p) (y:=y)
    t.high.ground (ordOfReg t.high.reg) t.names (get List.mem_cons_self)
    (Order.extra _ j)
  exact e.inlineProof i

private theorem fromActive (a : FamilySite.Data Γ w W κ L b M)
    (i : Pf Γ (named w x) d) (s : Pf Γ (sub x L) h) (j : Pf Γ (Atoms.EqLogic.active w p y x) 512) :
    Inside Γ w L y (max d h + 2^120) := by
  refine ⟨?_,pad (live a i j) (by omega)⟩
  have t := Hit.mk j (small (activeDepth ..))
  have e := opening t
  have b := entryBound (a.low.map e) (x:=x.succ) (y:=y.succ) (c:=0)
    (carry e s) t.opened.left.pf
  exact pad (t.elim (p:=.mem y L) (done b) (of_decide_eq_true rfl)) (by omega)

theorem Universe.read (u : Universe Γ α U W M)
    (j : Pf Γ (Atoms.EqLogic.active (targetSite α) p y U) 512) :
    Inside Γ (targetSite α) (α 12) y (57 + 2^120) :=
  fromActive u.data u.name (Family.tagSubset u.law) j

theorem Inside.child (a : Inside Γ w L x d) (data : FamilySite.Data Γ w W κ L b M)
    (j : Pf Γ (Atoms.EqLogic.active w p y x) 512) :
    Inside Γ w L y (d + 2^121) := by
  have t := fromActive data a.live (included data.low a.low) j
  exact ⟨pad t.low (by omega),pad t.live (by omega)⟩

theorem Inside.activate (a : Inside Γ w L y d) (data : FamilySite.Data Γ w W κ L b M)
    (law : Pf Γ (Law w L U) 0) (pair : Order.pairLaw n ∈ Γ)
    (zero : Pf Γ (ex (empty 0)) 512) (p : Fin n) :
    Pf Γ (Atoms.EqLogic.active w p y U) (2*d + 2^245) := by
  let C := Graph.contributes y U
  have j := Force.addContext Γ (HF.Formula.mem y L)
  have k := Force.addContext (.mem y L :: Γ) (named w y)
  have tag : Pf Γ C (d + (d + (2^120 + 223))) := by
    have v := contributes (w:=w) (y:=y) (U:=U) (L:=L) (data.map (comp j k))
      (Order.extra _ (Order.extra _ law))
      (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
    exact (v.inlineProof (Order.extra _ a.live)).inlineProof a.low
  have z := Force.addContext Γ C
  have eq := data.low.ground.equality.map z
  have activeRow := Graph.activate (u:=y) (y:=y) (z:=U) w p eq (.tail _ pair)
    (Order.extra _ zero) (pad (eq.refl y) (by decide)) (get List.mem_cons_self)
  exact pad (activeRow.inlineProof tag) (by omega)

open Prepared.Bearing.HeadSite (expanded)
open Order.Compose.Joint.Ordinals (headClosed)

theorem Universe.force (u : Universe Γ α U W M)
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    (s : Inside Γ (targetSite α) (α 12) y d)
    (v : Pf Γ (Force.valid (targetSite α) p) 512) :
    Pf Γ (memAt (targetSite α) p y U) (2*d + 2^246) := by
  let Ξ := full (Joint.augment (baseList (site Ω)))
  let Λ := withCollection (Operation.base Ξ)
  have c := (headClosed (setupTheory Λ)).map e
  have pair : Order.pairLaw n ∈ Γ := c _ (inputPairing _)
  have seed : closedAtInput NumberSetup.seed ∈ setupTheory Λ :=
    inductionKept (.tail _ (numberSeed _))
  have zero : Pf Γ (ex (empty 0)) 512 := NumberCases.obtainZero (get (c _ seed))
  have A := Measure.Pinned.siteAt e (setupSite (collectionInputs (Operation.base Ξ)))
  exact pad (childMember A v (s.activate u.data u.law pair zero p)) (by unfold T; omega)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankBoundary

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
section



/-! # Forced transitivity of the listed rank

The two membership witnesses can appear at successive refinements.
At the first refinement transport the inner membership to the actual
low name. At the second, force the low child into the listing, using
equality at that same condition to return to the original argument.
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
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open Atoms.EqLogic (memAt)
open Force (carryValid carryEdge tr)
open Foundation (carryMem)
open private Line.downF from Hub.ClassCost
variable {α : Fin 19 → Fin n} {s r t z : Fin n}

private theorem basis (e : Force.extend α (expanded (target (site Ω))) Γ) :
    Foundation.Data Γ (targetSite α) :=
  Measure.Pinned.siteAt e
    (setupSite (collectionInputs (Operation.base (full (Joint.augment (baseList (site Ω)))))))

private theorem lower (A : Foundation.Data Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (vt : Pf Γ (Force.valid w t) 512)
    (e : Pf Γ (Force.edge w t p) d) (b : Pf Γ (memAt w p x y) h) :
    Pf Γ (memAt w t x y) (max T (max d h)+4) := by
  have l := (Force.Laws.here A.order).down (r:=2) (.mem 0 1) p t (two x y)
  exact pad (ap (ap (ap (ap l vp) vt) e) b) (by unfold T; omega)

private theorem descend (e : Force.extend α (expanded (target (site Ω))) Γ)
    (u : Universe Γ α U W M)
    (a : Inside Γ (targetSite α) (α 12) z (57+2^120))
    (vr : Pf Γ (Force.valid (targetSite α) r) 512)
    (vt : Pf Γ (Force.valid (targetSite α) t) 512)
    (rt : Pf Γ (Force.edge (targetSite α) t r) 512)
    (no : Pf Γ (notMem (targetSite α) r y U) 512)
    (g : Pf Γ (memAt (targetSite α) t y z) (2^245)) :
    Pf Γ .bot (2^248) := by
  have A := basis e
  have self := Force.self A.order (pad vt (by decide))
  refine pad (Foundation.witness (k:=2^247) g (pad vt (by decide)) self ?_) (by decide)
  intro m Δ f i p j vp pt act eq
  have B := A.map i
  have edge := Force.join B.order (pad (carryValid i vr) (by decide))
    (pad (carryValid i vt) (by decide)) (pad vp (by decide)) (pad pt (by decide))
    (pad (carryEdge i rt) (by decide))
  have l := (a.map i).child (u.map i).data act
  have yes := (u.map i).force (comp e i) l vp
  have answer := Decide.transport B vp (B.symmetry vp eq)
    (ap (B.here.refl p (f U)) vp) yes
  exact pad (denyMem vp edge (carryNotMem i no) answer) (by decide)

theorem under (e : Force.extend α (expanded (target (site Ω))) Γ)
    (u : Universe Γ α U W M)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (vs : Pf Γ (Force.valid (targetSite α) s) 512)
    (sp : Pf Γ (Force.edge (targetSite α) s p) 512)
    (parent : Pf Γ (memAt (targetSite α) p x U) 512)
    (child : Pf Γ (memAt (targetSite α) s y x) 512) :
    Pf Γ (memAt (targetSite α) s y U) (2^249+16) := by
  have A := basis e
  have par := lower A vp vs sp parent
  refine Decide.regular (d:=2^249) (σ:=two y U) A vs (.mem 0 1) (by decide) ?_
  intro m Δ f i r vr rs no
  rw [SetArithmetic.two_map] at no
  have sub := lower (A.map i) (carryValid i vs) vr rs (carryMem i child)
  refine pad (Foundation.witness (k:=2^248) (carryMem i par) vr rs ?_) (by decide)
  intro k Λ g j t z vt rt act eq
  have B := (A.map i).map j
  have l := lower B (carryValid j vr) vt rt (carryMem j sub)
  have h := Decide.transport B vt (ap (B.here.refl t (g (f y))) vt) eq l
  have u' := (u.map i).map j
  exact descend (comp e (comp i j)) u' (u'.read act) (carryValid j vr) vt rt
    (carryNotMem (x:=f y) (y:=f U) j no) (pad h (by decide))

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankTrans
section


/-! # Quantify the forced transitivity test -/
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
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open Atoms.EqLogic (memAt)
open Force (carryValid carryEdge tr)
open Foundation (carryMem)
open private Line.downF from Hub.ClassCost
variable {α : Fin 19 → Fin n} {s r t z : Fin n}

private theorem atomicAt {l : Nat} (w : Site n) (p : Fin n) (σ : Fin l → Fin n)
    (i j : Fin l) : tr w p σ (.mem i j) = memAt w p (σ i) (σ j) := rfl

attribute [local irreducible] tr memAt

private theorem targetMap (α : Fin 19 → Fin n) (f : Fin n → Fin m) :
    (targetSite α).map f = targetSite (f ∘ α) := rfl

private theorem siteMap {l : Nat} (w : Site n) (f : Fin n → Fin m) (g : Fin m → Fin l) :
    (w.map f).map g = w.map (g ∘ f) := rfl

private def Below (Γ : List (HF.Formula n)) (w : Site n) (U : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ x y p s, Pf Δ (Force.valid (w.map f) p) 512 →
    Pf Δ (Force.valid (w.map f) s) 512 → Pf Δ (Force.edge (w.map f) s p) 512 →
    Pf Δ (memAt (w.map f) p x (f U)) 512 → Pf Δ (memAt (w.map f) s y x) 512 →
    Pf Δ (memAt (w.map f) s y (f U)) (2^249+16)

private theorem belowOf (e : Force.extend α (expanded (target (site Ω))) Γ)
    (u : Universe Γ α U W M) : Below Γ (targetSite α) U := by
  intro m Δ f i x y p s vp vs sp h t
  rw [targetMap] at vp vs sp h t ⊢
  exact under (Ω:=Ω) (x:=x) (y:=y) (p:=p) (s:=s) (comp e i) (u.map i) vp vs sp h t

private theorem atPair (σ : Fin 3 → Fin n) (p : Fin n) (q : Below Γ w (σ 2)) :
    Pf Γ (tr w p σ (.imp (.mem 1 2) (.imp (.mem 0 1) (.mem 0 2))))
      (2^249+36) := by
  refine Decide.belowI (d:=2^249+26) (of_decide_eq_true rfl) ?_
  intro l Λ h a t vt _ par
  rw [atomicAt] at par
  refine Decide.belowI (d:=2^249+16) (of_decide_eq_true rfl) ?_
  intro r Ξ v b s vs sp child
  rw [atomicAt] at child ⊢
  have l := carryValid b vt
  have k := carryMem b par
  rw [siteMap] at l k vs sp child ⊢
  exact q (comp a b) (v (h (σ 1))) (v (h (σ 0))) (v t) s
    l vs sp k child

/-- Reserve the last block of height for assembling the four region laws. -/
def Component (Ω : List (HF.Formula 1)) (P : HF.Formula 1) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n},
    Force.extend α (expanded (target (site Ω))) Γ →
    ∀ {U W M}, Universe Γ α U W M →
    Pf Γ (tr (targetSite α) (α 13) (fun _ => U) P) (2^251)

theorem transitivePart (Ω : List (HF.Formula 1)) : Component Ω Line.downF := by
  intro n Γ α e U W M u
  unfold Line.downF
  refine pad (Decide.forallI (d:=2^249+42) (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f i x _
  refine Decide.forallI (d:=2^249+36) (of_decide_eq_true rfl) ?_
  intro k Θ g j y _
  have chain := comp (comp e i) j
  have q : Below Θ (targetSite (g ∘ f ∘ α)) (g (f U)) := belowOf chain ((u.map i).map j)
  rw [targetMap,targetMap]
  exact atPair (Fin.cases y (g ∘ Fin.cases x (f ∘ (fun _ : Fin 1 => U))))
    (g (f (α 13))) q

theorem transitive (Ω : List (HF.Formula 1)) : Test Ω Line.downF :=
  by
    intro n Γ α e U W M u
    exact pad (transitivePart Ω e u) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankTrans

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankResidual
section


/-! # Remaining deductions for one named rank

Use the proved transitivity theorem and the three remaining region
components at the same name. The other rank tests can spend the full
budget. No additional fact about the chosen universe is assumed.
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

open Prepared.Tag
open Prepared.Bearing.HeadSite (expanded)
open Measure.Pinned (targetSite)
open Force (Bundle tr)
open private Line.downF Line.powersF Line.commonF Line.omegaF
  from Hub.ClassCost

/-- The parameters and their names are supplied by the listing,
including after any extension of the nineteen original slots. -/
structure Residual (Ω : List (HF.Formula 1)) : Prop where
  powers : Component Ω Line.powersF
  common : Component Ω Line.commonF
  omega : Component Ω Line.omegaF
  collection : Test Ω collectionF
  pure : ∀ a ∈ core, Test Ω (closedAt (PureZFCore.sentence a))
  choice : Test Ω (closedAt WholenessProof.choiceFormula)
  measure : Test Ω Measure.inRank

private theorem combineRegion {a b c d : HF.Formula 1}
    (sm : depth (andF a (andF b (andF c d))) ≤ 800) :
    Deriv [a,b,c,d] (andF a (andF b (andF c d))) (4*2^220) 72 ∧
    ∀ p ∈ [a,b,c,d], depth p ≤ 2^220 := by
  simp only [depth_and] at sm
  constructor
  · have ha : Deriv [a,b,c,d] a (4*2^220) 0 :=
      (Deriv.hyp List.mem_cons_self).enlarge (Nat.zero_le _) le_rfl
    have hb : Deriv [a,b,c,d] b (4*2^220) 0 :=
      (Deriv.hyp (.tail _ List.mem_cons_self)).enlarge (Nat.zero_le _) le_rfl
    have hc : Deriv [a,b,c,d] c (4*2^220) 0 :=
      (Deriv.hyp (.tail _ (.tail _ List.mem_cons_self))).enlarge (Nat.zero_le _) le_rfl
    have hd : Deriv [a,b,c,d] d (4*2^220) 0 :=
      (Deriv.hyp (.tail _ (.tail _ (.tail _ List.mem_cons_self)))).enlarge (Nat.zero_le _) le_rfl
    have u := hc.andI hd (by simp only [price,depth_and]; omega)
    have v := hb.andI u (by simp only [price,depth_and]; omega)
    exact ha.andI v (by simp only [price,depth_and]; omega)
  · intro p i
    simp only [List.mem_cons,List.not_mem_nil,or_false] at i
    rcases i with rfl|rfl|rfl|rfl <;> omega

attribute [local irreducible] Force.tr

theorem regionAt (powers : Component Ω Line.powersF) (common : Component Ω Line.commonF)
    (omega : Component Ω Line.omegaF) {α : Fin 19 → Fin n}
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    {U W M} (u : Universe Γ α U W M) :
    Pf Γ (tr (targetSite α) (α 13) (fun _ => U) Line.regionF) (129*T) := by
  have go : Bundle.Ready Γ (targetSite α) (α 13) (fun _ => U)
      [Line.downF,Line.powersF,Line.commonF,Line.omegaF] (2^251) := by
    refine ⟨⟨fun p i => ?_⟩,Measure.Pinned.validAt e, fun _ => pad u.name (by decide)⟩
    rcases List.mem_cons.mp i with rfl | i
    · exact transitivePart Ω e u
    rcases List.mem_cons.mp i with rfl | i
    · exact powers e u
    rcases List.mem_cons.mp i with rfl | i
    · exact common e u
    obtain rfl := List.mem_singleton.mp i
    exact omega e u
  let Ξ := full (Joint.augment (baseList (site Ω)))
  have data := Measure.Pinned.siteAt e (setupSite (collectionInputs (Operation.base Ξ)))
  obtain ⟨der,sz⟩ := combineRegion (a:=Line.downF) (b:=Line.powersF)
    (c:=Line.commonF) (d:=Line.omegaF) Line.region_depth
  exact pad (go.force der le_rfl sz data.order (by decide)) (by decide)

theorem Residual.region (r : Residual Ω) : Test Ω Line.regionF := by
  intro n Γ α e U W M u
  exact pad (regionAt r.powers r.common r.omega e u) (by decide)

theorem Residual.tests (r : Residual Ω) : Tests Ω :=
  ⟨r.region,r.collection,r.pure,r.choice,r.measure⟩

theorem Residual.rank (r : Residual Ω) : atRank Ω rankF :=
  atRankOf r.tests

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankResidual

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePureLogic
section


/-! # Restricting ambient laws to a transitive set -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Core
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex)
open Prepared.Tag (closedAt)
open Order.Compose (iffF)
open private Line.downF Line.powersF Line.omegaF from Hub.ClassCost
open private LaverWA0.VonNeumannArithmetic.inductiveSet from Q5Bounds.Theory.VonNeumannArithmetic
variable {n d e : Nat} {Γ : List (HF.Formula n)} {p q : HF.Formula n}
  {P : HF.Formula (n+1)} {x y z c : Fin n}

abbrev Proof (Γ : List (HF.Formula n)) (p : HF.Formula n) (d : Nat) := Deriv Γ p 4096 d

def downAt (c : Fin n) :=
  HF.Formula.all (.all (.imp (.mem 1 c.succ.succ) (.imp (.mem 0 1) (.mem 0 c.succ.succ))))

def inside (c : Fin n) (P : HF.Formula (n+1)) :=
  HF.Formula.imp (.all (.imp (.mem 0 c.succ) (.imp P .bot))) .bot

def restrictAt (c : Fin n) (P : HF.Formula (n+1)) :=
  HF.Formula.all (.imp (.mem 0 c.succ) P)

theorem useHyp (h : p ∈ Γ) : Proof Γ p 0 :=
  (Deriv.hyp h).enlarge (Nat.zero_le _) le_rfl

theorem more (q : HF.Formula n) (a : Proof Γ p d) : Proof (q :: Γ) p d :=
  a.weaken fun _ h => .tail _ h

theorem up (a : Proof Γ p d) :
    Proof (Γ.map (rename Fin.succ)) (rename Fin.succ p) d := a.subst _

theorem descend (h : Proof Γ (downAt c) 0)
    (i : Proof Γ (.mem x c) d) (j : Proof Γ (.mem y x) e) :
    Proof Γ (.mem y c) (max (max 4 d + 1) e + 1) := by
  have a : Proof Γ ((HF.Formula.mem x c).imp (.imp (.mem y x) (.mem y c))) 4 :=
    ((h.allE x).allE y).enlarge (of_decide_eq_true rfl) le_rfl
  exact (a.mp i).mp j

theorem insideI (i : Fin n) (h : Proof Γ (.mem i c) d)
    (v : Proof Γ (rename (atSlot i) P) e) (sm : price (inside c P) ≤ 4096) :
    Proof Γ (inside c P) (max d e+12) := by
  let N := HF.Formula.all (.imp (.mem 0 c.succ) (.imp P .bot))
  have k : price N ≤ 4096 := by
    simp only [N,inside,price,depth] at sm ⊢
    omega
  have a : Proof (N :: Γ) ((HF.Formula.mem i c).imp ((rename (atSlot i) P).imp .bot)) 2 :=
    ((useHyp (p:=N) List.mem_cons_self).allE i).enlarge (max_le le_rfl k) le_rfl
  exact ((a.mp (more N h)).mp (more N v)).impI.enlarge (max_le le_rfl sm) (by omega)

theorem restrictAll (c : Fin n) (h : Proof Γ (.all P) d)
    (sm : price (restrictAt c P) ≤ 4096) : Proof Γ (restrictAt c P) (d+8) := by
  refine (more (.mem 0 c.succ) (h.fresh.enlarge (r:=4096) (e:=d+2) ?_ le_rfl)).impI.allI.enlarge ?_ le_rfl
  all_goals simp only [restrictAt,price,depth] at sm ⊢; omega

abbrev Deduces (p : HF.Formula 1) (a : PureZFCore.Axiom) :=
  Proof [Line.downF,p] (closedAt (PureZFCore.sentence a)) 4096

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Core
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePureLogic

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePureExt
section


/-! # Extensionality in the chosen rank -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Core
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex)
open Prepared.Tag (closedAt)
open Order.Compose (iffF)
open private Line.downF Line.powersF Line.omegaF from Hub.ClassCost
open private LaverWA0.VonNeumannArithmetic.inductiveSet from Q5Bounds.Theory.VonNeumannArithmetic
variable {n d e : Nat} {Γ : List (HF.Formula n)} {p q : HF.Formula n}
  {P : HF.Formula (n+1)} {x y z c : Fin n}

def agrees (c x y : Fin n) :=
  restrictAt c (iffF (.mem 0 x.succ) (.mem 0 y.succ))

def ambientExt : HF.Formula 1 := rename Fin.elim0 (PureZFCore.sentence .extensionality)

theorem compare (down : Proof Γ (downAt c) 0) (a : Proof Γ (.mem x c) 0)
    (b : Proof Γ (.mem y c) 0) (r : Proof Γ (agrees c x y) 0) (z : Fin n) :
    Proof Γ (iffF (.mem z x) (.mem z y)) 60 := by
  have test : Proof Γ ((HF.Formula.mem z c).imp (iffF (.mem z x) (.mem z y))) 2 :=
    (r.allE z).enlarge (of_decide_eq_true rfl) le_rfl
  let X := HF.Formula.mem z x
  let Y := HF.Formula.mem z y
  have forward : Proof (X :: Γ) X 0 := useHyp List.mem_cons_self
  have back : Proof (Y :: Γ) Y 0 := useHyp List.mem_cons_self
  have l := (more X test).mp (descend (more X down) (more X a) forward)
  have h := (more Y test).mp (descend (more Y down) (more Y b) back)
  have f := ((l.left (of_decide_eq_true rfl)).mp forward).impI
  have g := ((h.right (of_decide_eq_true rfl)).mp back).impI
  exact (f.andI g (of_decide_eq_true rfl)).enlarge (of_decide_eq_true rfl) (by decide)

theorem ext : Deduces ambientExt .extensionality := by
  let A := HF.Formula.mem (0 : Fin 2) 1
  let B := HF.Formula.mem (0 : Fin 3) 2
  let C := agrees (2 : Fin 3) 1 0
  let Δ := C :: B :: (A :: [Line.downF,ambientExt].map (rename Fin.succ)).map (rename Fin.succ)
  have p : Proof Δ (agrees 2 1 0) 0 := useHyp List.mem_cons_self
  have b : Proof Δ (.mem 0 2) 0 := useHyp (.tail _ List.mem_cons_self)
  have a : Proof Δ (.mem 1 2) 0 := useHyp (.tail _ (.tail _ List.mem_cons_self))
  have d : Proof Δ (downAt 2) 0 := useHyp (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  have e : Proof Δ (rename (fun _ => (2 : Fin 3)) ambientExt) 0 :=
    useHyp (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
  have t := compare (x:=2) (y:=1) (c:=3) (up d) (up a) (up b) (up p) 0
  have h := ((e.allE 1).allE 0).mp t.allI
  have j : Proof Δ (.eq 1 0) 80 := h.enlarge (of_decide_eq_true rfl) (by decide)
  exact j.impI.impI.allI.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Core
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePureExt

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePurePower
section


/-! # Power Set in the chosen rank -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Core
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex)
open Prepared.Tag (closedAt)
open Order.Compose (iffF)
open private Line.downF Line.powersF Line.omegaF from Hub.ClassCost
open private LaverWA0.VonNeumannArithmetic.inductiveSet from Q5Bounds.Theory.VonNeumannArithmetic
variable {n d e : Nat} {Γ : List (HF.Formula n)} {p q : HF.Formula n}
  {P : HF.Formula (n+1)} {x y z c : Fin n}

def inSub (c z x : Fin n) :=
  restrictAt c ((HF.Formula.mem 0 z.succ).imp (.mem 0 x.succ))

def inPower (c b x : Fin n) :=
  restrictAt c (iffF (.mem 0 b.succ) (inSub c.succ 0 x.succ))

def fullPower (b x : Fin n) :=
  HF.Formula.all (iffF (.mem 0 b.succ) (Superhuge.subset 0 x.succ))

theorem absoluteSub (d : Proof Γ (downAt c) 0) (l : Proof Γ (.mem z c) 0)
    (h : Proof Γ (inSub c z x) 0) : Proof Γ (Superhuge.subset z x) 16 := by
  let P := HF.Formula.mem 0 z.succ
  have u : Proof (P :: Γ.map (rename Fin.succ)) P 0 := useHyp List.mem_cons_self
  have m := descend (c:=c.succ) (x:=z.succ) (more P (up d)) (more P (up l)) u
  have t := ((more P h.fresh).mp m).mp u
  exact t.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)

theorem restrictPower {b : Fin n} (d : Proof Γ (downAt c) 0)
    (l : Proof Γ (.mem z c) 0) (h : Proof Γ (fullPower b x) 24) :
    Proof Γ (iffF (.mem z b) (inSub c z x)) 120 := by
  have a : Proof Γ (iffF (.mem z b) (Superhuge.subset z x)) 26 :=
    (h.allE z).enlarge (of_decide_eq_true rfl) le_rfl
  let M := HF.Formula.mem z b
  let S := inSub c z x
  have m : Proof (M :: Γ) M 0 := useHyp List.mem_cons_self
  have i : Proof (S :: Γ) S 0 := useHyp List.mem_cons_self
  have f := (more M (a.left (of_decide_eq_true rfl))).mp m
  have g := (more S (a.right (of_decide_eq_true rfl))).mp
    (absoluteSub (more S d) (more S l) i)
  have t := (restrictAll c f (of_decide_eq_true rfl)).impI
  exact (t.andI g.impI (of_decide_eq_true rfl)).enlarge (of_decide_eq_true rfl) (by decide)

theorem powerWitness {b : Fin n} (d : Proof Γ (downAt c) 0)
    (h : Proof Γ (andF (.mem b c) (fullPower b x)) 0) :
    Proof Γ (inside c (inPower c.succ 0 x.succ)) 144 := by
  let A := HF.Formula.mem 0 c.succ
  have m : Proof (A :: Γ.map (rename Fin.succ)) A 0 := useHyp List.mem_cons_self
  have u := restrictPower (x:=x.succ) (b:=b.succ) (c:=c.succ)
    (more A (up d)) m (more A (up (h.right (of_decide_eq_true rfl))))
  have v : Proof Γ (inPower c b x) 132 :=
    u.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)
  exact insideI (P:=inPower c.succ 0 x.succ) b (h.left (of_decide_eq_true rfl)) v (of_decide_eq_true rfl)

theorem power : Deduces Line.powersF .powerSet := by
  let A := HF.Formula.mem (0 : Fin 2) 1
  let G := [Line.downF,Line.powersF]
  let Δ := A :: G.map (rename Fin.succ)
  let P := andF (.mem 0 (2 : Fin 3)) (fullPower 0 1)
  let Q := inside (1 : Fin 2) (inPower 2 0 1)
  have h : Proof G Line.powersF 0 := useHyp (.tail _ List.mem_cons_self)
  have m : Proof Δ A 0 := useHyp List.mem_cons_self
  have b : Proof Δ (ex P) 3 :=
    ((more A h.fresh).mp m).enlarge (of_decide_eq_true rfl) le_rfl
  have d : Proof (P :: Δ.map (rename Fin.succ)) (downAt 2) 0 :=
    useHyp (.tail _ (.tail _ List.mem_cons_self))
  have res : Proof Δ Q 192 :=
    b.exE (q:=Q) (powerWitness (b:=0) (x:=1) d (useHyp List.mem_cons_self))
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact res.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Core
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePurePower

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePureInfinity
section


/-! # Use the same inductive set and its same members for relativised Infinity -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Core
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex)
open Prepared.Tag (closedAt)
open Order.Compose (iffF)
open private Line.downF Line.powersF Line.omegaF from Hub.ClassCost
open private LaverWA0.VonNeumannArithmetic.inductiveSet from Q5Bounds.Theory.VonNeumannArithmetic
variable {n d e : Nat} {Γ : List (HF.Formula n)} {p q : HF.Formula n}
  {P : HF.Formula (n+1)} {x y z c : Fin n}

def startAt (c w : Fin n) :=
  inside c (andF (.mem 0 w.succ)
    (restrictAt c.succ ((HF.Formula.mem 0 (Fin.succ 0)).imp .bot)))

def nextAt (c w x : Fin n) :=
  inside c (andF (.mem 0 w.succ)
    (restrictAt c.succ (iffF (.mem 0 (Fin.succ 0))
      (orF (.mem 0 x.succ.succ) (.eq 0 x.succ.succ)))))

def steps (c w : Fin n) :=
  restrictAt c ((HF.Formula.mem 0 w.succ).imp (nextAt c.succ w.succ 0))

variable {w : Fin n}

theorem start (down : Proof Γ (downAt c) 0) (m : Proof Γ (.mem w c) 24)
    (a : Proof Γ (ex (andF (empty 0) (.mem 0 w.succ))) 72) :
    Proof Γ (startAt c w) 132 := by
  let P := andF (empty 0) (.mem 0 w.succ)
  have h : Proof (P :: Γ.map (rename Fin.succ)) P 0 := useHyp List.mem_cons_self
  have i := h.right (of_decide_eq_true rfl)
  have j := descend (x:=w.succ) (c:=c.succ) (more P (up down)) (more P (up m)) i
  have b := restrictAll c.succ (h.left (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
  have u := i.andI b (of_decide_eq_true rfl)
  have g : Proof (P :: Γ.map (rename Fin.succ)) (startAt c.succ w.succ) 68 :=
    insideI (e:=56) (P:=andF (.mem 0 w.succ.succ)
      (restrictAt c.succ.succ ((HF.Formula.mem 0 (Fin.succ 0)).imp .bot))) 0 j u (of_decide_eq_true rfl)
  exact (a.exE (q:=startAt c w) g (of_decide_eq_true rfl)
    (of_decide_eq_true rfl)).enlarge le_rfl (by decide)

theorem next (down : Proof Γ (downAt c) 0) (m : Proof Γ (.mem w c) 24)
    (a : Proof Γ (ex (andF (VonNeumannArithmetic.successor x.succ 0) (.mem 0 w.succ))) 75) :
    Proof Γ (nextAt c w x) 132 := by
  let P := andF (VonNeumannArithmetic.successor x.succ 0) (.mem 0 w.succ)
  have h : Proof (P :: Γ.map (rename Fin.succ)) P 0 := useHyp List.mem_cons_self
  have i := h.right (of_decide_eq_true rfl)
  have j := descend (x:=w.succ) (c:=c.succ) (more P (up down)) (more P (up m)) i
  have b := restrictAll c.succ (h.left (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
  have u := i.andI b (of_decide_eq_true rfl)
  have g : Proof (P :: Γ.map (rename Fin.succ)) (nextAt c.succ w.succ x.succ) 68 :=
    insideI (e:=56) (P:=andF (.mem 0 w.succ.succ)
      (restrictAt c.succ.succ (iffF (.mem 0 (Fin.succ 0))
        (orF (.mem 0 x.succ.succ.succ) (.eq 0 x.succ.succ.succ))))) 0 j u (of_decide_eq_true rfl)
  exact (a.exE (q:=nextAt c w x) g (of_decide_eq_true rfl)
    (of_decide_eq_true rfl)).enlarge le_rfl (by decide)

theorem inductiveWitness (down : Proof Γ (downAt c) 0) (m : Proof Γ (.mem w c) 24)
    (a : Proof Γ (LaverWA0.VonNeumannArithmetic.inductiveSet w) 48) :
    Proof Γ (inside c (andF (startAt c.succ 0) (steps c.succ 0))) 176 := by
  let P := HF.Formula.mem 0 w.succ
  let Q := HF.Formula.mem 0 c.succ
  have i : Proof (P :: Q :: Γ.map (rename Fin.succ)) P 0 := useHyp List.mem_cons_self
  have h := (more P (more Q (a.right (of_decide_eq_true rfl)).fresh)).mp i
  have n := next (w:=w.succ) (x:=0) (c:=c.succ) (more P (more Q (up down)))
    (more P (more Q (up m))) (h.enlarge (of_decide_eq_true rfl) le_rfl)
  have t : Proof Γ (steps c w) 140 := n.impI.impI.allI.enlarge (of_decide_eq_true rfl) le_rfl
  have u := (start down m (a.left (of_decide_eq_true rfl))).andI t (of_decide_eq_true rfl)
  exact insideI (P:=andF (startAt c.succ 0) (steps c.succ 0)) w m u (of_decide_eq_true rfl)

theorem infinity : Deduces Line.omegaF .infinity := by
  let G := [Line.downF,Line.omegaF]
  let B := andF (LaverWA0.VonNeumannArithmetic.inductiveSet (0 : Fin 2))
    (.all (iffF (.mem 0 (Fin.succ 0)) (number 0)))
  let P := andF (.mem 0 (Fin.succ 0)) B
  have a : Proof G (ex P) 0 := useHyp (.tail _ List.mem_cons_self)
  have h : Proof (P :: G.map (rename Fin.succ)) P 0 := useHyp List.mem_cons_self
  have d : Proof (P :: G.map (rename Fin.succ)) (downAt 1) 0 :=
    useHyp (.tail _ List.mem_cons_self)
  have t := inductiveWitness d (w:=0) (h.left (of_decide_eq_true rfl))
    ((h.right (of_decide_eq_true rfl)).left (of_decide_eq_true rfl))
  exact (a.exE (q:=closedAt (PureZFCore.sentence .infinity)) t
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)).enlarge le_rfl (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Core
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePureInfinity

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePureLift
section





/-! # Transport the small deductions through forcing -/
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

open Prepared.Tag
open Prepared.Bearing.HeadSite (expanded)
open Measure.Pinned (targetSite)
open Force (Bundle tr)
open private Line.downF Line.powersF Line.commonF Line.omegaF
  from Hub.ClassCost



open private Force.trRename from Hub.CodeSiteTagRank
variable {α : Fin 19 → Fin n} {P : HF.Formula 1} {a : PureZFCore.Axiom}

theorem Universe.closure (u : Universe Γ α U W M) : NameClosure Γ (targetSite α) := by
  intro l Λ g e r y z _ i j
  exact pad (live (u.data.map e) i j) (by decide)

attribute [local irreducible] Force.tr

theorem ambientExtension (Ω : List (HF.Formula 1)) : Component Ω Core.ambientExt := by
  intro n Γ α e U W M u
  rw [Core.ambientExt,Force.trRename]
  have eq : (fun _ : Fin 1 => U) ∘ Fin.elim0 = (Fin.elim0 : Fin 0 → Fin n) := funext fun i => i.elim0
  rw [eq]
  exact pad (ForcedUnique.ext (basis e) u.closure (α 13)) (by decide)

def Ambient (Ω : List (HF.Formula 1)) (P : HF.Formula 1) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n},
    Force.extend α (expanded (target (site Ω))) Γ →
    ∀ {U W M}, Universe Γ α U W M →
    Pf Γ (tr (targetSite α) (α 13) (fun _ => U) P) (2^252+36)

theorem Core.liftAmbient (der : Core.Deduces P a) (sm : depth P ≤ 200)
    (h : Ambient Ω P) : Test Ω (closedAt (PureZFCore.sentence a)) := by
  intro n Γ α e U W M u
  have go : Bundle.Ready Γ (targetSite α) (α 13) (fun _ => U) [Line.downF,P] (2^252+36) := by
    refine ⟨⟨fun p i => ?_⟩,Measure.Pinned.validAt e,fun _ => pad u.name (by decide)⟩
    rcases List.mem_cons.mp i with rfl | i
    · exact pad (transitivePart Ω e u) (by decide)
    obtain rfl := List.mem_singleton.mp i
    exact h e u
  have sizes : ∀ p ∈ [Line.downF,P], depth p ≤ 2^220 := by
    intro p i
    rcases List.mem_cons.mp i with rfl | i
    · decide
    obtain rfl := List.mem_singleton.mp i
    exact sm.trans (by decide)
  exact pad (go.force der (by decide) sizes (basis e).order (by decide)) (by decide)

theorem Core.lift (der : Core.Deduces P a) (sm : depth P ≤ 200)
    (h : Component Ω P) : Test Ω (closedAt (PureZFCore.sentence a)) := by
  apply Core.liftAmbient der sm
  intro n Γ α e U W M u
  exact pad (h e u) (by decide)

theorem infinity (h : Component Ω Line.omegaF) :
    Test Ω (closedAt (PureZFCore.sentence .infinity)) :=
  Core.lift Core.infinity (by decide +kernel) h

theorem extensionality (Ω : List (HF.Formula 1)) :
    Test Ω (closedAt (PureZFCore.sentence .extensionality)) :=
  Core.lift Core.ext (by decide +kernel) (ambientExtension Ω)

theorem powerSet (h : Component Ω Line.powersF) :
    Test Ω (closedAt (PureZFCore.sentence .powerSet)) :=
  Core.lift Core.power (by decide +kernel) h

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePureLift

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionStageBase
section




/-! # The fixed regular stage for a union name

Choose the stage containing the original name before the forcing condition
is given. Projections of all later conditions use this same stage.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Union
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
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open Atoms.EqLogic (memAt active)
variable {α : Fin 19 → Fin n} {s r t z u v a j : Fin n}
variable {θ J : Fin n}

structure Stage (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n) (x θ J : Fin n) : Prop where
  low : CheckRank.Frame Γ θ J
  small : Pf Γ (.mem θ (α 6)) 24
  below : Pf Γ (.mem θ (α 11)) 24
  inside : Pf Γ (.mem x J) 512
  live : Pf Γ (named (targetSite α) x) 512
  order : Order.Frame Γ (α 11) (α 14) (α 15)
  pair : Order.pairLaw n ∈ Γ
  law : Order.closed n LowTag.law ∈ Γ
  zero : Pf Γ (ex (empty 0)) 512

theorem Stage.map (h : Stage Γ α x θ J) (i : Force.extend f Γ Δ) :
    Stage Δ (f ∘ α) (f x) (f θ) (f J) :=
  ⟨h.low.map i,carry i h.small,carry i h.below,carry i h.inside,carry i h.live,
   h.order.map i,Graph.carryPair i h.pair,DecoderArithmetic.Values.closedMap i h.law,
   carry i h.zero⟩

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Union
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionStageBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionProjection
section



/-! # Projecting two consecutive active entries for Union

A projected condition s must retain both the entry v of x and the
entry z of v. Bound v first and reuse a single comparison against
all low labels. The output puts both z and s in the chosen stage,
which are the two bounds needed by Filter.rowAtLevel.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Union
open Q5Bounds.Q5.Lower LaverWA0
open SetArithmetic (rename)
open GraphKit (depth)
open Force (Pf valid edge get pad carry comp)
open Decide
open Measure.Pinned (targetSite)
open Atoms.EqLogic (active carryActive)
variable {n d : Nat} {Γ : List (HF.Formula n)}
  {α : Fin 19 → Fin n} {θ J x v z t M : Fin n}
attribute [local irreducible] Atoms.EqLogic.active

theorem project (a : Stage Γ α x θ J) (hi : CheckRank.Frame Γ (α 11) M)
    (vt : Pf Γ (Force.valid (targetSite α) t) 512)
    (first : Pf Γ (Atoms.EqLogic.active (targetSite α) t v x) 512)
    (second : Pf Γ (Atoms.EqLogic.active (targetSite α) t z v) 512)
    {q : HF.Formula n} (sq : depth q ≤ 430)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ s, Pf Δ (.mem (f z) (f J)) 0 →
        Pf Δ (.mem s (f J)) 0 → Pf Δ (Force.valid (targetSite (f ∘ α)) s) 512 →
        Pf Δ (edge (targetSite (f ∘ α)) (f t) s) 0 →
        Pf Δ (Atoms.EqLogic.active (targetSite (f ∘ α)) s (f v) (f x)) 0 →
        Pf Δ (Atoms.EqLogic.active (targetSite (f ∘ α)) s (f z) (f v)) 0 →
        Pf Δ (rename f q) d) :
    Pf Γ q (d+2^242) := by
  refine pad (LowTag.withProjection (w:=targetSite α) (d:=2^241+d)
    a.low hi a.below a.order a.pair a.law vt sq ?_) (by omega)
  intro m Δ f i s cut low vs ts
  have b := a.map i
  have compare : Activity.Compare Δ (targetSite (f ∘ α)) (f J) (f t) s :=
    cut.compare (w:=targetSite (f ∘ α)) (hi.map i) b.below b.order b.pair
  have upper := Activity.project b.low compare vs b.inside (carryActive i first)
  have mid := Activity.child b.low b.inside (carryActive i first)
  let P := HF.Formula.mem (f v) (f J)
  have j := Force.addContext Δ P
  have small : Pf (P :: Δ) P 512 := get List.mem_cons_self
  have step := Order.extra P (carryActive i second)
  have child := (Activity.child (b.low.map j) small step).inlineProof mid
  have lower := (Activity.project (b.low.map j) (compare.map j)
    (Order.extra P vs) small step).inlineProof mid
  let w := targetSite (f ∘ α)
  let Ξ := [HF.Formula.mem (f z) (f J), .mem s (f J), edge w (f t) s,
    Atoms.EqLogic.active w s (f v) (f x), Atoms.EqLogic.active w s (f z) (f v)] ++ Δ
  have k : Force.extend f Γ Ξ := fun _ h => List.mem_append_right _ (i _ h)
  have out := go k s (get List.mem_cons_self) (get (.tail _ List.mem_cons_self))
    (vs.weaken (fun _ h => List.mem_append_right _ h))
    (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
  apply out.supplyAll le_rfl
  intro y hy
  simp only [Ξ, List.cons_append, List.nil_append, List.mem_cons] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | h
  · exact pad child (by decide)
  · exact pad low (by decide)
  · exact pad ts (by decide)
  · exact pad upper (by decide)
  · exact pad lower (by decide)
  · exact get h

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Union
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionProjection
