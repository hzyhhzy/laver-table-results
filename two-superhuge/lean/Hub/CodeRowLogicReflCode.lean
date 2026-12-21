import Hub.CodeRowLogicMultipleConflict
import Hub.CodeRowGateRejectKey
import Hub.CodeRowFlagCompare
import Hub.CodeJointLocalRow
import Hub.CodeDecoderMonotoneRows
import Hub.CodeRowMPReachModulusOpen
import Hub.CodeRowReportRequest
import Hub.CodeRowLogicOpen

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflCode
section


/-! # One separation predicate for both kinds of substitution rows

An index is the pairing of the kind, depth, input and output in that
order. Quantifying over its possible readings avoids any choice of a
decoding function. For a specified reading, pair cancellation makes
this test equivalent to the corresponding semantic comparison.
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

def index (k : Nat) (i z a b : Fin n) :=
  ex (andF (pairF a.succ b.succ 0) (MP.Tag.binary k i.succ z.succ 0))

def atIndex (insert form : Bool) (i U T D x : Fin n) : HF.Formula n :=
  .all (.all (.all (.imp (index (if form then 1 else 0) i.succ.succ.succ 2 1 0)
    (row insert form U.succ.succ.succ T.succ.succ.succ D.succ.succ.succ x.succ.succ.succ 2 1 0))))

def member (insert : Bool) (i U T D x : Fin n) :=
  andF (atIndex insert false i U T D x) (atIndex insert true i U T D x)

def code (insert : Bool) : HF.Formula 5 := member insert 0 1 2 3 4

theorem indexMap (g : Fin n → Fin m) (j : Nat) :
    rename g (index j i z a b) = index j (g i) (g z) (g a) (g b) := by
  simp only [index,MP.Tag.binary,tagged,Line.rename_ex,Line.rename_and,
    Line.rename_num,Line.rename_pair]
  rfl

theorem atIndexMap (g : Fin n → Fin m) :
    rename g (atIndex insert form i U T D x) =
      atIndex insert form (g i) (g U) (g T) (g D) (g x) := by
  simp only [atIndex,rename,indexMap,rowMap]
  rfl

theorem memberMap (g : Fin n → Fin m) :
    rename g (member insert i U T D x) = member insert (g i) (g U) (g T) (g D) (g x) := by
  simp only [member,Line.rename_and,atIndexMap]

theorem testCode (insert : Bool) (i U T D x : Fin n) :
    Strong.test (code insert) (Decoder.four U T D x) i = member insert i U T D x := by
  rw [Strong.test,code,memberMap]
  rfl

theorem indexSizeUpTo {j : Nat} (hj : j ≤ 4) (i z a b : Fin n) :
    depth (index j i z a b) ≤ 180 := by
  have h := Rejection.Probe.literalSizeAll (0 : Fin (n+3)) j
  simp only [index,MP.Tag.binary,tagged,depth_ex,depth_and,MP.Tag.size]
  omega

theorem indexSize {j : Nat} (hj : j ≤ 1) (i z a b : Fin n) :
    depth (index j i z a b) ≤ 180 := indexSizeUpTo (hj.trans (by decide)) i z a b

theorem atIndexSize (insert form : Bool) (i U T D x : Fin n) :
    depth (atIndex insert form i U T D x) ≤ 201 := by
  have q := indexSize (j:=if form then 1 else 0) (by split <;> decide) i.succ.succ.succ 2 1 0
  have w := rowSize insert form U.succ.succ.succ T.succ.succ.succ D.succ.succ.succ
    x.succ.succ.succ 2 1 0
  simp only [atIndex,depth]
  omega

theorem memberSize (insert : Bool) (i U T D x : Fin n) :
    depth (member insert i U T D x) ≤ 205 := by
  have a := atIndexSize insert false i U T D x
  have b := atIndexSize insert true i U T D x
  rw [member,depth_and]
  omega

theorem codeSize (insert : Bool) : depth (code insert) ≤ 205 := memberSize ..

structure Address (Γ : List (HF.Formula n)) (k : Nat) (i z a b h r w : Fin n) : Prop where
  label : Pf Γ (numeralF h k) 24
  outer : Pf Γ (pairF h r i) 24
  middle : Pf Γ (pairF z w r) 24
  inner : Pf Γ (pairF a b w) 24

variable {j : Nat} {h w : Fin n}

theorem Address.map (q : Address Γ j i z a b h r w) (e : Force.extend g Γ Δ) :
    Address Δ j (g i) (g z) (g a) (g b) (g h) (g r) (g w) :=
  ⟨mapLit e q.label, mapPair e q.outer, mapPair e q.middle, mapPair e q.inner⟩

theorem Address.readUpTo (q : Address Γ j i z a b h r w) (hj : j ≤ 4) :
    Pf Γ (index j i z a b) 132 := by
  have v : Build Γ (index j i z a b) Strong.K 132 := by
    unfold index
    apply Build.one w
    rw [Line.rename_and,Line.rename_pair,MP.Tag.binary,Line.rename_ex,Line.rename_and,Line.rename_pair,
      tagged,Line.rename_ex,Line.rename_and,Line.rename_num,Line.rename_pair]
    refine Build.and (e:=96) (done q.inner) ?_
    apply Build.one r
    rw [Line.rename_and,Line.rename_pair,Line.rename_ex,Line.rename_and,Line.rename_num,Line.rename_pair]
    refine Build.and (e:=60) (done q.middle) ?_
    apply Build.one h
    rw [Line.rename_and,Line.rename_num,Line.rename_pair]
    exact (done q.label).and (done q.outer)
  exact v (fit ((indexSizeUpTo hj ..).trans (by decide)))

theorem Address.read (q : Address Γ j i z a b h r w) (hj : j ≤ 1) :
    Pf Γ (index j i z a b) 132 := q.readUpTo (hj.trans (by decide))

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflCode

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflDecode
section


/-! # Comparing and decoding witnesses for a row index -/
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

variable {j j' : Nat} {h w r' h' w' z' a' b' : Fin n}

theorem Address.toRow (q : Address Γ (if form then 1 else 0) i z a b h r w)
    (src : Pf Γ (member insert i U T D x) d) :
    Pf Γ (row insert form U T D x z a b) (d+200) := by
  have v : Pf Γ (atIndex insert form i U T D x) (d+24) := by
    have s := fit ((memberSize insert i U T D x).trans (by decide))
    cases form
    · exact src.left s
    · exact src.right s
  have sz := atIndexSize insert form i U T D x
  have u := (v.allE z).enlarge (max_le le_rfl (fit (sz.trans (by decide)))) le_rfl
  rw [rename] at u
  simp only [atIndex,depth] at sz
  have v' := (u.allE a).enlarge (max_le le_rfl (fit (by
    simp only [depth,depth_rename]
    omega))) le_rfl
  rw [Line.rename_comp,rename] at v'
  have e := (v'.allE b).enlarge (max_le le_rfl (fit (by
    simp only [depth,depth_rename]
    omega))) le_rfl
  rw [Line.rename_comp,rename,indexMap,rowMap] at e
  exact pad (ap e (q.read (by split <;> decide))) (by omega)

private theorem changePair (A : MP.Context Γ U) (eq : Pf Γ (.eq s t) (2^224+2048))
    (h : Pf Γ (pairF a b s) 24) : Pf Γ (pairF a b t) (2^224+4096) := by
  have e (z : Fin n) : Pf Γ (.eq z z) (2^224+2053) :=
    pad (Order.AtRank.refl (by decide) A.env z) (by decide)
  have w : Order.AtRank.Agree Strong.K Γ (three a b s) (three a b t) (2^224+2053) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))
    · exact ⟨e _,e _⟩
    · exact ⟨e _,e _⟩
    · exact ⟨pad eq (by decide),Order.AtRank.symm (by decide) A.env eq⟩
  have l := Order.AtRank.congr A.env (pairF 0 1 2) (by rw [MP.Tag.size]; decide) _ _ w (by decide)
  rw [Line.rename_pair,Line.rename_pair,MP.Tag.size] at l
  exact pad (ap l h) (by decide)

open private MP.Tag.changeOutput from Hub.CodeDecoderMonotoneRows

theorem Address.equal (q : Address Γ j i z a b h r w)
    (o : Address Γ j' i z' a' b' h' r' w') (C : MP.Context Γ U) :
    Pf Γ (.eq z z') (2^225) ∧ Pf Γ (.eq a a') (2^225) ∧ Pf Γ (.eq b b') (2^225) := by
  have e := (cancel injective C q.outer o.outer).2
  have y := MP.Tag.changeOutput C e q.middle
  obtain ⟨ez,ew⟩ := cancel injective C y o.middle
  have l := changePair C (pad ew (by decide)) q.inner
  obtain ⟨ea,eb⟩ := cancel injective C l o.inner
  exact ⟨pad ez (by decide),pad ea (by decide),pad eb (by decide)⟩

private def seven (U T D x z a b : Fin n) : Fin 7 → Fin n :=
  Fin.cases U (Fin.cases T (Fin.cases D (Decoder.four x z a b)))

theorem changeRow (C : MP.Context Γ U) (p : Pf Γ (row insert form U T D x z a b) d)
    (ez : Pf Γ (.eq z z') (2^225)) (ea : Pf Γ (.eq a a') (2^225))
    (eb : Pf Γ (.eq b b') (2^225)) :
    Pf Γ (row insert form U T D x z' a' b') (max d (2^225)+3000) := by
  have e (z : Fin n) : Pf Γ (.eq z z) (2^225+5) :=
    pad (Order.AtRank.refl (by decide) C.env z) (by decide)
  have w : Order.AtRank.Agree Strong.K Γ (seven U T D x z a b) (seven U T D x z' a' b') (2^225+5) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_
      (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))))))
    · exact ⟨e _,e _⟩
    · exact ⟨e _,e _⟩
    · exact ⟨e _,e _⟩
    · exact ⟨e _,e _⟩
    · exact ⟨pad ez (by decide),Order.AtRank.symm (by decide) C.env ez⟩
    · exact ⟨pad ea (by decide),Order.AtRank.symm (by decide) C.env ea⟩
    · exact ⟨pad eb (by decide),Order.AtRank.symm (by decide) C.env eb⟩
  have sz := rowSize insert form (0 : Fin 7) 1 2 3 4 5 6
  have l := Order.AtRank.congr C.env (row insert form 0 1 2 3 4 5 6)
    (by unfold Strong.K;omega) _ _ w (by decide)
  rw [rowMap,rowMap] at l
  exact pad (ap l p) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflDecode

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflMember
section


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

variable {j : Nat} {h w : Fin n}

theorem withAddressUpTo (src : Pf Γ (index j i z a b) 0) (hj : j ≤ 4)
    (sq : depth p ≤ 2000)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ h r w, Address Δ j (g i) (g z) (g a) (g b) h r w →
        Pf Δ (rename g p) d) : Pf Γ p (d+200) := by
  let P := andF (pairF a.succ b.succ 0) (MP.Tag.binary j i.succ z.succ 0)
  let H := P :: Γ.map (rename Fin.succ)
  have e := Strong.bind Γ P
  have sz := indexSizeUpTo hj i z a b
  have sm : depth P ≤ 2000 := by
    rw [index,depth_ex] at sz
    unfold P
    omega
  obtain ⟨f,r,_,_⟩ := MP.parts (get (Γ:=H) (p:=P) (d:=0) List.mem_cons_self) sm
  have k : Pf H (rename Fin.succ p) (max 24 (max 24 d+48)+48) := by
    refine openCode (x:=z.succ) (y:=0) (c:=i.succ) (e:=d) (by omega) r (by rw [depth_rename];exact sq) ?_
    intro m Δ g j' h u l t o
    rw [Line.rename_comp]
    have a' : Pf Δ (pairF (g a.succ) (g b.succ) (g 0)) 24 :=
      mapPair (x:=a.succ) (y:=b.succ) (z:=0) j' f
    exact body (Force.comp e j') h u (g 0) ⟨l,t,o,a'⟩
  exact pad (src.exE k (by unfold index at sz; unfold price Strong.K;omega) (by unfold price Strong.K;omega))
    (by omega)

theorem withAddress (src : Pf Γ (index j i z a b) 0) (hj : j ≤ 1)
    (sq : depth p ≤ 2000)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ h r w, Address Δ j (g i) (g z) (g a) (g b) h r w →
        Pf Δ (rename g p) d) : Pf Γ p (d+200) :=
  withAddressUpTo src (hj.trans (by decide)) sq body

private theorem atIntro (body : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → ∀ z a b, Pf Δ (index (if form then 1 else 0) (g i) z a b) 0 →
    Pf Δ (row insert form (g U) (g T) (g D) (g x) z a b) d) :
    Pf Γ (atIndex insert form i U T D x) (d+14) := by
  let P := index (if form then 1 else 0) i.succ.succ.succ 2 1 0
  let H := Γ.map (rename Fin.succ)
  let Θ := H.map (rename Fin.succ)
  have j : Force.extend Fin.succ Γ H := fun _ h => List.mem_map_of_mem h
  have k : Force.extend Fin.succ H Θ := fun _ h => List.mem_map_of_mem h
  have e := Force.comp j (Force.comp k (Strong.bind Θ P))
  have u := body e 2 1 0 (get List.mem_cons_self)
  have sz := atIndexSize insert form i U T D x
  apply u.impI.allI.allI.allI.enlarge _ le_rfl
  simp only [price,max_le_iff]
  simp only [atIndex,depth] at sz
  simp only [depth,P,Function.comp_apply] at sz ⊢
  unfold Strong.K
  omega

private theorem Address.atCase (q : Address Γ (if form then 1 else 0) i z a b h r w)
    (C : MP.Context Γ U) (src : Pf Γ (row insert form U T D x z a b) d) (k : Bool) :
    Pf Γ (atIndex insert k i U T D x) (max d (2^225)+3214) := by
  refine atIntro (d:=max d (2^225)+3200) ?_
  intro m Δ g e z' a' b' t
  apply withAddress t (by split <;> decide) ((rowSize ..).trans (by decide))
  intro l Θ f j' h' r' w' t'
  rw [rowMap]
  have E := Force.comp e j'
  have Q := q.map E
  have C' := C.map E
  by_cases same : k = form
  · subst k
    have w := carry E src
    rw [rowMap] at w
    obtain ⟨ez,ea,eb⟩ := Q.equal t' C'
    exact changeRow C' w ez ea eb
  · have ne : (if k then 1 else 0) ≠ (if form then 1 else 0 : Nat) := by
      cases k <;> cases form <;> first | exact (same rfl).elim | decide
    have L := Gate.Label.ofPair C' (pad Q.label (by decide)) (pad Q.outer (by decide))
      (by split <;> decide)
    have o := L.deny (Force.sameContext Θ) ne (by split <;> decide) t'.label t'.outer
    let R := row insert k (f (g U)) (f (g T)) (f (g D)) (f (g x)) (f z') (f a') (f b')
    have sz : depth R ≤ 197 := rowSize ..
    apply (extra (R.imp .bot) o).impI.classical.enlarge _ (by omega)
    simp only [Strong.K,price,depth]
    omega

theorem Address.memberOf (q : Address Γ (if form then 1 else 0) i z a b h r w)
    (C : MP.Context Γ U) (src : Pf Γ (row insert form U T D x z a b) d) :
    Pf Γ (member insert i U T D x) (max d (2^225)+3300) := by
  have sm := fit ((memberSize insert i U T D x).trans (by decide))
  exact pad ((q.atCase C src false).andI (q.atCase C src true) sm) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflMember

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialCompressed
section



/-! # Semantic content of an internally constructed arithmetic table -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure (Mod Div divSizeSmall)
open Logic.Finite (Stage Bit Mark)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf pad get ap extra carry fit room)
open HistoryAgreement.Graph (Ground)
open Source.Forcing.Arithmetic (prodF)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {p q : HF.Formula n}
    {D B M T l i j x y z a b r s u v w k : Fin n}
variable {U H N c h L : Fin n} {insert form : Bool}
open private Line.rename_prod from Hub.ClassCost
open private Unpair.prodDepth from Hub.CodeAddSeedMul

/-- The set of addresses is retained in the proof of the correspondence.
Only the length, modulus multiplier and product occur in the arithmetic code. -/
def Compressed (Γ : List (HF.Formula n)) (insert : Bool) (U T D x l M v : Fin n) : Prop :=
  ∃ H, Pf Γ (Strong.law (code insert) l H (Source.Forcing.Decoder.four U T D x)) 0 ∧
       AddSeed.Pf Γ (Stage l M H l v) 0

theorem Compressed.map (c : Compressed Γ insert U T D x l M v) (e : Force.extend f Γ Δ) :
    Compressed Δ insert (f U) (f T) (f D) (f x) (f l) (f M) (f v) := by
  obtain ⟨H,t,b⟩ := c
  have p := carry e t
  have q := Values.carry e b
  rw [Strong.renameLaw,Source.Forcing.Decoder.four_map] at p
  rw [Stage.map] at q
  exact ⟨f H,p,q⟩

private theorem select (law : Pf Γ (Strong.law (code insert) l H (Source.Forcing.Decoder.four U T D x)) 0)
    (i : Fin n) :
    Pf Γ ((HF.Formula.mem i H).imp (andF (.mem i l) (member insert i U T D x))) 26 ∧
    Pf Γ ((andF (.mem i l) (member insert i U T D x)).imp (.mem i H)) 26 := by
  let σ := Source.Forcing.Decoder.four U T D x
  have small := (codeSize insert).trans (show 205 ≤ 1000 by decide)
  have b := Strong.rowSize small l.succ H.succ (Fin.succ ∘ σ) 0
  have t := (law.allE i).enlarge (max_le le_rfl (fit (by
    change depth (.all (Strong.row (code insert) l.succ H.succ (Fin.succ ∘ σ) 0)) ≤ 4000
    rw [depth]; omega))) le_rfl
  rw [Strong.renameRow] at t
  have r := fit ((Strong.rowSize small l H σ i).trans (by decide))
  have a : Pf Γ (Strong.row (code insert) l H σ i) 2 := t
  have z := And.intro (a.left r) (a.right r)
  simp only [Strong.part,σ,testCode] at z
  exact z

theorem Compressed.read (c : Compressed Γ insert U T D x l M v)
    (q : Address Γ (if form then 1 else 0) i z a b h r w)
    (m : Mod Γ M i s u B) (il : AddSeed.Pf Γ (.mem i l) 0)
    (src : Pf Γ (Div B v) d) : Pf Γ (row insert form U T D x z a b) (max d 1024+300) := by
  obtain ⟨H,t,g⟩ := c
  have b := Finite.Stage.hit g m il
  have b' : Pf Γ (Bit B H i l v) 1000 := b.enlarge (by decide) le_rfl
  have p := ap (b'.left (fit ((Bit.size ..).trans (by decide)))) src
  have u := ap (select t i).1 (p.right (of_decide_eq_true rfl))
  have s : depth (andF (.mem i l) (member insert i U T D x)) ≤ 4000 := by
    have := memberSize insert i U T D x
    rw [depth_and,depth]
    omega
  exact pad (q.toRow (u.right (fit s))) (by omega)

theorem Compressed.write (c : Compressed Γ insert U T D x l M v)
    (q : Address Γ (if form then 1 else 0) i z a b h r w)
    (C : MP.Context Γ U) (m : Mod Γ M i s u B) (il : AddSeed.Pf Γ (.mem i l) 0)
    (src : Pf Γ (row insert form U T D x z a b) d) :
    Pf Γ (Div B v) (max d (2^225)+3500) := by
  obtain ⟨H,t,g⟩ := c
  have a' := q.memberOf C src
  have y : Pf Γ (.mem i l) 0 := il.enlarge (by decide) le_rfl
  have s : depth (andF (.mem i l) (member insert i U T D x)) ≤ 4000 := by
    have := memberSize insert i U T D x
    rw [depth_and,depth]
    omega
  have u := ap (select t i).2 (y.andI a' (fit s))
  have b' : Pf Γ (Bit B H i l v) 1000 :=
    (Finite.Stage.hit g m il).enlarge (by decide) le_rfl
  exact pad (ap (b'.right (fit ((Bit.size ..).trans (by decide))))
    (y.andI u (of_decide_eq_true rfl))) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialCompressed

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialBuild
section


/-! # Building the substitution table inside the decoder -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure (Mod Div divSizeSmall)
open Logic.Finite (Stage Bit Mark)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf pad get ap extra carry fit room)
open HistoryAgreement.Graph (Ground)
open Source.Forcing.Arithmetic (prodF)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {p q : HF.Formula n}
    {D B M T l i j x y z a b r s u v w k : Fin n}
variable {U H N c h L : Fin n} {insert form : Bool}
open private Line.rename_prod from Hub.ClassCost
open private Unpair.prodDepth from Hub.CodeAddSeedMul

/-- Separate the semantic address set, then convert its bounded section to a
product code. Both operations take place in the very same domain of numbers. -/
theorem withCompressed (A : Base Γ) (G : Ground Γ U)
    (pay₁ : Order.closed n (RawSeparate.sepF Finite.multipleTest) ∈ Γ)
    (pay₂ : Order.closed n (RawSeparate.sepF Finite.productTest) ∈ Γ)
    (pay₃ : Order.closed n (RawSeparate.sepF (code insert)) ∈ Γ)
    (nl : AddSeed.Pf Γ (number l) 512) (T D x : Fin n)
    (sq : depth q ≤ 2^245)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ M v, AddSeed.Pf Δ (number M) 0 → AddSeed.Pf Δ (number v) 0 →
        Compressed Δ insert (f U) (f T) (f D) (f x) (f l) M v → Pf Δ (rename f q) d) :
    Pf Γ q (max d (2^232+2^230)+10100) := by
  let σ := Source.Forcing.Decoder.four U T D x
  let P := Strong.law (code insert) l.succ 0 (Fin.succ ∘ σ)
  let Θ := P :: Γ.map (rename Fin.succ)
  let j := Strong.bind Γ P
  have small := (codeSize insert).trans (show 205 ≤ 1000 by decide)
  have y := Strong.separate pay₃ small l σ
  have result : Pf Θ (rename Fin.succ q) (max d (2^232+2^230)+10000) := by
    refine Finite.build (d:=d) (A.map j) (G.map j) (Values.closedMap j pay₁)
      (Values.closedMap j pay₂) (Values.num j nl) 0 (by rw [depth_rename];exact sq) ?_
    intro m Δ g e M v nm nv s
    have t := carry e (get (Γ:=Θ) (p:=P) (d:=0) List.mem_cons_self)
    unfold P σ at t
    rw [Strong.renameLaw,
       Source.Forcing.Decoder.four_map,Source.Forcing.Decoder.four_map] at t
    rw [Line.rename_comp]
    exact body (Force.comp j e) M v nm nv ⟨g 0,t,s⟩
  exact pad (y.exE (p:=P) (q:=q) result
    (room ((Strong.subsetSize small l σ).trans (by decide)))
    (by unfold price Strong.K; omega)) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialBuild

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialQuotient
section


/-! # Bounded quotient witnesses at an arithmetic table address -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure (Mod Div divSizeSmall)
open Logic.Finite (Stage Bit Mark)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf pad get ap extra carry fit room)
open HistoryAgreement.Graph (Ground)
open Source.Forcing.Arithmetic (prodF)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {p q : HF.Formula n}
    {D B M T l i j x y z a b r s u v w k : Fin n}
variable {U H N c h L : Fin n} {insert form : Bool}
open private Line.rename_prod from Hub.ClassCost
open private Unpair.prodDepth from Hub.CodeAddSeedMul

/-- An opened modulus is a positive number. The quotient in a proof of
divisibility therefore belongs to the successor of the product, regardless of
the ambient bound used to check the arithmetic report. -/
theorem withQuotient (A : Base Γ) (m : Mod Γ M i s u B)
    (sc : AddSeed.Pf Γ (successor v c) 0) (hit : Pf Γ (Div B v) e)
    (sq : depth q ≤ 2^245)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ y, AddSeed.Pf Δ (number y) 0 →
        AddSeed.Pf Δ (.mem y (f c)) 0 → AddSeed.Pf Δ (prodF y (f B) (f v)) 0 →
        Pf Δ (rename f q) d) : Pf Γ q (max e (d+2^222)+48) := by
  let N := number (0 : Fin (n+1))
  let P := prodF B.succ 0 v.succ
  let R := andF N P
  let Θ := R :: Γ.map (rename Fin.succ)
  let Λ := P :: N :: Θ
  let a := Force.comp (Strong.bind Γ R) (Force.comp (Force.addContext Θ N)
    (Force.addContext (N::Θ) P))
  have t : Pf Θ R 0 := get List.mem_cons_self
  have rt : price R ≤ Strong.K := fit (by
    simp only [R,N,P,depth_and,AddAdvance.numDepth,Unpair.prodDepth]; decide)
  have ny : AddSeed.Pf Λ N 0 := AddSeed.get (.tail _ List.mem_cons_self)
  have eq : AddSeed.Pf Λ P 0 := AddSeed.get List.mem_cons_self
  let F := (A.map a).facts
  let h := m.map a
  have nu := Commutative.mulNumber (AddSeed.pad h.product (by decide))
  have b := Commutative.bound F.data F.compare F.left F.addInd F.ind F.difference
    (AddSeed.pad ny (by decide)) nu (AddSeed.pad h.last (by decide)) (AddSeed.pad eq (by decide))
  have small := AddSeed.ap (AddAdvance.successorTest (AddSeed.pad (Values.succMap a sc) (by decide)) 0).2 b
  have nb := AddAdvance.isSuccNumber F.data.basis.env nu (AddSeed.pad h.last (by decide))
  let X := number B.succ
  have swap : AddSeed.Pf Λ (prodF 0 B.succ v.succ) (600 + 2^220) := by
    let W := F.map (Force.addContext Λ X)
    exact (Commutative.mul W.data W.compare W.left W.addInd W.ind
      (AddSeed.get (p:=X) List.mem_cons_self) (AddSeed.extra X (AddSeed.pad ny (by decide)))
      (AddSeed.extra X (AddSeed.pad eq (by decide)))).inlineProof nb
  let S := HF.Formula.mem 0 c.succ
  let T := prodF 0 B.succ v.succ
  let u := Force.comp (Force.addContext Λ S) (Force.addContext (S::Λ) T)
  have y := body (Force.comp a u) 0 (Values.num u ny) (AddSeed.get (.tail _ List.mem_cons_self))
    (AddSeed.get List.mem_cons_self)
  have z := (y.inlineProof (extra S (swap.enlarge (by decide) le_rfl))).inlineProof
    (small.enlarge (by decide) le_rfl)
  have out : Pf Θ (rename Fin.succ q) (d+2^222) := by
    exact pad ((z.inlineProof (extra N (t.right rt))).inlineProof (t.left rt)) (by omega)
  exact hit.exE (p:=R) (q:=q) out
    (room ((divSizeSmall ..).trans (by decide))) (by unfold price Strong.K; omega)

/-- Reversing the order of the two factors recovers the divisibility bit. -/
theorem toDiv (A : Base Γ) (m : Mod Γ M i s u B)
    (ny : AddSeed.Pf Γ (number y) 512) (eq : AddSeed.Pf Γ (prodF y B v) 48) :
    Pf Γ (Div B v) (2^221) := by
  let F := A.facts
  have nu := Commutative.mulNumber (AddSeed.pad m.product (by decide))
  have nb := AddAdvance.isSuccNumber F.data.basis.env nu (AddSeed.pad m.last (by decide))
  let X := number B
  let W := F.map (Force.addContext Γ X)
  have swap := (Commutative.mul W.data W.compare W.left W.addInd W.ind
    (AddSeed.extra X ny) (AddSeed.get (p:=X) List.mem_cons_self)
    (AddSeed.extra X eq)).inlineProof nb
  exact (MP.Witness.Reach.Pure.divIntro ny swap).enlarge (by decide) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialQuotient

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignBase
section




/-! # Formula and term comparison over two assignment slots -/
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

def equalAt (T s t a x : Fin n) : HF.Formula n :=
  .all (.imp (tripleF T.succ a.succ s.succ 0) (tripleF T.succ x.succ t.succ 0))

theorem equalMap (f : Fin n → Fin m) :
    rename f (equalAt T s t a x) = equalAt (f T) (f s) (f t) (f a) (f x) := by
  rw [equalAt,rename,rename,tripleMap,tripleMap]
  rfl

theorem equalSize (T s t a x : Fin n) : depth (equalAt T s t a x) = 32 := rfl

def answer (formula : Bool) (U T D a x s t : Fin n) :=
  if formula then law (sat U D a s) (sat U D x t) else equalAt T s t a x

theorem answerMap (f : Fin n → Fin m) :
    rename f (answer formula U T D a x s t) =
      answer formula (f U) (f T) (f D) (f a) (f x) (f s) (f t) := by
  cases formula
  · exact equalMap f
  · simp only [answer,↓reduceIte,law,Line.rename_and,rename,satMap]

theorem answerSize (formula : Bool) (U T D a x s t : Fin n) :
    depth (answer formula U T D a x s t) ≤ 200 := by
  cases formula <;>
    simp only [answer,Bool.false_eq_true,↓reduceIte,equalSize,law,depth_and,depth,satDepth] <;> decide

def row (formula : Bool) (U T D a x : Fin n) (R : HF.Formula (n+2)) :=
  HF.Formula.all (.all (.imp R (answer formula U.succ.succ T.succ.succ D.succ.succ
    a.succ.succ x.succ.succ 1 0)))

theorem rowSize (formula : Bool) (U T D a x : Fin n) (small : depth R ≤ 1500) :
    depth (row formula U T D a x R) ≤ 1503 := by
  have h := answerSize formula U.succ.succ T.succ.succ D.succ.succ a.succ.succ x.succ.succ 1 0
  rw [row,depth,depth,depth]
  omega

theorem rowUse (h : Pf Γ (row formula U T D a x R) d) (small : depth R ≤ 1500)
    (u : Pf Γ (rename (Fin.cases t (Fin.cases s id)) R) e) :
    Pf Γ (answer formula U T D a x s t) (max d e+10) := by
  have sz := rowSize formula U T D a x small
  have g := (h.allE s).enlarge (max_le le_rfl (fit (sz.trans (by decide)))) le_rfl
  rw [rename] at g
  rw [row,depth] at sz
  have w := (g.allE t).enlarge (max_le le_rfl (fit (by
    rw [depth,depth_rename]
    rw [depth] at sz
    omega))) le_rfl
  rw [Line.rename_comp,rename,answerMap] at w
  have eq : atSlot t ∘ Fin.cases 0 (Fin.succ ∘ atSlot s) =
      Fin.cases t (Fin.cases s id) := funext (Fin.cases rfl fun _ => rfl)
  rw [eq] at w
  exact pad (ap w u) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignRelation
section



/-! # Shifted assignments for generalisation

A bound slot below the depth is unchanged on the two sides. Old free
slot zero moves to the bound slot at depth, while old free slot i+1
moves to free slot i. Both sides read their own stack in the same term
directory. No concrete witness for a term code is baked into the test.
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
open Source.Forcing.Arithmetic.Test (tagged)
open private Line.rename_num Line.rename_pair Line.rename_number
  from Hub.ClassCost

def port (k l : Nat) (T s t i j : Fin n) : HF.Formula n :=
  .all (.all (.imp (tagged k 1 i.succ.succ) (.imp (tagged l 0 j.succ.succ)
    (equalAt T.succ.succ s.succ.succ t.succ.succ 1 0))))

def oldBound (T s t z : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 z.succ) (port 0 0 T.succ s.succ t.succ 0 0))

def oldHead (T s t z : Fin n) : HF.Formula n :=
  .all (.imp (empty 0) (port 1 0 T.succ s.succ t.succ 0 z.succ))

def oldFree (T s t N : Fin n) : HF.Formula n :=
  .all (.imp (number 0) (.all (.imp (successor 1 0)
    (.imp (.mem 0 N.succ.succ) (port 1 1 T.succ.succ s.succ.succ t.succ.succ 0 1)))))

def matchAt (U T N z s t : Fin n) :=
  andF (.mem s U) (andF (.mem t U) (andF (oldFree T s t N)
    (andF (oldBound T s t z) (oldHead T s t z))))

def matchTwo (U T N z : Fin n) :=
  matchAt U.succ.succ T.succ.succ N.succ.succ z.succ.succ 1 0

def compare (formula : Bool) (U T D N z a x : Fin n) :=
  row formula U T D a x (matchTwo U T N z)

variable {k k' : Nat}

theorem portDepth (hk : k ≤ 28) (hl : k' ≤ 28) (T s t i j : Fin n) :
    depth (port k k' T s t i j) ≤ 815 := by
  have := MP.Tag.tagSize hk 1 i.succ.succ
  have := MP.Tag.tagSize hl 0 j.succ.succ
  simp only [port,depth,equalSize]
  omega

theorem matchSize (U T N z s t : Fin n) : depth (matchAt U T N z s t) ≤ 850 := by
  have a := portDepth (k:=0) (k':=0) (by decide) (by decide) T.succ s.succ t.succ 0 0
  have b := portDepth (k:=1) (k':=0) (by decide) (by decide) T.succ s.succ t.succ 0 z.succ
  have c := portDepth (k:=1) (k':=1) (by decide) (by decide)
    T.succ.succ s.succ.succ t.succ.succ 0 1
  have ni {m : Nat} (x : Fin m) : depth (number x) = 19 := rfl
  have zi {m : Nat} (x : Fin m) : depth (empty x) = 2 := rfl
  have si {m : Nat} (x y : Fin m) : depth (successor x y) = 7 := rfl
  simp only [matchAt,oldFree,oldHead,oldBound,depth_and,depth,ni,zi,si]
  omega

theorem portMap (f : Fin n → Fin m) :
    rename f (port k k' T s t i j) = port k k' (f T) (f s) (f t) (f i) (f j) := by
  simp only [port,rename,tagged,Line.rename_ex,Line.rename_and,Line.rename_num,Line.rename_pair,equalMap]
  rfl

theorem freeMap (f : Fin n → Fin m) :
    rename f (oldFree T s t N) = oldFree (f T) (f s) (f t) (f N) := by
  simp only [oldFree,rename,Line.rename_number,portMap]
  rfl

theorem boundMap (f : Fin n → Fin m) :
    rename f (oldBound T s t z) = oldBound (f T) (f s) (f t) (f z) := by
  simp only [oldBound,rename,portMap]
  rfl

theorem headMap (f : Fin n → Fin m) :
    rename f (oldHead T s t z) = oldHead (f T) (f s) (f t) (f z) := by
  simp only [oldHead,rename,portMap]
  rfl

theorem matchMap (f : Fin n → Fin m) :
    rename f (matchAt U T N z s t) = matchAt (f U) (f T) (f N) (f z) (f s) (f t) := by
  simp only [matchAt,Line.rename_and,rename,freeMap,boundMap,headMap]

theorem compareMap (f : Fin n → Fin m) :
    rename f (compare formula U T D N z a x) =
    compare formula (f U) (f T) (f D) (f N) (f z) (f a) (f x) := by
  rw [compare,row,rename,rename,rename,matchTwo,matchMap,answerMap]
  rfl

theorem compareUse (h : Pf Γ (compare formula U T D N z a x) d)
    (u : Pf Γ (matchAt U T N z s t) e) :
    Pf Γ (answer formula U T D a x s t) (max d e+10) := by
  apply rowUse (s:=s) (t:=t) h ((matchSize ..).trans (by decide))
  rw [matchTwo,matchMap]
  exact u

theorem compareIntro (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ s t,
    Pf Δ (matchAt (f U) (f T) (f N) (f z) s t) 0 →
    Pf Δ (answer formula (f U) (f T) (f D) (f a) (f x) s t) d) :
    Pf Γ (compare formula U T D N z a x) (d+10) := by
  let R := matchTwo U T N z
  let H := Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ H := fun _ h => List.mem_map_of_mem h
  have j := Force.comp i (bind H R)
  have p := body j 1 0 (get List.mem_cons_self)
  have size := rowSize formula U T D a x (R:=R) ((matchSize ..).trans (by decide))
  have q := p.impI.allI.allI
  apply q.enlarge _ le_rfl
  simp only [price,max_le_iff]
  simp only [row,depth] at size
  simp only [depth,R,matchTwo,Function.comp_apply] at size ⊢
  unfold Strong.K
  omega

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignRelation

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignVariable
section




/-! # Functionality of free variable tags and transport of an entry -/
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
open AddSeed (Env)

private theorem oneSame (E : Env Γ) (a : AddSeed.Pf Γ (numeralF x 1) 24)
    (b : AddSeed.Pf Γ (numeralF y 1) 24) : AddSeed.Pf Γ (.eq x y) 1800 := by
  let P := andF (empty (0 : Fin (n+1))) (successor 0 x.succ)
  let Q := andF (empty (0 : Fin (n+2))) (successor 0 y.succ.succ)
  let H := P :: Γ.map (rename Fin.succ)
  let Θ := Q :: H.map (rename Fin.succ)
  have u : AddSeed.Pf H P 0 := AddSeed.get List.mem_cons_self
  have r : AddSeed.Pf Θ (andF (empty 1) (successor 1 x.succ.succ)) 0 := AddSeed.raise Q u
  have s : AddSeed.Pf Θ Q 0 := AddSeed.get List.mem_cons_self
  have E' := (E.next P).next Q
  have e := E'.emptyEq (r.left (of_decide_eq_true rfl)) (s.left (of_decide_eq_true rfl))
  have t := DecoderArithmetic.Unpair.shiftSucc E' (AddSeed.pad e (by decide))
    (r.right (of_decide_eq_true rfl))
  let S := successor (0 : Fin (n+2)) x.succ.succ
  have v := AddAdvance.sameSucc (E'.push S) (x:=0) (a:=x.succ.succ) (AddSeed.get List.mem_cons_self)
    (AddSeed.extra S (s.right (of_decide_eq_true rfl)))
  rw [numeralF,numeralF] at a b
  have g : AddSeed.Pf H (ex Q) 24 := AddSeed.raise P b
  have f := g.exE (q:=.eq x.succ y.succ) (v.inlineProof t)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact AddSeed.pad (a.exE (q:=.eq x y) f
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide)

theorem freeCodeNumber (h : Pf Γ (tagged 1 c i) 0) : Pf Γ (number c) 2200 := by
  refine pad (MP.Tag.openTag (p:=number c) (e:=2100) (by decide) h
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ g j t _ q
  have k := MP.Witness.Reach.Grow.outputGuard (Γ:=pairF t (g i) (g c) :: Δ)
    (x:=t) (y:=g i) (z:=g c) (AddSeed.get List.mem_cons_self)
  exact pad ((k.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof q) (by decide)

private theorem variablePair (A : Base Γ) (r : Pf Γ (numeralF x 1) 24)
    (s : Pf Γ (numeralF y 1) 24) (p : Pf Γ (pairF x i a) 24)
    (q : Pf Γ (pairF y j b) 24) (e : Pf Γ (.eq i j) 672) : Pf Γ (.eq a b) 500000 := by
  let P := numeralF x 1
  let Q := numeralF y 1
  let R := pairF x i a
  let S := pairF y j b
  let Z := HF.Formula.eq i j
  have z := Force.comp (Force.addContext Γ P) (Force.addContext (P::Γ) Q)
  have w := Force.comp (Force.addContext (Q::P::Γ) R) (Force.addContext (R::Q::P::Γ) S)
  have k := Force.comp z (Force.comp w (Force.addContext (S::R::Q::P::Γ) Z))
  have B := A.map k
  have o := oneSame (x:=x) (y:=y) B.facts.data.basis.env
    (AddSeed.get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
    (AddSeed.get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
  have h := MP.Witness.Reach.Pure.pairFunctional (z:=a) (w:=b) (y:=i) (j:=j)
    B o (AddSeed.get List.mem_cons_self) (AddSeed.get (.tail _ (.tail _ List.mem_cons_self)))
    (AddSeed.get (.tail _ List.mem_cons_self))
  have t := (h.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof
    (extra S (extra R (extra Q (extra P e))))
  have t' := (t.inlineProof (extra R (extra Q (extra P q)))).inlineProof
    (extra Q (extra P p))
  exact pad ((t'.inlineProof (extra P s)).inlineProof r) (by decide)

theorem freeCodeSame (A : Base Γ) (p : Pf Γ (tagged 1 a i) 0)
    (q : Pf Γ (tagged 1 b j) 0) (e : Pf Γ (.eq i j) 672) : Pf Γ (.eq a b) 510000 := by
  refine pad (MP.Tag.openTag (p:=.eq a b) (e:=501000) (by decide) p
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f k x lit pair
  refine pad (MP.Tag.openTag (p:=.eq (f a) (f b)) (e:=500000) (by decide)
    (MP.Tag.mapTag k q) (of_decide_eq_true rfl) ?_) (by decide)
  intro l Θ g j' y lit' pair'
  exact variablePair (A.map (Force.comp k j')) (MP.Tag.mapLit j' lit) lit'
    (MP.Tag.mapPair j' pair) pair' (carry (Force.comp k j') e)

theorem moveCode (A : Base Γ) (p : Pf Γ (tripleF T a t x) 0)
    (e : Pf Γ (.eq a b) 510000) : Pf Γ (tripleF T b t x) 520000 := by
  let f : Fin 4 → Fin n := Fin.cases T (three a t x)
  let g : Fin 4 → Fin n := Fin.cases T (three b t x)
  have refl (z : Fin n) : Pf Γ (.eq z z) 510005 :=
    pad (Order.AtRank.refl (by decide) A.eq z) (by decide)
  have h : Order.AtRank.Agree Strong.K Γ f g 510005 := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)))
    · exact ⟨refl T,refl T⟩
    · exact ⟨pad e (by decide),Order.AtRank.symm (by decide) A.eq e⟩
    · exact ⟨refl t,refl t⟩
    · exact ⟨refl x,refl x⟩
  have z := Order.AtRank.congr A.eq (tripleF 0 1 2 3)
    (of_decide_eq_true rfl) _ _ h (by decide)
  exact pad (ap z p) (of_decide_eq_true rfl)

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignVariable

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialOutput
section





/-! # Stable readings of the leaves of a substitution row -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Strong (Pf pad get extra carry fit ap)
open SetArithmetic (Slots rename three)
open GraphKit (depth depth_ex depth_rename depth_and)
open MatrixEval (Arg E P)
open MatrixEval.Limited (wks top graph)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure (Mod Div)
open Calc (test openRegister openLiteral)
open Flag.Read (Reg)
open Unread (Output)
open private Line.rename_prod Line.rename_ex Line.rename_and Line.rename_num Line.rename_pair
  from Hub.ClassCost
variable {B : SortContext sig} {n m d e j k : Nat} {Γ : List (HF.Formula n)}
  {s : Slots B [] m} {ρ : Nat → Arg B} {f : Fin m → Fin n}
  {x y z a r i h w v U T D M q l L c b u t : Fin n} {p : HF.Formula n}
  {α β γ : E} {insert form : Bool}



/-- A compiled expression has a prescribed output in all extensions that
retain the same values for its source registers. -/
def Known (Γ : List (HF.Formula n)) (s : Slots B [] m) (f : Fin m → Fin n)
    (ρ : Nat → Arg B) (e : E) (x : Fin n) (d : Nat) : Prop :=
  ∀ {n' : Nat} {Δ : List (HF.Formula n')} {g : Fin n → Fin n'},
    Force.extend g Γ Δ → Base Δ →
    ∀ {C : SortContext sig} {m'} (u : Slots C [] m') (v : Fin m' → Fin n') (τ : Nat → Arg C)
      (z : Fin n'), (∀ {i y}, Reg s f ρ i y → Reg u v τ i (g y)) →
      Pf Δ (Output u v τ e z) 0 → depth (Output u v τ e z) ≤ 2^245 →
      Pf Δ (.eq z (g x)) d

theorem Known.reg (r : Reg s f ρ j x) : Known Γ s f ρ (.var j) x (2^226) := by
  intro n' Δ g e A C m' u v τ z keep H _
  obtain ⟨i,hi,w⟩ := keep r
  exact pad (openRegister A j i hi w H) (by decide)

theorem Known.lit (r : Pf Γ (numeralF x j) 24) (small : j ≤ 1) :
    Known Γ s f ρ (.lit j) x (2^226) := by
  intro n' Δ g e A C m' u v τ z _ H _
  let P := numeralF z j
  let Q := numeralF (g x) j
  let a := Force.comp (Force.addContext Δ P) (Force.addContext (P::Δ) Q)
  have lhs := openLiteral (s:=u) (f:=v) (ρ:=τ) (x:=z) A j (by omega) H
  have rhs := carry e r
  rw [Line.rename_num] at rhs
  have mid : AddSeed.Pf (Q::P::Δ) (.eq z (g x)) 1800 := by
    have p : AddSeed.Pf (Q::P::Δ) (numeralF z j) 24 := AddSeed.get (.tail _ List.mem_cons_self)
    have q : AddSeed.Pf (Q::P::Δ) (numeralF (g x) j) 24 := AddSeed.get List.mem_cons_self
    have h : j = 0 ∨ j = 1 := by omega
    rcases h with hj|hj
    · rw [hj] at p q
      exact AddSeed.pad (MP.Witness.Reach.Pure.zeroUnique (A.map a)
        (AddSeed.pad p (by decide)) (AddSeed.pad q (by decide))) (by decide)
    · rw [hj] at p q
      exact Unary.Alignment.oneSame (A.map a).facts.data.basis.env p q
  have v := mid.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
  exact pad ((v.inlineProof (extra P rhs)).inlineProof lhs) (by decide)

theorem Known.pad (r : Known Γ s f ρ α x d) (de : d ≤ e) : Known Γ s f ρ α x e := by
  intro n' Δ g h A C m' u v τ z keep H sz
  exact Strong.pad (r h A u v τ z keep H sz) de

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialOutput

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialOutputPair
section


/-! # Reading address expressions through nested graph binders -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Strong (Pf pad get extra carry fit ap)
open SetArithmetic (Slots rename three)
open GraphKit (depth depth_ex depth_rename depth_and)
open MatrixEval (Arg E P)
open MatrixEval.Limited (wks top graph)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure (Mod Div)
open Calc (test openRegister openLiteral)
open Flag.Read (Reg)
open Unread (Output)
open private Line.rename_prod Line.rename_ex Line.rename_and Line.rename_num Line.rename_pair
  from Hub.ClassCost
variable {B : SortContext sig} {n m d e j k : Nat} {Γ : List (HF.Formula n)}
  {s : Slots B [] m} {ρ : Nat → Arg B} {f : Fin m → Fin n}
  {x y z a r i h w v U T D M q l L c b u t : Fin n} {p : HF.Formula n}
  {α β γ : E} {insert form : Bool}

open private Calc.operationProof Calc.recover from Hub.CodeRowTrailProof
open private Calc.openArith from Hub.CodeRowReportRequest

private theorem both (A : Base Γ) (h : Pf Γ (Output s f ρ (.bin .pair α β) z) 0)
    (sm : depth (Output s f ρ (.bin .pair α β) z) ≤ 2^245)
    (body : Calc.BothOperands Γ s f ρ z α β (@pairF) d) : Pf Γ .bot (d+2^226) := by
  refine Calc.openArith .pair (@pairF) (s:=s) (f:=f) (ρ:=ρ) (z:=z) (a:=α) (b:=β) ?_
    A h sm body
  intro m Δ A x y z g nx ny op
  exact Calc.recover A nx ny (Calc.operationProof s x y z g op)

private theorem identify (A : Base Γ) (u : Pf Γ (pairF x y z) d)
    (v : Pf Γ (pairF x y w) 24) : Pf Γ (.eq z w) (d+300024) := by
  let P := pairF x y z
  let Q := pairF x y w
  let a := Force.comp (Force.addContext Γ P) (Force.addContext (P::Γ) Q)
  have k := MP.Witness.Reach.Pure.pairSame (x:=x) (y:=y) (z:=z) (w:=w)
    (A.map a) (AddSeed.get (.tail _ List.mem_cons_self)) (AddSeed.get List.mem_cons_self)
  have t := k.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
  exact (t.inlineProof (extra P v)).inlineProof u

private def fresh {m n} (x : Fin n) (f : Fin m → Fin n) : Fin (m+1) → Fin n := Fin.cases x f

theorem Known.pair (a : Known Γ s f ρ α x d) (b : Known Γ s f ρ β y e)
    (p : Pf Γ (pairF x y z) 24) :
    Known Γ s f ρ (.bin .pair α β) z (max d e + 2^227) := by
  intro n' Δ g j A C m' u v τ w keep H sz
  let N := (HF.Formula.eq w (g z)).imp .bot
  have bad : Pf (N :: Δ) .bot (max d e+2^220+300025+2^226) := by
    refine both (A.map (Force.addContext Δ N)) (extra N H) sz ?_
    intro k Θ l t x' y' pair L R sl sr
    let ext := Force.comp (Force.addContext Δ N) t
    let i := Force.comp j ext
    have X := a i (A.map ext) u.bind (fresh (l w) (l ∘ v)) (wks τ) x'
      (fun r => (keep r).push l (l w)) L sl
    have Y := b i (A.map ext) u.bind.bind (fresh x' (fresh (l w) (l ∘ v)))
      (wks (wks τ)) y' (fun r => ((keep r).push l (l w)).push id x') R sr
    have t' := carry i p
    rw [Line.rename_pair] at t'
    have E : Pf Θ (.eq (l w) (l (g z))) (max d e + 2^220 + 300024) := identify (A.map ext) (Calc.shiftPair (A.map ext) pair X Y) t'
    have no := carry t (get (Γ:=N::Δ) (p:=N) (d:=0) List.mem_cons_self)
    exact Strong.pad (ap no E) (by omega)
  exact bad.impI.classical.enlarge (of_decide_eq_true rfl) (by omega)

private theorem sameNext (A : Base Γ) (p : Pf Γ (successor x z) 0)
    (q : Pf Γ (successor y v) 24) (e : Pf Γ (.eq x y) d) :
    Pf Γ (.eq z v) (d+1464) := by
  let P := HF.Formula.eq x y
  let Q := successor y v
  let a := Force.comp (Force.addContext Γ P) (Force.addContext (P::Γ) Q)
  have b := (A.map a).facts.data.basis.env
  have r := Unpair.shiftSucc b (AddSeed.get (p:=P) (.tail _ List.mem_cons_self))
    (AddSeed.extra Q (AddSeed.extra P p.arithmetic))
  let S := successor y z
  have g := AddAdvance.sameSucc (x:=y) (a:=z) (b:=v) (b.push S)
    (AddSeed.get List.mem_cons_self) (AddSeed.get (.tail _ List.mem_cons_self))
  have h := (g.inlineProof r).enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
  exact (h.inlineProof (extra P q)).inlineProof e

theorem Known.next (a : Known Γ s f ρ α x d) (p : Pf Γ (successor x y) 24) :
    Known Γ s f ρ (.bin .add α (.lit 1)) y (d+2^228) := by
  intro n' Δ g j A C m' u v τ w keep H sz
  let N := (HF.Formula.eq w (g y)).imp .bot
  have bad : Pf (N :: Δ) .bot (d+1465+2^227) := by
    refine Calc.openSucc (a:=α) (s:=u) (f:=v) (ρ:=τ) (z:=w)
      (A.map (Force.addContext Δ N)) (extra N H) sz ?_
    intro k Θ l t x' step L sl
    let ext := Force.comp (Force.addContext Δ N) t
    let i := Force.comp j ext
    have X := a i (A.map ext) u.bind (fresh (l w) (l ∘ v)) (wks τ) x'
      (fun r => (keep r).push l (l w)) L sl
    have P : Pf Θ (successor (l (g x)) (l (g y))) 24 := carry i p
    have E := sameNext (A.map ext) step P X
    have no := carry t (get (Γ:=N::Δ) (p:=N) (d:=0) List.mem_cons_self)
    exact ap no E
  exact bad.impI.classical.enlarge (of_decide_eq_true rfl) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialOutputPair
