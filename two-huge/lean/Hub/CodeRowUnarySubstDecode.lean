import Hub.TermVector
import Hub.CodeRowLogicReflCode
import Hub.CodeRowLogicMultipleConflict
import Hub.CodeDecoderMonotoneRows
import Hub.CodeRowFlagLow
import Hub.CodeRowFlagCompare
import Hub.CodeRowMPReachModulusOpen
import Hub.CodeRowTrailProof
import Hub.CodeRowTrailEnter

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstDecode
section



/-! # Reading one of the five substitution fields -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Subst.Finite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Source.Forcing
open Source.Forcing.Arithmetic.Test (pairF)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename)
open Strong (Pf get carry fit room ap pad)
open Row.Rejection.Probe.Logic.Special.Alignment (index indexMap Address)
open private MP.parts from Hub.CodeRowMPContext
open private Line.rename_and Line.rename_pair Line.rename_comp
  from Hub.ClassCost
variable {n m j d e : Nat} {Γ : List (HF.Formula n)}
  {i U T D N v z x y p h r w : Fin n}

theorem heightBound (j : Nat) : height j ≤ 196 := by
  match j with
  | 0 | 1 | 2 | 3 | _+4 => exact of_decide_eq_true rfl

theorem fieldBound (j : Nat) (U T D N v z x y : Fin n) :
    depth (field j U T D N v z x y) ≤ 196 := (fieldSize ..).trans (heightBound _)

theorem indexBound (hj : j ≤ 4) (i U T D N v : Fin n) : depth (atIndex j i U T D N v) ≤ 200 := by
  have := heightBound j
  exact (atIndexSize hj ..).trans (by omega)

theorem unpack (pr : Pf Γ (pairF N v p) e) (src : Pf Γ (member i U T D p) d) :
    Pf Γ (fields i U T D N v) (max d e+10) := by
  have sz := memberSize i U T D p
  have u := (src.allE N).enlarge (max_le le_rfl (fit (sz.trans (by decide)))) le_rfl
  rw [rename] at u
  rw [member,depth] at sz
  have a := (u.allE v).enlarge (max_le le_rfl (fit (by
    rw [depth,depth_rename]
    rw [depth] at sz
    omega))) le_rfl
  rw [Line.rename_comp,rename,Line.rename_pair,fieldsMap] at a
  exact pad (ap a pr) (by omega)

theorem select (hj : j ≤ 4) (src : Pf Γ (fields i U T D N v) d) :
    Pf Γ (atIndex j i U T D N v) (d+96) := by
  have a := MP.parts src ((fieldsSize i U T D N v).trans (by decide))
  have b := MP.parts a.2.1 a.2.2.2
  have c := MP.parts b.2.1 b.2.2.2
  have k := MP.parts c.2.1 c.2.2.2
  rcases show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega with rfl|rfl|rfl|rfl|rfl
  · exact pad b.1 (by omega)
  · exact pad a.1 (by omega)
  · exact k.1
  · exact k.2.1
  exact pad c.1 (by omega)

theorem decode (hj : j ≤ 4) (q : Address Γ j i z x y h r w)
    (src : Pf Γ (atIndex j i U T D N v) d) :
    Pf Γ (field j U T D N v z x y) (d+200) := by
  have sz := indexBound hj i U T D N v
  have u := (src.allE z).enlarge (max_le le_rfl (fit (sz.trans (by decide)))) le_rfl
  rw [rename] at u
  simp only [atIndex,depth] at sz
  have v' := (u.allE x).enlarge (max_le le_rfl (fit (by
    simp only [depth,depth_rename]
    omega))) le_rfl
  rw [Line.rename_comp,rename] at v'
  have e := (v'.allE y).enlarge (max_le le_rfl (fit (by
    simp only [depth,depth_rename]
    omega))) le_rfl
  rw [Line.rename_comp,rename,indexMap,fieldMap] at e
  exact pad (ap e (q.readUpTo hj)) (by omega)

theorem toRow (hj : j ≤ 4) (q : Address Γ j i z x y h r w)
    (pr : Pf Γ (pairF N v p) e) (src : Pf Γ (member i U T D p) d) :
    Pf Γ (field j U T D N v z x y) (max d e + 306) :=
  decode hj q (select hj (unpack pr src))

end Q5Bounds.Frontend.SetProof.Row.Unary.Subst.Finite
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstDecode

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstChange
section


/-! # Writing a field of the substitution table

Both the table parameter and the address may be decomposed at fresh
variables. Pair cancellation identifies every coordinate used in the
semantic field, including the arity and the substitution vector.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Subst.Finite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Source.Forcing
open Source.Forcing.Arithmetic.Test (pairF)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename)
open Strong (Pf get carry extra fit room ap pad)
open Row.Rejection.Probe.Logic.Special.Alignment (index indexMap Address withAddressUpTo)
open MP.Tag (mapPair cancel)
open MP.Tag.Shell (injective)
open private Line.rename_and Line.rename_pair Line.rename_comp
  from Hub.ClassCost
variable {n m j k d e : Nat} {Γ : List (HF.Formula n)}
  {i U T D N v z x y p h r w N' v' z' x' y' : Fin n}

private def eight (U T D N v z x y : Fin n) : Fin 8 → Fin n :=
  Fin.cases U (Fin.cases T (Fin.cases D (Fin.cases N (Decoder.four v z x y))))

theorem changeField (C : MP.Context Γ U) (src : Pf Γ (field j U T D N v z x y) d)
    (en : Pf Γ (.eq N N') (2^225)) (ev : Pf Γ (.eq v v') (2^225))
    (ez : Pf Γ (.eq z z') (2^225)) (ex : Pf Γ (.eq x x') (2^225))
    (ey : Pf Γ (.eq y y') (2^225)) :
    Pf Γ (field j U T D N' v' z' x' y') (max d (2^225)+3000) := by
  have e (z : Fin n) : Pf Γ (.eq z z) (2^225+5) :=
    pad (Order.AtRank.refl (by decide) C.env z) (by decide)
  have w : Order.AtRank.Agree Strong.K Γ (eight U T D N v z x y)
      (eight U T D N' v' z' x' y') (2^225+5) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_
      (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)))))))
    · exact ⟨e _,e _⟩
    · exact ⟨e _,e _⟩
    · exact ⟨e _,e _⟩
    · exact ⟨pad en (by decide),Order.AtRank.symm (by decide) C.env en⟩
    · exact ⟨pad ev (by decide),Order.AtRank.symm (by decide) C.env ev⟩
    · exact ⟨pad ez (by decide),Order.AtRank.symm (by decide) C.env ez⟩
    · exact ⟨pad ex (by decide),Order.AtRank.symm (by decide) C.env ex⟩
    · exact ⟨pad ey (by decide),Order.AtRank.symm (by decide) C.env ey⟩
  have sz := fieldBound j (0 : Fin 8) 1 2 3 4 5 6 7
  have l := Order.AtRank.congr C.env (field j 0 1 2 3 4 5 6 7)
    (by unfold Strong.K;omega) _ _ w (by decide)
  rw [fieldMap,fieldMap] at l
  exact pad (ap l src) (by omega)

theorem atIntro (hj : j ≤ 4)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ z x y, Pf Δ (index j (g i) z x y) 0 →
      Pf Δ (field j (g U) (g T) (g D) (g N) (g v) z x y) d) :
    Pf Γ (atIndex j i U T D N v) (d+14) := by
  let P := index j i.succ.succ.succ 2 1 0
  let H := Γ.map (rename Fin.succ)
  let Θ := H.map (rename Fin.succ)
  have a : Force.extend Fin.succ Γ H := fun _ h => List.mem_map_of_mem h
  have b : Force.extend Fin.succ H Θ := fun _ h => List.mem_map_of_mem h
  have e := Force.comp a (Force.comp b (Strong.bind Θ P))
  have u := body e 2 1 0 (get List.mem_cons_self)
  have sz := indexBound hj i U T D N v
  apply u.impI.allI.allI.allI.enlarge _ le_rfl
  simp only [price,max_le_iff]
  simp only [atIndex,depth] at sz
  simp only [depth,P,Function.comp_apply] at sz ⊢
  unfold Strong.K
  omega

end Q5Bounds.Frontend.SetProof.Row.Unary.Subst.Finite
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstChange

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstMember
section


/-! # Writing a field of the substitution table

Both the table parameter and the address may be decomposed at fresh
variables. Pair cancellation identifies every coordinate used in the
semantic field, including the arity and the substitution vector.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Subst.Finite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Source.Forcing
open Source.Forcing.Arithmetic.Test (pairF)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename)
open Strong (Pf get carry extra fit room ap pad)
open Row.Rejection.Probe.Logic.Special.Alignment (index indexMap Address withAddressUpTo)
open MP.Tag (mapPair)
open private Line.rename_and Line.rename_pair Line.rename_comp
  from Hub.ClassCost
variable {n m j k d e : Nat} {Γ : List (HF.Formula n)}
  {i U T D N v z x y p h r w N' v' z' x' y' : Fin n}

private theorem atCase (q : Address Γ j i z x y h r w) (C : MP.Context Γ U)
    (hj : j ≤ 4) (hk : k ≤ 4)
    (en : Pf Γ (.eq N N') (2^225)) (ev : Pf Γ (.eq v v') (2^225))
    (src : Pf Γ (field j U T D N v z x y) d) :
    Pf Γ (atIndex k i U T D N' v') (max d (2^225)+3214) := by
  refine atIntro (d:=max d (2^225)+3200) hk ?_
  intro m Δ g e z' x' y' t
  refine withAddressUpTo (d:=max d (2^225)+3000)
    (p:=field k (g U) (g T) (g D) (g N') (g v') z' x' y') t hk
    ((fieldBound ..).trans (by decide)) ?_
  intro l Θ f j' h' r' w' t'
  rw [fieldMap]
  have E := Force.comp e j'
  have Q := q.map E
  have C' := C.map E
  by_cases same : k = j
  · subst k
    have w := carry E src
    rw [fieldMap] at w
    obtain ⟨ez,ex,ey⟩ := Q.equal t' C'
    exact changeField C' w (carry E en) (carry E ev) ez ex ey
  have L := Rejection.Gate.Label.ofPair C' (pad Q.label (by decide))
    (pad Q.outer (by decide)) (by omega)
  have o := L.deny (Force.sameContext Θ) same (by omega) t'.label t'.outer
  let R := field k (f (g U)) (f (g T)) (f (g D)) (f (g N')) (f (g v')) (f z') (f x') (f y')
  have sz : depth R ≤ 196 := fieldBound k (f (g U)) (f (g T)) (f (g D))
    (f (g N')) (f (g v')) (f z') (f x') (f y')
  change Pf Θ R _
  apply (extra (R.imp .bot) o).impI.classical.enlarge _ (by omega)
  simp only [Strong.K,price,depth]
  omega

theorem fieldsOf (q : Address Γ j i z x y h r w) (C : MP.Context Γ U)
    (hj : j ≤ 4) (en : Pf Γ (.eq N N') (2^225)) (ev : Pf Γ (.eq v v') (2^225))
    (src : Pf Γ (field j U T D N v z x y) d) :
    Pf Γ (fields i U T D N' v') (max d (2^225)+3310) := by
  have t (k : Nat) (hk : k ≤ 4) := DecoderArithmetic.done (atCase q C hj hk en ev src)
  have b := (t 1 (by decide)).and ((t 0 (by decide)).and ((t 4 (by decide)).and
    ((t 2 (by decide)).and (t 3 (by decide)))))
  exact pad (b (fit ((fieldsSize i U T D N' v').trans (by decide)))) (by omega)

theorem memberOf (q : Address Γ j i z x y h r w) (C : MP.Context Γ U)
    (hj : j ≤ 4) (pr : Pf Γ (pairF N v p) 48) (src : Pf Γ (field j U T D N v z x y) d) :
    Pf Γ (member i U T D p) (max d (2^225)+3320) := by
  let P := pairF 1 0 p.succ.succ
  let H := Γ.map (rename Fin.succ)
  have a : Force.extend Fin.succ Γ H := fun _ h => List.mem_map_of_mem h
  have e := Force.comp a (Strong.bind H P)
  have C' := C.map e
  have u := mapPair e pr
  have b : Pf (P :: H.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  obtain ⟨en,ev⟩ := MP.Tag.cancel (u:=1) (v:=0) (z:=p.succ.succ) MP.Tag.Shell.injective C' u b
  have l := carry e src
  rw [fieldMap] at l
  have t : Pf (P :: H.map (rename Fin.succ))
      (fields i.succ.succ U.succ.succ T.succ.succ D.succ.succ 1 0) (max d (2^225) +3310) :=
    fieldsOf (N':=1) (v':=0) (q.map e) C' hj (pad en (by decide)) (pad ev (by decide)) l
  have sz := memberSize i U T D p
  apply t.impI.allI.allI.enlarge _ le_rfl
  simp only [price,max_le_iff]
  simp only [member,depth] at sz
  simp only [depth,P] at sz ⊢
  unfold Strong.K
  omega

end Q5Bounds.Frontend.SetProof.Row.Unary.Subst.Finite
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstMember

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstCompressed
section



/-! # Arithmetic read and write operations for free-substitution rows -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Subst.Finite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure (Mod Div divSizeSmall)
open Rejection.Probe.Logic.Finite (Stage Bit)
open Rejection.Probe.Logic.Special.Alignment (Address)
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
variable {U H N c h L P W : Fin n} {op : Nat}
open Source.Forcing.Arithmetic.Test (pairF)
open private Line.rename_pair from Hub.ClassCost
open private Line.rename_prod from Hub.ClassCost
open private Unpair.prodDepth from Hub.CodeAddSeedMul

/-- The set of addresses is retained in the proof of the correspondence.
Only the length, modulus multiplier and product occur in the arithmetic code. -/
def Compressed (Γ : List (HF.Formula n)) (U T D N W l M v : Fin n) : Prop :=
  ∃ P H, AddSeed.Pf Γ (pairF N W P) 0 ∧
       Pf Γ (Strong.law code l H (Source.Forcing.Decoder.four U T D P)) 0 ∧
       AddSeed.Pf Γ (Stage l M H l v) 0

theorem Compressed.map (c : Compressed Γ U T D N W l M v) (e : Force.extend f Γ Δ) :
    Compressed Δ (f U) (f T) (f D) (f N) (f W) (f l) (f M) (f v) := by
  obtain ⟨P,H,pr,t,b⟩ := c
  have p := carry e t
  have q := Values.carry e b
  rw [Strong.renameLaw,Source.Forcing.Decoder.four_map] at p
  rw [Stage.map] at q
  have r := Values.carry e pr
  rw [Line.rename_pair] at r
  exact ⟨f P,f H,r,p,q⟩

private theorem rowOf (law : Pf Γ (Strong.law code l H (Source.Forcing.Decoder.four U T D x)) 0)
    (i : Fin n) :
    Pf Γ ((HF.Formula.mem i H).imp (andF (.mem i l) (member i U T D x))) 26 ∧
    Pf Γ ((andF (.mem i l) (member i U T D x)).imp (.mem i H)) 26 := by
  let σ := Source.Forcing.Decoder.four U T D x
  have small := codeSize.trans (show 210 ≤ 1000 by decide)
  have b := Strong.rowSize small l.succ H.succ (Fin.succ ∘ σ) 0
  have t := (law.allE i).enlarge (max_le le_rfl (fit (by
    change depth (.all (Strong.row code l.succ H.succ (Fin.succ ∘ σ) 0)) ≤ 4000
    rw [depth]; omega))) le_rfl
  rw [Strong.renameRow] at t
  have r := fit ((Strong.rowSize small l H σ i).trans (by decide))
  have a : Pf Γ (Strong.row code l H σ i) 2 := t
  have z := And.intro (a.left r) (a.right r)
  simp only [Strong.part,σ,testCode] at z
  exact z

theorem Compressed.read (c : Compressed Γ U T D N W l M v)
    (hj : op ≤ 4) (q : Address Γ op i z a b h r w)
    (m : Mod Γ M i s u B) (il : AddSeed.Pf Γ (.mem i l) 0)
    (src : Pf Γ (Div B v) d) : Pf Γ (field op U T D N W z a b) (max d 1024+500) := by
  obtain ⟨P,H,pr,t,g⟩ := c
  have b := Stage.hit g m il
  have b' : Pf Γ (Bit B H i l v) 1000 := b.enlarge (by decide) le_rfl
  have p := ap (b'.left (fit ((Bit.size ..).trans (by decide)))) src
  have u := ap (rowOf t i).1 (p.right (of_decide_eq_true rfl))
  have s : depth (andF (.mem i l) (member i U T D P)) ≤ 4000 := by
    have := memberSize i U T D P
    rw [depth_and,depth]
    omega
  exact pad (toRow hj q (pr.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl) (u.right (fit s))) (by omega)

theorem Compressed.write (c : Compressed Γ U T D N W l M v)
    (hj : op ≤ 4) (q : Address Γ op i z a b h r w)
    (C : MP.Context Γ U) (m : Mod Γ M i s u B) (il : AddSeed.Pf Γ (.mem i l) 0)
    (src : Pf Γ (field op U T D N W z a b) d) :
    Pf Γ (Div B v) (max d (2^225)+3600) := by
  obtain ⟨P,H,pr,t,g⟩ := c
  have entry := memberOf q C hj (pr.enlarge (show AddSeed.K ≤ Strong.K by decide)
    (show 0 ≤ 48 by decide)) src
  have y : Pf Γ (.mem i l) 0 := il.enlarge (by decide) le_rfl
  have s : depth (andF (.mem i l) (member i U T D P)) ≤ 4000 := by
    have := memberSize i U T D P
    rw [depth_and,depth]
    omega
  have u := ap (rowOf t i).2 (y.andI entry (fit s))
  have b' : Pf Γ (Bit B H i l v) 1000 :=
    (Stage.hit g m il).enlarge (by decide) le_rfl
  exact pad (ap (b'.right (fit ((Bit.size ..).trans (by decide))))
    (y.andI u (of_decide_eq_true rfl))) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Unary.Subst.Finite
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstCompressed

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicVacAccept
section



/-! # Reading the deletion test at the very address used by the ordinary table -/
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

open Special.Alignment (index indexMap indexSize Address withAddress)
open SetArithmetic (three)
open private Line.rename_comp from Hub.ClassCost
variable {z' h' : Fin n}

theorem toDeleted (q : Address Γ 1 i z a b t r w)
    (src : Pf Γ (accept i e p c) d) :
    Pf Γ (deleted z a b e p c) (d+200) := by
  have sz := acceptSize i e p c
  have u := (src.allE z).enlarge (max_le le_rfl (fit (sz.trans (by decide)))) le_rfl
  rw [rename] at u
  simp only [accept,depth] at sz
  have v' := (u.allE a).enlarge (max_le le_rfl (fit (by
    simp only [depth,GraphKit.depth_rename]
    omega))) le_rfl
  rw [Line.rename_comp,rename] at v'
  have o := (v'.allE b).enlarge (max_le le_rfl (fit (by
    simp only [depth,GraphKit.depth_rename]
    omega))) le_rfl
  rw [Line.rename_comp,rename,indexMap,deletedMap] at o
  exact pad (ap o (q.read (by decide))) (by omega)

private theorem acceptIntro (body : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → ∀ z a b, Pf Δ (index 1 (g i) z a b) 0 →
    Pf Δ (deleted z a b (g e) (g p) (g c)) d) :
    Pf Γ (accept i e p c) (d+14) := by
  let P := index 1 i.succ.succ.succ 2 1 0
  let H := Γ.map (rename Fin.succ)
  let Θ := H.map (rename Fin.succ)
  have j : Force.extend Fin.succ Γ H := fun _ h => List.mem_map_of_mem h
  have k : Force.extend Fin.succ H Θ := fun _ h => List.mem_map_of_mem h
  have q := Force.comp j (Force.comp k (Strong.bind Θ P))
  have u := body q 2 1 0 (get List.mem_cons_self)
  have sz := acceptSize i e p c
  apply u.impI.allI.allI.allI.enlarge _ le_rfl
  simp only [price,max_le_iff]
  simp only [accept,depth] at sz
  simp only [depth,P,Function.comp_apply] at sz ⊢
  unfold Strong.K
  omega

private def six (z a b e p c : Fin n) : Fin 6 → Fin n :=
  Fin.cases z (Fin.cases a (Fin.cases b (three e p c)))

theorem changeDeleted (E : Order.EqEnv Γ) (ok : Pf Γ (deleted z a b e p c) d)
    (ez : Pf Γ (.eq z z') (2^225)) (ea : Pf Γ (.eq a a') (2^225))
    (eb : Pf Γ (.eq b b') (2^225)) :
    Pf Γ (deleted z' a' b' e p c) (max d (2^225)+3000) := by
  have r (z : Fin n) : Pf Γ (.eq z z) (2^225+5) :=
    pad (Order.AtRank.refl (by decide) E z) (by decide)
  have w : Order.AtRank.Agree Strong.K Γ (six z a b e p c) (six z' a' b' e p c) (2^225+5) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_
      (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)))))
    · exact ⟨pad ez (by decide),Order.AtRank.symm (by decide) E ez⟩
    · exact ⟨pad ea (by decide),Order.AtRank.symm (by decide) E ea⟩
    · exact ⟨pad eb (by decide),Order.AtRank.symm (by decide) E eb⟩
    · exact ⟨r _,r _⟩
    · exact ⟨r _,r _⟩
    · exact ⟨r _,r _⟩
  have sz := deletedSize (0 : Fin 6) 1 2 3 4 5
  have l := Order.AtRank.congr E (deleted 0 1 2 3 4 5)
    (by unfold Strong.K;omega) _ _ w (by decide)
  rw [deletedMap,deletedMap] at l
  exact pad (ap l ok) (by omega)

theorem acceptForm (q : Address Γ 1 i z a b t r w)
    (C : MP.Context Γ U) (src : Pf Γ (deleted z a b e p c) d) :
    Pf Γ (accept i e p c) (max d (2^225)+3214) := by
  refine acceptIntro (d:=max d (2^225)+3200) ?_
  intro m Δ g j z' a' b' t
  apply withAddress t (by decide) ((deletedSize ..).trans (by decide))
  intro l Θ f j' h' r' w' t'
  rw [deletedMap]
  have E := Force.comp j j'
  have Q := q.map E
  have C' := C.map E
  have o := carry E src
  rw [deletedMap] at o
  obtain ⟨ez,ea,eb⟩ := Q.equal t' C'
  exact changeDeleted C'.env o ez ea eb

theorem acceptTerm (q : Address Γ 0 i z a b t r w)
    (C : MP.Context Γ U) (e p c : Fin n) :
    Pf Γ (accept i e p c) (2^225) := by
  refine pad (acceptIntro (d:=2^224+130300) ?_) (by decide)
  intro m Δ g j z' a' b' t
  apply withAddress t (by decide) ((deletedSize ..).trans (by decide))
  intro l Θ f j' h' r' w' t'
  rw [deletedMap]
  have E := Force.comp j j'
  have Q := q.map E
  have L := Gate.Label.ofPair (C.map E) (pad Q.label (by decide))
    (pad Q.outer (by decide)) (by decide)
  have o := L.deny (Force.sameContext Θ) (show 1 ≠ 0 by decide) (by decide) t'.label t'.outer
  let R := deleted (f z') (f a') (f b') (f (g e)) (f (g p)) (f (g c))
  apply (extra (R.imp .bot) o).impI.classical.enlarge _ (by decide)
  exact of_decide_eq_true rfl

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Vac
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicVacAccept

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicVacSteps
section



/-! # Every applicable syntax step respects the two exclusions -/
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

open private MP.Tag.changeOutput from Hub.CodeDecoderMonotoneRows
open private Special.Alignment.changePair from Hub.CodeRowLogicReflCode

private theorem project (C : MP.Context Γ U)
    (ap : Pf Γ (.eq a p) 0)
    (outer : Pf Γ (pairF t r a) 0) (inner : Pf Γ (pairF i j r) 0)
    (parent : Pf Γ (pairF t' r' p) 0) (data : Pf Γ (pairF x y r') 0) :
    Pf Γ (.eq i x) (2^225) ∧ Pf Γ (.eq j y) (2^225) := by
  have eq := MP.Tag.changeOutput C (pad ap (by decide)) (pad outer (by decide))
  have b := (cancel injective C eq parent).2
  have w := Special.Alignment.changePair C (pad b (by decide)) (pad inner (by decide))
  have v := cancel injective C w data
  exact ⟨pad v.1 (by decide),pad v.2 (by decide)⟩

private theorem clashIntro
    (casesBody : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      Pf Δ (.eq z e) 0 → Pf Δ (.eq a p) 0 → Pf Δ (.eq b p) 0 → Pf Δ .bot d) :
    Pf Γ (clash z a b e p) (d+6) := by
  let r := HF.Formula.eq z e
  let s := HF.Formula.eq a p
  let t := HF.Formula.eq b p
  have w := Force.comp (Force.addContext Γ r) (Force.comp (Force.addContext (r::Γ) s)
    (Force.addContext (s::r::Γ) t))
  have out := casesBody w (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact out.impI.impI.impI.enlarge (of_decide_eq_true rfl) (by omega)

private theorem different (C : MP.Context Γ U) (nk : k ≠ 7) (hk : k ≤ 28)
    (tag : Pf Γ (numeralF t k) 0) (outer : Pf Γ (pairF t r a) 0)
    (label : Pf Γ (numeralF t' 7) 0) (head : Pf Γ (pairF t' r' p) 0)
    (u : Pf Γ (.eq a p) 0) : Pf Γ .bot (2^224+130000) := by
  have eq := MP.Tag.changeOutput C (pad u (by decide)) (pad outer (by decide))
  have same := (cancel injective C eq head).1
  exact pad (conflict C nk hk (by decide) same (pad tag (by decide))
    (pad label (by decide))) (by decide)

theorem Block.noTag (q : Block Γ U T D e c p) (C : MP.Context Γ U)
    (nk : k ≠ 7) (hk : k ≤ 28) (tag : Pf Γ (numeralF t k) 0)
    (outer : Pf Γ (pairF t r a) 0) : Pf Γ (clash z a b e p) (2^225) := by
  obtain ⟨_,_,⟨_,_,_,_,label,head,_⟩,_⟩ := q
  refine pad (clashIntro (z:=z) (a:=a) (b:=b) (e:=e) (p:=p) (d:=2^224+130000) ?_) (by decide)
  intro Δ ext _ u _
  exact different (C.map ext) nk hk (mapLit ext tag) (mapPair ext outer)
    (mapLit ext label) (mapPair ext head) u

theorem Deleted.noTag (q : Deleted Γ e p c U T D) (C : MP.Context Γ U)
    (nk : k ≠ 7) (hk : k ≤ 28) (tag : Pf Γ (numeralF t k) 0)
    (outer : Pf Γ (pairF t r a) 0) : Pf Γ (deleted z a b e p c) (2^225+24) := by
  exact pad ((q.root.noTag (z:=z) (b:=b) C nk hk tag outer).andI (q.other.noTag (z:=z) (b:=b) C nk hk tag outer)
    (of_decide_eq_true rfl)) (by decide)

private theorem impossible (q : Block Γ U T D e c w) (C : MP.Context Γ U)
    (outer : Pf Γ (pairF t r a) 0) (inner : Pf Γ (pairF i j r) 0)
    (outer' : Pf Γ (pairF t' r' b) 0) (inner' : Pf Γ (pairF i' j' r') 0)
    (left : Pf Γ (row false true U T D e z i i') d)
    (right : Pf Γ (row false true U T D e z j j') d)
    (okL : Pf Γ (deleted z i i' e p c) d) (okR : Pf Γ (deleted z j j' e p c) d)
    (ze : Pf Γ (.eq z e) 0) (aw : Pf Γ (.eq a w) 0) (bw : Pf Γ (.eq b w) 0) :
    Pf Γ .bot (max d (2^225)+4000) := by
  obtain ⟨_,_,⟨_,_,_,_,_,head,children⟩,no⟩ := q
  have l := project C aw outer inner head children
  have r := project C bw outer' inner' head children
  rcases no with no|no
  · exact no.reject C ze l.1 r.1 left okL
  · exact no.reject C ze l.2 r.2 right okR

theorem Block.binary (q : Block Γ U T D e c w) (C : MP.Context Γ U)
    (outer : Pf Γ (pairF t r a) 0) (inner : Pf Γ (pairF i j r) 0)
    (outer' : Pf Γ (pairF t' r' b) 0) (inner' : Pf Γ (pairF i' j' r') 0)
    (left : Pf Γ (row false true U T D e z i i') d)
    (right : Pf Γ (row false true U T D e z j j') d)
    (okL : Pf Γ (deleted z i i' e p c) d) (okR : Pf Γ (deleted z j j' e p c) d) :
    Pf Γ (clash z a b e w) (max d (2^225)+4010) := by
  refine pad (clashIntro (z:=z) (a:=a) (b:=b) (e:=e) (p:=w) (d:=max d (2^225)+4000) ?_) (by omega)
  intro Δ ext ze aw bw
  have l := carry ext left
  have r := carry ext right
  rw [rowMap] at l r
  exact impossible (q.map ext) (C.map ext) (mapPair ext outer) (mapPair ext inner)
    (mapPair ext outer') (mapPair ext inner') l r (p:=p) (carry ext okL) (carry ext okR)
    ze aw bw

theorem Deleted.binary (q : Deleted Γ e p c U T D) (C : MP.Context Γ U)
    (outer : Pf Γ (pairF t r a) 0) (inner : Pf Γ (pairF i j r) 0)
    (outer' : Pf Γ (pairF t' r' b) 0) (inner' : Pf Γ (pairF i' j' r') 0)
    (left : Pf Γ (row false true U T D e z i i') d)
    (right : Pf Γ (row false true U T D e z j j') d)
    (okL : Pf Γ (deleted z i i' e p c) d) (okR : Pf Γ (deleted z j j' e p c) d) :
    Pf Γ (deleted z a b e p c) (max d (2^225)+4100) := by
  have l := q.root.binary C outer inner outer' inner' left right okL okR
  have r := q.other.binary C outer inner outer' inner' left right okL okR
  exact pad (l.andI r (of_decide_eq_true rfl)) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Vac
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicVacSteps

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicVacFiltered
section




/-! # Two separations for the exceptional rows

The first set J lists the ordinary semantic comparisons. The second
keeps exactly those members of J passing the address test. Only this
second set H is sent to the product constructor.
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
variable {T e p i j l r M H J w h v s u B : Fin n}

open DecoderArithmetic.Values (closedMap)
open MP.Witness.Reach.Pure (Mod Div)
open Logic.Finite (Stage Bit)
open Strong (room)
open GraphKit (depth_rename)
open Source.Forcing.Decoder (four four_map)
open Special.Alignment (Address member memberSize code codeSize)
open private Line.rename_comp from Hub.ClassCost
variable {form : Bool} {q : HF.Formula n}

open private Special.Alignment.select from Hub.CodeRowLogicReflCode

def Filtered (Γ : List (HF.Formula n)) (U T D e p c l M v : Fin n) : Prop :=
  ∃ J H, Pf Γ (Strong.law (code false) l J (four U T D e)) 0 ∧
       Pf Γ (Strong.law acceptCode J H (four e p c e)) 0 ∧
       AddSeed.Pf Γ (Stage l M H l v) 0

theorem Filtered.map (data : Filtered Γ U T D e p c l M v) (i : Force.extend g Γ Δ) :
    Filtered Δ (g U) (g T) (g D) (g e) (g p) (g c) (g l) (g M) (g v) := by
  obtain ⟨J,H,f,t,s⟩ := data
  have a := carry i f
  have b := carry i t
  have z := DecoderArithmetic.Values.carry i s
  rw [Strong.renameLaw,four_map] at a b
  rw [Stage.map] at z
  exact ⟨g J,g H,a,b,z⟩

private theorem select (law : Pf Γ (Strong.law acceptCode J H (four e p c e)) 0)
    (i : Fin n) :
    Pf Γ ((HF.Formula.mem i H).imp (andF (.mem i J) (accept i e p c))) 26 ∧
    Pf Γ ((andF (.mem i J) (accept i e p c)).imp (.mem i H)) 26 := by
  let σ := four e p c e
  have small := acceptCodeSize.trans (show 184 ≤ 1000 by decide)
  have b := Strong.rowSize small J.succ H.succ (Fin.succ ∘ σ) 0
  have t := (law.allE i).enlarge (max_le le_rfl (fit (by
    change depth (.all (Strong.row acceptCode J.succ H.succ (Fin.succ ∘ σ) 0)) ≤ 4000
    rw [depth]; omega))) le_rfl
  rw [Strong.renameRow] at t
  have r := fit ((Strong.rowSize small J H σ i).trans (by decide))
  have a : Pf Γ (Strong.row acceptCode J H σ i) 2 := t
  have z := And.intro (a.left r) (a.right r)
  simp only [Strong.part,σ,testAccept] at z
  exact z

private theorem acceptFit (i J e p c : Fin n) :
    price (andF (.mem i J) (accept i e p c)) ≤ Strong.K := by
  apply fit
  have := acceptSize i e p c
  rw [depth_and,depth]
  omega

private theorem memberFit (i l U T D e : Fin n) :
    price (andF (.mem i l) (member false i U T D e)) ≤ Strong.K := by
  apply fit
  have := memberSize false i U T D e
  rw [depth_and,depth]
  omega

private theorem openBoth (data : Filtered Γ U T D e p c l M v)
    (m : Mod Γ M i s u B) (il : AddSeed.Pf Γ (.mem i l) 0)
    (src : Pf Γ (Div B v) d) :
    Pf Γ (member false i U T D e) (max d 1024+100) ∧
    Pf Γ (accept i e p c) (max d 1024+100) := by
  obtain ⟨J,H,t,k,g⟩ := data
  have b' : Pf Γ (Bit B H i l v) 1000 :=
    (Finite.Stage.hit g m il).enlarge (by decide) le_rfl
  have x := ap (b'.left (fit ((Bit.size ..).trans (by decide)))) src
  have y := ap (select k i).1 (x.right (of_decide_eq_true rfl))
  have z := ap (Special.Alignment.select t i).1 (y.left (acceptFit ..))
  exact ⟨pad (z.right (memberFit ..)) (by omega),pad (y.right (acceptFit ..)) (by omega)⟩

theorem Filtered.read (data : Filtered Γ U T D e p c l M v)
    (addr : Address Γ (if form then 1 else 0) i z a b h r w)
    (m : Mod Γ M i s u B) (il : AddSeed.Pf Γ (.mem i l) 0)
    (src : Pf Γ (Div B v) d) :
    Pf Γ (row false form U T D e z a b) (max d 1024+300) :=
  addr.toRow (openBoth data m il src).1

theorem Filtered.valid (data : Filtered Γ U T D e p c l M v)
    (addr : Address Γ 1 i z a b h r w)
    (m : Mod Γ M i s u B) (il : AddSeed.Pf Γ (.mem i l) 0)
    (src : Pf Γ (Div B v) d) :
    Pf Γ (deleted z a b e p c) (max d 1024+300) :=
  toDeleted addr (openBoth data m il src).2

private theorem writeBoth (data : Filtered Γ U T D e p c l M v)
    (m : Mod Γ M i s u B) (il : AddSeed.Pf Γ (.mem i l) 0)
    (src : Pf Γ (member false i U T D e) d) (keep : Pf Γ (accept i e p c) d) :
    Pf Γ (Div B v) (max d 1024+200) := by
  obtain ⟨J,H,t,k,g⟩ := data
  have y : Pf Γ (.mem i l) 0 := il.enlarge (by decide) le_rfl
  have u := ap (Special.Alignment.select t i).2 (y.andI src (memberFit ..))
  have z := ap (select k i).2 (u.andI keep (acceptFit ..))
  have b' : Pf Γ (Bit B H i l v) 1000 :=
    (Finite.Stage.hit g m il).enlarge (by decide) le_rfl
  exact pad (ap (b'.right (fit ((Bit.size ..).trans (by decide))))
    (y.andI z (of_decide_eq_true rfl))) (by omega)

theorem Filtered.writeForm (data : Filtered Γ U T D e p c l M v)
    (addr : Address Γ 1 i z a b h r w)
    (C : MP.Context Γ U) (m : Mod Γ M i s u B) (il : AddSeed.Pf Γ (.mem i l) 0)
    (src : Pf Γ (row false true U T D e z a b) d) (ok : Pf Γ (deleted z a b e p c) d) :
    Pf Γ (Div B v) (max d (2^225)+3500) := by
  have u := addr.memberOf (form:=true) C src
  exact pad (writeBoth data m il u (pad (acceptForm addr C ok) (by omega))) (by omega)

theorem Filtered.writeTerm (data : Filtered Γ U T D e p c l M v)
    (addr : Address Γ 0 i z a b h r w)
    (C : MP.Context Γ U) (m : Mod Γ M i s u B) (il : AddSeed.Pf Γ (.mem i l) 0)
    (src : Pf Γ (row false false U T D e z a b) d) :
    Pf Γ (Div B v) (max d (2^225)+3500) := by
  have u := addr.memberOf (form:=false) C src
  exact pad (writeBoth data m il u (pad (acceptTerm addr C e p c) (by omega))) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Vac
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicVacFiltered

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicVacDirectory
section


/-! # One interface for ordinary and filtered comparison tables

For the term rules there is no difference. At formula addresses the
filtered table also certifies omission of the indicated ancestors.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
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

open Logic.Vac (deleted deletedSize deletedMap Filtered Deleted)
open MP.Tag (cancel mapPair mapLit conflict)
open MP.Tag.Shell (injective)
open Strong (ap)
variable {T e p i j l r M H J w h v s u B : Fin n}

open MP.Witness.Reach.Pure (Mod Div)
open Strong (room)
open GraphKit (depth_rename)
variable {erase insert : Bool}
open private Line.rename_and Line.rename_comp from Hub.ClassCost
variable {form : Bool} {q : HF.Formula n}

def entry (erase insert form : Bool) (U T D x p c z a b : Fin n) :=
  if erase && form then andF (row insert form U T D x z a b) (deleted z a b x p c)
  else row insert form U T D x z a b

theorem entryMap (g : Fin n → Fin m) :
    rename g (entry erase insert form U T D x p c z a b) =
      entry erase insert form (g U) (g T) (g D) (g x) (g p) (g c) (g z) (g a) (g b) := by
  unfold entry
  split
  · rw [Line.rename_and,rowMap,deletedMap]
  · rw [rowMap]

theorem entrySize (erase insert form : Bool) (U T D x p c z a b : Fin n) :
    depth (entry erase insert form U T D x p c z a b) ≤ 201 := by
  have s := rowSize insert form U T D x z a b
  have t := deletedSize z a b x p c
  unfold entry
  split
  · rw [depth_and]; omega
  · omega

theorem entryRow (a₀ : Pf Γ (entry erase insert form U T D x p c z a b) d) :
    Pf Γ (row insert form U T D x z a b) (d+24) := by
  have s := fit ((entrySize erase insert form U T D x p c z a b).trans (by decide))
  unfold entry at s a₀
  split at s <;> rename_i h₀
  · rw [if_pos h₀] at a₀
    exact a₀.left s
  · rw [if_neg h₀] at a₀
    exact pad a₀ (by omega)

theorem entryDeleted (a₀ : Pf Γ (entry true insert true U T D x p c z a b) d) :
    Pf Γ (deleted z a b x p c) (d+24) :=
  a₀.right (fit ((entrySize true insert true U T D x p c z a b).trans (by decide)))

def Directory (Γ : List (HF.Formula n)) (erase insert : Bool) (U T D x p c l M v : Fin n) :=
  if erase then insert = false ∧ Filtered Γ U T D x p c l M v ∧ Deleted Γ x p c U T D
  else Compressed Γ insert U T D x l M v

theorem Directory.plain (table : Compressed Γ insert U T D x l M v) (p c : Fin n) :
    Directory Γ false insert U T D x p c l M v := table

theorem Directory.filtered (table : Filtered Γ U T D x p c l M v)
    (path : Deleted Γ x p c U T D) : Directory Γ true false U T D x p c l M v :=
  ⟨rfl,table,path⟩

theorem Directory.map (table : Directory Γ erase insert U T D x p c l M v)
    (j : Force.extend g Γ Δ) :
    Directory Δ erase insert (g U) (g T) (g D) (g x) (g p) (g c) (g l) (g M) (g v) := by
  cases erase
  · exact Directory.plain (Compressed.map table j) _ _
  · obtain ⟨rfl,t,path⟩ := table
    exact Directory.filtered (t.map j) (path.map j)

theorem Directory.read (table : Directory Γ erase insert U T D x p c l M v)
    (addr : Address Γ (if form then 1 else 0) i z a b h r w)
    (m : Mod Γ M i s u B) (il : AddSeed.Pf Γ (.mem i l) 0)
    (src : Pf Γ (Div B v) d) :
    Pf Γ (entry erase insert form U T D x p c z a b) (max d 1024+400) := by
  cases erase
  · exact pad (Compressed.read (form:=form) table addr m il src) (by omega)
  · obtain ⟨rfl,t,path⟩ := table
    cases form
    · exact pad (t.read (form:=false) addr m il src) (by omega)
    · have a₀ := t.read (form:=true) addr m il src
      exact pad (a₀.andI (t.valid addr m il src)
        (fit ((entrySize true false true U T D x p c z a b).trans (by decide)))) (by omega)

theorem Directory.write (table : Directory Γ erase insert U T D x p c l M v)
    (addr : Address Γ (if form then 1 else 0) i z a b h r w)
    (C : MP.Context Γ U) (m : Mod Γ M i s u B) (il : AddSeed.Pf Γ (.mem i l) 0)
    (src : Pf Γ (entry erase insert form U T D x p c z a b) d) :
    Pf Γ (Div B v) (max d (2^225)+3600) := by
  cases erase
  · exact pad (Compressed.write (form:=form) table addr C m il (entryRow src)) (by omega)
  · obtain ⟨rfl,t,path⟩ := table
    cases form
    · exact pad (t.writeTerm addr C m il (entryRow src)) (by omega)
    · exact pad (t.writeForm addr C m il (entryRow src) (entryDeleted src)) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicVacDirectory

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicVacDispatch
section


/-! # The two ways to close a formula comparison at a table address -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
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

open Logic.Vac (deleted deletedSize deletedMap Filtered Deleted)
open MP.Tag (cancel mapPair mapLit conflict)
open MP.Tag.Shell (injective)
open Strong (ap)
variable {T e p i j l r M H J w h v s u B : Fin n}

open MP.Witness.Reach.Pure (Mod Div)
open Strong (room)
open GraphKit (depth_rename)
variable {erase insert : Bool}
open private Line.rename_comp from Hub.ClassCost
variable {form : Bool} {q : HF.Formula n}

theorem entryTerm (src : Pf Γ (row insert false U T D x z a b) d) :
    Pf Γ (entry erase insert false U T D x p c z a b) d := by
  cases erase <;> exact src

theorem Directory.noTag (table : Directory Γ erase insert U T D x p c l M v)
    (C : MP.Context Γ U)
    (nk : k ≠ 7) (hk : k ≤ 28) (tag : Pf Γ (numeralF t k) 0)
    (outer : Pf Γ (pairF t r a) 0) (src : Pf Γ (row insert true U T D x z a b) d) :
    Pf Γ (entry erase insert true U T D x p c z a b) (max d (2^225)+100) := by
  cases erase
  · exact pad src (by omega)
  · obtain ⟨rfl,_,path⟩ := table
    have ok := path.noTag (z:=z) (b:=b) C nk hk tag outer
    have s := fit ((entrySize true false true U T D x p c z a b).trans (by decide))
    exact pad (src.andI ok s) (by omega)

variable {i' j' t' r' : Fin n} {h' : Nat}

theorem Directory.binary (table : Directory Γ erase insert U T D x p c l M v)
    (C : MP.Context Γ U)
    (outer : Pf Γ (pairF t r a) 0) (inner : Pf Γ (pairF i j r) 0)
    (outer' : Pf Γ (pairF t' r' b) 0) (inner' : Pf Γ (pairF i' j' r') 0)
    (left : Pf Γ (entry erase insert true U T D x p c z i i') d)
    (right : Pf Γ (entry erase insert true U T D x p c z j j') d)
    (src : Pf Γ (row insert true U T D x z a b) h') :
    Pf Γ (entry erase insert true U T D x p c z a b) (max h' (max d (2^225))+4200) := by
  cases erase
  · exact pad src (by omega)
  · obtain ⟨rfl,_,path⟩ := table
    have ok := path.binary C outer inner outer' inner'
      (entryRow left) (entryRow right) (entryDeleted left) (entryDeleted right)
    have s := fit ((entrySize true false true U T D x p c z a b).trans (by decide))
    exact pad (src.andI ok s) (by omega)

theorem entryDeny (E : Order.EqEnv Γ)
    (src : Pf Γ (entry true false true U T D x p c x p p) d) :
    Pf Γ .bot (d+124) :=
  Logic.Vac.deleted.missing E (entryDeleted src)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicVacDispatch

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialOutputMul
section


/-! # Multiplicative transport for a congruence address -/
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

open private Unpair.prodDepth from Hub.CodeAddSeedMul

theorem shiftProduct (A : Base Γ) (p : Pf Γ (prodF x y z) 0)
    (l : Pf Γ (.eq x u) d) (r : Pf Γ (.eq y v) e)
    (t : Pf Γ (.eq z w) j) :
    Pf Γ (prodF u v w) (max (max d e) j + 2^220) := by
  have a : Order.AtRank.Agree Strong.K Γ (three x y z) (three u v w) (max (max d e) j+5) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))
    · exact ⟨pad l (by omega),pad (Order.AtRank.symm (by decide) A.eq l) (by omega)⟩
    · exact ⟨pad r (by omega),pad (Order.AtRank.symm (by decide) A.eq r) (by omega)⟩
    exact ⟨pad t (by omega),pad (Order.AtRank.symm (by decide) A.eq t) (by omega)⟩
  have h := Order.AtRank.congr A.eq (prodF 0 1 2)
    (by rw [Unpair.prodDepth]; decide) _ _ a (by omega)
  rw [Line.rename_prod,Line.rename_prod,Unpair.prodDepth] at h
  exact pad (ap h p) (by omega)

private theorem identify (A : Base Γ) (u : Pf Γ (prodF x y z) d)
    (v : Pf Γ (prodF x y w) 24) : Pf Γ (.eq z w) (d+300024) := by
  let P := prodF x y z
  let Q := prodF x y w
  let a := Force.comp (Force.addContext Γ P) (Force.addContext (P::Γ) Q)
  have k := Unpair.LeftProof.sameMul (x:=x) (y:=y) (u:=z) (v:=w)
    (A.map a).facts.data (A.map a).facts.compare (AddSeed.get (.tail _ List.mem_cons_self)) (AddSeed.get List.mem_cons_self)
  have t := k.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
  exact pad ((t.inlineProof (extra P v)).inlineProof u) (by omega)

private def fresh {m n} (x : Fin n) (f : Fin m → Fin n) : Fin (m+1) → Fin n := Fin.cases x f

theorem Known.mul (a : Known Γ s f ρ α x d) (b : Known Γ s f ρ β y e)
    (p : Pf Γ (prodF x y z) 24) :
    Known Γ s f ρ (.bin .mul α β) z (max d e + 2^228) := by
  intro n' Δ g j A C m' u v τ w keep H sz
  let N := (HF.Formula.eq w (g z)).imp .bot
  have bad : Pf (N :: Δ) .bot (max d e+2^220+300027+2^227) := by
    refine Calc.openMul (s:=u) (f:=v) (ρ:=τ) (a:=α) (b:=β) (z:=w) (A.map (Force.addContext Δ N)) (extra N H) sz ?_
    intro k Θ l t x' y' pair L R sl sr
    let ext := Force.comp (Force.addContext Δ N) t
    let i := Force.comp j ext
    have X := a i (A.map ext) u.bind (fresh (l w) (l ∘ v)) (wks τ) x'
      (fun r => (keep r).push l (l w)) L sl
    have Y := b i (A.map ext) u.bind.bind (fresh x' (fresh (l w) (l ∘ v)))
      (wks (wks τ)) y' (fun r => ((keep r).push l (l w)).push id x') R sr
    have t' := carry i p
    rw [Line.rename_prod] at t'
    have E := identify (A.map ext) (shiftProduct (A.map ext) pair X Y (Order.AtRank.refl (by decide) (A.map ext).eq _)) t'
    have no := carry t (get (Γ:=N::Δ) (p:=N) (d:=0) List.mem_cons_self)
    exact Strong.pad (ap no E) (by omega)
  exact bad.impI.classical.enlarge (of_decide_eq_true rfl) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialOutputMul

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialCoordinates
section


/-! # Stable address coordinates under the quotient binder -/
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

open Alignment (Address)
open MatrixEval.Coding (pair)
variable {st : Trail.Stage B m}

/-- A source coordinate is stable even after register 11 has been rebound. -/
structure Coordinate (Γ : List (HF.Formula n)) (st : Trail.Stage B m) (f : Fin m → Fin n)
    (α : E) (x : Fin n) : Prop where
  here : Known Γ st.slots f st.reg α x (2^229)
  under : ∀ {m' : Nat} {Δ : List (HF.Formula m')} {g : Fin n → Fin m'},
    Force.extend g Γ Δ → ∀ y,
      Known Δ (st.push 11).slots (Fin.cases y (g ∘ f)) (st.push 11).reg α (g x) (2^229)

theorem Coordinate.reg (r : Reg st.slots f st.reg j x) (ne : j ≠ 11) :
    Coordinate Γ st f (.var j) x := by
  refine ⟨Known.pad (e:=2^229) (Known.reg r) (by decide),?_⟩
  intro m' Δ g _ y
  have rp : Flag.Register st f j x := r
  intro _ _ _ ext
  exact Known.pad (e:=2^229) (Known.reg ((rp.map g).push y ne)) (by decide) ext

theorem Coordinate.lit (r : Pf Γ (numeralF x j) 24) (small : j ≤ 1) :
    Coordinate Γ st f (.lit j) x := by
  refine ⟨Known.pad (e:=2^229) (Known.lit r small) (by decide),?_⟩
  intro m' Δ g e _
  have t := carry e r
  rw [Line.rename_num] at t
  intro _ _ _ ext
  exact Known.pad (e:=2^229) (Known.lit t small) (by decide) ext

theorem Coordinate.next (r : Reg st.slots f st.reg j x) (ne : j ≠ 11)
    (p : Pf Γ (successor x y) 24) :
    Coordinate Γ st f (.bin .add (.var j) (.lit 1)) y := by
  refine ⟨Known.pad (e:=2^229) (Known.next (Known.reg r) p) (by decide),?_⟩
  intro m' Δ g e z
  have rp : Flag.Register st f j x := r
  have t : Pf Δ (successor (g x) (g y)) 24 := carry e p
  intro _ _ _ ext
  exact Known.pad (e:=2^229) (Known.next (Known.reg ((rp.map g).push z ne)) t) (by decide) ext

def location (j : Nat) (α β γ : E) := pair (E.lit j) (pair α (pair β γ))

def divisor (α : E) := MatrixEval.Table.plus
  (MatrixEval.Table.times (.var 4) (MatrixEval.Table.plus α (.lit 1))) (.lit 1)

theorem knownLocation (q : Address Γ j i z a b h r w) (small : j ≤ 1)
    (dz : Known Γ s f ρ α z (2^229)) (aa : Known Γ s f ρ β a (2^229))
    (bb : Known Γ s f ρ γ b (2^229)) :
    Known Γ s f ρ (location j α β γ) i (2^230) := by
  exact Known.pad (e:=2^230) (Known.pair (Known.lit q.label small)
    (Known.pair dz (Known.pair aa bb q.inner) q.middle) q.outer) (by decide)

theorem knownModulus (r : Reg s f ρ 4 M) (md : Mod Γ M i t u b)
    (a : Known Γ s f ρ α i (2^230)) :
    Known Γ s f ρ (divisor α) b (2^231-2^228) := by
  have s : Pf Γ (successor i t) 24 := md.first.enlarge (by decide) (by decide)
  have p : Pf Γ (prodF M t u) 24 := md.product.enlarge (by decide) (by decide)
  have h : Pf Γ (successor u b) 24 := md.last.enlarge (by decide) (by decide)
  intro _ _ _ ext
  exact Known.pad (e:=2^231-2^228) (Known.next (Known.mul (Known.reg r) (Known.next a s) p) h) (by decide) ext

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialCoordinates

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialOutputLow
section



/-! # Recovering the length test at an already parsed address -/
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

open private Flag.registerBound from Hub.CodeRowFlagLow
open private Line.rename_comp from Hub.ClassCost
variable {st : Trail.Stage B m}

theorem Known.low (A : Base Γ) (a : Known Γ st.slots f st.reg α i (2^230)) (r : Reg st.slots f st.reg j l)
    (h : Pf Γ (st.view f (.lt α (.var j))) 0)  (sm : depth (st.view f (.lt α (.var j))) ≤ 2^245) :
    Pf Γ (.mem i l) (2^230+600) := by
  let N := (HF.Formula.mem i l).imp .bot
  let e := Force.addContext Γ N
  have bad : Pf (N::Γ) .bot (2^230+500) := by
    have v := extra N h
    change Pf _ (Calc.test st.slots f (MatrixEval.Limited.compareAt st.reg α (.var j) true)) 0 at v
    change depth (Calc.test st.slots f (MatrixEval.Limited.compareAt st.reg α (.var j) true)) ≤ _ at sm
    rw [MatrixEval.Limited.compareAt] at v sm
    refine Calc.openBound (d:=2^230+260) v sm le_rfl ?_
    intro m₁ Δ g j₁ x _ left tail size small
    refine Calc.openBound (d:=2^230+20) tail small le_rfl ?_
    intro m₂ Θ k j₂ y _ right cmp _ _
    let u := Force.comp j₁ j₂
    let t := Force.comp e u
    have A' := A.map t
    obtain ⟨i',hi,hl⟩ := r
    have eq := openRegister (s:=st.slots.bind) (ρ:=wks st.reg)
      (f:=k ∘ Fin.cases x (g ∘ f)) (x:=y) (y:=k (g l))
      A' j (.there i') (by rw [wks,hi]; rfl) (by rw [← hl]; rfl) right
    rw [Calc.test,if_pos rfl,MatrixEval.Limited.prev,MatrixEval.Limited.top,Probe.less,Probe.ltAtMap] at cmp
    have bound := Flag.registerBound (x:=k x) A' cmp eq
    have ix := a (Force.comp e j₁) (A.map (Force.comp e j₁)) st.slots (g ∘ f) st.reg x
      (fun r => Unread.Reg.map r g) left size
    have iy : Pf Θ (.eq (k x) (k (g i))) (2^230) := carry j₂ ix
    have direct := ap (Order.AtRank.mem (by decide) A'.eq iy
      (Order.AtRank.refl (by decide) A'.eq (k (g l)))) bound
    have no : Pf Θ ((HF.Formula.mem (k (g i)) (k (g l))).imp .bot) 0 :=
      carry u (get List.mem_cons_self)
    exact Strong.pad (ap no direct) (by decide)
  exact bad.impI.classical.enlarge (of_decide_eq_true rfl) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialOutputLow

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialOutputDivision
section


/-! # Reading the multiplication witness of a substitution table -/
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

open private Trail.changeAt from Hub.CodeRowMPReachModulusOpen
open MP.Witness.Reach.Pure (divRename divSizeSmall)
open MatrixEval.Table (one times)
variable {st : Trail.Stage B m}

private theorem predecessor (A : Base Γ) (eq : Pf Γ (.eq z c) 0)
    (step : Pf Γ (successor w z) 0) (sc : AddSeed.Pf Γ (successor v c) 0) :
    Pf Γ (.eq w v) (2^60) := by
  have j := Trail.changeAt (U:=successor (1 : Fin 2) 0) (f:=fun _ : Fin 1 => v)
    (d:=0) A.eq (of_decide_eq_true rfl) eq
  have u : Pf Γ (successor v z) (0+2^55) := j (sc.enlarge (by decide) le_rfl)
  let P := successor v z
  have q := Flag.samePred (y:=v) (A.map (Force.addContext Γ P))
    (extra P (pad step (by decide))) (get List.mem_cons_self)
  exact pad (q.inlineProof u) (by decide)

private theorem finish (A : Base Γ) (md : Mod Γ M i t u b) (ny : AddSeed.Pf Γ (number y) 0)
    (pr : Pf Γ (prodF y x w) 0) (step : Pf Γ (successor w z) 0)
    (eq : Pf Γ (.eq z c) 0) (sc : AddSeed.Pf Γ (successor v c) 0)
    (xb : Pf Γ (.eq x b) d) : Pf Γ (Div b v) (d+2^222) := by
  have h := predecessor A eq step sc
  have prod := shiftProduct A pr (Order.AtRank.refl (by decide) A.eq y) xb h
  let T := prodF y b v
  let e := Force.addContext Γ T
  have div := Alignment.toDiv (A.map e) (md.map e)
    (AddSeed.pad (Values.num e ny) (by decide)) (AddSeed.get List.mem_cons_self)
  exact pad (div.inlineProof prod) (by omega)

def payload (α : E) := P.eq (.var 3) (MatrixEval.Table.plus (times (.var 11) α) one)

theorem Known.divide (A : Base Γ) (md : Mod Γ M i t u b) (ny : AddSeed.Pf Γ (number y) 0)
    (sc : AddSeed.Pf Γ (successor v c) 0) (rc : Reg st.slots f st.reg 3 c)
    (ry : Reg st.slots f st.reg 11 y)
    (a : Known Γ st.slots f st.reg α b d)
    (h : Pf Γ (st.view f (payload α)) 0) (sm : depth (st.view f (payload α)) ≤ 2^245) :
    Pf Γ (Div b v) (d+2^231) := by
  let N := (Div b v).imp .bot
  let e := Force.addContext Γ N
  have bad : Pf (N::Γ) .bot (d+2^222+1+2^229+2^230) := by
    obtain ⟨j,rj,zj⟩ := rc
    refine Calc.readTest (s:=st) (a:=MatrixEval.Table.plus (times (.var 11) α) one)
      (f:=f) (A.map e) 3 j rj zj (extra N h) sm le_rfl ?_
    intro k Θ g j x' z eq src small
    let ext := Force.comp e j
    let f' : Fin (m + 1) → Fin k := Fin.cases x' (g ∘ f)
    refine Flag.Read.factor (s:=st.slots.bind) (f:=f') (ρ:=wks st.reg)
      (b:=α) (z:=z) (A.map ext) (ry.push g x') src small ?_
    intro m Δ l p C n' s' v' τ y' w keep pr step mul size
    let i := Force.comp ext p
    have a' := a i (A.map i) s' v' τ y' (fun r => keep (r.push g x')) mul size
    have div := finish (A.map i) (md.map i) (Values.num i ny) pr step
      (carry p eq) (Values.succMap p (Values.succMap ext sc)) a'
    have neg := carry (Force.comp j p) (get (Γ:=N::Γ) (p:=N) (d:=0) List.mem_cons_self)
    unfold N at neg
    rw [rename,divRename] at neg
    exact Strong.pad (ap neg div) (by omega)
  apply bad.impI.classical.enlarge _ (by omega)
  have := divSizeSmall b v
  simp only [N,price,depth,Strong.K]
  omega

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialOutputDivision

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialOpenRow
section



/-! # Opening the bounded quotient register of a table test -/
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
open private Line.rename_prod Line.rename_ex Line.rename_and Line.rename_num Line.rename_pair Line.rename_number
  from Hub.ClassCost
variable {B : SortContext sig} {n m d e j k : Nat} {Γ : List (HF.Formula n)}
  {s : Slots B [] m} {ρ : Nat → Arg B} {f : Fin m → Fin n}
  {x y z a r i h w v U T D M q l L c b u t : Fin n} {p : HF.Formula n}
  {α β γ : E} {insert form : Bool}

open MatrixEval.Limited (assign)
open MatrixEval (shift)
variable {st : Trail.Stage B m}
private theorem shape (st : Trail.Stage B m) (f : Fin m → Fin n) (a : P) :
    st.view f (.ex 11 a) = ex (andF (number 0)
      (andF (st.below (Fin.succ ∘ f) 0)
      ((st.push 11).view (Fin.cases 0 (Fin.succ ∘ f)) a))) := by
  let g := SetArithmetic.formula ArithmeticPath.canonical st.slots.bind
    (RawEndpoint.lt top (shift st.lim))
  let t := compiled st.slots.bind (shift st.lim) (assign st.reg 11) a
  change rename f (ex (andF (number 0) (andF g t))) = _
  rw [Line.rename_ex,Line.rename_and,Line.rename_number,Line.rename_and]
  rfl

theorem openAccount {a : P}
    (src : Pf Γ (st.view f (.ex 11 a)) 24)
    (sm : depth (st.view f (.ex 11 a)) ≤ 2^245)
    (sq : depth p ≤ 4000)
    (body : ∀ {k : Nat} {Δ : List (HF.Formula k)} {g : Fin n → Fin k}, Force.extend g Γ Δ →
      ∀ y, AddSeed.Pf Δ (number y) 0 →
        Pf Δ ((st.push 11).view (Fin.cases y (g ∘ f)) a) 0 →
        depth ((st.push 11).view (Fin.cases y (g ∘ f)) a) ≤ 2^245 → Pf Δ (rename g p) d) :
    Pf Γ p (d+200) := by
  rw [shape] at src sm
  let N := number (0 : Fin (n+1))
  let L := st.below (Fin.succ ∘ f) 0
  let V := (st.push 11).view (Fin.cases (0 : Fin (n+1)) (Fin.succ ∘ f)) a
  let R := andF N (andF L V)
  let Θ := R :: Γ.map (rename Fin.succ)
  let e := Force.comp (Strong.bind Γ R) (Force.comp (Force.addContext Θ N)
    (Force.addContext (N::Θ) V))
  have h : Pf Θ R 0 := get List.mem_cons_self
  change depth (ex R) ≤ 2^245 at sm
  have s := sm
  rw [depth_ex] at s
  have rc : price R ≤ Strong.K := by unfold price Strong.K;omega
  have k : depth (andF L V) ≤ 2^245 := by
    change depth (andF N (andF L V)) + _ ≤ _ at s
    rw [depth_and] at s
    omega
  have z : depth V ≤ 2^245 := by rw [depth_and] at k; omega
  have out := body e 0 (AddSeed.get (.tail _ List.mem_cons_self)) (get List.mem_cons_self) z
  have b := (out.inlineProof (extra N ((h.right rc).right
    (show price (andF L V) ≤ Strong.K by unfold price Strong.K;omega)))).inlineProof (h.left rc)
  exact pad (src.exE (p:=R) (q:=p) b (by unfold price Strong.K;omega) (Strong.room sq)) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialOpenRow

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialReader
section






/-! # From an actual substitution table hit to the semantic row -/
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

open MP.Witness.Reach.Pure (divSizeSmall divRename)
open Alignment (Address Compressed)
variable {st : Trail.Stage B m}

theorem readBit (A : Base Γ) (sc : AddSeed.Pf Γ (successor v c) 0)
    (addr : Address Γ j i z x y h r w) (small : j ≤ 1)
    (md : Mod Γ M i t u b) (rc : Reg st.slots f st.reg 3 c)
    (rm : Reg st.slots f st.reg 4 M)
    (dz : Coordinate Γ st f α z) (aa : Coordinate Γ st f β x) (bb : Coordinate Γ st f γ y)
    (src : Pf Γ (st.view f (.ex 11 (payload (divisor (location j α β γ))))) 24)
    (sm : depth (st.view f (.ex 11 (payload (divisor (location j α β γ))))) ≤ 2^245) :
    Pf Γ (Div b v) (2^232-2^228+200) := by
  refine pad (openAccount (d:=2^231-2^228+2^231)
    src sm ((divSizeSmall ..).trans (by decide)) ?_) (by decide)
  intro n' Δ g e y' ny t' st'
  rw [divRename]
  let st₁ := st.push 11
  let f₁ : Fin (m+1) → Fin n' := Fin.cases y' (g ∘ f)
  have rm' : Reg st₁.slots f₁ st₁.reg 4 (g M) :=
    ((show Flag.Register st f 4 M from rm).map g).push y' (by decide)
  have rc' : Reg st₁.slots f₁ st₁.reg 3 (g c) :=
    ((show Flag.Register st f 3 c from rc).map g).push y' (by decide)
  have q : Reg st₁.slots f₁ st₁.reg 11 y' := ⟨.here,rfl,rfl⟩
  exact Known.divide (d:=2^231-2^228) (st:=st₁) (f:=f₁) (A.map e) (md.map e)
    ny (Values.succMap e sc) rc' q (knownModulus rm' (md.map e)
      (knownLocation (addr.map e) small (dz.under e y') (aa.under e y') (bb.under e y'))) t' st'

variable {erase : Bool} {p₀ p₁ : Fin n}

theorem readEntry (A : Base Γ) (table : Alignment.Directory Γ erase insert U T D a p₀ p₁ l M v)
    (sc : AddSeed.Pf Γ (successor v c) 0)
    (addr : Address Γ (if form then 1 else 0) i z x y h r w)
    (md : Mod Γ M i t u b)
    (rl : Reg st.slots f st.reg 2 l) (rc : Reg st.slots f st.reg 3 c)
    (rm : Reg st.slots f st.reg 4 M)
    (dz : Coordinate Γ st f α z) (aa : Coordinate Γ st f β x) (bb : Coordinate Γ st f γ y)
    (src : Pf Γ (st.view f (MatrixEval.Table.row (if form then 1 else 0) α β γ)) 0)
    (sm : depth (st.view f (MatrixEval.Table.row (if form then 1 else 0) α β γ)) ≤ 2^245) :
    Pf Γ (Alignment.entry erase insert form U T D a p₀ p₁ z x y) (2^232) := by
  let j := if form then 1 else 0
  have hj : j ≤ 1 := by unfold j;split <;> decide
  let L := st.view f (.lt (location j α β γ) (.var 2))
  let R := st.view f (.ex 11 (payload (divisor (location j α β γ))))
  change Pf Γ (andF L R) 0 at src
  change depth (andF L R) ≤ 2^245 at sm
  have cost : price (andF L R) ≤ Strong.K := by unfold price Strong.K;omega
  rw [depth_and] at sm
  have lit := readBit (j:=j) A sc addr hj md rc rm dz aa bb (src.right cost) (by
    change depth R ≤ 2^245;omega)
  let P := HF.Formula.mem i l
  let inc := Force.addContext Γ P
  have read := (table.map inc).read (addr.map inc) (md.map inc) (AddSeed.get List.mem_cons_self)
    (extra P lit)
  have low : Pf Γ L 24 := src.left cost
  let e := Force.addContext Γ L
  have idx : Pf (L::Γ) P (2^230+600) :=
    Known.low (st:=st) (f:=f) (j:=2) (A.map e) (knownLocation (addr.map e) hj
      (fun {_ _ _} i => dz.here (Force.comp e i)) (fun {_ _ _} i => aa.here (Force.comp e i))
      (fun {_ _ _} i => bb.here (Force.comp e i))) rl (get List.mem_cons_self)
      (by change depth L ≤ 2^245;omega)
  have u := idx.inlineProof low
  have sz := Alignment.entrySize erase insert form U T D a p₀ p₁ z x y
  apply (u.cut read).enlarge _ (by decide)
  change max (max Strong.K (price (P.imp (Alignment.entry erase insert form U T D a p₀ p₁ z x y)))) Strong.K ≤ _
  simp only [price,P,depth,Strong.K]
  omega

theorem read (A : Base Γ) (table : Compressed Γ insert U T D a l M v)
    (sc : AddSeed.Pf Γ (successor v c) 0)
    (addr : Address Γ (if form then 1 else 0) i z x y h r w)
    (md : Mod Γ M i t u b)
    (rl : Reg st.slots f st.reg 2 l) (rc : Reg st.slots f st.reg 3 c)
    (rm : Reg st.slots f st.reg 4 M)
    (dz : Coordinate Γ st f α z) (aa : Coordinate Γ st f β x) (bb : Coordinate Γ st f γ y)
    (src : Pf Γ (st.view f (MatrixEval.Table.row (if form then 1 else 0) α β γ)) 0)
    (sm : depth (st.view f (MatrixEval.Table.row (if form then 1 else 0) α β γ)) ≤ 2^245) :
    Pf Γ (Alignment.row insert form U T D a z x y) (2^232) :=
  readEntry A (Alignment.Directory.plain table a a) sc addr md rl rc rm dz aa bb src sm

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialReader

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTableLiteral
section



/-! # Comparing two explicit numeral witnesses

At a successor open the stored predecessor, without assuming the two
proofs were produced using the same parameters or identifiers.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic.Test (numeralF)
open MP.Witness.Reach (Base)
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_and)
open AddSeed (Pf pad ap extra get)
open Values (bind fit room carry)
open private Line.rename_num from Hub.ClassCost
variable {n j k : Nat} {Γ : List (HF.Formula n)} {x y a b : Fin n}

private theorem step (E : AddSeed.Env Γ) {d : Nat} (h : Pf Γ (.eq x y) d)
    (l : Pf Γ (successor x a) 24) (r : Pf Γ (successor y b) 24) :
    Pf Γ (.eq a b) (d+1440) := by
  let P := HF.Formula.eq x y
  let Q := successor y a
  have v := Unpair.shiftSucc (x:=x) (y:=y) (E.push P) (get List.mem_cons_self) (extra _ l)
  have u := AddAdvance.sameSucc (x:=y) (a:=a) ((E.push P).push Q)
    (get List.mem_cons_self) (extra _ (extra _ r))
  exact (u.inlineProof v).inlineProof h

theorem literalIdentity (A : Base Γ) (hj : j ≤ 31)
    (u : Pf Γ (numeralF x j) 24) (v : Pf Γ (numeralF y j) 24) :
    Pf Γ (.eq x y) (2000*j+256) := by
  induction j generalizing n with
  | zero =>
    exact pad (MP.Witness.Reach.Pure.zeroUnique A (pad u (by decide)) (pad v (by decide))) (by decide)
  | succ j ih =>
    let P := andF (numeralF 0 j) (successor 0 x.succ)
    let Q := andF (numeralF 0 j) (successor 0 y.succ.succ)
    let Δ := P :: Γ.map (rename Fin.succ)
    let Θ := Q :: Δ.map (rename Fin.succ)
    have e := bind Γ P
    have f := bind Δ Q
    have a := literalSizeAll x (j+1)
    have b := literalSizeAll y.succ (j+1)
    rw [numeralF,depth_ex] at a b
    have c : price P ≤ AddSeed.K := fit (by unfold P;omega)
    have d : price Q ≤ AddSeed.K := fit (by unfold Q;omega)
    have p : Pf Δ P 0 := get List.mem_cons_self
    have q : Pf Θ Q 0 := get List.mem_cons_self
    have t := carry f (p.left c)
    rw [Line.rename_num] at t
    have B := A.map (Force.comp e f)
    have s := step B.facts.data.basis.env (ih B (by omega) t (q.left d))
      (Values.succMap f (p.right c)) (q.right d)
    have r := carry e v
    rw [Line.rename_num,numeralF] at r
    have z := r.exE (p:=Q) (q:=.eq x.succ y.succ) s
      (room (by rw [depth_ex];unfold Q;omega)) (of_decide_eq_true rfl)
    rw [numeralF] at u
    exact pad (u.exE (p:=P) (q:=.eq x y) z (room (by rw [depth_ex];unfold P;omega))
      (of_decide_eq_true rfl)) (by omega)

theorem literalLess (A : Base Γ) (lt : j < k) (hk : k ≤ 31)
    (u : Pf Γ (numeralF x j) 24) (v : Pf Γ (numeralF y k) 24) :
    Pf Γ (.mem x y) (2000*k+256) := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    let P := andF (numeralF 0 k) (successor 0 y.succ)
    let Δ := P :: Γ.map (rename Fin.succ)
    have e := bind Γ P
    have a := literalSizeAll y (k+1)
    rw [numeralF,depth_ex] at a
    have c : price P ≤ AddSeed.K := fit (by unfold P;omega)
    have p : Pf Δ P 0 := get List.mem_cons_self
    have t := carry e u
    rw [Line.rename_num] at t
    have w : Pf Δ (Unpair.before x.succ 0) (2000*k+288) := by
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with h | rfl
      · exact pad (Unpair.left (ih (A.map e) h (by omega) t (p.left c))
          (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by omega)
      exact pad (Unpair.right (literalIdentity (A.map e) (by omega) t (p.left c))
        (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by omega)
    have w' := ap (AddAdvance.successorTest (pad (p.right c) (by decide)) x.succ).2 w
    rw [numeralF] at v
    exact pad (v.exE (p:=P) (q:=.mem x y) w' (room (by rw [depth_ex];unfold P;omega))
      (of_decide_eq_true rfl)) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTableLiteral

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstReader
section




/-! # Reading any of the five substitution fields

A successful bounded lookup gives both an address below the table
length and divisibility of the coded product. The label is compared
by numeral identity, so this read covers labels 2, 3 and 4 as well.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter.Sub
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
open Logic.Special.Counter (Known Coordinate location divisor payload openAccount knownModulus literalIdentity)
open private Line.rename_prod Line.rename_ex Line.rename_and Line.rename_num Line.rename_pair
  from Hub.ClassCost
variable {B : SortContext sig} {n m d e j k : Nat} {Γ : List (HF.Formula n)}
  {s : Slots B [] m} {ρ : Nat → Arg B} {f : Fin m → Fin n}
  {x y z a r i h w v U T D M q l L c b u t : Fin n} {p : HF.Formula n}
  {α β γ : E} {insert form : Bool}

open MP.Witness.Reach.Pure (divSizeSmall divRename)
open Logic.Special.Alignment (Address)
open Row.Unary.Subst.Finite (field fieldBound Compressed)
variable {W : Fin n}
variable {st : Trail.Stage B m}

private theorem labelAt (r : Pf Γ (numeralF x j) 24) (small : j ≤ 4) :
    Known Γ s f ρ (.lit j) x (2^226) := by
  intro n' Δ g e A C m' u v τ z _ H _
  let P := numeralF z j
  let Q := numeralF (g x) j
  let a := Force.comp (Force.addContext Δ P) (Force.addContext (P::Δ) Q)
  have lhs := openLiteral (s:=u) (f:=v) (ρ:=τ) (x:=z) A j (by omega) H
  have rhs := carry e r
  rw [Line.rename_num] at rhs
  have mid := literalIdentity (x:=z) (y:=g x) (j:=j) (A.map a) (by omega)
    (AddSeed.get (.tail _ List.mem_cons_self)) (AddSeed.get List.mem_cons_self)
  have v := mid.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
  exact pad ((v.inlineProof (extra P rhs)).inlineProof lhs) (by omega)

theorem knownLocation (q : Address Γ j i z a b h r w) (small : j ≤ 4)
    (dz : Known Γ s f ρ α z (2^229)) (aa : Known Γ s f ρ β a (2^229))
    (bb : Known Γ s f ρ γ b (2^229)) :
    Known Γ s f ρ (location j α β γ) i (2^230) := by
  exact Known.pad (e:=2^230) (Known.pair (labelAt q.label small)
    (Known.pair dz (Known.pair aa bb q.inner) q.middle) q.outer) (by decide)

theorem readBit (A : Base Γ) (sc : AddSeed.Pf Γ (successor v c) 0)
    (addr : Address Γ j i z x y h r w) (small : j ≤ 4)
    (md : Mod Γ M i t u b) (rc : Reg st.slots f st.reg 3 c)
    (rm : Reg st.slots f st.reg 4 M)
    (dz : Coordinate Γ st f α z) (aa : Coordinate Γ st f β x) (bb : Coordinate Γ st f γ y)
    (src : Pf Γ (st.view f (.ex 11 (Logic.Special.Counter.payload (divisor (location j α β γ))))) 24)
    (sm : depth (st.view f (.ex 11 (Logic.Special.Counter.payload (divisor (location j α β γ))))) ≤ 2^245) :
    Pf Γ (Div b v) (2^232-2^228+200) := by
  refine pad (openAccount (d:=2^231-2^228+2^231)
    src sm ((divSizeSmall ..).trans (by decide)) ?_) (by decide)
  intro n' Δ g e y' ny t' st'
  rw [divRename]
  let st₁ := st.push 11
  let f₁ : Fin (m+1) → Fin n' := Fin.cases y' (g ∘ f)
  have rm' : Reg st₁.slots f₁ st₁.reg 4 (g M) :=
    ((show Flag.Register st f 4 M from rm).map g).push y' (by decide)
  have rc' : Reg st₁.slots f₁ st₁.reg 3 (g c) :=
    ((show Flag.Register st f 3 c from rc).map g).push y' (by decide)
  have q : Reg st₁.slots f₁ st₁.reg 11 y' := ⟨.here,rfl,rfl⟩
  exact Known.divide (d:=2^231-2^228) (st:=st₁) (f:=f₁) (A.map e) (md.map e)
    ny (Values.succMap e sc) rc' q (knownModulus rm' (md.map e)
      (knownLocation (addr.map e) small (dz.under e y') (aa.under e y') (bb.under e y'))) t' st'

theorem readEntry (A : Base Γ) (table : Compressed Γ U T D a W l M v)
    (sc : AddSeed.Pf Γ (successor v c) 0)
    (hj : j ≤ 4) (addr : Address Γ j i z x y h r w)
    (md : Mod Γ M i t u b)
    (rl : Reg st.slots f st.reg 2 l) (rc : Reg st.slots f st.reg 3 c)
    (rm : Reg st.slots f st.reg 4 M)
    (dz : Coordinate Γ st f α z) (aa : Coordinate Γ st f β x) (bb : Coordinate Γ st f γ y)
    (src : Pf Γ (st.view f (MatrixEval.Table.row j α β γ)) 0)
    (sm : depth (st.view f (MatrixEval.Table.row j α β γ)) ≤ 2^245) :
    Pf Γ (field j U T D a W z x y) (2^232) := by
  let L := st.view f (.lt (location j α β γ) (.var 2))
  let R := st.view f (.ex 11 (Logic.Special.Counter.payload (divisor (location j α β γ))))
  change Pf Γ (andF L R) 0 at src
  change depth (andF L R) ≤ 2^245 at sm
  have cost : price (andF L R) ≤ Strong.K := by unfold price Strong.K;omega
  rw [depth_and] at sm
  have lit := readBit (j:=j) A sc addr hj md rc rm dz aa bb (src.right cost) (by
    change depth R ≤ 2^245;omega)
  let P := HF.Formula.mem i l
  let inc := Force.addContext Γ P
  have read := (table.map inc).read hj (addr.map inc) (md.map inc) (AddSeed.get List.mem_cons_self)
    (extra P lit)
  have low : Pf Γ L 24 := src.left cost
  let e := Force.addContext Γ L
  have idx : Pf (L::Γ) P (2^230+600) :=
    Known.low (st:=st) (f:=f) (j:=2) (A.map e) (knownLocation (addr.map e) hj
      (fun {_ _ _} i => dz.here (Force.comp e i)) (fun {_ _ _} i => aa.here (Force.comp e i))
      (fun {_ _ _} i => bb.here (Force.comp e i))) rl (get List.mem_cons_self)
      (by change depth L ≤ 2^245;omega)
  have u := idx.inlineProof low
  have sz := fieldBound j U T D a W z x y
  apply (u.cut read).enlarge _ (by decide)
  change max (max Strong.K (price (P.imp (field j U T D a W z x y)))) Strong.K ≤ _
  simp only [price,P,depth,Strong.K]
  omega

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter.Sub
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstReader

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTableTree
section


/-! # Register arithmetic under a bounded quotient witness -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open AddSeed (Pf get ap pad extra)
open SetArithmetic (rename Slots)
open GraphKit (depth depth_and depth_ex depth_rename)
open MatrixEval (Arg E shift P Op)
open MatrixEval.Limited (bound wks top prev graph exLt cap assign)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open MP.Witness.Reach (Base)
open Trail (Fits Stage)
open private Line.rename_pair Line.rename_num Line.rename_plus Line.rename_prod
  from Hub.ClassCost
variable {B : SortContext sig} {n m d e : Nat} {Γ : List (HF.Formula n)}
  {s : Slots B [] m} {ρ : Nat → Arg B} {f : Fin m → Fin n}
  {x y z : Fin n} {a b : E} {j k : Nat} {t : Stage B m}

theorem Tree.map {r : Nat} {Δ : List (HF.Formula r)} {g : Fin n → Fin r}
    (w : Tree Γ s f ρ a x k) (u : Force.extend g Γ Δ) :
    Tree Δ s (g ∘ f) ρ a (g x) k := by
  induction w with
  | reg h nx =>
    obtain ⟨i,e,rfl⟩ := h
    exact .reg ⟨i,e,rfl⟩ (Values.num u nx)
  | lit nx hj h =>
    have v := Values.carry u h
    rw [Line.rename_num] at v
    exact .lit (Values.num u nx) hj v
  | @binary x y z a b k o nz eq _ _ l r =>
    refine .binary (Values.num u nz) ?_ l r
    have v := Values.carry u eq
    cases o <;> simp only [equation,Line.rename_pair,Line.rename_plus,Line.rename_prod] at v <;> exact v

def avoids (i : Nat) : E → Prop
  | .var j => j ≠ i
  | .lit _ => True
  | .bin _ l r => avoids i l ∧ avoids i r

theorem Tree.install (w : Tree Γ s f ρ a x k) (v : Fin n) (h : avoids j a) :
    Tree Γ s.bind (Fin.cases v f) (assign ρ j) a x k := by
  induction w with
  | reg i nx =>
    obtain ⟨i,e,rfl⟩ := i
    exact .reg ⟨.there i,by rw [assign,if_neg (show _ ≠ j from h),e];rfl,rfl⟩ nx
  | lit nx hj v => exact .lit nx hj v
  | binary nz eq _ _ l r => exact .binary nz eq (l h.1) (r h.2)

theorem Tree.raise (w : Tree Γ s f ρ a x k) (le : k ≤ j) :
    Tree Γ s f ρ a x j := by
  induction w generalizing j with
  | reg i nx => exact .reg i nx
  | lit nx hj v => exact .lit nx hj v
  | binary nz eq _ _ l r =>
    cases j with
    | zero => omega
    | succ j => exact .binary nz eq (l (by omega)) (r (by omega))

theorem Tree.checkVarWide (A : Base Γ)
    (h : ∃ i, t.reg j = .bvar i ∧ f (t.slots.bound i) = x)
    (nx : Pf Γ (number x) 512)
    (r : Tree Γ t.slots f t.reg b x k) (hk : k ≤ 24) :
    Fits Γ (t.view f (.eq (.var j) b)) (2^230) := by
  have l : Tree Γ t.slots f t.reg (.var j) x 0 := .reg h nx
  have c := (l.value A (by decide)).equal ((r.push x).valueWide A hk)
    A.facts.data.basis.env (pad (A.facts.data.basis.env.refl x) (by decide))
  change Fits Γ (test t.slots f (MatrixEval.Limited.compareAt t.reg (.var j) b false)) _
  exact c.pad (by unfold cost;omega)

theorem Tree.checkVarLong (A : Base Γ)
    (h : ∃ i, t.reg j = .bvar i ∧ f (t.slots.bound i) = x)
    (nx : Pf Γ (number x) 512)
    (r : Tree Γ t.slots f t.reg b x k) (hk : k ≤ 16) :
    Fits Γ (t.view f (.eq (.var j) b)) (2^230) :=
  Tree.checkVarWide A h nx r (by omega)

theorem Tree.checkLessWide (A : Base Γ) (l : Tree Γ t.slots f t.reg a x j)
    (r : Tree Γ t.slots f t.reg b y k) (u : Pf Γ (.mem x y) 48)
    (hj : j ≤ 24) (hk : k ≤ 24) :
    Fits Γ (t.view f (.lt a b)) (2^230) := by
  have c := (l.valueWide A hj).less ((r.push x).valueWide A hk) A u
  change Fits Γ (test t.slots f (MatrixEval.Limited.compareAt t.reg a b true)) _
  exact c.pad (by unfold cost;omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTableTree
